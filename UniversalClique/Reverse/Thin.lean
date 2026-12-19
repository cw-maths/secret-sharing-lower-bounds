module

public import UniversalClique.ClippingLoss
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Thinning one conditional distribution

At one value of all other coordinates, p is the current distribution
on target sites. A fresh row supplies slots. Each light probability
is rescaled, the excess over total mass one is normalised away, and
any deficit becomes an erasure. The KL estimate uses only unbiasedness
of the fresh row. Its variance is needed separately for the erasure cost.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Reverse

open Finset RelativeEntropy

variable {T B J : Type} [Fintype T] [Fintype B] [Fintype J]

def light (K t x : ℝ) : ℝ := if t*x ≤ K then x else 0

def heavy (K t x : ℝ) : ℝ := if t*x ≤ K then 0 else x

def proposal (K : ℝ) (p : T → ℝ) (row : B → T) (b : B) : ℝ :=
  (Fintype.card T : ℝ) / Fintype.card B *
    light K (Fintype.card T) (p (row b))

def accept (d : B → ℝ) (b : B) : ℝ := d b / max 1 (∑ i, d i)

def thin (d : B → ℝ) : Option B → ℝ
  | none => 1 - ∑ b, accept d b
  | some b => accept d b

def slotRef : Option B → ℝ
  | none => 1 / 2
  | some _ => 1 / (2 * (Fintype.card B : ℝ))

theorem thin_sum (d : B → ℝ) : ∑ b, thin d b = 1 := by
  rw [Fintype.sum_option]
  simp only [thin,sub_add_cancel]

theorem accept_le {d : B → ℝ} (hd : ∀ i, 0 ≤ d i) (b : B) : thin d (some b) ≤ d b :=
  div_le_self (hd b) (le_max_left _ _)

theorem erased (d : B → ℝ) :
    thin d none = max 0 (1 - ∑ b, d b) := by
  simp only [thin,accept,div_eq_mul_inv,← sum_mul]
  rcases le_total 1 (∑ b, d b) with h|h
  · rw [max_eq_right h, mul_inv_cancel₀ (zero_lt_one.trans_le h).ne',sub_self,
      max_eq_left (sub_nonpos.mpr h)]
  · rw [max_eq_left h,inv_one,mul_one,max_eq_right (sub_nonneg.mpr h)]

theorem thin_nn {d : B → ℝ} (hd : ∀ i, 0 ≤ d i) (b : Option B) : 0 ≤ thin d b := by
  cases b with
  | none => rw [erased]; exact le_max_left _ _
  | some b => exact div_nonneg (hd b) (zero_le_one.trans (le_max_left _ _))

theorem proposal_nn (K : ℝ) {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (row : B → T) (b : B) :
    0 ≤ proposal K p row b := by
  unfold proposal light
  apply mul_nonneg (by positivity)
  split
  · exact hp _
  · exact le_rfl

theorem thin_dominated (K : ℝ) {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (row : B → T) (b : B) :
    thin (proposal K p row) (some b) ≤
      (Fintype.card T : ℝ) / Fintype.card B * p (row b) := by
  apply (accept_le (proposal_nn K hp row) b).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold light
  split
  · exact le_rfl
  · exact hp _

private theorem keep_cost {x d t m : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hm : 0 < m)
    (hd : 0 ≤ d) (h : d ≤ t/m*x) :
    d * Real.log (d / (1 / (2*m))) ≤ d * Real.log 2 +
      t/m * (x * max 0 (Real.log (t*x))) := by
  rcases hd.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul,zero_add]
    exact mul_nonneg (by positivity) (mul_nonneg hx (le_max_left _ _))
  have a : m*d ≤ t*x := by
    apply (mul_le_mul_of_nonneg_left h hm.le).trans
    exact le_of_eq (by field_simp)
  have b : d / (1 / (2*m)) = 2 * (m*d) := by field_simp
  rw [b,Real.log_mul (by norm_num) (by positivity),mul_add,← mul_assoc (t/m)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.log_le_log (by positivity) a).trans (le_max_right _ _)) hd |>.trans
    (mul_le_mul_of_nonneg_right h (le_max_left _ _)))

private theorem light_cost {x K t : ℝ} (hx : 0 ≤ x) (hK : 0 < K) (ht : 0 < t) :
    light K t x * max 0 (Real.log (t * light K t x)) + Real.log K * heavy K t x ≤
      x * Real.log (x / t⁻¹) + t⁻¹ := by
  have a := atom_log_lower hx (inv_pos.mpr ht).le (fun _ => inv_pos.mpr ht)
  rw [div_inv_eq_mul,mul_comm x t] at a ⊢
  unfold light heavy
  by_cases h : t*x ≤ K
  · simp only [ite_eq_left h,mul_zero,add_zero]
    rcases le_total 0 (Real.log (t*x)) with l|l
    · rw [max_eq_right l]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_left l,mul_zero]
      linarith only [hx,a]
  · simp only [ite_eq_right h,zero_mul,zero_add]
    have e := mul_le_mul_of_nonneg_left (Real.log_le_log hK (not_le.mp h).le) hx
    linarith only [e,(inv_pos.mpr ht)]

/-- Cost of a realised row before averaging. -/
private theorem thin_cost [Nonempty T] [Nonempty B] (K : ℝ) {p : T → ℝ}
    (hp : ∀ i, 0 ≤ p i) (row : B → T) :
    let t := (Fintype.card T : ℝ)
    let m := (Fintype.card B : ℝ)
    let c := fun i => light K t (p i)
    kl (thin (proposal K p row)) slotRef ≤
      Real.log 2 + ∑ b, t/m * (c (row b) * max 0 (Real.log (t*c (row b)))) := by
  intro t m c
  let d := proposal K p row
  let u := thin d
  have hd := proposal_nn K hp row
  have hn : ∀ i, 0 ≤ u i := thin_nn hd
  have he : u none ≤ 1 := sub_le_self _ (sum_nonneg fun b _ => hn (some b))
  have hnone : u none * Real.log (u none / slotRef (B := B) none) ≤ u none * Real.log 2 := by
    rcases (hn none).eq_or_lt with e|e
    · simp [← e]
    apply mul_le_mul_of_nonneg_left _ e.le
    unfold slotRef
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    linarith only [he]
  have hsum : u none + ∑ b, u (some b) = 1 := by
    simpa only [Fintype.sum_option] using thin_sum d
  rw [kl,Fintype.sum_option]
  change u none * _ + ∑ b, u (some b) * _ ≤ _
  calc
    _ ≤ u none * Real.log 2 + ∑ b, (u (some b) * Real.log 2 +
        t/m * (c (row b) * max 0 (Real.log (t*c (row b))))) := by
      apply add_le_add hnone
      refine sum_le_sum fun b _ => keep_cost ?_ (by unfold t; positivity)
        (by positivity) (hn _) (accept_le hd b)
      unfold c light
      split
      · exact hp _
      · exact le_rfl
    _ = _ := by rw [sum_add_distrib,← sum_mul,← add_assoc,← add_mul,hsum,one_mul]

/-- Expected KL after the update pays for the heavy mass removed.
The slack 1 replaces the sharper 1/e from the paper. -/
theorem thin_charge [Nonempty T] [Nonempty B] {K : ℝ} (hK : 0 < K)
    {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (w : J → ℝ) (row : J → B → T)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (unbiased : ∀ f : T → ℝ, (∑ j, w j * ∑ b,
      (Fintype.card T : ℝ) / Fintype.card B * f (row j b)) = ∑ i, f i) :
    (∑ j, w j * kl (thin (proposal K p (row j))) slotRef) +
      Real.log K * ∑ i, heavy K (Fintype.card T) (p i) ≤
    kl p (fun _ => (Fintype.card T : ℝ)⁻¹) + Real.log 2 + 1 := by
  let t := (Fintype.card T : ℝ)
  have ht : 0 < t := by unfold t; positivity
  let c := fun i => light K t (p i)
  let f := fun i => c i * max 0 (Real.log (t*c i))
  have a := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (thin_cost K hp (row j)) (hw j)
  simp only [mul_add,sum_add_distrib,← sum_mul,hw1,one_mul] at a
  rw [unbiased f] at a
  have b := sum_le_sum (s := univ) fun i _ => light_cost (hp i) hK ht
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at b
  have he : (Fintype.card T : ℝ) * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  rw [he] at b
  unfold kl at *
  unfold f c t at *
  linarith only [a,b]

end UniversalClique.Reverse
