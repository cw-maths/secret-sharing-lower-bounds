module

public import UniversalClique.Overlap
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity

/-!
# The intersection bound for short panel rows

At a fixed observation, a surviving tuple gives a set of real slots.
Two tuples of opposite colours have at most one common slot. The
weights below are joint masses, so the argument requires neither
conditioning on a common observation nor symmetrising the tuples.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Reverse

open Finset Overlap

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The colouring is fixed by the visible keys, message and panel. -/
def Clique (colour : S → S → Bool) (a : Bool) (A : Finset S) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → colour i j = a

omit [Fintype S] in
theorem intersection_le_one {colour : S → S → Bool} {A B : Finset S}
    (ha : Clique colour false A) (hb : Clique colour true B) :
    (A ∩ B).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  by_contra ne
  exact Bool.false_ne_true ((ha i ia j ja ne).symm.trans (hb i ib j jb ne))

def hit (p : Finset S → ℝ) (i : S) : ℝ := ∑ A, if i ∈ A then p A else 0

theorem hit_nn {p : Finset S → ℝ} (hp : ∀ A, 0 ≤ p A) (i : S) : 0 ≤ hit p i :=
  sum_nonneg fun A _ => by split; exact hp A; exact le_rfl

/-- The dot product counts the expected intersection under independent draws,
scaled by the two masses. -/
theorem hit_product (p q : Finset S → ℝ) :
    ∑ i, hit p i * hit q i = ∑ A, ∑ B, p A * q B * (A ∩ B).card := by
  simp only [hit, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  calc
    _ = ∑ i : S, if i ∈ A ∩ B then p A * q B else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]
    _ = _ := by rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem hit_bound (p q : Finset S → ℝ) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (colour : S → S → Bool)
    (hc : ∀ A, 0 < p A → Clique colour false A)
    (hd : ∀ A, 0 < q A → Clique colour true A) :
    (common (hit p) (hit q))^2 ≤
      (Fintype.card S : ℝ) * ((∑ A, p A) * ∑ B, q B) := by
  have h : (∑ i, hit p i * hit q i) ≤ (∑ A, p A) * ∑ B, q B := by
    rw [hit_product,sum_mul_sum]
    refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
    rcases (hp A).eq_or_lt with ha|ha
    · simp [← ha]
    rcases (hq B).eq_or_lt with hb|hb
    · simp [← hb]
    apply mul_le_of_le_one_right (mul_nonneg ha.le hb.le)
    exact_mod_cast intersection_le_one (hc A ha) (hd B hb)
  unfold common
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_univ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun i _ => ?_) h
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
    (le_min (hit_nn hp i) (hit_nn hq i)) (hit_nn hp i)

/-- For L rows of at most L/16 slots the joint hit overlap is at most
L/8 times the sum of the two observation masses. -/
theorem short_rows (L : ℕ) (hs : 16 * Fintype.card S ≤ L^2)
    (p q : Finset S → ℝ) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (colour : S → S → Bool)
    (hc : ∀ A, 0 < p A → Clique colour false A)
    (hd : ∀ A, 0 < q A → Clique colour true A) :
    common (hit p) (hit q) ≤ L/8 * ((∑ A, p A) + ∑ B, q B) := by
  let P := ∑ A, p A
  let Q := ∑ B, q B
  have a : 0 ≤ P := sum_nonneg fun A _ => hp A
  have b : 0 ≤ Q := sum_nonneg fun B _ => hq B
  have c : 16 * (Fintype.card S : ℝ) ≤ (L : ℝ)^2 := by exact_mod_cast hs
  have d := hit_bound p q hp hq colour hc hd
  change common (hit p) (hit q) ^ 2 ≤ (Fintype.card S : ℝ) * (P * Q) at d
  have e : common (hit p) (hit q) ^ 2 ≤ ((L : ℝ)/8 * (P+Q))^2 := by
    linarith only [d, mul_le_mul_of_nonneg_right c (mul_nonneg a b),
      sq_nonneg ((L : ℝ) * (P-Q))]
  exact le_of_sq_le_sq e (by positivity)

end UniversalClique.Reverse
