module

public import UniversalClique.Reverse.Intersection

/-!
# A direct obstruction for the marked and thinned panel laws

For each bit, p is the joint law of the observation and surviving slot set.
The mass of a slot in the marked experiment is q. Choosing a uniform row
of the thinned tuple gives hit / L on real slots. The missing mass accounts
for both thinning erasures and any initial failure to decode.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Reverse

open Finset Overlap

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]

/-- A branch can have zero mass on some observations. -/
structure PanelBranch (L : ℕ) (colour : V → S → S → Bool) (a : Bool)
    (p : V → Finset S → ℝ) (q : V → S → ℝ) : Prop where
  nn : ∀ v A, 0 ≤ p v A
  total : ∑ v, ∑ A, p v A = 1
  correct : ∀ v A, 0 < p v A → Clique (colour v) a A
  marked : ∑ v, ∑ i, q v i = 1
  dominated : ∀ v i, hit (p v) i ≤ L * q v i

def missing (L : ℕ) (p : V → Finset S → ℝ) : ℝ :=
  (L : ℝ) - ∑ v, ∑ A, p v A * A.card

theorem hit_total (p : Finset S → ℝ) : ∑ i, hit p i = ∑ A, p A * A.card := by
  unfold hit
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

variable {L : ℕ} {colour : V → S → S → Bool}
  {p₀ p₁ : V → Finset S → ℝ} {q₀ q₁ : V → S → ℝ}

private theorem sum_loss {p : V → Finset S → ℝ} {q : V → S → ℝ} {a : Bool}
    (b : PanelBranch L colour a p q) :
    ∑ v, loss (fun i => L * q v i) (hit (p v)) = missing L p := by
  simp only [missing,loss,sum_sub_distrib,← mul_sum,b.marked,mul_one,hit_total]

private theorem sum_common (b₀ : PanelBranch L colour false p₀ q₀)
    (b₁ : PanelBranch L colour true p₁ q₁) :
    ∑ v, common (fun i => L * q₀ v i) (fun i => L * q₁ v i) =
      L * (1 - (∑ v, ∑ i, |q₀ v i - q₁ v i|)/2) := by
  calc
    _ = ∑ v, ∑ i, L * (q₀ v i + q₁ v i - |q₀ v i - q₁ v i|)/2 := by
      refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
      rcases le_total (q₀ v i) (q₁ v i) with h|h
      · rw [min_eq_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)),
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    _ = _ := by
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_sub_distrib,sum_add_distrib,b₀.marked,b₁.marked]
      ring

/-- TV plus the two erasure fractions is at least 3/4. This version
avoids division by L. The slot space can be any labelling of the panel. -/
theorem panel_tradeoff (hs : 16 * Fintype.card S ≤ L^2)
    (b₀ : PanelBranch L colour false p₀ q₀) (b₁ : PanelBranch L colour true p₁ q₁) :
    3 * (L : ℝ) / 4 ≤ L * ((∑ v, ∑ i, |q₀ v i - q₁ v i|)/2) +
      missing L p₀ + missing L p₁ := by
  have h := sum_le_sum (s := univ) fun v _ =>
    (common_sub_loss_le _ _ _ _ (b₀.dominated v) (b₁.dominated v)).trans
      (short_rows L hs _ _ (b₀.nn v) (b₁.nn v) (colour v) (b₀.correct v) (b₁.correct v))
  rw [sum_sub_distrib, sum_common b₀ b₁, sum_add_distrib, sum_loss b₀, sum_loss b₁,
    ← mul_sum,sum_add_distrib,b₀.total,b₁.total] at h
  linarith only [h]

theorem panel_obstruction (hl : 0 < L) (hs : 16 * Fintype.card S ≤ L^2)
    (b₀ : PanelBranch L colour false p₀ q₀) (b₁ : PanelBranch L colour true p₁ q₁)
    (hpriv : (∑ v, ∑ i, |q₀ v i - q₁ v i|)/2 ≤ 1/4)
    (herase : missing L p₀ + missing L p₁ ≤ L/4) : False := by
  have h := panel_tradeoff hs b₀ b₁
  linarith only [h,herase,mul_le_mul_of_nonneg_left hpriv (Nat.cast_nonneg L),
    show (0 : ℝ) < L from Nat.cast_pos.mpr hl]

end UniversalClique.Reverse
