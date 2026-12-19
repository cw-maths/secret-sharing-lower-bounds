module

public import UniversalClique.NativeScores
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Nested dyadic marks

A mark at scale j clips a likelihood at 2^j and records units of 2^(-j).
Its alphabet and the decoder between scales are independent of the law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Quantitative

def mark (j : ℕ) (x : ℝ) : ℕ := ⌊min x (2^j) * 2^j⌋₊

theorem mark_le (j : ℕ) (x : ℝ) : mark j x ≤ 2^(2*j) := by
  have h : min x (2^j) * 2^j ≤ ((2^(2*j) : ℕ) : ℝ) := by
    push_cast
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  simpa only [mark,Nat.floor_natCast] using Nat.floor_mono h

theorem mark_coarsen {i j : ℕ} (h : i ≤ j) (x : ℝ) :
    mark i x = min (2^(2*i)) (mark j x / 2^(j-i)) := by
  have e : mark j x / 2^(j-i) = ⌊min x (2^j) * 2^i⌋₊ := by
    unfold mark
    rw [← Nat.floor_div_natCast]
    push_cast
    congr 1
    rw [div_eq_iff (by positivity), mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  rw [e]
  have hl : (2:ℝ)^i ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
  rcases le_total x (2^i) with hx|hx
  · rw [min_eq_right (by simpa [mark,min_eq_left hx,min_eq_left (hx.trans hl)] using mark_le i x :
        ⌊min x (2^j) * 2^i⌋₊ ≤ 2^(2*i))]
    simp only [mark,min_eq_left hx,min_eq_left (hx.trans hl)]
  · have cap : (((2^(2*i)) : ℕ) : ℝ) = 2^i * 2^i := by
      push_cast
      rw [two_mul,pow_add]
    have lower : 2^(2*i) ≤ ⌊min x (2^j) * 2^i⌋₊ := by
      apply Nat.le_floor
      rw [cap]
      exact mul_le_mul_of_nonneg_right (le_min hx hl) (by positivity)
    rw [min_eq_left lower]
    unfold mark
    rw [min_eq_right hx, ← cap, Nat.floor_natCast]

def normalized (j : ℕ) (K x : ℝ) : ℝ := min 1 (((mark j x : ℝ) / 2^j) / K)

/-- Any real clipping threshold K within the scale can be used. -/
theorem normalized_spec {K η : ℝ} {j : ℕ} (hK : 1 < K) (hη : 0 < η)
    (hk : K ≤ 2^j) (he : 1 / η ≤ 2^j) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ normalized j K x ∧ normalized j K x ≤ 1 ∧
    |min 1 (x / K) - normalized j K x| ≤ η := by
  have hk0 := zero_lt_one.trans hK
  refine ⟨le_min zero_le_one (by positivity), min_le_left _ _, ?_⟩
  let y := min x (2^j)
  have hy : 0 ≤ y := le_min hx (by positivity)
  have eq : min 1 (x/K) = min 1 (y/K) := by
    rcases le_total x (2^j) with h|h
    · simp [y,min_eq_left h]
    · rw [min_eq_left ((one_le_div hk0).mpr (hk.trans h)),
        min_eq_left ((one_le_div hk0).mpr (le_min (hk.trans h) hk))]
  have low : (mark j x : ℝ) / 2^j ≤ y :=
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg hy (by positivity)))
  have high : y - (mark j x : ℝ) / 2^j ≤ η := by
    have a : 1 ≤ η * 2^j := by
      rw [mul_comm]; exact (div_le_iff₀ hη).mp he
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    have b : y * 2^j < (mark j x : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [a,b]
  rw [eq]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  apply max_le (by simpa using hη.le)
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr low) hk0.le)]
  exact (div_le_iff₀ hk0).mpr (high.trans (le_mul_of_one_le_right hη.le hK.le))

end UniversalClique.Quantitative
