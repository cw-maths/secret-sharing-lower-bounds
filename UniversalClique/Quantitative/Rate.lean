module

public import Init

/-!
# Inverting the proposed setup threshold

The discrete multiplier rounds down both outer binary logarithms.
All estimates include the factor-six construction and arbitrary padding
up to the next block. No entropy bound is assumed in the arithmetic.
-/

@[expose] public section
namespace UniversalClique.Quantitative

def tower : Nat → Nat
  | 0 => 1
  | h+1 => 2 ^ tower h

theorem tower_mono {i j : Nat} (h : i ≤ j) : tower i ≤ tower j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem height_lt (h : Nat) : h < tower h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h ih => exact Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self

/-- Least height reaching n. The recurrence advances at most one level. -/
def logStar : Nat → Nat
  | 0 => 0
  | n+1 => if n+1 ≤ tower (logStar n) then logStar n else logStar n + 1

theorem logStar_le (n h : Nat) : logStar n ≤ h ↔ n ≤ tower h := by
  induction n generalizing h with
  | zero => simp [logStar]
  | succ n ih =>
    have base := (ih (logStar n)).mp (Nat.le_refl _)
    rw [logStar]
    split
    next fit =>
      exact ⟨fun e => Nat.le_trans fit (tower_mono e),
        fun e => (ih h).mpr (by omega)⟩
    next miss =>
      constructor
      · intro e
        have step : tower (logStar n) < tower (logStar n + 1) := Nat.lt_two_pow_self
        exact Nat.le_trans (by omega : n+1 ≤ tower (logStar n + 1)) (tower_mono e)
      · intro e
        by_cases bad : h ≤ logStar n
        · exact False.elim (miss (Nat.le_trans e (tower_mono bad)))
        · omega

def rate (n : Nat) : Nat := (logStar n).log2.log2

def threshold (d : Nat) : Nat := tower (2 ^ (2 ^ d))

theorem rate_ge {n d : Nat} (h : threshold d < n) : d ≤ rate n := by
  have hl : 2 ^ (2 ^ d) < logStar n := Nat.lt_of_not_ge fun e =>
    Nat.not_le_of_lt h ((logStar_le _ _).mp e)
  have h₁ : 2 ^ d ≤ (logStar n).log2 := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge (Nat.le_of_lt hl) ((Nat.log2_lt (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hl))).mp e)
  unfold rate
  exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge h₁
    ((Nat.log2_lt (by have := Nat.pow_pos (n := d) (by decide : 0 < 2); omega)).mp e)

private theorem twice_le_pow (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

private theorem tower_growth (h r : Nat) : 2^r * tower h ≤ tower (h+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm]
    have e := twice_le_pow (tower (h+r))
    change _ ≤ 2 ^ tower (h+r)
    omega

/-- The hypothesis on n includes n < 6 * blockSize (k+1). -/
theorem padded_height {n k h : Nat} (hk : k < tower h)
    (hn : n < 6 * (30 * (k+1) * 2^(12*(k+1)))) :
    logStar n ≤ h + 6 := by
  apply (logStar_le _ _).mpr
  have g := tower_growth h 5
  have a := Nat.lt_two_pow_self (n := k+1)
  have b : 6 * (30 * (k+1)) ≤ 2 ^ (8 + (k+1)) := by
    rw [Nat.pow_add]
    omega
  have e : 8 + (k+1) + 12*(k+1) ≤ tower (h+5) := by omega
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [Nat.pow_add 2 (8 + (k+1))] at t
  rw [← Nat.mul_assoc] at hn
  exact Nat.le_trans (Nat.le_of_lt hn) (Nat.le_trans (Nat.mul_le_mul_right _ b) t)

/-- A setup threshold indexed by d bounds the physical multiplier by d+2. -/
theorem invert {n k d : Nat} (hk : k < threshold d)
    (hn : n < 6 * (30 * (k+1) * 2^(12*(k+1)))) : rate n ≤ d + 2 := by
  have h := padded_height (h := 2 ^ (2 ^ d)) hk hn
  have a : 2 ^ d + 3 ≤ 2 ^ (d+2) := by
    rw [Nat.pow_add]
    have := Nat.pow_pos (n := d) (by decide : 0 < 2)
    omega
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) a
  rw [Nat.pow_add 2 (2 ^ d) 3] at b
  have c : logStar n < 2 ^ (2 ^ (d+2)) := by
    have := Nat.pow_pos (n := 2^d) (by decide : 0 < 2)
    omega
  unfold rate
  by_cases z : logStar n = 0
  · simp [z]
  have e := (Nat.log2_lt z).mpr c
  by_cases w : (logStar n).log2 = 0
  · simp [w]
  exact Nat.le_of_lt ((Nat.log2_lt w).mpr e)

end UniversalClique.Quantitative
