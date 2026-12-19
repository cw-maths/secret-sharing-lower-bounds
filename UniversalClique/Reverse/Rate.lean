module

public import Init

/-!
# Inverting a double-exponential setup threshold

The discrete multiplier uses three successive binary logarithms, each
rounded down. The input size can include the factor-six lift and padding.
-/

@[expose] public section

namespace UniversalClique.Reverse

def threshold (d : Nat) : Nat := 2 ^ (2 ^ d)

def rate (n : Nat) : Nat := n.log2.log2.log2

private theorem log_small {n d : Nat} (h : n < 2 ^ (d+1)) : n.log2 ≤ d := by
  by_cases z : n = 0
  · simp [z]
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr h)

private theorem log_lower {n d : Nat} (h : 2 ^ d ≤ n) : d ≤ n.log2 := by
  have hp : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge h ((Nat.log2_lt (Nat.ne_of_gt hp)).mp e)

theorem rate_ge {n d : Nat} (h : 2 ^ threshold d ≤ n) : d ≤ rate n :=
  log_lower (log_lower (log_lower h))

theorem invert {n k d : Nat} (hk : k < threshold d)
    (hn : n < 6 * (30 * (k+1) * 2^(12*(k+1)))) : rate n ≤ d+3 := by
  have a : 6 * (30 * (k+1)) ≤ 2 ^ (8 + (k+1)) := by
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n := k+1)
    omega
  have b : n < 2 ^ (8 + (k+1) + 12*(k+1)) := by
    rw [← Nat.mul_assoc] at hn
    rw [Nat.pow_add 2 (8 + (k+1))]
    exact Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_right _ a)
  have c : 8 + (k+1) + 12*(k+1) < 2^(5 + 2^d) := by
    unfold threshold at hk
    rw [Nat.pow_add]
    omega
  have e : 5 + 2^d ≤ 2^(d+3) := by
    rw [Nat.pow_add]
    have := Nat.pow_pos (n := d) (by decide : 0 < 2)
    omega
  have step {i j : Nat} (hi : i < 2^j) : i.log2 ≤ j :=
    log_small (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  have l₁ := Nat.lt_of_le_of_lt (step b) c
  have l₂ := Nat.le_trans (step l₁) e
  exact log_small (Nat.lt_of_le_of_lt l₂
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

end UniversalClique.Reverse
