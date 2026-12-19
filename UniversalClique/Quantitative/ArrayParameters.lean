module

public import UniversalClique.Parameters
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Explicit parameters for the two-history test

Take K = exp (32 (C+1)), start the history search at ceil(K^5),
and allow any array size at least K^15. The two history lengths
are removed before the column test. All costs here are in nats.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Quantitative

open Merge

def clipping (C : ℝ) : ℝ := Real.exp (32 * (C + 1))

def historyStart (C : ℝ) : ℕ := ⌈clipping C ^ 5⌉₊

theorem clipping_large {C : ℝ} (hC : 0 ≤ C) :
    1000000000 * (C + 1) ≤ clipping C := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have e : (1000000000 : ℝ) ≤ Real.exp 30 := by
    have a := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 30
    rw [← Real.exp_nat_mul] at a
    norm_num at a
    exact le_trans (by norm_num) a
  exact (mul_le_mul e (Real.add_one_le_exp C) (by positivity) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))

theorem history_pos (C : ℝ) : 0 < historyStart C := by
  unfold historyStart clipping
  positivity

theorem array_power (C : ℝ) : clipping C ^ 15 = Real.exp (480 * (C + 1)) := by
  unfold clipping
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem numeric_test {C K : ℝ} {R N : ℕ} (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hr : 0 < R) (hrn : R < N)
    (ha : 100000000 * C * K^4 ≤ R)
    (hb : 100000000 * C * R * K^8 ≤ (N : ℝ) - R) :
    Small K (testError C K 0 R N) (columnCost C R N) := by
  have hk := zero_lt_one.trans_le hK
  have hd : 0 < (N : ℝ) - R := sub_pos.mpr (by exact_mod_cast hrn)
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have aux (i : ℕ) (hi : i ≤ 8) :
      100000000 * C * K^i ≤ (N : ℝ) - R := by
    apply le_trans _ hb
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) hR)
      (pow_le_pow_right₀ hK hi) (by positivity) (by positivity)
  have a : K^4 * (4*C/R) ≤ 1/1000000 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < R)]
    linarith only [ha, Nat.cast_nonneg (α := ℝ) R]
  have b : K^4 * (4*C/((N : ℝ)-R)) ≤ 1/1000000 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith only [aux 4 (by decide), hd]
  have c : K^6 * (8*C/((N : ℝ)-R)) ≤ 1/1000000 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith only [aux 6 (by decide), hd]
  have left : K^2 * Real.sqrt (4*C/R + 4*C/((N : ℝ)-R)) ≤ 1/500 := by
    have sq : (K^2 * Real.sqrt (4*C/R + 4*C/((N : ℝ)-R)))^2 ≤ (1/500 : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_add]
      linarith only [a,b]
    nlinarith only [sq]
  have right : K^3 * Real.sqrt (8*C/((N : ℝ)-R)) ≤ 1/1000 := by
    have sq : (K^3 * Real.sqrt (8*C/((N : ℝ)-R)))^2 ≤ (1/1000 : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      linarith only [c]
    nlinarith only [sq]
  constructor
  · unfold testError
    linarith only [left,right]
  · unfold columnCost
    rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith only [hb,hd]

private theorem size_estimates {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hm : Real.exp (480 * (C+1)) ≤ m) :
    clipping C ^ 5 ≤ (historyStart C : ℝ) ∧
    1000000000 * (C+1) * historyStart C * clipping C ^ 8 ≤ (m : ℝ) := by
  rw [← array_power] at hm
  have big := clipping_large hC
  have hk : 2 ≤ clipping C := by linarith
  have hp : 1 ≤ clipping C ^ 5 := one_le_pow₀ (by linarith)
  have hr : (historyStart C : ℝ) ≤ clipping C ^ 6 := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ clipping C ^ 5 by linarith)
    unfold historyStart
    rw [pow_succ (clipping C) 5]
    linarith only [ht, hp, mul_le_mul_of_nonneg_left hk (zero_le_one.trans hp)]
  refine ⟨Nat.le_ceil _, ?_⟩
  calc
    _ ≤ clipping C * clipping C ^ 6 * clipping C ^ 8 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul big hr (Nat.cast_nonneg _) (by linarith)) (by positivity)
    _ = clipping C ^ 15 := by ring
    _ ≤ _ := hm

theorem history_room {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hm : Real.exp (480 * (C+1)) ≤ m) : 12 * historyStart C ≤ m := by
  have hk : 1 ≤ clipping C := by linarith [clipping_large hC]
  have h := (size_estimates hC hm).2
  have h₁ := le_mul_of_one_le_right (show 0 ≤ 1000000000 * (C+1) * (historyStart C : ℝ)
    by positivity) (one_le_pow₀ hk (n := 8))
  have e : 12 * (historyStart C : ℝ) ≤ m := by
    linarith only [h,h₁,mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (historyStart C)),
      Nat.cast_nonneg (α := ℝ) (historyStart C)]
  exact_mod_cast e

/-- Uniform over the experiment-dependent choice of history length R. -/
theorem history_test {C : ℝ} {m R : ℕ} (hC : 0 ≤ C)
    (hm : Real.exp (480 * (C+1)) ≤ m)
    (lo : historyStart C ≤ R) (hi : R < 2 * historyStart C) :
    128 * clipping C ^ 4 ≤ ((m - 2*R : ℕ) : ℝ) / 4 ∧
    Small (clipping C) (testError C (clipping C) 0 R (m-2*R))
      (columnCost C R (m-2*R)) := by
  have room := history_room hC hm
  have big := clipping_large hC
  have hk : 1 ≤ clipping C := by linarith
  have hk0 := zero_lt_one.trans_le hk
  obtain ⟨hr,hs⟩ := size_estimates hC hm
  have hr' : (historyStart C : ℝ) ≤ R := by exact_mod_cast lo
  have hi' : (R : ℝ) < 2 * historyStart C := by exact_mod_cast hi
  have hn : ((m - 2*R : ℕ) : ℝ) = (m : ℝ) - 2 * R := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hroom : 12 * (historyStart C : ℝ) ≤ m := by exact_mod_cast room
  have hp := mul_le_mul_of_nonneg_right big (pow_nonneg hk0.le 4)
  have hc := mul_nonneg hC (pow_nonneg hk0.le 4)
  have hl : 100000000 * C * clipping C^4 ≤ R := by
    linarith only [hp,hc,hr,hr',pow_nonneg hk0.le 4]
  constructor
  · rw [hn]
    linarith only [hp,hc,hr,hi',hroom,pow_nonneg hk0.le 4]
  · apply numeric_test hC hk (by omega) (by omega) hl
    rw [hn]
    have hmul := mul_le_mul_of_nonneg_right hi'.le
      (show 0 ≤ C * clipping C^8 by positivity)
    linarith only [hs,hmul,hroom,hi',
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (historyStart C)) (pow_nonneg hk0.le 8)]

end UniversalClique.Quantitative
