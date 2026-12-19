module

public import UniversalClique.Quantitative.Rate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Uniform bounds in tower levels

The index type may package any inputs and side conditions. The extra height
is chosen once, before the inputs. Closure under operations lets different
parts of the scale construction use a common height accounting.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Quantitative

def Elementary {ι : Type*} (H : ι → ℕ) (f : ι → ℝ) : Prop :=
  ∃ d : ℕ, ∀ x, 0 ≤ f x ∧ f x ≤ tower (H x + d)

namespace Elementary

variable {ι : Type*} {H : ι → ℕ} {f g : ι → ℝ}

theorem input (hf : ∀ x, 0 ≤ f x ∧ f x ≤ tower (H x)) : Elementary H f :=
  ⟨0,hf⟩

theorem const (H : ι → ℕ) (c : ℝ) (hc : 0 ≤ c) : Elementary H (fun _ => c) := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  refine ⟨n,fun x => ⟨hc,hn.le.trans ?_⟩⟩
  exact_mod_cast (height_lt n).le.trans (tower_mono (Nat.le_add_left n (H x)))

theorem mono (hf : Elementary H f) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ f x) :
    Elementary H g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x => ⟨(hg x).1,(hg x).2.trans (hd x).2⟩⟩

private theorem common (hf : Elementary H f) (hg : Elementary H g) :
    ∃ d : ℕ, ∀ x, (0 ≤ f x ∧ f x ≤ tower (H x+d)) ∧
      (0 ≤ g x ∧ g x ≤ tower (H x+d)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun x => ⟨⟨(ha x).1,(ha x).2.trans ?_⟩,⟨(hb x).1,(hb x).2.trans ?_⟩⟩⟩
  · exact Nat.cast_le.mpr (tower_mono (by omega))
  · exact Nat.cast_le.mpr (tower_mono (by omega))

private theorem twice (n : ℕ) : n+n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

theorem add (hf : Elementary H f) (hg : Elementary H g) :
    Elementary H (fun x => f x + g x) := by
  obtain ⟨d,h⟩ := common hf hg
  refine ⟨d+1,fun x => ?_⟩
  obtain ⟨⟨a,b⟩,c,e⟩ := h x
  refine ⟨add_nonneg a c,(add_le_add b e).trans ?_⟩
  rw [← Nat.add_assoc,tower]
  exact_mod_cast twice (tower (H x+d))

theorem mul (hf : Elementary H f) (hg : Elementary H g) :
    Elementary H (fun x => f x * g x) := by
  obtain ⟨d,h⟩ := common hf hg
  refine ⟨d+2,fun x => ?_⟩
  obtain ⟨⟨a,b⟩,c,e⟩ := h x
  refine ⟨mul_nonneg a c,(mul_le_mul b e c (by positivity)).trans ?_⟩
  let n := tower (H x+d)
  have l : n ≤ 2^n := Nat.lt_two_pow_self.le
  have u : n*n ≤ 2^(2^n) := by
    apply (Nat.mul_le_mul l l).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (twice n)
  exact_mod_cast u

theorem pow (hf : Elementary H f) (n : ℕ) : Elementary H (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const H 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem exp (hf : Elementary H f) : Elementary H (fun x => Real.exp (f x)) := by
  have a : Real.exp (1/2) ≤ 2 := by
    have b := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at b
    have h := (le_inv_comm₀ (by norm_num : (0 : ℝ) < -(1/2)+1) (Real.exp_pos _)).mp b
    norm_num at h
    exact h
  obtain ⟨d,h⟩ := hf.add hf
  refine ⟨d+1,fun x => ⟨(Real.exp_pos _).le,?_⟩⟩
  let n := tower (H x+d)
  have e : f x ≤ (n : ℝ) * (1/2) := by unfold n; linarith only [(h x).2]
  apply (Real.exp_le_exp.mpr e).trans
  rw [Real.exp_nat_mul, ← Nat.add_assoc, tower, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_left₀ (Real.exp_pos _).le a n

theorem twoPow {n : ι → ℕ} (hn : Elementary H (fun x => (n x : ℝ))) :
    Elementary H (fun x => (2 : ℝ) ^ n x) := by
  obtain ⟨d,h⟩ := hn
  refine ⟨d+1,fun x => ⟨by positivity,?_⟩⟩
  rw [← Nat.add_assoc,tower]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_le.mp (h x).2)

theorem ceil (hf : Elementary H f) : Elementary H (fun x => (⌈f x⌉₊ : ℝ)) := by
  obtain ⟨d,h⟩ := hf
  exact ⟨d,fun x => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.ceil_le.mpr (h x).2)⟩⟩

theorem floor (hf : Elementary H f) : Elementary H (fun x => (⌊f x⌋₊ : ℝ)) := by
  obtain ⟨d,h⟩ := hf
  exact ⟨d,fun x => ⟨Nat.cast_nonneg _, (Nat.floor_le (h x).1).trans (h x).2⟩⟩

end Elementary
end UniversalClique.Quantitative
