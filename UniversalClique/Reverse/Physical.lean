module

public import UniversalClique.Reverse.Rate
public import UniversalClique.PhysicalReduction
public import UniversalClique.CompressSetup
public import UniversalClique.DealerEntropy

/-!
# Triple-logarithmic lower bounds from the double-exponential cutoff

The cutoff is an explicit hypothesis throughout. The coefficient c refers
to a physical block before padding. Setup costs in this file are in bits.
-/

@[expose] public section
namespace UniversalClique.Reverse

open Foundations
open scoped ENNReal

/-- Open finite problem. The constant A absorbs the physical price conversion,
the change of logarithm base and the additive compression cost. -/
def FiniteCutoff (A : ℕ) : Prop :=
  ∀ c k : ℕ, threshold (A * (c+1)) ≤ k →
    ∀ (X : Type) [Fintype X] [Nonempty X] (v : FiniteSetup k X),
      v.Accurate (1/1000000) →
      v.setup.Within (900 * (c : ℝ) + 2 * (1/1000000)) → False

/-- Uniform in the coefficient, which may therefore depend on n.
N is either the physical size n or a size with floor(N/6) = n. -/
theorem total_of_cutoff {A : ℕ} (cut : FiniteCutoff A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, N < 6 * (n+1) →
      ∀ c : ℕ, A * (c * 6144 ^ 2 + 1) + 3 < rate N →
        ∀ d : Deal (People n), d.Perfect (family n) → ↑(c * n ^ 2) < d.total := by
  obtain ⟨a,ha⟩ := common_setup_from_physical
  refine ⟨blockSize (max a 2), ?_⟩
  intro n hn N hN c hc d hd
  have hk : max a 2 ≤ blockIndex n := index_large hn
  have next := next_too_large n
  have hratio : n ≤ 6144 * blockSize (blockIndex n) :=
    next.le.trans (bounded_ratio (by omega))
  have hbig : threshold (A * (c * 6144 ^ 2 + 1)) ≤ blockIndex n := by
    apply Nat.le_of_not_gt
    intro small
    have bound : N < 6 * blockSize (blockIndex n + 1) := by omega
    exact Nat.not_le_of_lt hc (invert small bound)
  by_contra! low
  have price : c * n ^ 2 ≤ c * 6144 ^ 2 * blockSize (blockIndex n) ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hratio 2)
  obtain ⟨u,hi,hw⟩ := ha (blockIndex n) (by omega) (c * 6144 ^ 2)
    (restrictDeal d) (perfect_restrict hd)
    ((total_restrict d).trans (low.trans (Nat.cast_le.mpr price)))
  obtain ⟨X,inst,ne,v,hv,hcost⟩ := Compression.finite_setup u hi hw
    (by norm_num : (0 : ℝ) < 1/1000000)
  exact cut _ _ hbig X v hv hcost

/-- One denominator pays for the block ratio, the lift and rounding losses. -/
def denominator (A : ℕ) := A * (146 * 6144^2 + 1) + 4

private theorem coefficient {A N : ℕ} (h : denominator A ≤ rate N) :
    let c := rate N / denominator A
    A * ((c * 12^2 + 2) * 6144^2 + 1) + 3 < rate N := by
  intro c
  have hpos : 1 ≤ c := Nat.div_pos h (by unfold denominator; omega)
  have h₁ := Nat.mul_le_mul_left (A * (2 * 6144^2 + 1) + 4) hpos
  calc
    _ < denominator A * c := by
      unfold denominator
      nlinarith only [h₁]
    _ ≤ rate N := Nat.mul_div_le _ _

open JointLift
set_option synthInstance.maxSize 1024

/-- Conditional on the finite reverse-sampling problem, all four conclusions
hold for every sufficiently large size with a common triple-log multiplier. -/
theorem physical_rates {A : ℕ} (cut : FiniteCutoff A) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, let c := rate N / denominator A
      (∀ d : Deal (People N), d.Perfect (family N) →
        ↑(c * N^2) < d.total ∧ ∃ i : People N, ↑(c * N) < d.cost i) ∧
      (∀ d : Deal (JointPeople N), d.Perfect (jointFamily N) →
        ↑(c * N^2) < d.joint ∧ ∀ {R : Type} (coins : d.Ω → R),
          d.Generates coins → ↑(c * N^2) < pmfEntropy (d.μ.map coins)) := by
  obtain ⟨a,ha⟩ := total_of_cutoff cut
  refine ⟨max (2 ^ threshold (denominator A)) (6 * (blockSize 2 + a + 1)), ?_⟩
  intro N hN c
  have h : denominator A ≤ rate N := rate_ge (by omega)
  have hc : A * ((c * 12^2 + 2) * 6144^2 + 1) + 3 < rate N := coefficient h
  constructor
  · intro d hd
    have small : A * (c * 6144^2 + 1) + 3 < rate N :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left A (by omega)) _) hc
    have ht := ha N (by omega) N (by omega) c small d hd
    refine ⟨ht,?_⟩
    have result := d.large_share c (by rw [card_people]; exact ht)
    rwa [card_people] at result
  · intro d hd
    let n := N/6
    have he : blockSize 2 ≤ n := by unfold n; omega
    have hn : 0 < n := by unfold n; omega
    have hsize : N ≤ 12 * n := by unfold n; omega
    have hard := ha n (by unfold n; omega) N (by unfold n; omega) (c * 12^2 + 2) hc
    have hr : (restrictDeal d).Perfect (rule (familyAccess n he).Authorized) :=
      perfect_restrict hd
    have hj := (joint_of_total (familyAccess n he) (restrictDeal d) hr _ hard
      (by rw [card_people]; exact hn)).trans (joint_restrict d)
    have hbound : 1 + c * N^2 < (c * 12^2 + 2) * n^2 := by
      have hmul := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize 2)
      rw [mul_pow, ← mul_assoc] at hmul
      rw [add_mul]
      have : 0 < n^2 := by positivity
      omega
    have gap : 1 + (↑(c * N^2) : ℝ≥0∞) < d.joint := by
      have hb := (Nat.cast_lt (α := ℝ≥0∞)).mpr hbound
      rw [Nat.cast_add,Nat.cast_one] at hb
      exact hb.trans_le hj
    refine ⟨lt_of_le_of_lt (le_add_self) gap, ?_⟩
    intro R coins gen
    by_contra! low
    exact gap.not_ge ((d.joint_le_coins coins gen).trans (add_le_add le_rfl low))

end UniversalClique.Reverse
