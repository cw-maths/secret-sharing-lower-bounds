module

public import UniversalClique.Quantitative.Search
public import UniversalClique.PhysicalReduction
public import UniversalClique.CompressSetup

/-!
# Reduction of the quantitative claim to a finite setup cutoff

The cutoff is an explicit hypothesis throughout. The coefficient c refers
to a physical block before padding. Setup costs in this file are in bits.
-/

@[expose] public section
namespace UniversalClique.Quantitative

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
      ∀ c : ℕ, A * (c * 6144 ^ 2 + 1) + 2 < rate N →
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

theorem maximum_of_cutoff {A : ℕ} (cut : FiniteCutoff A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c : ℕ, A * (c * 6144 ^ 2 + 1) + 2 < rate n →
      ∀ d : Deal (People n), d.Perfect (family n) → ∃ i : People n, ↑(c * n) < d.cost i := by
  obtain ⟨n₀,h⟩ := total_of_cutoff cut
  refine ⟨n₀, ?_⟩
  intro n hn c hc d hd
  have ht := h n hn n (by omega) c hc d hd
  have result := d.large_share c (by rw [card_people]; exact ht)
  rwa [card_people] at result

end UniversalClique.Quantitative
