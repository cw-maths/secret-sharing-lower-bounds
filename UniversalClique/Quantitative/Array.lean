module

public import UniversalClique.Quantitative.ArrayParameters
public import UniversalClique.FiniteArray

/-!
# An exponential size bound for arrays with zero decoding error

Use the same history extraction and singleton tolerance as FiniteArray.
The explicit test applies after removing both histories.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Quantitative

open Merge MergeUpper

private theorem exclude_history {C : ℝ} {m R : ℕ} (hC : 0 ≤ C)
    (hm : Real.exp (480 * (C+1)) ≤ m)
    (lo : historyStart C ≤ R) (hi : R < 2 * historyStart C) :
    ¬ Feasible C (clipping C) 0 R (m-2*R) := by
  obtain ⟨hpool,small⟩ := history_test hC hm lo hi
  have hK : 1 < clipping C := by linarith [clipping_large hC]
  have hlog : 8 * (4 * C + 1) ≤ Real.log (clipping C) := by
    rw [clipping, Real.log_exp]
    linarith
  have room := history_room hC hm
  let N := m - 2*R
  have hsize : R ≤ N := by unfold N; omega
  rintro ⟨J, A, B, I, X, V, L, Z, D, E, _, _, _, _, _, _, _, _, _, _, _,
    m, r, s, d, hn, v, h₀, h₁, htv, hc₀, hc₁, c₀, c₁⟩
  have hcost : 0 ≤ columnCost C R N := by
    have hrn : (R : ℝ) ≤ N := by exact_mod_cast hsize
    exact div_nonneg (by positivity) (sub_nonneg.mpr hrn)
  have hpriv := Experiment.privacy_of_tv v h₀ h₁ htv
  have h := Experiment.finite_obstruction v hK (4*C) hlog h₀ h₁ hpriv hc₀ hc₁
    (hpool.trans hn) d c₀ c₁ hcost hcost
  exact h ⟨small,small⟩

open ArrayModel RelativeEntropy HistoryChain

/-- If the privacy discrepancy is at most 1/4 and the two KL costs sum to
at most C times the number of sites, at least one branch has positive
decoding error whenever the number of sites reaches exp(480(C+1)). -/
theorem array_obstruction (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hm : Real.exp (480 * (C+1)) ≤ m) :
      ∀ (V A L : Type) [Fintype V] [Fintype A] [Fintype L]
        (b : Kernels m V A L) (μ : Bool → Outcome m V A L → ℝ) (d : Decoder m V A L),
        (∀ s z, 0 ≤ μ s z) → (∀ s, ∑ z, μ s z = 1) →
        (∀ s z, 0 < μ s z → 0 < b.law z) →
        kl (μ false) b.law + kl (μ true) b.law ≤ C * m →
        (tests d).privacy μ ≤ 1/4 →
        ∃ s, 0 < (tests d).error (μ s) s := by
  have hr := history_pos C
  have room := history_room hC hm
  have hK : 1 < clipping C := by linarith [clipping_large hC]
  intro V A L _ _ _ b μ d hμ hn hdom hkl hpriv
  by_contra! herr
  have ref := b.model
  obtain ⟨R,hlo,hhi,he⟩ := Records.estimates ref.toReference b.law_nn μ hμ hdom hn
    b.law_sum C hC hkl hr (by omega)
  have hR : 0 < R := by omega
  have hsize : 2 * R ≤ m := by omega
  have hslot : 3 * R < m := by omega
  have v : ∀ i : Fin m, ∃ _ : V, True := by
    intro i
    by_contra! h
    have hw := b.w_sum i
    have : IsEmpty V := ⟨fun x => h x⟩
    simp at hw
  let v₀ := fun i => (v i).choose
  have h := b.realizes v₀ hsize hR μ hμ hn hdom d
  have hq : ∀ s, Records.Change (μ s) b.law := fun s => ⟨hμ s,hn s,hdom s⟩
  exact exclude_history hC hm hlo hhi
    (h.feasible ref (correctReading d) hq b.law_nn he herr hpriv hR hslot hC (zero_le_one.trans hK.le))

end UniversalClique.Quantitative
