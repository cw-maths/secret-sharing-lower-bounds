module

public import UniversalClique.Quantitative.ScoreCounts

/-!
# A native predictor with explicit observation bounds

The role counts and the least required dyadic precision are fixed before
the choice of alphabet or law. The same predictor works at every finer
precision. Only visible sets need to be read.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Quantitative

open Finset FiniteScore
open scoped Classical

def scoreCut (M ε : ℝ) : ℝ := Real.exp (2 * (M + 1) / ε)

def tolerance (M ε : ℝ) : ℝ := (ε / (2 * scoreCut M ε)) ^ 2

def precision (M ε : ℝ) : ℕ :=
  ⌈max (scoreCut M ε) (1 / (tolerance M ε / 4))⌉₊

def blocksRoot (t : ℕ) (C ε : ℝ) : ℕ :=
  packingSize t C (tolerance (C * (t : ℝ)^2) ε / 2)

def ordinaryCount (t : ℕ) (C ε : ℝ) : ℕ := width t * blocksRoot t C ε

def layerCount (t : ℕ) (C ε : ℝ) : ℕ := depth (blocksRoot t C ε ^ 3)

theorem counts_valid (t : ℕ) (C ε : ℝ) :
    t ≤ ordinaryCount t C ε ∧ 0 < layerCount t C ε := by
  unfold ordinaryCount width blocksRoot packingSize layerCount depth
  exact ⟨(Nat.le_mul_of_pos_right t (by omega)).trans
    (Nat.le_mul_of_pos_right _ (by omega)), Nat.succ_pos _⟩

private theorem cut_spec {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    1 < scoreCut M ε ∧ 0 < tolerance M ε ∧
    (M+1) / Real.log (scoreCut M ε) + scoreCut M ε * Real.sqrt (tolerance M ε) ≤ ε := by
  have hK : 1 < scoreCut M ε := Real.one_lt_exp_iff.mpr (by positivity)
  have hk := zero_lt_one.trans hK
  have hx : 0 < ε / (2 * scoreCut M ε) := by positivity
  refine ⟨hK,sq_pos_of_pos hx,?_⟩
  have hlog : Real.log (scoreCut M ε) = 2 * (M+1) / ε := Real.log_exp _
  rw [hlog, tolerance, Real.sqrt_sq hx.le]
  have hm : 0 < M+1 := by positivity
  apply le_of_eq
  field_simp
  ring

private theorem predict {t n D : ℕ} {C M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (S : Finset (Finset (Fin n))) (c : ℝ) (hpack : Packing.IsPacking t S)
    (hc : 0 < c) (hc' : c ≤ 1/2)
    (hlarge : C * (n : ℝ)^2 + 1 < (S.card : ℝ) * (c*(tolerance M ε/2) - 2*c^2))
    (hdepth : D = depth S.card)
    {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) (ℓ : Finset (Role n D) → Ω → ℝ)
    (a : Experiment t C M p q ℓ) (B : Finset (Fin n)) (hb : B.card = t) :
    ∃ f : Ω → ℝ, Reads (view (rounded (normalized (precision M ε) (scoreCut M ε)) ℓ) B D) f ∧
      (∑ z, p z * |ℓ (native D B) z - f z|) ≤ ε := by
  subst D
  let D := depth S.card
  let K := scoreCut M ε
  let δ := tolerance M ε
  let j := precision M ε
  let r := normalized j K
  obtain ⟨hK,hδ,hacc⟩ := cut_spec hM hε
  have bound : max K (1 / (δ/4)) ≤ (2 : ℝ)^j := by
    have h : (j : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    exact (Nat.le_ceil _).trans h
  have hr := normalized_spec hK (by positivity : 0 < tolerance M ε / 4)
    (le_trans (le_max_left _ _) bound) (le_trans (le_max_right _ _) bound)
  let X := fun U => rounded r ℓ (native D U)
  let H := view (rounded r ℓ)
  let E := fun U d => energy p (X U) (H U d)
  have hx (U) (_ : U ∈ S) (z : Ω) : 0 ≤ X U z ∧ X U z ≤ 1 := by
    have e := hr _ (a.nonneg (native D U) z)
    exact ⟨e.1,e.2.1⟩
  have hmono (U d) : Reads (H U (d+1)) (H U d) :=
    view_mono _ (Nat.le_succ d)
  obtain ⟨d,he⟩ := energy_step S.card _ S E rfl (energy_bounds p X H S a.p_nonneg a.p_sum hx)
    (fun U _ => energy_mono p X H a.p_nonneg hmono U)
  obtain ⟨U,hu,hlow⟩ : ∃ U ∈ S, (∑ z, q z * residual p X H U d.val z) < δ/2 := by
    by_contra! hall
    have hm := packed_gain p X H S q d.val hc hc' a.p_nonneg a.p_sum a.q_nonneg
      a.q_sum a.dom hx hmono (score_swaps _ (a.round_symm r) hpack d) he hall
    linarith [a.cost]
  have htU := hpack.1 U hu
  let Y := ℓ (native D U)
  have ha (z) : |clip K Y z - X U z| ≤ δ/4 := (hr _ (a.nonneg (native D U) z)).2.2
  have hg := rounded_gain p q Y (X U) (H U d.val) K (δ/4) a.p_nonneg a.p_sum
    (a.nonneg _) (a.norm U htU) hK (by positivity) (hx U hu) ha (a.round_proj r U htU d)
  have hsm : (∑ z, p z * (clip K Y z - pred p (clip K Y) (H U d.val) z)^2) ≤ δ := by
    unfold FiniteScore.residual at hlow
    linarith only [hlow,hg]
  refine transport r a.symm (htU.trans hb.symm) d (fun z => K * pred p (clip K Y) (H U d.val) z) ?_ ?_
  · intro x y h
    exact congrArg (fun v => K * v) (reads_pred p (clip K Y) (H U d.val) x y h)
  exact (recover p Y (H U d.val) K M a.p_nonneg (a.nonneg _) a.p_sum
    (a.norm U htU) hK (a.local_cost U htU)).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsm)
      (zero_le_one.trans hK.le))).trans hacc)


/-- One nonnegative predictor, determined by the visible dyadic marks at any
scale at least the stated precision. The error is measured under p. -/
theorem native_predictor (t : ℕ) (ht : 3 ≤ t) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    let n := ordinaryCount t C ε
    let D := layerCount t C ε
    ∀ (Ω Y : Type) [Fintype Ω] [Fintype Y] (p ν : Ω → ℝ)
      (a : Finset (Role n D) → Ω → Y), Native C p ν a →
      ∀ B : Finset (Fin n), B.card = t →
        ∃ f : Ω → ℝ, (∀ z, 0 ≤ f z) ∧
          (∀ j ≥ precision (C * (t : ℝ)^2) ε, ∀ x y,
            (∀ S, Visible B D S →
              mark j (scores p ν a S x) = mark j (scores p ν a S y)) → f x = f y) ∧
          (∑ z, p z * |scores p ν a (native D B) z - f z|) ≤ ε := by
  intro n D Ω Y _ _ p ν a b B hb
  let M := C * (t : ℝ)^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hd := (cut_spec hM hε).2.1
  obtain ⟨S,c,hpack,hs,hc,hc',hlarge⟩ :=
    explicit_packing t ht C (tolerance M ε / 2) hC (by positivity)
  have he : D = depth S.card := by rw [hs]; rfl
  obtain ⟨f,hf,herr⟩ := predict (n := n) (D := D) hM hε S c hpack hc hc' hlarge he p _ _
    (b.experiment t) B hb
  refine ⟨fun z => max 0 (f z), fun z => le_max_left _ _, ?_, ?_⟩
  · intro j hj x y h
    apply congrArg (max (0 : ℝ))
    apply hf
    funext U
    by_cases hu : Visible B D U
    · have eq : mark (precision M ε) (scores p ν a U x) =
          mark (precision M ε) (scores p ν a U y) := by
        rw [mark_coarsen hj, mark_coarsen hj, h U hu]
      simp only [view,ite_eq_left hu,rounded,normalized,eq]
    · simp only [view,ite_eq_right hu]
  · apply le_trans _ herr
    apply sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (b.p_nonneg z)
    dsimp only
    have hz := (b.experiment t).nonneg (native D B) z
    rcases le_total 0 (f z) with pos|neg
    · simp only [max_eq_right pos, le_refl]
    · rw [max_eq_left neg,sub_zero,abs_of_nonneg hz,abs_of_nonneg (sub_nonneg.mpr (neg.trans hz))]
      linarith only [neg]

end UniversalClique.Quantitative
