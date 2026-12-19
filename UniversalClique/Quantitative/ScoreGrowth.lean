module

public import UniversalClique.Quantitative.Predictor
public import UniversalClique.Quantitative.Elementary

/-!
# The likelihood construction costs a bounded number of tower levels

The budget includes the whole injection and the required mark precision.
The additional height is independent of the ordinary block size, price,
accuracy and incoming height.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Quantitative

def scoreBudget (t : ℕ) (C ε : ℝ) : ℕ :=
  ordinaryCount t C ε * (1 + layerCount t C ε) + precision (C * (t : ℝ)^2) ε

private theorem reciprocal_gain (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 1) (x : ℝ) :
    x / (weight (δ/2) * (δ/2) - 2 * weight (δ/2)^2) = x * 32 * (1/δ)^2 := by
  unfold weight
  rw [min_eq_left (by linarith : δ / 2 / 4 ≤ 1 / 2),
    show δ/2/4 * (δ/2) - 2 * (δ/2/4)^2 = δ^2/32 by ring]
  field_simp

private theorem score_size {ι : Type} (H t : ι → ℕ) (C ε : ι → ℝ)
    (ht : Elementary H (fun x => (t x : ℝ))) (hc : Elementary H C)
    (he : Elementary H (fun x => 1 / ε x))
    (hc₀ : ∀ x, 0 ≤ C x) (he₀ : ∀ x, 0 < ε x) (he₁ : ∀ x, ε x ≤ 1) :
    Elementary H (fun x => (scoreBudget (t x) (C x) (ε x) : ℝ)) := by
  have one := Elementary.const H 1 zero_le_one
  have two := Elementary.const H 2 (by norm_num)
  let M := fun x => C x * (t x : ℝ)^2
  let K := fun x => scoreCut (M x) (ε x)
  let δ := fun x => tolerance (M x) (ε x)
  have hM : Elementary H M := hc.mul (ht.pow 2)
  have hK : Elementary H K := by
    simp only [K, scoreCut, div_eq_mul_inv]
    have hi : Elementary H (fun x => (ε x)⁻¹) := by simpa only [one_div] using he
    exact ((two.mul (hM.add one)).mul hi).exp
  have hk (x) : 1 < K x := by
    have h := hc₀ x
    have g := he₀ x
    unfold K scoreCut M
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hδ (x) : 0 < δ x ∧ δ x ≤ 1 := by
    have k := hk x
    have h := he₀ x
    change 0 < (ε x / (2 * K x))^2 ∧ (ε x / (2 * K x))^2 ≤ 1
    exact ⟨by positivity, pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [he₁ x]))⟩
  have hi : Elementary H (fun x => 1 / δ x) := by
    have eq : (fun x => 1 / δ x) = fun x => (2 * K x * (1 / ε x))^2 := by
      funext x
      change 1 / (ε x / (2 * K x))^2 = _
      rw [one_div, ← inv_pow, inv_div, one_div, div_eq_mul_inv]
    rw [eq]
    exact ((two.mul hK).mul he).pow 2
  have hj : Elementary H (fun x => (precision (M x) (ε x) : ℝ)) := by
    apply Elementary.ceil
    apply (hK.add ((Elementary.const H 4 (by norm_num)).mul hi)).mono
    intro x
    have k := hk x
    have d := (hδ x).1
    change 0 ≤ max (K x) (1 / (δ x / 4)) ∧ max (K x) (1 / (δ x / 4)) ≤ K x + 4*(1/δ x)
    rw [show 1 / (δ x / 4) = 4*(1/δ x) by ring]
    exact ⟨le_max_of_le_left (by linarith), max_le (le_add_of_nonneg_right (by positivity)) (by linarith)⟩
  have hw : Elementary H (fun x => (width (t x) : ℝ)) := by
    simp only [width, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    exact ht.mul ((one.add ht).add (ht.pow 2))
  let p := fun x => blocksRoot (t x) (C x) (ε x)
  have hp : Elementary H (fun x => (p x : ℝ)) := by
    simp only [p, blocksRoot, packingSize, Nat.cast_add, Nat.cast_one]
    apply Elementary.add _ one
    apply Elementary.floor
    have eq (x) := reciprocal_gain (δ x) (hδ x).1 (hδ x).2
    unfold δ M at eq
    simp only [eq]
    exact (((hc.mul (hw.pow 2)).add one).mul (Elementary.const H 32 (by norm_num))).mul (hi.pow 2)
  have hn : Elementary H (fun x => (ordinaryCount (t x) (C x) (ε x) : ℝ)) := by
    simp only [ordinaryCount,Nat.cast_mul]
    simpa only [width,Nat.cast_mul] using hw.mul hp
  have hN : Elementary H (fun x => ((p x ^ 3 : ℕ) : ℝ)) := by
    simp only [Nat.cast_pow]
    exact hp.pow 3
  have hD : Elementary H (fun x => (layerCount (t x) (C x) (ε x) : ℝ)) := by
    change Elementary H (fun x => (depth (p x ^ 3) : ℝ))
    simp only [depth, Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    simpa only [Nat.cast_pow] using (hN.mul ((hN.mul hN.twoPow).pow 2)).add one
  simp only [scoreBudget,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  exact (hn.mul (one.add hD)).add hj

/-- A uniform additive height cost for all admissible inputs. -/
theorem score_height :
    ∃ d : ℕ, ∀ (h t : ℕ) (C ε : ℝ), t ≤ tower h → 0 ≤ C → C ≤ tower h →
      0 < ε → ε ≤ 1 → 1 / ε ≤ tower h → scoreBudget t C ε ≤ tower (h + d) := by
  let I := {z : ℕ × ℕ × ℝ × ℝ //
    z.2.1 ≤ tower z.1 ∧ 0 ≤ z.2.2.1 ∧ z.2.2.1 ≤ tower z.1 ∧
    0 < z.2.2.2 ∧ z.2.2.2 ≤ 1 ∧ 1 / z.2.2.2 ≤ tower z.1}
  obtain ⟨d,hd⟩ := score_size (fun x : I => x.val.1) (fun x => x.val.2.1)
    (fun x => x.val.2.2.1) (fun x => x.val.2.2.2)
    (Elementary.input fun x => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr x.property.1⟩)
    (Elementary.input fun x => ⟨x.property.2.1,x.property.2.2.1⟩)
    (Elementary.input fun x => ⟨one_div_nonneg.mpr x.property.2.2.2.1.le,
      x.property.2.2.2.2.2⟩)
    (fun x => x.property.2.1) (fun x => x.property.2.2.2.1) (fun x => x.property.2.2.2.2.1)
  exact ⟨d,fun h t C ε ht hc hc' he he' hi =>
    Nat.cast_le.mp (hd ⟨(h,t,C,ε),ht,hc,hc',he,he',hi⟩).2⟩

end UniversalClique.Quantitative
