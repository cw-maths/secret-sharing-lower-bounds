module

public import Foundations.DiscreteEntropy

/-! # Uniform probability on a nonempty finite alphabet -/

@[expose] public section

namespace Foundations

open scoped BigOperators ENNReal Classical

/-- The uniform probability mass function on a finite nonempty alphabet. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp))

@[simp] theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

end Foundations
