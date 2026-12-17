module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-! # Access structures on finite sets of participants -/

@[expose] public section

namespace Foundations

/-- A proper monotone access structure on a finite participant type. -/
structure AccessStructure (P : Type*) [Fintype P] where
  Authorized : Finset P → Prop
  upward_closed : ∀ {U V : Finset P}, U ⊆ V → Authorized U → Authorized V
  empty_unauthorized : ¬ Authorized ∅
  univ_authorized : Authorized Finset.univ

end Foundations
