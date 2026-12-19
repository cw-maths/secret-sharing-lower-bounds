module

public import UniversalClique.AtomKernel
public import UniversalClique.EdgeError

/-!
# Reversing the hidden-sample experiment

Fix the panel indices and the request. X includes the public data and observed
keys, R includes the message and secret, and each h i gives the marked key,
public data and a possible hidden sample. Only the channel for X survives in
the final upper bound. In particular the request may affect R arbitrarily.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Reverse

open FiniteScore RelativeEntropy Finset ArmRepair MergeUpper
open scoped Classical

variable {Ω X R H I : Type} [Fintype Ω] [Fintype I]
  (p : Ω → ℝ) (x : Ω → X) (r : Ω → R)

/-- Exchange the native and resampled variables inside a conditional fibre. -/
theorem reverse_atom (h : Ω → H) (hp : ∀ z, 0 ≤ p z) (a : X) (b : R) :
    (∑ z, p z * (atom x a z * kernel p r h z b)) =
      ∑ z, p z * (atom r b z * kernel p x h z a) := by
  have hx := orthogonal p (atom x a) h (pred p (atom r b) h) hp
    (reads_pred p (atom r b) h)
  have hr := orthogonal p (atom r b) h (pred p (atom x a) h) hp
    (reads_pred p (atom x a) h)
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (sub_eq_zero.mpr (hx.trans hr.symm))
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold kernel
  ring

variable (h : I → Ω → H) (w : I → ℝ)

/-- Redraw the output given the hidden sample, retaining the panel. -/
def simulated (v : X × R) : ℝ :=
  ∑ i, w i * ∑ z, p z * (atom x v.1 z * kernel p r (h i) z v.2)

/-- Mixture of the observed-key channels at the original setup draw. -/
def reverseChannel (z : Ω) (a : X) : ℝ :=
  ∑ i, w i * kernel p x (h i) z a

variable [Fintype X]

theorem reverse_law (hp : ∀ z, 0 ≤ p z) :
    simulated p x r h w =
      marginal (ArmRepair.attach p (reverseChannel p x h w)) (fun z => (z.1,r z.2)) := by
  funext v
  obtain ⟨a,b⟩ := v
  simp only [simulated,reverse_atom p x r _ hp,marginal,Fintype.sum_prod_type,
    Prod.mk.injEq,ArmRepair.attach,mul_sum]
  rw [sum_comm (f := fun i z => w i * (p z * (atom r b z * kernel p x (h i) z a)))]
  rw [sum_comm (f := fun u z => if u = a ∧ r z = b then
    p z * reverseChannel p x h w z u else 0)]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : r z = b
  · simp only [atom,e,ite_true,one_mul,and_true,sum_ite_eq',mem_univ,reverseChannel,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  · simp [atom,e]

/-- Inequality (1) of the reverse-sampling argument. The weights can depend
on the fixed request. Neither the output map nor its alphabet occurs on
the right hand side. -/
theorem reverse_tv [Fintype R] (w' : I → ℝ) (hp : ∀ z, 0 ≤ p z) :
    tv (simulated p x r h w) (simulated p x r h w') ≤
      ∑ z, p z * tv (reverseChannel p x h w z) (reverseChannel p x h w' z) := by
  rw [reverse_law p x r h w hp, reverse_law p x r h w' hp, ← attach_tv p hp]
  exact contract _ _ _

end UniversalClique.Reverse
