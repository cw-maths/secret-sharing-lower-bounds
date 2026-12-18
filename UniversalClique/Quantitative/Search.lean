module

public import UniversalClique.Quantitative.Rate

/-!
# Accounting for the two decoder searches

Use the floor of twice an entropy sum divided by ρ as a natural budget.
A nondecreasing step of that budget suffices. The pair budget changes
with the decoder depth, whereas the site budget is reset each round.
-/

@[expose] public section
namespace UniversalClique.Quantitative

private theorem good_step (f : Nat → Nat) (b : Nat) (hf : f 0 ≤ b) :
    ∃ i, i ≤ b ∧ f i ≤ f (i+1) := by
  by_cases ok : ∃ i, i ≤ b ∧ f i ≤ f (i+1)
  · exact ok
  exfalso
  have claim : ∀ i, i ≤ b+1 → f i + i ≤ b := by
    intro i
    induction i with
    | zero => intro _; exact hf
    | succ i ih =>
      intro hi
      have step : f (i+1) < f i :=
        Nat.lt_of_not_ge fun h => ok ⟨i, by omega, h⟩
      have := ih (by omega)
      omega
  have := claim (b+1) (Nat.le_refl _)
  omega

/-- After i elementary enlargements, bound the actual scale, even for
an adaptive schedule without any monotonicity assumption on its update. -/
theorem scale_bound (scale : Nat → Nat) (start cost : Nat)
    (base : scale 0 ≤ tower start)
    (step : ∀ i h, scale i ≤ tower h → start ≤ h → scale (i+1) ≤ tower (h+cost))
    (i : Nat) : scale i ≤ tower (start + i * cost) := by
  induction i with
  | zero => simpa using base
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact step i _ ih (by omega)

/-- Use equal-length inner searches, padding shorter trials. At outer
index q the history length is q+1. The site budget is at most B*(q+2)
when B bounds twice the squared target count divided by ρ. -/
theorem nested_search (B : Nat) (pair : Nat → Nat) (site : Nat → Nat → Nat)
    (hp : pair 0 ≤ B) (hs : ∀ q, q ≤ B → site q 0 ≤ B*(q+2)) :
    ∃ q i, q ≤ B ∧ i < (B+1)^2 ∧
      pair q ≤ pair (q+1) ∧ site q i ≤ site q (i+1) ∧
      q * (B+1)^2 + (i+1) ≤ (q+1) * (B+1)^2 ∧
      (q+1) * (B+1)^2 ≤ (B+1)^3 := by
  obtain ⟨q,hq,good⟩ := good_step pair B hp
  obtain ⟨i,hi,small⟩ := good_step (site q) _ (hs q hq)
  have bound : i < (B+1)^2 := by
    have e := Nat.mul_le_mul_left B (show q+2 ≤ B+2 by omega)
    rw [Nat.mul_add B B, Nat.mul_two] at e
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  refine ⟨q,i,hq,bound,good,small,?_,?_⟩
  · rw [Nat.succ_mul]
    omega
  · rw [Nat.pow_succ (B+1) 2, Nat.mul_comm ((B+1)^2)]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The scale at the selected outer endpoint covers the fresh row
of any inner trial, assuming each update reserves at least that row. -/
theorem fresh_row (scale J : Nat → Nat)
    (step : ∀ i, J (scale i) + 1 ≤ scale (i+1))
    (large : ∀ a, a ≤ J a) {i stop : Nat} (hi : i < stop) :
    J (scale i) + 1 ≤ scale stop := by
  induction hi with
  | refl => exact step i
  | step _ ih =>
    exact Nat.le_trans ih (Nat.le_trans (large _) (Nat.le_trans
      (Nat.le_succ _) (step _)))

end UniversalClique.Quantitative
