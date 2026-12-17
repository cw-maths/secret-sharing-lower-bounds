module

public import Foundations
public import UniversalClique

/-!
# Lower bounds for perfect sharing of a fair bit

Read Scheme.lean for the model and Foundations/DiscreteEntropy.lean for entropy
in bits. Rule.lean and Padding.lean specify the first family. JointLift.lean
and JointFamily.lean specify the second. The names below expose the quantifiers
of the results in LowerBound.lean and JointLowerBound.lean.
-/

@[expose] public section

namespace MainTheorems

open UniversalClique Foundations

/-! ## The first family -/

theorem participant_count (n : ℕ) : Fintype.card (People n) = n :=
  card_people n

theorem access_structure (n : ℕ) (hn : blockSize 2 ≤ n) :
    ∃ a : AccessStructure (People n), a.Authorized = family n :=
  ⟨familyAccess n hn, family_correct n hn⟩

/-- At least one share has entropy greater than c times the participant count. -/
theorem maximum_share_lower_bound :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (People n),
      d.Perfect (family n) → ∃ i : People n, ↑(c * n) < d.cost i :=
  maximumLowerBound

/-- The total exceeds c n², equivalently the average exceeds c n for n positive. -/
theorem total_share_lower_bound :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (People n),
      d.Perfect (family n) → ↑(c * n ^ 2) < d.total :=
  averageLowerBound

/-! ## A general transformation on labelled access structures -/

theorem lift_size (P : Type) [Fintype P] :
    Fintype.card (JointLift.Players P) = 6 * Fintype.card P :=
  JointLift.card_players P

/-- The strict total threshold b gives a weak joint threshold b on the lift. -/
theorem joint_from_total {P : Type} [Fintype P] [Encodable P]
    (a : AccessStructure P) (hp : 0 < Fintype.card P) (b : ℕ)
    (hard : ∀ q : Deal P, q.Perfect a.Authorized → ↑b < q.total) :
    ∀ d : Deal (JointLift.Players P), d.Perfect (JointLift.rule a.Authorized) →
      ↑b ≤ d.joint :=
  fun d hd => JointLift.joint_of_total a d hd b hard hp

/-! ## The second family -/

theorem joint_participant_count (n : ℕ) : Fintype.card (JointPeople n) = n :=
  card_jointPeople n

theorem joint_access_structure (n : ℕ) (hn : 6 * (blockSize 2 + 1) ≤ n) :
    ∃ a : AccessStructure (JointPeople n), a.Authorized = jointFamily n :=
  ⟨jointAccess n hn, jointFamily_correct n hn⟩

/-- Entropy of the entire share vector, with the secret omitted. -/
theorem joint_entropy_lower_bound :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (JointPeople n),
      d.Perfect (jointFamily n) → ↑(c * n ^ 2) < pmfEntropy (d.μ.map (d.view Finset.univ)) :=
  jointLowerBound

/-- The dealer input may be correlated with the secret. The encoder sees both. -/
theorem dealer_randomness_lower_bound :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (JointPeople n),
      d.Perfect (jointFamily n) → ∀ {R : Type} (coins : d.Ω → R),
        (∃ enc : Bool → R → ∀ i, d.Alphabet i,
          ∀ w ∈ d.μ.support, ∀ i, enc (d.secret w) (coins w) i = d.share i w) →
        ↑(c * n ^ 2) < pmfEntropy (d.μ.map coins) :=
  dealerLowerBound

/-- A single threshold and a single family suffice for all four conclusions. -/
theorem simultaneous_lower_bounds :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (JointPeople n),
      d.Perfect (jointFamily n) →
        (∃ i, ↑(c * n) < d.cost i) ∧
        ↑(c * n ^ 2) < d.total ∧
        ↑(c * n ^ 2) < d.joint ∧
        ∀ {R : Type} (coins : d.Ω → R), d.Generates coins →
          ↑(c * n ^ 2) < pmfEntropy (d.μ.map coins) := by
  intro c
  obtain ⟨j, hj⟩ := jointLowerBound c
  obtain ⟨r, hr⟩ := dealerLowerBound c
  refine ⟨max j r, ?_⟩
  intro n hn d hd
  have h := hj n (le_trans (le_max_left j r) hn) d hd
  have ht : ↑(c * n ^ 2) < d.total := lt_of_lt_of_le h (d.view_le_sum Finset.univ)
  refine ⟨?_, ht, h, hr n (le_trans (le_max_right j r) hn) d hd⟩
  have hm := d.large_share c (by rw [card_jointPeople]; exact ht)
  rwa [card_jointPeople] at hm

end MainTheorems
