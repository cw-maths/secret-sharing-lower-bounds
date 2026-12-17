# From participants to a common setup

[Access rules](../STATEMENTS.md) · [Proof overview](../PROOF_OVERVIEW.md) · [Finite transfer](FiniteTransfer.md)

## Physical reduction

### A single distribution works for all targets

[MessageBudget.lean](../../UniversalClique/MessageBudget.lean) isolates the message budget. This is a question about finite sets and a probability distribution over choices of participants. There are no secret-sharing axioms or limiting distributions in this statement.

For each sufficiently large block, choose **one** finite distribution over helper plans. Each [plan](../../UniversalClique/Experiment.lean) gives the stage, a lower helper set in each bank and a pair of fresh helpers for each address. Publicly sample a plan and independently sample the offsets and group uniformly. Let H be any normalized monotone submodular function on physical coalitions whose singleton values sum to at most $c N_k^2$.

For each key, measure how much the requested helper pair reduces the marginal contribution of that key to H given the public coalition and earlier keys. Average over the public choices. The required bound on the sum of these averages is $225(4k)c$ for **every ordering of the keys**, even when a **different target** is specified at each step. For entropy this charge equals the conditional mutual information with the message. Lean proves this identity in `messageCost_eq_price`.

The theorem [`message_budget`](../../UniversalClique/PhysicalReduction.lean) proves this statement. Its proof uses one success event for the entire sequence of stages.

1. [Sample](../../UniversalClique/Sample.lean), [Occupancy](../../UniversalClique/Occupancy.lean) and [LevelSize](../../UniversalClique/LevelSize.lean) use one label per stage per bank. Keep a sample when every label occurs fewer times in its bank than the depth. At least half of the samples pass. This gives enough room to add the requested helpers at every stage.
2. [Shuffle](../../UniversalClique/Shuffle.lean) and [WalkPlan](../../UniversalClique/WalkPlan.lean) give the plan for a successful sample. Changing the current label permutes the whole sample space. This puts each requested observation between the common lower endpoint and a matched upper endpoint.
3. [WalkCharge](../../UniversalClique/WalkCharge.lean) uses diminishing returns and sums over the full sample space. Reindexing cancels the target-dependent permutation. [WalkTelescope](../../UniversalClique/WalkTelescope.lean) then sums over keys, groups and stages. [WalkAverage](../../UniversalClique/WalkAverage.lean) and [WalkCombine](../../UniversalClique/WalkCombine.lean) restore the denominator for the successful samples.

### Applying the budget to a deal

The theorem `physical_to_profiles` combines `message_budget` and `profiles_of_message_budget`. Here is how these results connect to the physical scheme.

- [FiniteEntropy](../../UniversalClique/FiniteEntropy.lean) allows the physical theorem to remove unused dealer randomness. Finite total share entropy suffices for finite entropy of the joint secret and shares. [Submodularity](../../UniversalClique/Submodularity.lean) and [ConditionalTable](../../UniversalClique/ConditionalTable.lean) supply the set-function hypotheses for the actual law.
- [Banks](../../UniversalClique/Banks.lean), [SelectedData](../../UniversalClique/SelectedData.lean) and [Experiment](../../UniversalClique/Experiment.lean) verify the privacy and recovery tests for **any** public mixture of valid plans, allowing separate lower sets in the two banks. [Mixture](../../UniversalClique/Mixture.lean), [MixtureCost](../../UniversalClique/MixtureCost.lean) and [PhysicalProfile](../../UniversalClique/PhysicalProfile.lean) prove the exact averaging identities.
- [Budget](../../UniversalClique/Budget.lean), [SubmodularBudget](../../UniversalClique/SubmodularBudget.lean) and [PhysicalBudget](../../UniversalClique/PhysicalBudget.lean) prove the data and guard accounting for the total correlation bound. The theorem `experiment_tc` applies it to that same mixture. Its conditional total correlation is at most $(225/4)c(4k)^2$.
- [Rekey](../../UniversalClique/Rekey.lean), [Prefix](../../UniversalClique/Prefix.lean), [PermutationPrice](../../UniversalClique/PermutationPrice.lean), [WideProfile](../../UniversalClique/WideProfile.lean) and [Reduction](../../UniversalClique/Reduction.lean) implement the random prefix. Publicly reveal the first r keys of a random permutation for r uniform from 0 through k−1. Retain the next k. The theorem `reduce_to_profiles` constructs one setup satisfying **both** bounds. [Setup](../../UniversalClique/Setup.lean) converts them to the common price $900c$.

## What the setup implements

[CliqueObstruction](../../UniversalClique/Setup.lean) rules out, for each fixed $C\ge0$, every sufficiently large setup satisfying both `Implements` and `Within C`. Before any message, all the keys together with public data $Z$ must reveal nothing about the secret. For each target set $T$ of at least two keys, there is a message $M_T$. With $Z$ and this message, every pair in $T$ recovers the bit, while any one key in $T$ together with all outsiders still reveals nothing. For all allowed conditioning sets $A$ we ask whether both inequalities can hold

```math
I(Y_i;Y_j\mid Z,Y_A)\le C, \qquad I(Y_i;M_T\mid Z,Y_A)\le C.
```

Here $A$ excludes the displayed keys. The first test is for distinct keys. The second includes keys outside $T$. The intermediate setup has finite underlying entropy. The reduction to this case is justified in the physical theorem by replacing a low-cost deal with the joint record of its secret and shares.

[common_setup_from_physical](../../UniversalClique/PhysicalReduction.lean) constructs a setup with both costs at most $900c$ for any low-cost perfect deal on a sufficiently large block. [LowerBound.lean](../../UniversalClique/LowerBound.lean) proves the obstruction and applies it to the padded family.
