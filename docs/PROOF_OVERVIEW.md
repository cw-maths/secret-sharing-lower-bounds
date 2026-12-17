# Why the shares must be large

[Mathematical statements](STATEMENTS.md) · [Main theorems](../MainTheorems.lean) · [Verification](VERIFICATION.md)

A pair of participants can recover a fair bit even though neither knows anything
about it alone. Give Alice an independent fair bit $U$ and Bob $U\oplus S$.
The construction uses one bit per participant. Why should a more elaborate
access rule force any individual share to be large?

The difficulty comes from **reuse**. We will take the same collection of shares
and use different coalitions of other participants to specify which pairs can
recover. Each choice creates a different set of privacy requirements. The
information cost of supporting all those choices on a common distribution
is what the proof exploits.

The shortest route through the argument starts at the intermediate problem.
Write $n$ for a participant count, $k$ for a number of keys and $m$ for the size
of an auxiliary array. These parameters play different roles.

## 1. One set of keys must serve many requests

Imagine a dealer who distributes keys $Y_1,\ldots,Y_k$. There is also public
data $Z$. Even someone holding $Z$ and **all** the keys learns nothing about
the secret bit. For each target set $T$ of size at least two the dealer has
a message $M_T$.

- After receiving this message, any two distinct members of $T$ can recover
  the bit using their keys and $Z$.
- One member of $T$, even with the help of every outsider, learns nothing
  from the same message and $Z$.

The recovering pairs form a clique on $T$. For example, if $T=\{1,2,3\}$
among five keys, holders 1 and 2 recover, while 1, 4 and 5 together remain
ignorant. A different message can request $T=\{1,4,5\}$ on the same keys.
Each test uses one message at a time.

The relevant cost is how much one observation can tell us about another,
even after revealing some keys. A price bound $C$ requires

$$
I(Y_i;Y_j\mid Z,Y_A)\le C,\qquad
I(Y_i;M_T\mid Z,Y_A)\le C
$$

for every conditioning set $A$ excluding the displayed keys, with $i\ne j$
in the first test. The second test includes $i$ outside $T$. These are
ordinary conditional mutual informations in bits, averaged over the conditioning
values. Individual keys and messages could have much larger entropy.

**The obstruction.** For fixed $C$, such a setup is impossible for all
sufficiently large $k$. See [Setup.lean](../UniversalClique/Setup.lean) for
the precise model and [LowerBound.lean](../UniversalClique/LowerBound.lean)
for `cliqueObstruction`. Sections 3–5 below explain the obstruction.

## 2. How the access rule forces that setup

Consider one [physical block](STATEMENTS.md#construction-of-the-first-family).
Choose a guard in each row. Its offset determines where to start reading
that row of data. One group index now selects one participant per row.
These participants supply the initial keys.

Include a selector and stop one helper short of its threshold in each bank.
There is still a helper of each residue available in each bank. By adding
one helper per bank we can set the two modular sums arbitrarily. Together
they specify the desired group and **any** subset of the rows. The shares
of these two helpers play the role of the message. At equality the access
rule is exactly the requested pair test. Before the additions, even the
whole group is below threshold. This explains both the recovery and the
privacy clauses.

There is a second reason for the threshold rule. Adding one more helper after
equality might change the address. Granting access automatically at that
point preserves monotonicity. The two-guards rule serves a similar purpose
when the offset ceases to be unique.

The combinatorics alone give no useful information bound. To see why
averaging helps, consider adding a helper share $W$ to a public view $B$.
The drop in the cost of a key $Y$ is

$$
H(Y\mid B)-H(Y\mid B,W)=I(Y;W\mid B).
$$

Along a nested sequence of views the drops telescope. Here the requested
pair of helpers varies with the target. The proof constructs a random
sequence for which changing the requested address permutes the samples.
After averaging, the upper and lower endpoints still telescope. A second
estimate controls dependence among the selected data shares. Revealing
a random initial segment of a permutation of the $4k$ rows and retaining
the next $k$ converts both aggregate estimates into bounds for every
allowed conditioning set on one setup.

The [physical reduction](proof/PhysicalReduction.md) proves that total
entropy at most $cN_k^2$ on a sufficiently large block yields a setup at
price at most $900c$. A finite bound on total cost lets us discard unused
dealer randomness. The joint record of the secret and the shares has finite
entropy, which justifies the entropy differences in this step.

## 3. The comparison experiment

Fix a small target $T$ of size $m$ and expose some outsiders $B$. Write
$X=Y_T$, $M=M_T$ and $Z'=(Z,Y_B)$. Let $Q_s$ denote the law of $(X,M,Z')$
when the secret is $s$. Construct a comparison law $P$ by retaining $Z'$
and drawing $X$ and $M$ independently from their conditional marginals.

This cuts just one dependence. The target keys in $X$ can still be very
correlated. The information cost of restoring the actual joint law is
controlled by the chain rule, one key at a time. With finite records and
price $C'$ the [comparison estimate](proof/FiniteTransfer.md) is

$$
D(Q_0\Vert P)+D(Q_1\Vert P)\le 2\log_e(2)(C'm+1).
$$

The extra bit pays for conditioning on the secret. Relative entropy here
is in nats. In particular the budget grows only linearly in $m$.

The proof first compresses countable observations to finite ones. It keeps
values seen on a large finite set of outcomes and uses one overflow symbol
per observation. The discarded outcomes have small mass and small entropy
contribution. Privacy survives deterministic postprocessing exactly. All
decoders remain correct simultaneously on the retained outcomes. For this
reason the final contradiction must tolerate small errors.

## 4. Turning the comparison into an array

The aim is a model in which dependence is local enough to analyse. In
the ideal reference, each site draws an independent vertex. Each unordered
pair then draws two arms and a label, independently of other pairs given
the vertices. The marginal of each arm can depend only on its own vertex.
The two arms of one edge can be correlated. A site sees its vertex and
all its arms. A pair decoder also sees the label on their shared edge.

Why might this work for highly correlated keys? We have the freedom to
choose the small target randomly among very many keys and use others as
probes. We only need to reproduce the observations relevant to the tests.
The proof makes three approximations work together.

1. **Predict correlations.** Compare actual keys with independent draws
   from the individual conditional marginals. Record rounded likelihood
   ratios on small subsets. A packing argument exploits the discrepancy
   between a quadratic information budget and cubically many overlapping
   tests. The [likelihood estimates](proof/Likelihoods.md) let observations
   involving at most two ordinary roles, together with auxiliary probes,
   predict a larger block's likelihood.
2. **Recover the local structure.** Extra copies give multiple ways to
   predict each observation. The mean square of a conditional prediction
   increases with additional information and is bounded for bounded tests.
   At suitable depths further observations change predictions very little.
   The [factorisation estimates](proof/Factorisation.md) use swaps and
   prediction bounds to justify local sampling. The [array construction](proof/NativeArray.md)
   corrects small errors in the arm marginals to give exact local dependence.
3. **Preserve what the parties see.** The decoder and the array use
   different observations. They must agree on the same sampled data.
   The [common experiment](proof/SplitDecoder.md#common-finite-experiment-and-replacement-histories)
   selects compatible observations and controls the cost of replacing
   decoder histories. [Private tables](proof/SplitDecoder.md#private-tables-and-the-common-channel)
   supply a useful device. Sample a table of local answers and overwrite
   the accessed entry with the actual answer. Reading that entry returns
   the required value. Under the ideal sampling law the replacement has
   the correct conditional distribution, so averaging restores the table law.

Crucially, **one randomised map** acts on $P$, $Q_0$ and $Q_1$. This lets
data processing bound the output divergences relative to the actual image
of $P$. That image is close in total variation to an ideal array law.
Replacing it inside a logarithm without further justification could be
disastrous on rare events. The [nearby-reference argument](proof/FiniteArray.md)
handles precisely this issue.

The resulting [finite transfer](../UniversalClique/Transfer.lean) fixes the
array budget $D=8(C+2)$ before choosing $m$. For any fixed $m\ge2$ and
positive error and reference tolerances, enough keys yield the required
approximation. The proof uses finite observations throughout the transfer.
Some uniform existence arguments use ultrafilters, so this is not an
algorithm for computing practical size thresholds.

## 5. The contradiction from two histories

The array has two laws, one per secret value. A single site sees nearly
the same distribution in each. A pair is supposed to tell them apart
almost perfectly. The global divergence budget restricts how the two
laws can accomplish this across many pairs.

What if the two secret values make entire histories mutually incompatible?
Conditioning both branches on the same history would then give no comparison.
The proof samples **two separate histories on disjoint sets of sites**, one
from each branch, and tests a fresh pair outside both sets. The reference
structure allows the effects of the two histories on different arms to
be combined.

Each history supplies a bounded weight for a site. Roughly, this is a
likelihood ratio truncated to keep rare outcomes under control. Consider
the expected product of the four weights for the two sites and two histories
in the same merged experiment.

- **Lower estimate.** Singleton privacy forces substantial common mass.
  The information bounds limit the mass lost by truncation. Two applications
  of convexity turn this overlap into a lower bound for the product. A
  projection estimate bounds the effect of the shared edge when averaging
  over many possible partners.
- **Upper estimate.** The common decoder gives one Boolean answer on the
  tested pair. It must fail for one of the two proposed secret values.
  Discarding the other history costs little on average by the divergence
  estimates. Accurate decoding then forces the product to be small.

For sufficiently large arrays these estimates conflict. See
[the merged experiment](proof/MergedHistories.md) for the inequality and
[the finite array theorem](proof/FiniteArray.md) for its hypotheses.

The order of choices closes the argument. Fix the setup price and hence
the linear array budget. The obstruction gives an error tolerance and
a minimum array size. Choose a size, then its reference tolerance. Only
now invoke the transfer and take enough keys. This proves the obstruction
from section 1 and contradicts the low-cost block from section 2.
Consecutive block sizes have bounded ratio, so [padding](../UniversalClique/Consequences.lean)
extends the conclusion to every sufficiently large participant count.

## 6. Why a second family forces large joint entropy

Large individual shares could repeat the same randomness many times.
The second construction forces fresh conditional entropy. For any set $A$
of fewer than $n$ previously chosen data positions, a control pattern
selects a copy of the original access structure on $n$ unused positions
$B_A$. Condition on the shares of $A$ and the controls. For every supported
value the secret stays fair and that copy is a perfect deal.

If the original total cost always exceeds $b$, summing over the copy
**before** averaging over the conditioning value gives

$$
\sum_{i\in B_A} H(X_i\mid X_A)\ge b.
$$

Some fresh position thus adds at least $b/n$ bits. Repeat $n$ times and
use the chain rule. The resulting joint entropy is at least $b$ among
only $6n$ participants. Finally, if the dealer uses $R$ to generate
all the shares, $H(X_P)\le H(S,R)\le 1+H(R)$. The [lifting proof](proof/JointEntropy.md)
handles padding, the strict thresholds and infinite entropies.
