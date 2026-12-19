# Reverse sampling and the triple logarithm

**Paper verdict, 19 December 2026.** I find the argument in
`reverse-sampling.tex` sound for the model of [Setup](../UniversalClique/Setup.lean).
The proof below uses a simpler final step. **The Lean proof remains partial.**
The open goal is to exhibit an absolute A satisfying
[`Reverse.FiniteCutoff A`](../UniversalClique/Reverse/Physical.lean).
No such witness is assumed in the original verified results.

## A shorter contradiction

Use L sampled vertices and m slots in each of L rows. The draft takes
$m=L^2$ and needs an entropy argument with two histories at the end.
Instead take **L = 16m** and the thinning cutoff $K=\sqrt m$. For example,
in terms of the number k of keys, take

$$
s=\lfloor(\log k)^{1/16}\rfloor,\quad m=s^2,\quad L=16s^2,\quad
K=s,\quad q=Lm,\quad r=L-1,\quad t=\lfloor k^{1/4}\rfloor.
$$

Then $\log L$ and $\log K$ are both of order $\log\log k$,
$\sqrt{K/m}=s^{-1/2}$ tends to zero, and if $C_{key}\le\sqrt{\log k}$
then $rq C_{key}=O((\log k)^{7/8})$. This last bound is small compared
with $\log k$. All logs in the argument below are natural.

For each bit a, let $p_a(v,A)$ be the joint probability of the visible
observation v and the set A of surviving real slots in the independently
drawn panel experiment, conditional on the bit. Set

$$
h_a(v,i)=\sum_{A\ni i}p_a(v,A),\qquad P_a(v)=\sum_A p_a(v,A).
$$

At fixed v every slot pair has a fixed colour. Distinct surviving slots
in either tuple have distinct physical sites. Coincident sites across the
panel can be coloured arbitrarily. Opposite-colour cliques A and B share
at most one slot. Consequently

$$
\sum_i h_0(v,i)h_1(v,i)
=\sum_{A,B} p_0(v,A)p_1(v,B)|A\cap B|\le P_0(v)P_1(v).
$$

Cauchy–Schwarz over the Lm slots, followed by the arithmetic-geometric
mean inequality, gives

$$
\sum_i\min(h_0(v,i),h_1(v,i))
\le\sqrt{Lm P_0(v)P_1(v)}\le\tfrac L8(P_0(v)+P_1(v)).
$$

Summing over v and dividing by L bounds the overlap by 1/4. On the other
hand the sublaw $h_a/L$ is dominated by the marked-panel law $Q_a$.
Write $e_a$ for the missing mass, the expected fraction erased in branch a.
Since the marked laws are probability measures, this gives

$$
\boxed{\operatorname{TV}(Q_0,Q_1)+e_0+e_1\ge 3/4.}
$$

This finite inequality is proved in [Panel](../UniversalClique/Reverse/Panel.lean)
using [Intersection](../UniversalClique/Reverse/Intersection.lean).
It dispenses with picking a common observation, controlling the final
conditional divergence there, symmetrisation, history selection and clipping
next-entry densities. It still needs the evolving divergence to pay for erasures.

## Independent checks of the probabilistic argument

### The marked law

Choose a uniform t-set T and an ordered L-sample A without replacement
from T, independently of the setup. Redraw $R=(M_T,S)$ given the public
data Z and sampled keys. At each fixed choice of indices the sampled
keys, Z and the redrawn output have exactly their original joint law.
Thus the bit is fair even conditional on the indices. Every sampled pair
decodes it in the exact model. Use a common decoder on the support and
extend it arbitrarily elsewhere.

For the marked law choose a uniform row J and slot b, plant $A_J$ at
that slot, and sample the rest of each row uniformly without replacement,
independently across rows. The observer sees T, Z, the message, the
panel indices and keys, and the marked slot. The other sampled indices
are hidden. The probability of any repeated panel index or of another
sampled index hitting the rest of the panel is at most

$$
q^2/t+r(q-1)/(t-1)=o(1).
$$

These events are independent of the bit. Conditional on avoiding both,
fix **only the indices** of the panel and the mark. All choices with
these sizes are equiprobable by permutation invariance of index sampling.
The remaining target set U is uniform of size $u=t-q$ among $N=k-q$
sites, and the hidden H is uniform of size r inside U. This argument
uses no symmetry of the key distribution.

### The reversal and its cost

With $W=(Z,Y_{A_J})$, write X for the remaining panel keys. For fixed
indices the two directions integrate the same product of conditional
marginals of X and R given $(W,Y_H)$. [Channel](../UniversalClique/Reverse/Channel.lean)
proves the finite identity and its TV consequence using conditional means.
In the reversed order, average the X-kernels over H **before** taking TV.
The original setup draw and actual output may be retained on both sides
of the comparison. Projection contracts TV. The resulting upper bound
contains only the native keys and Z, so the dependence of the message
on T causes no selection bias. The observer still sees T. The bound
is taken at fixed T and then averaged over U.

Replacing H by a sample outside T gives exact privacy. In the forward
description the bit is fair independently of the message conditional
on W and the chosen outsider keys, by singleton-plus-outsiders privacy.
The fresh draw therefore preserves this independence even with the
observed panel keys. Apply this privacy argument to the forward experiment. The extra native
data used to bound TV in the reverse description are projected away.

For each fixed H, write $f_H$ for the conditional X density relative
to its law given W. Absolute continuity holds on supported fibres. The
averaged KL is $I(X;Y_H\mid W)\le r(q-1)C_{key}$ by two chain rules.
Each term conditions on the marked key and earlier keys of the two
disjoint lists. No pointwise bound on conditional KL is needed.

Clip at $e^h$ with $h=(\log k)/10$. The mean removed mass is at most
$(r(q-1)C_{key}+1/e)/h$, by the negative part bound for $x\log x$.
At fixed full native data, the clipped densities have integral at most
one and squared norm at most $e^h$. Randomly permuting U and using
$a=\lfloor u/r\rfloor$ disjoint blocks gives its block average in
conditional expectation. For independent uniform blocks the integrated
variance of the mean is at most $e^h/a$. Conditioning those blocks on no
collision costs at most twice their collision probability in expected
L¹ error, since that error lies in [0,2]. The collision probability is
at most $u^2/(2N)$. The outside average differs from the population
average in L¹ by at most $2ru/N$. Both random block choices have uniform
unconditional marginal, so restoring the two tails is justified.

All these costs vanish, including $\sqrt{e^h/a}$ since
$a$ has order $k^{1/4}/L$. The TV comparison includes the bit. Passing to
a conditional branch costs at most a factor two because both laws have
the same fair prior. The triangle inequality now gives marked TV $o(1)$.

### Posterior and thinning

Let O contain T, Z, all keys and the simulated output. The divergence
of the posterior of A from independent uniform target indices averages
to $I(A;O\mid T)+\log(t^L/(t)_L)$. The second term is $O(L^2/t)$.
For the first term, compare the simulated output given A, T, Z and the
full keys with its actual law given T and Z. Averaging the conditional
KL yields exactly the actual $I(R;Y_A\mid T,Z,A)$. The chain rule
subtracts a nonnegative divergence to get the desired information about
A. Expose the message first, then the bit. The result is at most
$LC_{msg}+\log 2$. Only message prices for target keys conditioned
on earlier target keys are needed.

Now draw the panel independently conditional on O. At a given step
condition on **all other coordinates** of the current law. Draw the
fresh row independently. For conditional probabilities $p_i$ keep only
$t p_i\le K$, scale by $t/m$, and divide by the larger of one and the
sum of these proposals. Put any deficit on erasure. Earlier updates
preserved the current coordinate's marginal for every realisation of
earlier rows. Later updates preserve its new marginal. Thus the chance
of selecting b at j is at most $(t/m)\Pr(A_j=P_{jb}\mid O)$. This is
exactly L times the marked density relative to the unmarked panel,
since planting a site in a specified slot multiplies its density by t.
Projection proves the domination used above. Every supported tuple has
a completion in the original posterior support, by induction on updates.

Let β be the current heavy mass. The sum of proposals has mean $1-β$
and variance at most $K/m$ by the without-replacement covariance formula.
The mean erasure is at most $β+\sqrt{K/m}$. The new conditional KL
against a half-erasure, half-uniform reference, plus $β\log K$, is at
most the old conditional KL plus $\log 2+1$ in expectation over the row.
[Thin](../UniversalClique/Reverse/Thin.lean) proves this charge for any
unbiased row and the stated update. It uses 1 in place of 1/e.

The other coordinates have unchanged joint marginal and unchanged
reference at that step. Their terms cancel in the KL chain rule. Summing
over steps and dropping the nonnegative final divergence gives

$$
\frac{e_0+e_1}{2}
\le\frac{C_{msg}+(\log 2+O(L^2/t))/L+\log 2+1}{\log K}
    +\sqrt{K/m}
$$

in the exact model. Thus $C_{msg}=o(\log\log k)$ contradicts the panel
inequality whenever $C_{key}\le\sqrt{\log k}$. Failure of a uniform
common-price lower bound would supply such a subsequence.

### Check of the draft's longer ending

With the original $m=L^2$ the intersection estimate above is too weak.
I also checked the draft's two-history argument. The average overlap and
divergence estimates transfer to the common submeasure by monotonicity
and the vanishing mass deficit. The permutation of rows incurs at most
$\log(L^L/L!)\le L$ nats per branch, including when erased labels are
forgotten. For exchangeable tuples the increment of the next-entry
divergence is conditional mutual information because successive entries
have identical conditional marginals given the prefix. The selected
histories may be drawn independently. Their clipped expected densities
retain overlap at least $1/2$ on real slots. On expanding the squared
inner product, every real pair has the wrong colour in at least one
branch, including repeated slots. Bounding the opposite density factors
by $H^2$ and applying Pinsker on that branch gives the claimed upper
bound $H^2\sqrt{6d/L}$. With $d=o(\log L)$ this tends to zero, in
conflict with the lower bound $1/16$. The short-row proof avoids these
steps entirely.

### Compression and the finite cutoff

For finite compression, split the initial posterior according to whether
every sampled pair decodes correctly. Average the conditional initial KL
over this extra bit, paying at most $\log 2$ by the chain rule. Thin only
the good part and send the whole bad part to erasures. Its unconditional
mass is at most the simultaneous decoder error by equality of the sampled
marginal. The slot domination survives mixing because the good submass
is bounded by the full posterior. Keep this flag hidden in the marked
comparison. The displayed bound on the average erasure gains at most
$10^{-6}+(\log 2)/(L\log K)$, well within the constant gap. This avoids
assuming that the compressed scheme has perfect support.

This also proves the existence of a uniform double-exponential cutoff
on paper. Otherwise, for every positive integer A one could choose c
and $k\ge 2^{2^{A(c+1)}}$ with a finite counterexample of price at most
$900c+2\cdot10^{-6}$ bits. Along these choices as A tends to infinity,
$\log\log k\ge A(c+1)\log 2+\log\log 2$, so both prices in nats
are $o(\log\log k)$. The preceding constant gap rules this out.

## What is formal and what remains

[Rate](../UniversalClique/Reverse/Rate.lean) and
[Physical](../UniversalClique/Reverse/Physical.lean) prove the discrete
inversion and all four physical implications conditional on the cutoff.
The repository's physical reduction is uniform in the integer coefficient.
It first yields a countable setup, then compression gives the stated finite
problem. The discrete multiplier is three base-two logs with a floor at
each stage. For large inputs flooring loses only a bounded additive term.
The conversion to real-log asymptotic notation is on paper.

Remaining Lean work, in dependency order:

1. Construct the sampled and marked laws, including the collision estimates,
   and instantiate the channel identity. Bound the clipped block averages.
2. Prove the posterior budget and the compressed good/bad decomposition.
3. Iterate the row update, proving the variance estimate, support and
   marginal invariants, and telescope the conditional KL charges.
4. Produce both `PanelBranch` witnesses, choose parameters, prove existence
   of A and discharge the hypothesis of `physical_rates`.
5. Audit statements and run the complete verification before merging.

## Targeted verification

```sh
lake --wfail build UniversalClique.Reverse.Channel UniversalClique.Reverse.Panel \
  UniversalClique.Reverse.Physical UniversalClique.Reverse.Thin
for m in Rate Physical Intersection Panel Channel Thin; do
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "UniversalClique.Reverse.$m" || exit 1
done
```
