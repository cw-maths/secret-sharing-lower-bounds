# Audit and plan for the iterated-logarithm bound

Base revision `ac21a885fa55ee803bd7dd567b7487bfa7b40ecb`. This audit covers
the main argument in sections 1–8 of the private note `quantitative.tex`.
The special case and research proposals in section 9 are independent.

**Verdict.** I found no counterexample or fatal inference in the main argument.
The finite cutoff is still open in Lean. The qualitative obstruction on main
does not supply it. The largest proof obligations are the observation maps
under the swaps and the construction of the joint comparison law.

## Precise interface

Read [Physical.lean](../UniversalClique/Quantitative/Physical.lean) first.
The goal is existence of a single positive natural A satisfying
`FiniteCutoff A`. For every integer block coefficient c the threshold is
$T(2^{2^{A(c+1)}})$, where $T(0)=1$ and $T(i+1)=2^{T(i)}$.
The price is $900c+2/10^6$ bits. Multiplying by ln 2 and taking the maximum
with 1 gives a permissible price in nats. Rounding the exponent constant
up absorbs these conventions uniformly, including c = 0.

[Rate.lean](../UniversalClique/Quantitative/Rate.lean) defines logStar by
the least tower height reaching n. This convention includes exact tower
endpoints. The multiplier r is the floor of the binary logarithm of the
floor of the binary logarithm of logStar. For L = logStar at least 4,
$\log_2\log_2 L - 2 \le r \le \log_2\log_2 L$ since flooring the inner
logarithm loses at most a factor of two. Thus the change to natural logs
only changes constants and a bounded additive term. This real-log comparison
is on paper. The discrete theorem uses integer division by a fixed positive
denominator. Its quantifiers allow the coefficient to depend on n.

## Audit by dependency

1. **Split and product laws.** Average the two branch divergences before
   invoking the chain rule. Privacy gives the same public marginal and
   independence of the secret from the native key tuple. The split cost is
   $I(Y_T;M,S\mid Z,Y_B,\pi)$, bounded by $Cm+\ln 2$.
   Each separate branch costs at most twice this. For the product comparison
   add total correlation, at most $C\binom m2$. The comparison with raw B
   also pays $C|B|$ for M. The repository's message price includes outsiders.
   The sharper branch estimate applies only after forgetting raw B.
2. **Grid.** Earlier cells sharing an active endpoint are readable from
   the enlarged vertex record and the other raw keys. A shared inactive
   endpoint contributes no input, since row and column roles are fixed.
   Average over the order before using symmetry. A fixed realised assignment
   need not have equal entropies. Reserve enough positions for the full
   prefix $b+m+2r$ plus its two distinguished endpoints. This pays for the
   four slack positions beyond the actual conditioning prefix. The sum of
   four drops telescopes from at most 4L. Pick b only after s is fixed.
   The arm repair must be charged under the original vertex distribution
   before replacing that distribution by a product.
3. **Likelihood prediction.** The existential theorem `approximate_native`
   hides the depth and the rounding rule. Reuse its proof with explicit
   choices. Choose the *least* power of two meeting the cutoff and the
   least admissible packing integer. An arbitrary larger choice would not
   prove the size bound. Use a full native law and a product law on the
   random injection with M forgotten. Every synthetic role has its own
   physical identity, disjoint from ordinary roles. Synthetic roles are
   probes under the product law. The tilted law changes only ordinary keys.
   This distinction is needed for the projection identity.
   For $X$ rounded down from $v=\min(1,\ell/K)$ and
   $u=X-E[X\mid H]$, one has $E[Xu]=E[u^2]$ and $|u|\le1$.
   On the tail, X is exactly 1. Hence the proposed residual test gives
   $E[u^2]\le\delta/K+\lambda$. The L1 cost is bounded by the tail
   plus $K(\lambda+\sqrt{\delta/K+\lambda})$, below the target.
   Use a finite dyadic mesh with endpoint 1. Multiplying back by K requires
   cutoff at least K and mesh at most K times the score mesh.
4. **Raw outsiders.** Keep the order, the product display, raw B, predictor
   scores and all mixed prefix marks in J. The predictor ignores M, so
   integrating the message likelihood over M preserves its L1 error.
   If the density is within ε of a J-measurable function, conditional
   expectation and the triangle inequality give L1 error at most 2ε from
   its J-projection. This also avoids division on null fibres. Swapping
   B's zeros into row j+1 fixes O and the old display. Mixed target–B
   scores become legal because B misses the original auxiliaries and
   the synthetic list. B can overlap later auxiliary lists since those
   old observations use only earlier positive rows. Omitting mixed marks
   would invalidate the later projection to the entire native array.
5. **Local decoder.** Swaps act under the product law, never under a true
   branch. For a site, move all other zeros. Earlier site histories then
   use only probes and the retained site input is unchanged. For a pair,
   move every other zero. An earlier unordered edge contains at most one
   retained endpoint. Its answer needs at most the extra decoder row j+1.
   The final transposition with u+1 preserves the enlarged observation
   *partition*, since it contains every positive row choice up to c'.
   It need not preserve the smaller input. Apply it only to the subtracted
   conditional entropy. All steps can use one common product experiment
   with enough rows and positions reserved in advance.
6. **Trimming.** The bad kernel event depends only on the target display.
   Transfer its probability directly to each true branch. On its complement
   the L1 cost is at most $4\gamma$. Where $P>2P'$ the retained branch
   loses at most $8e^x\gamma$. After projection the next comparison loses
   at most $4e^x\gamma$ by the positive part formula for TV. Compression
   gives unconditional failure at most $10^{-6}$, hence at most twice that
   in either branch. Use the same table completion kernel on untrimmed
   branches before bounding singleton TV. For each site the accessed
   input and answer are functions of the public record and one true key.
   Select a common public value by averaging summed losses. Renormalising
   a sublaw of mass 1−δ costs at most δ in TV from its original law.
7. **Obstruction.** The existing robust theorem hides the threshold.
   Replay its proof at zero error with the explicit constants in section 7.
   For $N=m-2R$, $N-R\ge m/2$ and $R<2R_0$. Thus the scaled column
   cost is at most $32/10^9$ and the scaled error is at most
   $\sqrt{4/10^8+8/10^9}+2\sqrt{16/10^9}$, both within the required
   tests. Keep the robust singleton tolerance. The exact privacy version
   cannot be applied after trimming.
8. **Height accounting.** With $m=\exp(O(C))$, the reciprocal of ρ is
   at most double exponential in C. In [Search.lean](../UniversalClique/Quantitative/Search.lean)
   take B at least $2m^2/\rho$, rounded up. Use floors of twice each entropy
   sum divided by ρ. A nondecreasing floor implies a drop below ρ/2.
   Allow $(B+1)^2$ inner steps at every outer trial. The total is at most
   $(B+1)^3$. Each scale update must have an absolute height cost uniform
   over all parameters above the starting threshold. The grid recurrence
   is affine in the evolving prefix with fixed multiplier per scale.
   Its iteration costs one exponential, followed by a fixed number for
   packing, layers and posterior transfer. No decoder depth is set equal
   to the evolving native scale.

## Checked quantitative inputs

The branch has completed steps 1 and 2 below. These refinements use slightly
different numerical choices from the paper audit above.

* [Array.lean](../UniversalClique/Quantitative/Array.lean) proves
  `array_obstruction`. When the two KL divergences sum to at most $Cm$ nats
  and the average singleton discrepancy is at most $1/4$, an array on
  $m\ge\exp(480(C+1))$ sites has positive decoding error in some branch.
  [ArrayParameters.lean](../UniversalClique/Quantitative/ArrayParameters.lean)
  uses $K=\exp(32(C+1))$, $R_0=\lceil K^5\rceil$ and $m\ge K^{15}$.
  The conclusion requires the trimming argument to produce zero decoding
  error. It supplies no positive uniform error margin.
* [Dyadic.lean](../UniversalClique/Quantitative/Dyadic.lean) proves that
  the mark $\lfloor 2^j\min(x,2^j)\rfloor$ is at most $2^{2j}$ and
  determines every coarser mark. The proof rounds raw scores before
  normalising, allowing an arbitrary real likelihood cutoff.
* [Predictor.lean](../UniversalClique/Quantitative/Predictor.lean) proves
  `native_predictor` for the existing `FiniteScore.Native` hypotheses.
  It gives one nonnegative predictor with reference L¹ error at most ε,
  readable from visible marks at every sufficiently fine scale.
  [ScoreCounts.lean](../UniversalClique/Quantitative/ScoreCounts.lean)
  fixes the cubic packing and the energy depth in advance.
* [ScoreGrowth.lean](../UniversalClique/Quantitative/ScoreGrowth.lean)
  proves `score_height` using the closure lemmas in
  [Elementary.lean](../UniversalClique/Quantitative/Elementary.lean).
  For one absolute d, if $t,C,1/ε\le T(h)$ with $C\ge0$ and $0<ε\le1$,
  then $n(1+D)+j_0\le T(h+d)$. Here n counts ordinary roles, D counts
  layers of n synthetic roles and $j_0$ is the minimum precision required
  by this construction. The extra height is independent of all four inputs.

The next interface is the random injection and probe experiment. In particular,
the predictor theorem still needs an instance of `Native` and a proof that
the moved mixed marks can be read from the enlarged target display. The
uniform height lemma covers the likelihood calculation alone.

## Implementation order

1. Check the discrete inversion, search accounting and conditional physical
   consequences. Keep the original family and scheme definitions.
2. Extract explicit numerical versions of ScoreLength, ScoreApproximation,
   Parameters and FiniteArray. Track tower bounds alongside the witnesses.
3. Define the common experiment, displays and read maps. Prove both swap
   identities and the row permutation lemma before the probability estimates.
4. Establish the raw-prefix grid, arm repair, split density approximation
   and decoder chain rule. Connect the entropy floors to nested_search.
5. Implement restricted-law comparisons, private tables and public-value
   selection. Combine the size bounds to prove existence of A.
6. Apply the conditional theorem, then transport the varying coefficient
   through JointFamily and the randomness inequality. Audit the resulting
   statements and replay the complete project before merging.

## Reproduce the targeted checks

After fetching the pinned dependencies and Mathlib cache, run

```sh
lake --wfail build UniversalClique.Quantitative.Physical \
  UniversalClique.Quantitative.Array UniversalClique.Quantitative.ScoreGrowth
for m in Rate Search Physical ArrayParameters Array Dyadic ScoreCounts Predictor Elementary ScoreGrowth; do
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "UniversalClique.Quantitative.$m" || exit 1
done
```

Inspect the statement and dependencies with the following Lean file.

```lean
import UniversalClique.Quantitative.Physical
import UniversalClique.Quantitative.Array
import UniversalClique.Quantitative.ScoreGrowth
open UniversalClique.Quantitative
#print FiniteCutoff
#check rate_of_cutoff
#print axioms rate_of_cutoff
#print axioms array_obstruction
#print axioms native_predictor
#print axioms score_height
```

These are targeted checks. The full repository verification script additionally
rebuilds the original results, audits every declaration and replays imports.
