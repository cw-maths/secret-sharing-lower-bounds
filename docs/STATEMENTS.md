# Mathematical statements

[Lean statements](../MainTheorems.lean) · [Proof overview](PROOF_OVERVIEW.md) · [Verification](VERIFICATION.md)

## Model

Let $P$ be a finite labelled set of participants. An [access structure](../Foundations/AccessStructure.lean)
is an upward-closed family $\Gamma\subseteq 2^P$ containing $P$ and excluding
$\varnothing$. Members of $\Gamma$ are authorised.

A [deal](../UniversalClique/Scheme.lean) consists of a countable probability space
with mass function $\mu$, a fair bit $S$ and one share $X_i$ for each $i\in P$.
These variables are functions on the same outcome space. The shares may have
different countable alphabets. Write $X_A=(X_i)_{i\in A}$ for the labelled tuple
available to a coalition $A$.

A deal is **perfect** for $\Gamma$ when both of the following hold.

- For each $A\in\Gamma$ there is a function $D_A$ such that $D_A(X_A)=S$
  at every outcome of positive mass.
- For each $A\notin\Gamma$, $X_A$ and $S$ are independent.

Lean expresses privacy by comparing the joint masses of a Boolean test of the view
with the two values of $S$. [Semantics.lean](../UniversalClique/Semantics.lean)
proves equivalence to equality on every view atom. Fairness then gives independence.
The same file shows that recovery is equivalent to the absence of two supported
outcomes with the same view and different secrets.

[Shannon entropy](../Foundations/DiscreteEntropy.lean) is measured in bits,

$$
H(X)=\sum_x -p_x\log_2 p_x,\qquad p_x=\Pr[X=x],
$$

with zero contribution from null atoms. The value $+\infty$ is allowed. A
participant's cost is $H(X_i)$. Total cost sums those numbers, counting shared
information once per recipient. Joint entropy measures the single random tuple
$X_P$. Neither quantity includes an extra copy of the secret.

A [dealer input](../UniversalClique/DealerEntropy.lean) $R$ generates a deal if
one deterministic encoder $E$ satisfies $E(S,R)=X_P$ on the support of $\mu$.
The quantifier ranges over every such random variable on the deal's outcome
space. No independence between $R$ and $S$ is required. The countable source
ensures that $R$ has at most countable support even if its codomain is larger.

## Theorems

The two families $\Gamma_n$ and $\Lambda_n$ below are fixed before choosing
any constants or schemes. Each has exactly $n$ participants.

**First family.** For every $c\in\mathbb N$ there exists $n_0$ such that for
every $n\ge n_0$ every perfect deal for $\Gamma_n$ satisfies

$$
\sum_{i\in P} H(X_i)>cn^2,\qquad \exists i\in P,\quad H(X_i)>cn.
$$

See [LowerBound.lean](../UniversalClique/LowerBound.lean) and the expanded
`total_share_lower_bound` and `maximum_share_lower_bound` in
[MainTheorems.lean](../MainTheorems.lean). The first inequality gives the
second by averaging, so the threshold for the first suffices for both.

**Second family.** For every $c\in\mathbb N$ there exists $n_0$ such that
for every $n\ge n_0$ every perfect deal for $\Lambda_n$ satisfies both
inequalities above and

$$
H(X_P)>cn^2,\qquad H(R)>cn^2\quad\text{for every generating dealer input }R.
$$

See [JointLowerBound.lean](../UniversalClique/JointLowerBound.lean) and
`simultaneous_lower_bounds` in [MainTheorems.lean](../MainTheorems.lean).
The large participant may depend on the scheme. The threshold is independent
of the deal, the alphabets and the dealer input. Integer constants suffice
because every real constant is bounded above by an integer.

**General lifting theorem.** Given a proper access structure on $n>0$ labelled
participants, suppose every perfect deal has total cost strictly greater than
$b\in\mathbb N$. There is an explicit access structure on $6n$ participants
for which every perfect deal has joint entropy **at least** $b$. In Lean,
`joint_from_total` takes an encoding of the original labels to order them.
The [proof](proof/JointEntropy.md) explains how the strict asymptotic bound
follows despite this weak inequality.

## Construction of the first family

Here is the full [block rule](../UniversalClique/Rule.lean). All indices start
at zero. For $k\ge2$ put

$$
b=4k,\quad q=2^b,\quad L=q^3,\quad M=q^2,\quad D=bq,\quad t=2kL.
$$

| Participants | Labels | Count |
| --- | --- | --- |
| Data | row $p<b$, column $x<2L$ | $2bL$ |
| Guards | row $p<b$, offset $z<L$ | $bL$ |
| Selectors | index $i<t$ | $t$ |
| Helpers | bank $0$ or $1$, residue $a<M$, copy $h<2D$ | $4MD$ |

The total is $N_k=30k\,2^{12k}$. To test a coalition, use the following rule.

1. Two distinct guards in any one row authorise the coalition immediately.
2. Otherwise every row must have a guard. Denote its offset by $z_p$.
3. At least one present selector $i$ must pass the following test. Set
   $u=t+2i+1$. Both banks must contain at least $u$ helpers of the coalition.
   If either bank has more than $u$, the selector passes.
4. At equality in both banks, let $a_0,a_1$ be the sums of the present
   helper residues in their respective banks, reduced modulo $M$. Write
   $Ma_0+a_1=qj+r$ with $0\le r<q$. Since $M^2=Lq$, this gives $0\le j<L$.
   Read $r$ as a subset of the rows, with row zero the least significant bit.
   The selector passes if at least two distinct rows $p$ in that subset
   have data participant $(p,z_p+j)$ present. The column addition does not wrap.

For $n\ge N_2$, use the largest block fitting in $n$ and add participants
who each qualify alone. A coalition consisting only of block participants
keeps its original rule. [Padding.lean](../UniversalClique/Padding.lean)
proves the count and validity used in `participant_count` and `access_structure`.

## Construction of the second family

Put $s=\lfloor n/6\rfloor$. Take $2s$ ordered data positions and a pair of
controls at every position. For each set $A$ of fewer than $s$ data positions,
let $C_A$ contain the control at position $i$ labelled by the bit $1_{i\in A}$.
Place a copy of $\Gamma_s$ on the first $s$ positions outside $A$, in label
order. Take the upward closure of all sets

$$
A\cup C_A\cup T
$$

where $T$ is authorised in this copy. Add $n-6s$ participants who each qualify
alone. See [JointLift.lean](../UniversalClique/JointLift.lean) and
[JointFamily.lean](../UniversalClique/JointFamily.lean). The verified validity
threshold $6(N_2+1)$ and the first family's $N_2$ ensure proper access structures.
They give no estimate of the $n_0$ in the entropy bounds.

## Scope

The results allow arbitrary nonlinear schemes and unbounded computation. They
concern perfect discrete schemes with a uniform one-bit secret. They give no
specific diverging rate, bound uniform in secret length, or robustness theorem
for imperfect physical schemes. The superquadratic joint entropy conclusion is
established for $\Lambda_n$. Its analogue for $\Gamma_n$ is left open here.
