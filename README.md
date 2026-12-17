# Superlinear lower bounds for secret sharing

**Christopher Williamson** · Lean 4 formalisation

How much information must a participant receive to share a single fair bit perfectly?
For an explicit family of access structures on $n$ participants, **even the average
share entropy grows faster than any constant times $n$**. A second explicit family
also forces superquadratic entropy in the full vector of shares and in the dealer's
randomness.

[Csirmaz](https://doi.org/10.1007/s001459900029) showed that some access
structures force at least one share to have entropy $\Omega(n/\log n)$ times
the secret entropy. [Williamson](https://arxiv.org/abs/2608.17047) raised this
factor to $\Omega(n)$ even for the average share. Up to constant factors,
this is the strongest lower bound Shannon inequalities alone can prove.

Could stronger information inequalities push the bound past linear?
The [bounded-arity theorem](https://github.com/cw-maths/bounded-arity-secret-sharing#the-result)
shows that for any fixed $r\ge 2$, even adding **all** valid homogeneous
information inequalities on at most $r$ groups of variables leaves the linear
barrier in place. The groups can be arbitrarily large and may overlap.
For a single fair bit, the [proof here](docs/PROOF_OVERVIEW.md) breaks that
barrier by exploiting the fact that a single joint distribution of the secret
and shares must satisfy every privacy and reconstruction requirement at once.

What if the dealer shares many bits at once?
[Beimel and Nir (Corollary 1.4)](https://eccc.weizmann.ac.il/report/2026/213/download/#page=5)
showed that for sufficiently long secrets, almost all access structures on $n$
participants admit schemes in which even the largest share uses $O(n^5)$ bits
per secret bit. Whether the explicit families here force a superlinear cost
per secret bit for arbitrarily long secrets remains a separate question.

[Mathematical statements](docs/STATEMENTS.md) · [Lean theorems](MainTheorems.lean) · [Proof overview](docs/PROOF_OVERVIEW.md) · [Verification](docs/VERIFICATION.md)

## Results

Write $X_i$ for the share of participant $i$ and $R$ for any discrete input from
which the dealer can produce all the shares given the secret. Entropies are in bits.

| Quantity | Lower bound | Theorem in [MainTheorems.lean](MainTheorems.lean) |
| --- | --- | --- |
| Largest share $\max_i H(X_i)$ | $\omega(n)$ | `maximum_share_lower_bound` |
| Total $\sum_i H(X_i)$ | $\omega(n^2)$ | `total_share_lower_bound` |
| Entire tuple $H(X_1,\ldots,X_n)$ | $\omega(n^2)$ | `joint_entropy_lower_bound` |
| Dealer randomness $H(R)$ | $\omega(n^2)$ | `dealer_randomness_lower_bound` |

The first two bounds hold for [the original family](UniversalClique/Padding.lean).
**All four hold together** for [the lifted family](UniversalClique/JointFamily.lean)
by `simultaneous_lower_bounds`. The second construction applies to any total entropy
lower bound and multiplies the participant count by six before padding.

For each constant $c$, the relevant quantity exceeds $cn$ or $cn^2$ for **every**
sufficiently large $n$ and **every** perfect scheme for the indicated family.
The model allows arbitrary countable alphabets and imposes no linearity or
computational restrictions. It requires exact privacy and zero-error reconstruction.
The secret is a uniform bit. No growth rate for the diverging factor is claimed.

## Verify the proof

Install [Lean via elan](https://lean-lang.org/install/), then run from a fresh checkout

```sh
lake exe cache get
bash scripts/verify.sh --fresh-build
```

The [verification script](scripts/verify.sh) builds the pinned project with warnings
treated as errors, prints the statements, audits the transitive axiom dependencies
of every project declaration and replays the proof objects and their imports in
a fresh Lean kernel environment. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

To inspect the model directly, start with [Scheme.lean](UniversalClique/Scheme.lean),
[DiscreteEntropy.lean](Foundations/DiscreteEntropy.lean) and
[MainTheorems.lean](MainTheorems.lean). The [verification guide](docs/VERIFICATION.md)
explains what the checks establish and how to reproduce them.

## Related work and attribution

The separate [bounded-arity project](https://github.com/cw-maths/bounded-arity-secret-sharing)
studies limitations of fixed-arity information inequalities. This repository builds
independently of it.

[Apache 2.0](LICENSE) · [Citation metadata](CITATION.cff) · [Acknowledgements and AI assistance](ACKNOWLEDGEMENTS.md)
