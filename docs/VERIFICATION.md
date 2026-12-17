# Verifying the formalisation

[Statements](STATEMENTS.md) · [MainTheorems.lean](../MainTheorems.lean) · [Proof overview](PROOF_OVERVIEW.md)

## Reproduce the checks

Use a clean checkout at the commit you intend to review. Record the full commit
ID so another reader can reproduce the same test. Install Git, Bash and
[elan](https://lean-lang.org/install/). A first build needs network access for
Lean, Mathlib and the audit tool. Run these commands at the repository root.

```sh
git rev-parse HEAD
git status --short
lake exe cache get
bash scripts/verify.sh --fresh-build
```

The first command identifies the commit. The second should print nothing in
a clean checkout. The cache command retrieves compiled dependencies.
`--fresh-build` removes this project's `.lake/build` directory, retaining the
dependency cache. Omitting that flag allows an incremental build.

A successful run exits with status zero and writes `.verification/PASS.txt`.
The script removes the previous success marker at the start of verification.
Only a completed run provides evidence for every stage.

## What is checked

| Stage | Evidence in `.verification/` |
| --- | --- |
| Lean and Lake versions | `environment.txt` |
| Source build with warnings treated as errors | `build.log` |
| Expanded statements and selected axiom dependencies | `declaration-audit.log` |
| Automatic axiom audit of the three libraries | `Foundations-axioms.json`, `UniversalClique-axioms.json`, `MainTheorems-axioms.json` |
| Kernel replay from an empty environment | `kernel-replay.log` |

[MainTheorems.lean](../MainTheorems.lean) imports both library roots. It
checks the four bounds at their expanded types, as well as the participant
counts, validity of the access rules, lift and simultaneous conclusion.
[AxiomAudit.lean](../AxiomAudit.lean) prints these statements, selected
definitions and the intermediate transfer and obstruction checks. For a
shorter inspection after the build, run

```sh
lake env lean -DwarningAsError=true AxiomAudit.lean
```

The automatic [axiom-audit](https://github.com/leanprover-community/axiom-audit/tree/46024e005996495c65ef609368e11ab39c4222e3)
step checks transitive dependencies for declarations defined in each library,
including private declarations. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. In particular, a dependency on `sorryAx` fails
verification. The printing commands alone do not enforce this rule.

The last stage invokes `leanchecker --fresh --verbose MainTheorems` and
checks the stored proof objects and their transitive imports, including
Mathlib, without rerunning the tactics. It uses the same Lean kernel
implementation as the build. See the [Lean validation guide](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/).

The [GitHub Actions workflow](../.github/workflows/verify.yml) invokes the same
script on pushes, pull requests and manual runs. Match the full commit ID
to the workflow run before citing a result.

## Pins and trust

- [Lean](../lean-toolchain) is pinned to `leanprover/lean4:v4.36.0`.
- [Lake](../lakefile.toml) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
  The [manifest](../lake-manifest.json) fixes transitive revisions.
- [verify.sh](../scripts/verify.sh) checks the audit tool's tag against its
  full commit ID, then builds it with the project toolchain. With a local
  Git checkout of that tool, `AXIOM_AUDIT_REPO=/path/to/axiom-audit bash scripts/verify.sh --fresh-build`
  builds from an archive of the same pinned commit, ignoring working tree edits.

The kernel establishes the formal propositions subject to its implementation
and foundations. The separate mathematical question is whether the definitions
and theorems express the intended claims. To examine that correspondence,
compare the [model and constructions](STATEMENTS.md) with
[Scheme.lean](../UniversalClique/Scheme.lean),
[Semantics.lean](../UniversalClique/Semantics.lean),
[DiscreteEntropy.lean](../Foundations/DiscreteEntropy.lean),
[Rule.lean](../UniversalClique/Rule.lean) and
[JointLift.lean](../UniversalClique/JointLift.lean).
