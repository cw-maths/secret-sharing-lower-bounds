# Acknowledgements

Christopher Williamson developed this work with substantial assistance from
OpenAI's ChatGPT in mathematical research, proof development, Lean formalisation,
debugging and exposition.

The proof builds on Lean and Mathlib. The verification workflow also uses
[axiom-audit](https://github.com/leanprover-community/axiom-audit) and Lean's
kernel replay tool.

The foundational definitions and entropy lemmas were adapted from the
[bounded-arity project](https://github.com/cw-maths/bounded-arity-secret-sharing/tree/81780dd6d7a8e0b5de1798894288a3afd9042210/BoundedArity)
under the Apache License 2.0. The access structure and uniform probability
modules retain the portions used here. The namespace has changed to
`Foundations`. The [development snapshot](https://github.com/cw-maths/bounded-arity-secret-sharing/tree/81780dd6d7a8e0b5de1798894288a3afd9042210/UniversalClique)
records the provenance of the universal clique proof.
