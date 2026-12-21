# Arithmetic formula proofs in $\mathbb P_f$

Let $R$ be a semiring and $V$ any set of variables. A formula is a [circuit](circuit-proofs.md) over $R$ in variables from $V$ in which every node other than the output has out-degree one. Thus two uses of the same variable require separate leaves.

A $\mathbb P_f(R)$ proof is a finite sequence of equations between formulas. Each line must be an instance of A1–A10 or follow from earlier lines by one of the four equality rules. These [axioms and rules](circuit-proofs.md) apply here to formulas; the circuit axioms C1 and C2 are not included. A nonempty proof proves its last equation; an empty sequence proves none. Its size is the sum of the numbers of nodes on both sides of every line.

## Sources

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities* (arXiv:1112.6265v2, §1.1, definitions of the systems) (not read; unverified)][hrubes2015short].

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2
