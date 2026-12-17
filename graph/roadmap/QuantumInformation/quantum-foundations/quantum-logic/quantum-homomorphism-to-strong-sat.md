# Quantum homomorphisms reduce to strong projector satisfiability on the same space

There is an algorithm that takes two finite relational structures $\mathcal M$ and $\mathcal N$ in a common finite relational signature and returns a propositional formula $\varphi_{\mathcal M,\mathcal N}$. The input specifies the relation symbols and their arities, the two finite universes, and the tuples in each interpreted relation. For every nonzero real or complex Hilbert space $\mathcal H$, there is an $\mathcal H$-quantum homomorphism from $\mathcal M$ to $\mathcal N$ if and only if some substitution strongly satisfies $\varphi_{\mathcal M,\mathcal N}$ in the projector partial Boolean algebra $\mathbf P(\mathcal H)$. The algorithm does not take $\mathcal H$ or its scalar field as input.

## Depends on

- [Quantum homomorphisms between finite relational structures](hilbert-space-quantum-homomorphism.md)
- [Propositional formulas](pbaformula.md)
- [Projector partial Boolean structure](projector-structure.md)
- [Strong satisfaction](strongly-satisfies.md)

## Proof depends on

- [Meaningful substitution](eval.md)

## Sources

- Anuj Dawar and Nihil Shah, "Complexity of Satisfiability in Kochen–Specker Partial Boolean Algebras", 41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026), LIPIcs 380, doi:10.4230/LIPIcs.LICS.2026.37, arXiv:2602.24164v1, Section 7.1, Proposition 7.3 and the paragraph following it; proof of Theorem 3.7 for the pairwise commutation tests.
