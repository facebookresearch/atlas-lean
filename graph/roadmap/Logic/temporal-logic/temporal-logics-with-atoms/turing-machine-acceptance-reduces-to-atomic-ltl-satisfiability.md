# Acceptance of the empty word by a Turing machine reduces to satisfiability of atomic LTL

For equality atoms and for ordered atoms, from every Turing machine $M$ with states $Q$ and tape alphabet $\Gamma$ one can compute a formula $\varphi_M$ of [atomic LTL](atomic-ltl.md) over the basic propositions $\$$, $\mathit{atom}_a$ for $a \in \mathbb A$, $\mathit{tape}_\gamma$ for $\gamma \in \Gamma$ and $\mathit{head}_q$ for $q \in Q$ such that $\varphi_M$ is satisfiable if and only if $M$ accepts the empty word.

## Depends on

- [Atomic LTL](atomic-ltl.md)

## Proof depends on

None.

## Expansion

- Prove that every Turing machine can be effectively replaced by one that accepts the same words and, upon reaching an accepting configuration, stays in that configuration forever (used without proof in Klin and Łełyk, proof of Theorem 9.1).
- Prove that the orbit-finite conjunctions over atoms in $\varphi_M$ have finite presentations by set-builder expressions, so that $\varphi_M$ is computable from $M$ (Klin and Łełyk, Section 3).

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, doi:10.23638/LMCS-15(4:5)2019; read as arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9: Theorem 9.1 and its proof.
