# Recurrent tilings reduce to satisfiability over omega

Let $T = \{t_0, \dots, t_s\}$ with $s \geq 0$ be a finite set of tile types with designated type $t_0$ as in the [recurrent tiling problem](recurrent-tiling-problem.md), and let $A$ be the two-variable modal formula built from $T$ and $t_0$. Then a recurrent tiling $f: \mathbb N \times \mathbb N \to T$ satisfying ($T_1$) through ($T_3$) exists if and only if $A$ is satisfiable in a model over $\langle \mathbb N, \leq \rangle$ in the sense of [first-order modal logics of single Kripke frames](first-order-modal-logics-of-linear-frames.md).

## Depends on

- [Recurrent tiling problem](recurrent-tiling-problem.md)
- [First-order modal logics of single Kripke frames](first-order-modal-logics-of-linear-frames.md)

## Proof depends on

None.

## Expansion

- Define the two-variable modal formula $A$ built from $T$ and $t_0$ (Rybakov and Shkatov, Section 3.1).

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:10.1093/logcom/exab030; read as arXiv:2105.11811v1, <https://arxiv.org/abs/2105.11811v1>, whose numbering is used here: Lemma 3.1 and Section 3.1.
