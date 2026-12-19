# The indices of deterministic Büchi tiling systems are recursive

Fix $\Sigma=\{a,b\}$ and the enumeration $(T_y)_{y\in\mathbb N}$ of Büchi tiling systems over $\Sigma$. The set

$$
D=\{y\in\mathbb N\mid T_y\text{ is deterministic}\}
$$

is recursive: given $y$, it is decidable whether $y\in D$. This is a test of the indexed system itself, not of whether another deterministic system recognizes its language.

## Depends on

- [Deterministic tiling systems on infinite pictures](deterministic-tiling-systems.md)
- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). proof of Theorem 5.13, opening sentence (the recursive set $D$) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
