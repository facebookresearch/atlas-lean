# A provable tiling formula comes from a solvable puzzle

Let $G$ be a [deterministic tiling puzzle](deterministic-tiling-puzzle.md), with environment $\Gamma_G$ and [formula $\Phi_G$](delta-2-formula-of-a-tiling-puzzle.md). If $\mathit{start}$ is derivable from the assumptions $\Gamma_G$ in [natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md), equivalently if $\Phi_G$ is derivable from no assumptions, then $G$ is solvable.

## Depends on

- [The Δ₂ formula of a deterministic tiling puzzle](delta-2-formula-of-a-tiling-puzzle.md)
- [Deterministic tiling puzzles](deterministic-tiling-puzzle.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Expansion

A good expansion adds:

1. Pages on long normal forms in the source's $(\forall, \to)$ proof-term calculus: the calculus and its long normal forms, the existence of long normal proofs (its Lemma 2.2, which it takes from A. Schubert, P. Urzyczyn and D. Walukiewicz-Chrząszcz, Proc. TYPES 2014), the shape of long normal proofs of atoms (its Lemma 2.3), and a page relating derivability in this calculus to derivability in natural deduction for $(\forall, \to)$ formulas without function symbols.
2. A definition page for the coordinates of variables and the good environments of Section 4.
3. A page for the source's Lemma 4.1: a good environment that, together with $\Gamma_G$, derives $\mathit{loop}$ forces $G$ to be solvable.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Lemma 4.2 (p. 12), with Lemmas 2.2 and 2.3 (pp. 4–5) and the good environments and Lemma 4.1 of Section 4 (pp. 10–12) of arXiv:1610.02675v3.
