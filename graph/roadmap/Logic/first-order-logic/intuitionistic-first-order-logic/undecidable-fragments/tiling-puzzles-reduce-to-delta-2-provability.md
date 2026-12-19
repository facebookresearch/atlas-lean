# Deterministic tiling puzzles reduce to intuitionistic provability of Δ₂ formulas

Every deterministic tiling puzzle can be effectively translated into a $\Delta_2$ formula of the implicational-universal fragment that is intuitionistically provable exactly when the puzzle is solvable.

**Lemma (Schubert, Urzyczyn and Zdanowski).** There is an effective translation that assigns to every [deterministic tiling puzzle](solvability-of-deterministic-tiling-puzzles-is-undecidable.md) $G$ a formula $\Phi_G$ of the $(\forall, \to)$-fragment of intuitionistic first-order logic, in the class $\Delta_2$ of the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md), such that $\Phi_G$ is [intuitionistically provable](../natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $G$ is solvable. Its predicate symbols are one unary symbol for each tile, further unary symbols, the binary symbols $H$ and $V$ and nullary atoms.

## Depends on

- [Solvability of deterministic tiling puzzles is undecidable](solvability-of-deterministic-tiling-puzzles-is-undecidable.md)
- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Proof sketch

$\Phi_G$ has the form $\zeta_1 \to \cdots \to \zeta_m \to \mathit{start}$; with $\Gamma_G = \{\zeta_1, \ldots, \zeta_m\}$ the question is whether $\Gamma_G \vdash \mathit{start}$. Variables stand for tile positions, $H$ and $V$ for horizontal and vertical adjacency, and each rule $R(K, L, M, N) = T$ gives a formula that, from positions carrying $K, L, M, N$ in the right configuration, lets a proof add a fresh position carrying $T$. Further formulas start the iteration, place the edge tile, and stop it when $ok$ is placed. Within each premise $\zeta_i$ all quantifiers have the same sign, although the sign can differ between premises. The outer implications reverse those signs when the premises are placed in $\Phi_G$, leaving no alternation of quantifier signs along a branch. Thus $\Phi_G$ lies in $\Delta_2$. If $\Gamma_G \vdash \mathit{start}$ then $G$ is solvable (Lemma 4.2, by induction on long normal proofs), and conversely (Lemma 4.4).

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; numbers of arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 4: the construction of $\Gamma_G$ and $\Phi_G$, Lemmas 4.1, 4.2 and 4.4, and the proof of Theorem 4.5.
