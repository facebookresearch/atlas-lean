# No computable small-model bound even for one outer universal quantifier

Consider radius-two local first-order logic on finite nonempty structures with a finite set $\Sigma$ of unary predicates and two natural-number data fields per node. Let $\Gamma=\{{}_1{\sim}_1,{}_2{\sim}_2,{}_1{\sim}_2\}$, where $x\mathrel{{}_i{\sim}_j}y$ compares field $i$ of $x$ with field $j$ of $y$ for equality.

For a finite domino system $\mathcal D$ whose [radius-2 sentence](radius-2-domino-sentence.md) $\varphi_{\mathcal D}$ is satisfiable, let $N$ be the least number of nodes of a model and $m$ the least positive side length of a square torus tiled by $\mathcal D$. Then

$$
3m\le N\le 3m^2.
$$

In particular $m=1$ gives $N=3$. The minima are only defined here for satisfiable instances.

Fix a Gödel numbering of the finite signatures and sentences by natural numbers, computable in both directions. Let $L$ be the length of the binary representation of the code of the signature and sentence, without leading zeros. There is no total computable function $b:\mathbb N\to\mathbb N$ with $N\le b(L)$ for every satisfiable $\varphi_{\mathcal D}$.

Given $\Sigma$ and a sentence in this logic, it is undecidable whether some finite nonempty structure satisfies the sentence, even for sentences of the form

$$
\forall x.\,\langle\!\langle\psi(x)\rangle\!\rangle^2_x,
$$

where the outer quantifier ranges over nodes and $\psi$ is first-order with at most $x$ free, evaluated in the radius-two view of $x$. Thus the full problem $\mathrm{DataSat}(2\text{-}\mathrm{Loc}\text{-}\mathrm{dFO},2,\Gamma)$ is undecidable. Here undecidability means that no multi-stack machine decides the set of positive instance codes.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)
- [The radius-2 sentence of a domino system](radius-2-domino-sentence.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A domino system tiles some square torus exactly when its radius-2 sentence is satisfiable](domino-tiling-of-a-torus-iff-radius-2-sentence-satisfiable.md): this supplies existence of the two minima on positive instances.
- [Normal form of all finite models of the radius-two domino sentence](normal-form-of-all-finite-models-of-the-radius-two-domino-sentence.md)
- [Orbit–stabilizer formula](../../../../../GroupTheory/permutation-groups/group-actions/orbit-stabilizer-formula.md): use the permutation group induced on one orbit.
- [Lagrange's theorem](../../../../../GroupTheory/group-basics/lagrange-theorem.md): the size of that orbit is a common period for the two restricted permutations.
- [Labellings of commuting permutations give torus tilings](labellings-of-commuting-permutations-give-torus-tilings.md)
- [Tilings of a square torus are labellings of its two shifts](tilings-of-a-square-torus-label-its-two-shifts.md)
- [The square-torus domino problem is undecidable](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

The quantitative bounds, the reduction and the conclusion for one quantifier outside one local modality are derived here.

- B. Bollig, A. Sangnier and O. Stietel, *On the Satisfiability of Local First-Order Logics with Data*, Logical Methods in Computer Science 20(3) (2024), paper 1, 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>, Section 3.2.3, Theorem 3.30 (not read; unverified), for the undecidability of the full problem only.
