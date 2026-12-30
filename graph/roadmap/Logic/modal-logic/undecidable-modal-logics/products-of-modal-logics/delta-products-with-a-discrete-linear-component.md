# δ-products with a discrete linear component are Π¹₁-hard

If the horizontal component of a δ-product is a logic of discrete linear orders validated by $(\omega,<)$ and the vertical one has an infinite fan among its frames, the δ-product logic is $\Pi^1_1$-hard, hence not recursively enumerable.

**Theorem (Hampson, Kikot and Kurucz).** Let $L_h$ be a Kripke complete unimodal logic containing $\mathbf{DisK4.3}$ such that $(\omega,<)$ is a frame for $L_h$, and let $L_v$ be a Kripke complete unimodal logic such that some $\omega$-fan is a frame for $L_v$. Then the [δ-product](delta-products-of-modal-logics.md) $L_h \times^\delta L_v$ is $\Pi^1_1$-hard (Theorem 5), and so is its variant over δ-products of rooted frames with equal universes.

Here a frame $(W, R)$ is *modally discrete* if there are no points $x_0, x_1, \dots, x_\infty$ in $W$ with $x_0 R x_1 R x_2 R \cdots$, $x_n R x_\infty$, $x_n \neq x_{n+1}$ and not $x_\infty R x_n$ for all $n < \omega$. Write $\mathbf{DisK4.3}$ for the logic of all modally discrete linear orders (Section 6 of the source).

For either δ-product logic $L$, let $V_L$ be the set of codes of formulas in $L$. Use propositional variables $p_0,p_1,\dots$ and a coding of formulas by natural numbers with computable encoding and decoding, including detection of invalid codes.

At the first level of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), $\Pi^1_1$ consists of the complements of [$\Sigma^1_1$ sets](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Here $\Pi^1_1$-hardness of validity means that every $\Pi^1_1$ set $A \subseteq \mathbb N$ [many-one reduces](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $V_L$: there is a total computable $f : \mathbb N \to \mathbb N$ such that for every $n$, $n \in A$ if and only if $f(n) \in V_L$. The function $f$ need not be injective.

## Depends on

- [Delta-products of modal logics](delta-products-of-modal-logics.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [δ-products with a linear component are undecidable](delta-products-with-a-linear-component-are.md)
- [Σ¹₁ properly contains the co-recognizable problems](../../epistemic-logic-model-change-and-belief-revision/epistemic-logic/public-announcement-logic/qpalc-satisfiability/co-re-is-a-proper-subclass-of-sigma-1-1.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Expansion

An expansion needs the recurrence version of the linear-component encoding for each of the two classes of δ-product frames above: a computable map from nondeterministic two-counter machines $M$ to formulas $\varphi_M$ such that $\varphi_M$ is satisfiable over the class if and only if $M$ has a computation visiting instruction $1$ infinitely often.

## Sources

- Christopher Hampson, Stanislav Kikot and Agi Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, doi:10.1007/s11225-015-9647-7; read as arXiv:1509.02060v1, <https://arxiv.org/abs/1509.02060v1>: Theorem 5 and its proof sketch in Section 6 of arXiv:1509.02060v1.
