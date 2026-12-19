# Inverse-role constraints force a Cartesian-product role extension

Let $A$ and $B$ be concept names and let $r$ be a role name in
$\mathcal{ALCISCC}^{++}$ with inverse roles enabled. In every finite
interpretation $\mathcal I$ satisfying the four constraints

$$
\begin{aligned}
A &\equiv \exists r.\top, & B &\equiv \exists r^-.\top,\\
A &\sqsubseteq \mathrm{sat}(B = r), & B &\sqsubseteq \mathrm{sat}(A = r^-),
\end{aligned}
$$

the role extension of $r$ equals the Cartesian product of the extensions of $A$
and $B$:

$$
r^{\mathcal I} = A^{\mathcal I} \times B^{\mathcal I},
$$

that is, $(d, e) \in r^{\mathcal I}$ if and only if $d \in A^{\mathcal I}$ and
$e \in B^{\mathcal I}$ for all $d, e \in \Delta^{\mathcal I}$. Here $\top$
abbreviates $A \sqcup \neg A$, $\exists t.\top$ denotes the elements with at
least one $t$-successor (written $\mathrm{sat}(0 < |t|)$ in QFBAPA syntax for a
role term $t$, including an inverse), each $\mathrm{sat}$ takes a single atomic
constraint, an inclusion requires containment of extensions in $\mathcal I$,
and a concept equivalence requires equality of extensions.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Role terms](role-term.md)
- [Set terms](set-term.md)
- [Presburger terms](integer-term.md)
- [Atomic QFBAPA constraints](constraint.md)
- [QFBAPA formulas](formula.md)
- [Extended concepts](extended-concept.md)
- [Finite interpretations](finite-interpretation.md)
- [Role-term relations](holds-3.md)
- [Semantics](semantics.md)

## Proof depends on

None.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616-623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): §5, Example 8, p. 620 (the four constraints on $r$ forcing $r^{\mathcal I} = A^{\mathcal I} \times B^{\mathcal I}$); §5, p. 620 (inverse roles); §2, Definition 1 and the preceding paragraph, p. 617 (finite interpretations, $\top$, atomic constraints and the semantics of $\mathrm{sat}$); §1, p. 616 and footnote 2 (concept inclusions and existential restrictions).
