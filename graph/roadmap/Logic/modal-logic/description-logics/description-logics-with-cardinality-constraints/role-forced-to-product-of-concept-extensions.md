# Two sat-equivalences force a role to be the product of two concept extensions

Let $A$ and $B$ be concept names, not necessarily distinct, and $r$ a role name of [ALCSCC++](alcscc-with-global-and-local-cardinality.md), and let $\mathcal I$ be a [finite interpretation](finite-interpretation.md) that satisfies the two concept equivalences

$$
A \equiv \mathrm{sat}(0 < |r|) \qquad \text{and} \qquad A \equiv \mathrm{sat}(r = B),
$$

that is, $A^{\mathcal I} = \mathrm{sat}(0 < |r|)^{\mathcal I}$ and $A^{\mathcal I} = \mathrm{sat}(r = B)^{\mathcal I}$. In a sat-restriction evaluated at an element $d$, the role name $r$ denotes the set $r^{\mathcal I}(d) = \{e \in \Delta^{\mathcal I} : (d, e) \in r^{\mathcal I}\}$ of $r$-successors of $d$, and the concept name $B$ denotes its extension $B^{\mathcal I}$; so $d \in \mathrm{sat}(0 < |r|)^{\mathcal I}$ if and only if $r^{\mathcal I}(d) \neq \emptyset$, and $d \in \mathrm{sat}(r = B)^{\mathcal I}$ if and only if $r^{\mathcal I}(d) = B^{\mathcal I}$. Then

$$
r^{\mathcal I} = A^{\mathcal I} \times B^{\mathcal I}.
$$

## Remarks

The source writes, for the concept inclusions $\mathcal T_{\mathfrak e}$ of an equation $\mathfrak e = (x = y \cdot z)$, with $r_{\mathfrak e}$ a fresh role name: "Writing $C \equiv D$ as a shorthand for $C \sqsubseteq D$ and $D \sqsubseteq C$, we can encode the equation $\mathfrak e = (x = y \cdot z)$ over integers as a product of cardinalities $|A_x^{\mathcal I}| = |A_y^{\mathcal I}| \cdot |A_z^{\mathcal I}|$, in three steps. First, we enforce $r_{\mathfrak e}^{\mathcal I} = A_y^{\mathcal I} \times A_z^{\mathcal I}$ to hold with $A_y \equiv \mathrm{sat}(|r_{\mathfrak e}| \geqslant 1)$ and $A_y \equiv \mathrm{sat}(r_{\mathfrak e} = A_z)$" (thesis, p. 127; the proceedings say the same, pp. 690–691). It proves the step at the start of the proof of Lemma 9.21: "First, we show that $r_{\mathfrak e}^{\mathcal I} = A_y^{\mathcal I} \times A_z^{\mathcal I}$. If $(d, e) \in r_{\mathfrak e}^{\mathcal I}$ holds, then $d \in A_y^{\mathcal I}$ follows from $A_y \equiv \mathrm{sat}(|r_{\mathfrak e}| \geqslant 1)$; in turn, this implies that $e \in A_z^{\mathcal I}$ due to $A_y \equiv \mathrm{sat}(r_{\mathfrak e} = A_z)$. Vice versa, if $d \in A_y^{\mathcal I}$ and $e \in A_z^{\mathcal I}$, then $A_y \equiv \mathrm{sat}(r_{\mathfrak e} = A_z)$ implies that $(d, e) \in r_{\mathfrak e}^{\mathcal I}$. We conclude that $(d, e) \in r_{\mathfrak e}^{\mathcal I}$ iff $d \in A_y^{\mathcal I}$ and $e \in A_z^{\mathcal I}$." (thesis, p. 127). The page writes the constraint $|r| \geqslant 1$ as $0 < |r|$, a constraint $k < \ell$ of QFBAPA. The source states the step for the models of $\mathcal T_{\mathfrak e}$, finite interpretations of $\mathcal{ALCSCC}^{++}(\mathcal D)$ that also interpret feature names; the page states it for finite interpretations of concept and role names, the only names the two equivalences use.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Role Term](role-term.md)
- [Set Term](set-term.md)
- [Integer Term](integer-term.md)
- [Constraint](constraint.md)
- [Formula](formula.md)
- [Extended Concept](extended-concept.md)
- [Finite Interpretation](finite-interpretation.md)
- [Semantics](semantics.md)
- [Substitution](substitution.md)
- [Successors](successors.md)

## Proof depends on

None.

## Sources

- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, the paragraph "Local and global cardinality constraints", pp. 126–127, with the inclusions $\mathcal T_{\mathfrak e}$ and the first paragraph of the proof of Lemma 9.21, p. 127.
- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics", in *Automated Deduction – CADE 30*, Lecture Notes in Artificial Intelligence 15943, Springer, 2025, pp. 676–695, <https://doi.org/10.1007/978-3-031-99984-0_35> (open access, CC BY 4.0): §6, the paragraph "Local and Global Cardinality Constraints", pp. 690–691.
- The extended version of the second source, arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint: Appendix C.1, the inclusions $\mathcal T_{\mathfrak e}$ and the first paragraph of the proof of Lemma 11, p. 27, the same text.
