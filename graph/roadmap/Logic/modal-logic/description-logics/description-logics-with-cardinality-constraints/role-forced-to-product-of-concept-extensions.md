# Two sat-equivalences force a role to be the product of two concept extensions

Fix finite sets $N_C$ of concept names and $N_R$ of role names as in [ALCSCC++](alcscc-with-global-and-local-cardinality.md), without inverse roles. Choose $A,B \in N_C$ (possibly equal) and $r \in N_R$. Let $\mathcal I$ be a [finite interpretation](finite-interpretation.md) with a finite nonempty domain $\Delta^{\mathcal I}$. Individual names, if present, may denote arbitrary domain elements. Suppose $\mathcal I$ satisfies the two concept equivalences

$$
A \equiv \mathrm{sat}(0 < |r|) \qquad \text{and} \qquad A \equiv \mathrm{sat}(r = B),
$$

that is, $A^{\mathcal I} = \mathrm{sat}(0 < |r|)^{\mathcal I}$ and $A^{\mathcal I} = \mathrm{sat}(r = B)^{\mathcal I}$. In a sat-restriction evaluated at an element $d$, the role name $r$ denotes the set $r^{\mathcal I}(d) = \{e \in \Delta^{\mathcal I} : (d, e) \in r^{\mathcal I}\}$ of $r$-successors of $d$, and the concept name $B$ denotes its extension $B^{\mathcal I}$; so $d \in \mathrm{sat}(0 < |r|)^{\mathcal I}$ if and only if $r^{\mathcal I}(d) \neq \emptyset$, and $d \in \mathrm{sat}(r = B)^{\mathcal I}$ if and only if $r^{\mathcal I}(d) = B^{\mathcal I}$. Then

$$
r^{\mathcal I} = A^{\mathcal I} \times B^{\mathcal I}.
$$

## Remarks

The source's claims beyond the statement above. For an equation $\mathfrak e = (x = y \cdot z)$ and a fresh role name $r_{\mathfrak e}$, the source uses the equivalences $A_y \equiv \mathrm{sat}(|r_{\mathfrak e}| \geqslant 1)$ and $A_y \equiv \mathrm{sat}(r_{\mathfrak e} = A_z)$, where $C \equiv D$ abbreviates the two inclusions $C \sqsubseteq D$ and $D \sqsubseteq C$, as the first of three steps that encode the equation by the product of cardinalities $|A_x^{\mathcal I}| = |A_y^{\mathcal I}| \cdot |A_z^{\mathcal I}|$ (thesis, §9.4, p. 127; proceedings, §6, pp. 690–691). It proves $r_{\mathfrak e}^{\mathcal I} = A_y^{\mathcal I} \times A_z^{\mathcal I}$ at the start of the proof of Lemma 9.21: for a pair in $r_{\mathfrak e}^{\mathcal I}$, the first equivalence puts its first element in $A_y^{\mathcal I}$ and the second equivalence then puts its second element in $A_z^{\mathcal I}$; conversely, the second equivalence puts every pair of $A_y^{\mathcal I} \times A_z^{\mathcal I}$ into $r_{\mathfrak e}^{\mathcal I}$ (thesis, p. 127). The page writes the constraint $|r| \geqslant 1$ as $0 < |r|$, a constraint $k < \ell$ of QFBAPA. The source states the step for the models of $\mathcal T_{\mathfrak e}$, finite interpretations of $\mathcal{ALCSCC}^{++}(\mathcal D)$ that also interpret feature names; the page states it for finite interpretations of concept and role names, the only names the two equivalences use.

## Sources

- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, the paragraph "Local and global cardinality constraints", pp. 126–127, with the inclusions $\mathcal T_{\mathfrak e}$ and the first paragraph of the proof of Lemma 9.21, p. 127.
- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics", in *Automated Deduction – CADE 30*, Lecture Notes in Artificial Intelligence 15943, Springer, 2025, pp. 676–695, <https://doi.org/10.1007/978-3-031-99984-0_35> (open access, CC BY 4.0): §6, the paragraph "Local and Global Cardinality Constraints", pp. 690–691.
- The extended version of the second source, arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint: Appendix C.1, the inclusions $\mathcal T_{\mathfrak e}$ and the first paragraph of the proof of Lemma 11, p. 27, the same text.
- For the finite signature, domain and interpretation of the constraints: F. Baader, B. Bednarczyk and S. Rudolph, [*Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*](https://iccl.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf), ECAI 2020, §2, Definition 1, p. 617.
