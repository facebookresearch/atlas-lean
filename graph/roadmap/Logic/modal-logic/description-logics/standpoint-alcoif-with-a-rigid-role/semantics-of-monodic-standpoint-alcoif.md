# Satisfaction of monodic standpoint ALCOIF TBoxes

Let $\mathfrak M = \langle \Delta, \Pi, \sigma, \gamma\rangle$ be a [standpoint structure](standpoint-structures.md) for a signature $\langle \mathbf P, \mathbf C, \mathbf S\rangle$ all of whose predicates are unary or binary. For each precisification $\pi$, the structure $\gamma(\pi)$ is then an [ALC interpretation](../../alc-description-logic/interpretation.md) with domain $\Delta$, over the concept names and role names of $\mathbf P$, with the constants as individual names. The concepts, GCIs and functionality axioms of [monodic standpoint ALCOIF](monodic-standpoint-alcoif.md) take their meaning from a translation into [first-order standpoint logic](first-order-standpoint-logic.md) with the two variables $x$ and $y$.

For $z, z' \in \{x, y\}$ and a role name $P$, let $\mathrm{rtrans}(z, z', P) = P(z, z')$ and $\mathrm{rtrans}(z, z', P^-) = P(z', z)$. For $z \in \{x, y\}$, let $\bar z$ be the other variable, and define the formula $\mathrm{ctrans}(z, C)$ by induction on the concept $C$, for a concept name $A$, a constant $o$, $n \in \mathbb N$, a role $R$ and a standpoint expression $e$:

$$
\begin{aligned}
\mathrm{ctrans}(z, A) &= A(z), \\
\mathrm{ctrans}(z, \neg C) &= \neg\,\mathrm{ctrans}(z, C), \\
\mathrm{ctrans}(z, \{o\}) &= z \doteq o, \\
\mathrm{ctrans}(z, C \sqcap D) &= \mathrm{ctrans}(z, C) \wedge \mathrm{ctrans}(z, D), \\
\mathrm{ctrans}(z, {\geqslant} n\, R.C) &= \exists^{\geq n} \bar z.\bigl(\mathrm{rtrans}(z, \bar z, R) \wedge \mathrm{ctrans}(\bar z, C)\bigr), \\
\mathrm{ctrans}(z, \lozenge_e C) &= \lozenge_e\, \mathrm{ctrans}(z, C).
\end{aligned}
$$

The clause for ${\geqslant} n\, R.C$ with $n = 2$ serves the functionality axioms. A GCI $C \sqsubseteq D$, a functionality axiom included, translates to the sentence $\forall x.\bigl(\mathrm{ctrans}(x, C) \to \mathrm{ctrans}(x, D)\bigr)$, and a TBox $\alpha_1 \wedge \dots \wedge \alpha_m$ to the conjunction of the translations of $\alpha_1, \dots, \alpha_m$. The structure $\mathfrak M$ is a *model* of a TBox $\mathcal T$ if it is a model of the translation of $\mathcal T$ in the sense of [satisfaction of first-order standpoint formulae](satisfaction-in-standpoint-structures.md), that is, if the translation holds at every precisification under every variable assignment.

## Remarks

The source's claims beyond the statement above. For reasons of space, the source gives the semantics directly by this translation into $\mathbb S^{\mathrm{mon}}_{\mathcal C^2}$ (p. 373). Its counting clauses, for $x$ and for $y$, put no brackets around the conjunction after $\exists^{\geq n} y$ and $\exists^{\geq n} x$ (p. 373); the page reads the counting quantifier as ranging over the conjunction. Its modal clause puts an existential quantifier $\exists z$ in front of $\lozenge_{\mathsf e}\,\mathsf{ctrans}(z, C)$, which binds the variable $z$ of the concept (p. 373). The page departs from it and translates $\lozenge_e C$ at $z$ by $\lozenge_e\,\mathrm{ctrans}(z, C)$, the reading the source gives to diamond concepts elsewhere: it explains the GCI $\neg\{o\} \sqsubseteq \lozenge_*\, \exists\mathtt P.\{o\}$ as saying that every element other than $o$ is $\mathtt P$-linked to $o$ in some precisification, and GCIs that include $\top \sqsubseteq \exists\mathtt E.\, \square_*\, \mathtt{Even} \sqcap \exists\mathtt E.\, \square_*\, \mathtt{Odd} \sqcap \lozenge_*\, \mathtt{Pick}$ as saying that each grid element $\delta$ is $\mathtt{Pick}$ed in some precisification (p. 374). The page reads a structure $\gamma(\pi)$ for such a signature, which interprets each concept name as a subset of $\Delta$, each role name as a binary relation on $\Delta$ and each constant as an element of $\Delta$ (Definition 2, p. 367), as an ALC interpretation.

## Depends on

- [Standpoint structures](standpoint-structures.md)
- [ALC interpretation](../../alc-description-logic/interpretation.md)
- [Concepts, functionality axioms and TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md)
- [Formulae of first-order standpoint logic](first-order-standpoint-logic.md)
- [Satisfaction of first-order standpoint formulae](satisfaction-in-standpoint-structures.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Definition 2, p. 367; Section 4.1, the translation, p. 373; Sections 5.1 and 5.2, p. 374, for the readings of diamond concepts.
