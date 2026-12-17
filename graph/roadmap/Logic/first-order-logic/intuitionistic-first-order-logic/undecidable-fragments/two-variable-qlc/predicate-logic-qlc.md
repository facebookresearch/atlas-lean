# The superintuitionistic predicate logic QLC of linear Kripke frames

Let $\mathcal{L}$ be the language of [superintuitionistic predicate logics](superintuitionistic-predicate-logics.md), the formulas of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) that do not contain $\top$. A [Kripke model](../../kripke-models-for-iqc.md) $(C, \leq, \{\mathcal{A}_c\}_{c \in C})$ is *linear* when $\leq$ is a linear order on $C$. $\mathbf{QLC}$ is the set of formulas $\varphi \in \mathcal{L}$ such that, in every linear Kripke model, $c, \vec{a} \Vdash \varphi$ for every $c \in C$ and every vector $\vec{a}$ of elements of the domain of $\mathcal{A}_c$ assigned to the free variables of $\varphi$.

## Remarks

The source's main aim is to settle the open question whether the superintuitionistic predicate logic $\mathbf{QLC}$ is decidable. It gives three equivalent definitions of $\mathbf{QLC}$, referring to [8, Section 6.7] for details: the logic of linear Kripke frames; the extension of the intuitionistic predicate logic $\mathbf{QInt}$ by all formulas $(\varphi \to \psi) \vee (\psi \to \varphi)$ as axioms; and the 'superintuitionistic' fragment of the modal predicate logic $\mathbf{QS4.3}$ (p. 1). A Kripke frame $\mathfrak{F} = \langle W, R \rangle$ is *intuitionistic* there when $R$ is a partial order on $W$ (reflexive, transitive and antisymmetric), and *linear* when its accessibility relation is a linear order (p. 2). For a propositional superintuitionistic logic $L$, the source sets $\mathbf{Q}L = \mathbf{QInt} + L$ (p. 3). It calls $\mathbf{QLC}$ the predicate counterpart of $\mathbf{LC} = \mathbf{Int} + (p \to q) \vee (q \to p)$, and recalls from [8, Section 6.7] that $\mathbf{QLC}$ coincides with the logic of all linear intuitionistic Kripke frames, and even with the logic of the single frame $\langle \mathbb{Q}, \leqslant \rangle$ (p. 4). Of these definitions the page uses the first, the logic of linear Kripke frames.

## Depends on

- [Superintuitionistic predicate logics](superintuitionistic-predicate-logics.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page numbers are those of arXiv:2505.00531v2: Section 1, p. 1 (the definitions of $\mathbf{QLC}$), and Section 2, pp. 2–4 (Kripke frames, augmented frames, models, $\mathbf{Q}L$ and $\mathbf{QLC}$).
