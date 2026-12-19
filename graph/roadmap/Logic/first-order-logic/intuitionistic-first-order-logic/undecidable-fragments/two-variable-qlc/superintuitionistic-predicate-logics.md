# Superintuitionistic predicate logics

Let $\mathcal{L}$ be the set of formulas of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) that do not contain $\top$: the formulas built from $\bot$ and the atomic formulas $P(x_1, \dots, x_n)$, where $P$ is one of countably many $n$-ary predicate letters for each $n \geq 0$ and $x_1, \dots, x_n$ are among countably many individual variables, by $\wedge$, $\vee$, $\to$, $\forall$ and $\exists$. A *superintuitionistic predicate logic* is a set $L \subseteq \mathcal{L}$ that contains every formula of $\mathcal{L}$ in $\mathbf{QInt}$ and is closed under modus ponens, substitution and generalization. For a superintuitionistic predicate logic $L$ and a set $\Gamma \subseteq \mathcal{L}$, $L + \Gamma$ is the smallest superintuitionistic predicate logic that contains $L \cup \Gamma$, and $L + \varphi$ is $L + \{\varphi\}$.

## Remarks

The source builds its intuitionistic predicate language $\mathcal{L}$ from a countable set of individual variables, a countable set of predicate letters for each arity, the constant $\bot$, the connectives $\wedge$, $\vee$ and $\to$ (all binary), and the quantifiers $\forall$ and $\exists$ (p. 2). It takes $\mathbf{QInt}$ to be the set of $\mathcal{L}$-formulas valid on all intuitionistic Kripke frames, which a Hilbert-style calculus with finitely many axioms also defines [8, 40]. A set of $\mathcal{L}$-formulas is a *superintuitionistic predicate logic* there when it contains $\mathbf{QInt}$ and is closed under Generalization, Substitution and Modus Ponens. For such a logic $L$ and a set $\Gamma$ of $\mathcal{L}$-formulas, $L + \Gamma$ is the least superintuitionistic logic that includes $L \cup \Gamma$, and $L + \{\varphi\}$ is shortened to $L + \varphi$ (p. 3).

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page numbers are those of arXiv:2505.00531v2: Section 2, pp. 2–3 (the language $\mathcal{L}$, $\mathbf{QInt}$ and superintuitionistic predicate logics).
