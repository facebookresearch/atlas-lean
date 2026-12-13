# The two-variable fragment $\mathbf{QInt}(2)$

Fix two distinct individual variables $x$ and $y$. A *two-variable formula* is a formula of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) that does not contain $\top$ and whose individual variables, free or bound, are among $x$ and $y$: it is built from $\bot$ and the atomic formulas $P(z_1, \dots, z_n)$, for an $n$-ary predicate letter $P$ ($n \geq 0$) and $z_1, \dots, z_n \in \{x, y\}$, by $\wedge$, $\vee$, $\to$, $\forall x$, $\forall y$, $\exists x$ and $\exists y$, and a quantifier may bind a variable again within the scope of a quantifier on the same variable. The *two-variable fragment* $\mathbf{QInt}(2)$ of $\mathbf{QInt}$ is the set of two-variable formulas that belong to $\mathbf{QInt}$.

The page assumes that the two variables $x$ and $y$ are fixed.

## Remarks

The source defines: "The alphabet of first-order intuitionistic logic $\mathbf{QInt}$ (without function symbols, constants and equality) consists of predicate symbols $P, Q, \dots$ of arbitrary finite arity, countably many individual variables $x, y, \dots$, propositional connectives $\wedge$, $\vee$, $\to$ and $\bot$ ('falsehood'), and quantifiers $\forall$ and $\exists$. Formulas are defined in the usual way." (p. 2), and "First-order intuitionistic logic $\mathbf{QInt}$ is the set of all formulas that are true in all first-order intuitionistic Kripke models. We denote by $\mathbf{QInt(2)}$ the two-variable fragment of $\mathbf{QInt}$, that is, the collection of those formulas from $\mathbf{QInt}$ that contain only two (bound or free) individual variables." (p. 3). In its Kripke models "$\delta$ is a function associating with every $w \in W$ a set $\delta(w) \subseteq \Delta$, called the *domain* of $w$" and "$I$ is a function associating with every $w \in W$ a classical first-order structure $I(w) = (\Delta, P^w, Q^w, \dots)$" (pp. 2–3), and of this definition it notes "For other equivalent definitions see, e.g., [19, 6, 28]." (footnote 1, p. 2). The page reads the source's $\mathbf{QInt}$ as the linked page's on formulas without $\top$, and "contain only two (bound or free) individual variables" as having all individual variables among $x$ and $y$. The page adds the assumption that the two variables are fixed.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, pp. 2–3 (the alphabet, first-order intuitionistic Kripke models, $\mathbf{QInt}$ and $\mathbf{QInt(2)}$).
