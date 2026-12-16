# The two-variable fragment $\mathbf{QInt}(2)$

Fix two distinct individual variables $x$ and $y$. A *two-variable formula* is a formula of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) that does not contain $\top$ and whose individual variables, free or bound, are among $x$ and $y$: it is built from $\bot$ and the atomic formulas $P(z_1, \dots, z_n)$, for an $n$-ary predicate letter $P$ ($n \geq 0$) and $z_1, \dots, z_n \in \{x, y\}$, by $\wedge$, $\vee$, $\to$, $\forall x$, $\forall y$, $\exists x$ and $\exists y$, and a quantifier may bind a variable again within the scope of a quantifier on the same variable. The *two-variable fragment* $\mathbf{QInt}(2)$ of $\mathbf{QInt}$ consists of the two-variable formulas that belong to $\mathbf{QInt}$.

The page assumes that the two variables $x$ and $y$ are fixed.

## Remarks

The source's alphabet for $\mathbf{QInt}$ has $\bot$ among its connectives but no $\top$, and no function symbols, constants or equality (Section 2, p. 2). In its Kripke models each world $w$ gets a domain $\delta(w)$ inside one fixed set $\Delta$, and the structure $I(w)$ at $w$ interprets the predicate symbols on all of $\Delta$ (pp. 2–3); footnote 1 (p. 2) refers to [19, 6, 28] for other definitions equivalent to this one. The page reads the source's $\mathbf{QInt}$, the formulas true in all such models (p. 3), as the linked page's on formulas without $\top$, and the source's requirement that a formula of $\mathbf{QInt(2)}$ have at most two individual variables, free or bound (p. 3), as having all its individual variables among $x$ and $y$. The page adds the assumption that the two variables are fixed.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, pp. 2–3 (the alphabet, first-order intuitionistic Kripke models, $\mathbf{QInt}$ and $\mathbf{QInt(2)}$).
