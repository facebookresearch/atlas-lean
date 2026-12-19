# Guarded fragment with local percentage quantifiers

$\mathrm{GF}_{\mathrm{loc}\%}$ extends the guarded fragment by local percentage quantifiers $\exists^{=q\%}_R y\, \varphi(x, y)$, whose subscript $R$ acts as a guard, and $\mathrm{GF}^k_{\mathrm{loc}\%}$ is its $k$-variable fragment.

Over a relational signature with equality, whose relation symbols may have any arity, $\mathrm{GF}_{\mathrm{loc}\%}$ is the least set of formulas that contains the atomic formulas, is closed under the Boolean connectives and under the guarded quantifications $\forall \bar y\, (G \to \psi)$ and $\exists \bar y\, (G \wedge \psi)$ of the [guarded fragment](../../guarded-and-fluted-fragments/guarded-fragment.md) $\mathrm{GF}$, applied to formulas $\psi$ of $\mathrm{GF}_{\mathrm{loc}\%}$, and contains $\exists^{=q\%}_R y\, \varphi(x, y)$ whenever $R$ is a binary relation symbol, $q$ a rational number with $0 \le q \le 100$, $x$ and $y$ are distinct variables and $\varphi(x, y)$ is a formula of $\mathrm{GF}$ whose free variables are among $x$ and $y$. The new quantifier is interpreted as on [Local percentage quantifiers](local-percentage-quantifiers.md), by the same clause in structures whose signature has symbols of arity greater than $2$. For $k \ge 1$, $\mathrm{GF}^k_{\mathrm{loc}\%}$ consists of the formulas of $\mathrm{GF}_{\mathrm{loc}\%}$ that admit such a construction with one pool of at most $k$ variables, free or bound, as $\mathrm{GF}^k$ is defined from $\mathrm{GF}$. A sentence is *finitely satisfiable* if it has a model with a finite nonempty universe, and the *finite satisfiability problem* for $\mathrm{GF}_{\mathrm{loc}\%}$, or for $\mathrm{GF}^k_{\mathrm{loc}\%}$, is the problem of deciding, given a sentence of it, whether it is finitely satisfiable.

The page assumes that universes are nonempty, allows relation symbols of every arity, and takes the guarded fragment, equality guards included, from the page linked above.

## Remarks

The definition follows Section 2.3 of the source (p. 36:4). There GF is the least set of first-order formulas that contains the atoms $R(\bar x)$ and the equalities of variables and is closed under the Boolean connectives and under the quantifications $\forall \bar y\, \gamma(\bar x, \bar y) \to \psi(\bar x, \bar y)$ and $\exists \bar y\, \gamma(\bar x, \bar y) \wedge \psi(\bar x, \bar y)$ guarded by a relational atom $\gamma$ that contains the free variables of $\psi$; $\mathrm{GF}_{loc\%}$ adds $\exists^{=q\%}_R y\, \varphi(x, y)$ for every GF formula $\varphi(x, y)$ whose free variables are $x$ and $y$; and $\mathrm{GF}^k_{gl\%}$, $\mathrm{GF}^k_{loc\%}$ and $\mathrm{GF}^k_{pres}$ denote the $k$-variable fragments. By the source's convention, $\varphi(\bar x)$ means that the free variables of $\varphi$ are among $\bar x$ (p. 36:3), and its formula $\varphi_{func}$ uses the equality $x = x$ as a guard (p. 36:9). The source's structures have finite universes and purely relational signatures, without constants or function symbols, of arity at most $2$, equality included (pp. 36:2–36:3). The page adds that universes are nonempty, as the guarded fragment page does, and allows relation symbols of every arity, as the source's definition of GF, which admits every atom $R(\bar x)$, and its $k$-variable fragments do and as its Theorem 9 needs (see issue #52553), while the local quantifiers stay binary: the source notes that local percentage quantifiers for relations of arity greater than two could be defined but are never used (p. 36:3, footnote 1). The source's satisfiability problem takes formulas as input (p. 36:3); the page takes sentences, as the guarded fragment page does.

The source's claims beyond the statement above. The relation $R$ in the subscript of a local quantifier acts as a guard (p. 36:4, footnote 2).

## Depends on

- [Guarded fragment of first-order logic](../../guarded-and-fluted-fragments/guarded-fragment.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 2, pp. 36:2–36:3, Section 2.1, p. 36:3, Section 2.3, p. 36:4, and Section 3.2, p. 36:9.
