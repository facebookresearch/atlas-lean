# The superintuitionistic predicate logic QLC.cd

Let $\mathcal{L}$ be the language of [superintuitionistic predicate logics](superintuitionistic-predicate-logics.md), and let $\mathit{cd}$ be the formula

$$
\forall x\,(P(x) \vee p) \to (\forall x\,P(x) \vee p)
$$

of $\mathcal{L}$, for a unary predicate letter $P$, an individual variable $x$ and a proposition letter (nullary predicate letter) $p$. $\mathbf{QLC.cd}$ is $\mathbf{QLC} + \mathit{cd}$, the smallest superintuitionistic predicate logic that contains [$\mathbf{QLC}$](predicate-logic-qlc.md) and $\mathit{cd}$.

## Remarks

The source takes a unary predicate letter $P$ and a proposition letter (a nullary predicate letter) $p$, notes that $\boldsymbol{cd} = \forall x\,(P(x) \vee p) \to \forall x\,P(x) \vee p$ holds on an intuitionistic augmented frame $\mathfrak{F}_D$ exactly when $\mathfrak{F}_D$ satisfies (2.2), and, for a superintuitionistic predicate logic $L$, writes $L.\mathbf{cd}$ for $L + \boldsymbol{cd}$ (p. 4). Condition (2.2), the *locally constant domain condition*, asks that $uRw$ imply $D_u = D_w$ for all $u, w \in W$ (p. 2). It presents $\mathbf{QLC.cd}$, the logic of the linear frames whose domains are constant, as one of the extensions of $\mathbf{QLC}$ to which its result also applies (p. 2). The page writes the brackets of $\mathit{cd}$ that the printed formula leaves to the reading of its connectives.

## Depends on

- [Superintuitionistic predicate logics](superintuitionistic-predicate-logics.md)
- [The superintuitionistic predicate logic QLC of linear Kripke frames](predicate-logic-qlc.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page numbers are those of arXiv:2505.00531v2: Section 1, p. 2 (the description of $\mathbf{QLC.cd}$), and Section 2, pp. 2 and 4 (the constant domain condition, the formula $\boldsymbol{cd}$ and $L.\mathbf{cd}$).
