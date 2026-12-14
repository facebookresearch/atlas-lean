# The superintuitionistic predicate logic QLC.cd

Let $\mathcal{L}$ be the language of [superintuitionistic predicate logics](superintuitionistic-predicate-logics.md), and let $\mathit{cd}$ be the formula

$$
\forall x\,(P(x) \vee p) \to (\forall x\,P(x) \vee p)
$$

of $\mathcal{L}$, for a unary predicate letter $P$, an individual variable $x$ and a proposition letter (nullary predicate letter) $p$. $\mathbf{QLC.cd}$ is $\mathbf{QLC} + \mathit{cd}$, the smallest superintuitionistic predicate logic that contains [$\mathbf{QLC}$](predicate-logic-qlc.md) and $\mathit{cd}$.

## Remarks

The source defines: "Let $P$ be a unary predicate letter and $p$ a proposition letter (i.e., nullary predicate letter); the formula $\boldsymbol{cd} = \forall x\,(P(x) \vee p) \to \forall x\,P(x) \vee p$ is valid on an intuitionistic augmented frame $\mathfrak{F}_D$ if, and only if, $\mathfrak{F}_D$ satisfies (2.2). If $L$ is a superintuitionistic predicate logic, then $L.\mathbf{cd}$ denotes the logic $L + \boldsymbol{cd}$." (p. 4), where "We say that $\mathfrak{F}_D$ satisfies the *locally constant domain condition* if, for all $u, w \in W$, $uRw \Longrightarrow D_u = D_w$, (2.2)" (p. 2); and it describes the logic: "Then, we also show that the result remains true for some extensions of $\mathbf{QLC}$, in particular, for $\mathbf{QLC.cd}$, the logic of linear frames with constant domains." (p. 2). The page writes the brackets of $\mathit{cd}$ that the printed formula leaves to the reading of its connectives.

## Depends on

- [Superintuitionistic predicate logics](superintuitionistic-predicate-logics.md)
- [The superintuitionistic predicate logic QLC of linear Kripke frames](predicate-logic-qlc.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page numbers are those of arXiv:2505.00531v2: Section 1, p. 2 (the description of $\mathbf{QLC.cd}$), and Section 2, pp. 2 and 4 (the constant domain condition, the formula $\boldsymbol{cd}$ and $L.\mathbf{cd}$).
