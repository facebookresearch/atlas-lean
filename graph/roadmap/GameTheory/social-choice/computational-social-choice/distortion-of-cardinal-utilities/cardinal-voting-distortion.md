# Distortion of a voting rule

Let $N$ be a finite set of $n$ voters and $C$ a finite set of $m$ candidates. Either set may be empty. A voting rule $F$ assigns a winner set $F(P) \subseteq C$ to each profile $P$ of strict rankings of $C$ by the voters. For example, a [positional scoring rule](positional-scoring-rule.md) returns all candidates tied for the highest score. A rule that selects a single candidate $f(P)$ is represented by $F(P)=\{f(P)\}$.

Consider all [cardinal profiles](cardinal-profile.md) $u$ for which there is an integer $K \ge 1$ with $\sum_{j \in C} u^i_j = K$ for every voter $i$, and all ranking profiles $P$ [derived from $u$](derived-ranking-profile.md). Writing $u_j$ for the [total utility](total-utility.md) of $j$, the *distortion* of the rule is

$$
\Delta^n_m(F) = \sup_{u,P} \frac{\sup_{j \in C} u_j}{\inf_{c \in F(P)} u_c}.
$$

For a nonempty winner set, ties are broken by electing a candidate of least total utility among the winners. For a single winner the denominator is $u_{f(P)}$. All operations take place in $[0,\infty]$: a positive number divided by zero is $\infty$, and $0/0=0$. An empty supremum is zero and an empty infimum is $\infty$, so an empty winner set contributes zero.

## Sources

Source: The definition for single-winner rules, with ties broken in favour of a candidate of least total utility, is from [A. D. Procaccia and J. S. Rosenschein, *The Distortion of Cardinal Preferences in Voting*, CIA 2006 (Definition 2)][procaccia2006distortion] (not read; unverified). The winner-set formulation for arbitrary finite voter and candidate sets, including the empty-set conventions and $0/0=0$, is introduced here.

[procaccia2006distortion]: https://doi.org/10.1007/11839354_23
