# Ordinal single-peaked preferences on an interval

Let $a, b$ be real numbers. A *single-peaked preference* on the closed interval $[a, b]$ is a weak order $\succsim$ on $[a, b]$ (a total preorder, $y \succsim x$ meaning that $y$ is at least as good as $x$, with strict part $\succ$) together with a point $p \in [a, b]$, its *peak*, such that preference strictly increases towards the peak on either side: if $x < y \le p$ then $y \succ x$, and if $p \le x < y$ then $x \succ y$. In particular $p$ is the unique most-preferred point; points on opposite sides of the peak may be ranked either way or tie.

## Remarks

The source's claims beyond the statement above. Schummer and Vohra define, on the unit interval $A = [0, 1]$: "A rule $f : \mathcal{R}^n \to A$ assigns an outcome $f(\succsim)$ to any preference profile $\succsim$. As before, a rule is strategy-proof if it is a dominant strategy for each agent to report his preferences truthfully when the rule is being used to choose a point."; "unanimity, which requires that whenever all agents' preferences have the same peak ($p_i = p_j$ for all $i, j$), the rule must choose that location as the outcome"; and "Pareto-optimality: for all $\succsim \in \mathcal{R}^n$, there exists no point $x \in [0, 1]$ such that $x \succ_i f(\succsim)$ for all $i \in N$" (Section 10.2, p. 245).

## Sources

- James Schummer and Rakesh V. Vohra, "Mechanism Design without Money", in *Algorithmic Game Theory*, N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Cambridge University Press, 2007, Chapter 10, Section 10.2, p. 245 and footnote 4: "The preference relation $\succsim_i$ is single-peaked if there exists a point $p_i \in A$ (the peak of $\succsim_i$) such that for all $x \in A \setminus \{p_i\}$ and all $\lambda \in [0, 1)$, $(\lambda x + (1 - \lambda) p_i) \succ_i x$", stated there on the unit interval $A = [0, 1]$, where preferences are weak orders; the points $\lambda x + (1 - \lambda) p_i$ with $\lambda \in [0, 1)$ are those strictly between $x$ and $p_i$ and $p_i$ itself.
