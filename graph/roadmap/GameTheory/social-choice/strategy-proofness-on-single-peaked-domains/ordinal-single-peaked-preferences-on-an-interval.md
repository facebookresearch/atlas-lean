# Ordinal single-peaked preferences on an interval

Let $a, b$ be real numbers. A *single-peaked preference* on the closed interval $[a, b]$ is a weak order $\succsim$ on $[a, b]$ (a total preorder, $y \succsim x$ meaning that $y$ is at least as good as $x$, with strict part $\succ$) together with a point $p \in [a, b]$, its *peak*, such that preference strictly increases towards the peak on either side: if $x < y \le p$ then $y \succ x$, and if $p \le x < y$ then $x \succ y$. In particular $p$ is the unique most-preferred point; points on opposite sides of the peak may be ranked either way or tie.

## Remarks

The source's claims beyond the statement above. Schummer and Vohra work on the unit interval $A = [0, 1]$. There, a rule $f : \mathcal{R}^n \to A$ gives every profile $\succsim$ of preferences an outcome $f(\succsim)$, and, as before, it is strategy-proof when, for every agent, truthful reporting is a dominant strategy while the rule is used to pick a point. They define unanimity: if every agent's peak is the same ($p_i = p_j$ for all $i, j$), the rule has to select that common peak. They also define Pareto-optimality: for no $\succsim \in \mathcal{R}^n$ does a point $x \in [0, 1]$ exist that every agent $i \in N$ strictly prefers to $f(\succsim)$, that is, with $x \succ_i f(\succsim)$ for all $i$ (Section 10.2, p. 245).

## Sources

- James Schummer and Rakesh V. Vohra, "Mechanism Design without Money", in *Algorithmic Game Theory*, N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Cambridge University Press, 2007, Chapter 10, Section 10.2, p. 245 and footnote 4, where $\succsim_i$ is single-peaked when some point $p_i \in A$, its peak, satisfies $(\lambda x + (1 - \lambda) p_i) \succ_i x$ whenever $x \in A \setminus \{p_i\}$ and $\lambda \in [0, 1)$, stated there on the unit interval $A = [0, 1]$, where preferences are weak orders; the points $\lambda x + (1 - \lambda) p_i$ with $\lambda \in [0, 1)$ are those strictly between $x$ and $p_i$ and $p_i$ itself.
