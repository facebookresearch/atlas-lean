# First-step recursion outside a set

For a matrix `P : Matrix X X ℝ`, a set $A$ of
states and `t : ℕ`, $\mathrm{hittingSurvival}\,P\,A\,t\,x$ is $0$ for $x \in A$, and for
$x \notin A$ it is $\mathrm{hittingSurvival}\,P\,A\,0\,x = 1$ and
$\mathrm{hittingSurvival}\,P\,A\,(t+1)\,x = \sum_y P(x, y)\,\mathrm{hittingSurvival}\,P\,A\,t\,y$.

## Sources

- introduced here, for the first hitting time of the additive drift theorem of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4), which is stated there for a stochastic process on a bounded set of nonnegative reals and its first hitting time of $0$.
