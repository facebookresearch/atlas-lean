# Tail sum of the recursion outside a set

For a matrix `P : Matrix X X ℝ`, a set $A$ of
states and a state $x$,
$\mathrm{expectedHittingTime}\,P\,A\,x = \sum_{t \ge 0} \mathrm{hittingSurvival}\,P\,A\,t\,x$, a
sum in $[0, \infty]$ with each term replaced by its positive part.

## Sources

- introduced here, for the expected first hitting time $E(T_0 \mid X_0)$ of the additive drift theorem of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4), which is stated there for a stochastic process on a bounded set of nonnegative reals and its first hitting time of $0$.
