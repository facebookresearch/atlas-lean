# Light traffic makes every equilibrium efficient for delays of a common degree

Consider a nonatomic routing network with finite sets of edges, commodities and available paths.
Each path serves one commodity and uses a finite set of edges. At nonnegative real load $x$, edge
$e$ has delay $a_e+b_ex^d$, with nonnegative real coefficients and the same real exponent $d>0$
for all edges. There is a positive demand threshold independent of the division of demand among
commodities. Below it, a feasible Wardrop flow (nonnegative path amounts meeting each demand,
with every used path minimizing delay for its commodity) minimizes total travel time among all
feasible flows. Total demand is the sum over commodities; total time is the sum of edge load
times edge delay. This cost comparison includes zero costs without taking a ratio.

## Sources

- R. Colini-Baldeschi, R. Cominetti, P. Mertikopoulos and M. Scarsini, [*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), arXiv:1703.00927v2, 10 April 2018, §3, (3.1) and Proposition 3.1, pp. 7–8, with proof in Appendix A: for positive coefficients and a common exponent, the low-demand price of anarchy is one. The uniform-in-demand-vector threshold and comparison without dividing by cost, allowing nonnegative coefficients and zero costs, are proved here.
