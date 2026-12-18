# Relativized pigeonhole principle formulas

The relativized pigeonhole formula with $k$ pigeons, $n$ resting places and $k-1$ holes claims that $k$ pigeons can be sent injectively to $n$ resting places and from the occupied ones injectively into $k-1$ holes.

Let $k$ and $n$ be natural numbers; the intended range is $2 \le k \le n$, and $k-1$ is read as $0$ when $k = 0$. The formula $\mathrm{RPHP}^k_{n,k-1}$ has variables $p_{u,v}$ ($u \in [k]$, $v \in [n]$) encoding a map $p : [k] \to [n]$, variables $q_{v,w}$ ($v \in [n]$, $w \in [k-1]$) encoding a map $q : [n] \to [k-1]$, and variables $r_v$ ($v \in [n]$) encoding a superset of the range of $p$. Its clauses are

$$
\begin{aligned}
& p_{u,1} \lor \dots \lor p_{u,n} && u \in [k], \\
& \overline{p}_{u,v} \lor \overline{p}_{u',v} && u \ne u' \in [k],\ v \in [n], \\
& \overline{p}_{u,v} \lor r_v && u \in [k],\ v \in [n], \\
& \overline{r}_v \lor q_{v,1} \lor \dots \lor q_{v,k-1} && v \in [n], \\
& \overline{r}_v \lor \overline{r}_{v'} \lor \overline{q}_{v,w} \lor \overline{q}_{v',w} && v \ne v' \in [n],\ w \in [k-1].
\end{aligned}
$$

The first two families say that $p$ maps $[k]$ injectively into $[n]$, the third records its range, and the last two force $q$ to be defined and injective on that range, which is impossible by the pigeonhole principle when $k \ge 1$ ([the wide formula is unsatisfiable](../relativized-pigeonhole-principle-formulas/wide-unsatisfiable.md)).

## Remarks

The source's claims beyond the statement above. "Next, we convert $\mathrm{RPHP}^{k,n}_{k-1}$ to a $3$-CNF formula. This is done in the standard way by using extension variables to break up the wide clauses in (3.1a) and (3.1d) and the $4$-clauses in (3.1e)." "The $3$-CNF formula consisting of the clauses in (3.2a)–(3.2j), which we will denote $\mathrm{ERPHP}^{k,n}_{k-1}$, is the formula for which we will prove […]. It is easy to verify that this formula has $O(kn^2)$ clauses over $O(n^2)$ variables." (Section 3.1. The source's $\mathrm{RPHP}^{k,n}_{k-1}$ is the formula above, and pages that cite this one write $F_{n,k}$ for $\mathrm{ERPHP}^{k,n}_{k-1}$; its [unsatisfiability](../relativized-pigeonhole-principle-formulas/narrow-unsatisfiable.md) for $k \ge 1$ and the bounds on its [variables](../relativized-pigeonhole-principle-formulas/narrow-card-vars-le.md) and [clauses](../relativized-pigeonhole-principle-formulas/narrow-length-le.md) have pages of their own.)

## Expansion

The formula is unsatisfiable because any assignment satisfying the first three families marks at least $k$ resting places with $r_v = 1$, and the last two families then give an injection of these $k$ places into $k - 1$ holes. Only $k$ out of $n$ resting places matter, which is what makes width $O(k)$ suffice while length must be $n^{\Omega(k)}$.

## Sources

- A. Atserias, M. Lauria, J. Nordström, "Narrow proofs may be maximally long", *ACM Transactions on Computational Logic* 17(3), 2016 (conference version CCC 2014), doi:10.1145/2898435, arXiv:1409.2731v1 (Section 3.1, the definition of the formula, clause families (3.1a)-(3.1e) of the wide encoding and the 3-CNF clauses (3.2a)-(3.2j)).
