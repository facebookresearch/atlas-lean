# Relativized pigeonhole principle formulas

The relativized pigeonhole formula with $k$ pigeons, $n$ resting places and $k-1$ holes claims that $k$ pigeons can be sent injectively to $n$ resting places and from the occupied ones injectively into $k-1$ holes.

Let $k$ and $n$ be natural numbers; the intended range is $2 \le k \le n$, and $k-1$ is read as $0$ when $k = 0$. The formula $\mathrm{RPHP}^k_{n,k-1}$ has variables $p_{u,v}$ for pigeon $u\in[k]$ choosing resting place $v\in[n]$, marks $r_v$ for the resting places, and variables $q_{v,w}$ for place $v\in[n]$ choosing hole $w\in[k-1]$. The hole requirements apply only to marked places. Its clauses are

$$
\begin{aligned}
& p_{u,1} \lor \dots \lor p_{u,n} && u \in [k], \\
& \overline{p}_{u,v} \lor \overline{p}_{u',v} && u \ne u' \in [k],\ v \in [n], \\
& \overline{p}_{u,v} \lor r_v && u \in [k],\ v \in [n], \\
& \overline{r}_v \lor q_{v,1} \lor \dots \lor q_{v,k-1} && v \in [n], \\
& \overline{r}_v \lor \overline{r}_{v'} \lor \overline{q}_{v,w} \lor \overline{q}_{v',w} && v \ne v' \in [n],\ w \in [k-1].
\end{aligned}
$$

The first two families require each pigeon to choose a nonempty set of resting places, with different pigeons' sets disjoint. The third family marks every chosen place but allows additional marks. The last two require nonempty, pairwise disjoint sets of holes for the marked places. Selecting one entry per required row gives injections from the pigeons into the marked places and from those places into the holes, which is impossible for $k\ge1$ ([the wide formula is unsatisfiable](../relativized-pigeonhole-principle-formulas/wide-unsatisfiable.md)).

## Remarks

The $3$-CNF version uses auxiliary variables to split long clauses. In the intended range it has $O(n^2)$ variables and $O(kn^2)$ clauses. (Section 3.1. The source's $\mathrm{RPHP}^{k,n}_{k-1}$ is the formula above, and pages that cite this one write $F_{n,k}$ for $\mathrm{ERPHP}^{k,n}_{k-1}$; its [unsatisfiability](../relativized-pigeonhole-principle-formulas/narrow-unsatisfiable.md) for $k \ge 1$ and the bounds on its [variables](../relativized-pigeonhole-principle-formulas/narrow-card-vars-le.md) and [clauses](../relativized-pigeonhole-principle-formulas/narrow-length-le.md) have pages of their own.)

## Expansion

For $k\ge1$, the first three families require at least $k$ marks, so the injection into $k-1$ holes required by the last two cannot exist. For $k=0$, setting every mark to false satisfies the formula.

## Depends on

- [CNF formula](../../../../propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)

## Proof depends on

None.

## Sources

- A. Atserias, M. Lauria, J. Nordström, "Narrow proofs may be maximally long", *ACM Transactions on Computational Logic* 17(3), 2016 (conference version CCC 2014), doi:10.1145/2898435, arXiv:1409.2731v1 (Section 3.1, the definition of the formula, clause families (3.1a)-(3.1e) of the wide encoding and the 3-CNF clauses (3.2a)-(3.2j)).
