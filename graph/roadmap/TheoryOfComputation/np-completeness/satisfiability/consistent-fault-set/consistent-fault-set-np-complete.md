# CONSISTENT FAULT SET is NP-complete

The decision problem CONSISTENT FAULT SET belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSISTENT FAULT SET belongs to NP](consistent-fault-set-mem-np.md), and [VERTEX COVER reduces to CONSISTENT FAULT SET](vertex-cover-dec-poly-many-one-red-consi.md), a reduction in the direction from VERTEX COVER to this problem: with the two tests $(u, v)$ and $(v, u)$ of outcome $1$ for every edge $uv$, the consistent fault sets are exactly the vertex covers. Since VERTEX COVER is NP-complete (Karp, 1972) and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness. Fujiwara and Kinoshita (1978, Problem 1 and Theorem 1) show, through the minimum fault set problem and recording the result of Maheshwari and Hakimi (1976), that the problem is solvable in polynomial time only if $\mathrm{P} = \mathrm{NP}$.

## Depends on

- [CONSISTENT FAULT SET as a decision problem](consistent-fault-set-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSISTENT FAULT SET belongs to NP](consistent-fault-set-mem-np.md)
- [VERTEX COVER reduces to CONSISTENT FAULT SET](vertex-cover-dec-poly-many-one-red-consi.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Fujiwara and K. Kinoshita, "On the computational complexity of system diagnosis", IEEE Transactions on Computers C-27 (1978), 881-885, doi:10.1109/TC.1978.1674966, Problem 1 (P1) and Theorem 1, recording the result of S. N. Maheshwari and S. L. Hakimi, "On models for diagnosable systems and probabilistic fault diagnosis", IEEE Transactions on Computers C-25 (1976), 228-236, doi:10.1109/TC.1976.5009249.
- R. M. Karp, "Reducibility among combinatorial problems", in R. E. Miller and J. W. Thatcher (eds.), *Complexity of Computer Computations*, Plenum Press, 1972, 85–103, Main Theorem (NODE COVER).
