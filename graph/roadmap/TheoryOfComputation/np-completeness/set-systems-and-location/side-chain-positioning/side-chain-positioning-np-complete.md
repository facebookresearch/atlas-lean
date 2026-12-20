# SIDE-CHAIN POSITIONING (PROTEIN DESIGN) is NP-complete

The SIDE-CHAIN POSITIONING (PROTEIN DESIGN) decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: positions $1, \dots, p$, each with a finite **nonempty** set $R_i$ of rotamers (the sets pairwise disjoint, every rotamer belonging to exactly one position); an integer self energy $E(r)$ for every rotamer $r$; an integer pairwise energy $E(r, s)$ for every ordered pair of rotamers; an integer $K$. Question: is there a choice of one rotamer $r_i \in R_i$ at each position $i$ whose total energy $\sum_i E(r_i) + \sum_i \sum_{j < i} E(r_i, r_j)$ is at most $K$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIDE-CHAIN POSITIONING (PROTEIN DESIGN) belongs to NP](side-chain-positioning-mem-np.md), and [SAT reduces to SIDE-CHAIN POSITIONING (PROTEIN DESIGN)](sat-dec-poly-many-one-red-side-chain-pos.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SIDE-CHAIN POSITIONING (PROTEIN DESIGN) decision problem](side-chain-positioning-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIDE-CHAIN POSITIONING (PROTEIN DESIGN) belongs to NP](side-chain-positioning-mem-np.md)
- [SAT reduces to SIDE-CHAIN POSITIONING (PROTEIN DESIGN)](sat-dec-poly-many-one-red-side-chain-pos.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. A. Pierce and E. Winfree, "Protein design is NP-hard", Protein Engineering 15 (2002), 779-782, doi:10.1093/protein/15.10.779.
- B. Chazelle, C. Kingsford and M. Singh, "A semidefinite programming approach to side chain positioning with new rounding strategies", INFORMS Journal on Computing 16 (2004), 380-392, doi:10.1287/ijoc.1040.0096.
