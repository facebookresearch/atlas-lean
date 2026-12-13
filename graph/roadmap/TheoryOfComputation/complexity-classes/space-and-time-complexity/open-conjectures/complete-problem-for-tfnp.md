# A complete problem for TFNP

Does the class of total NP search problems have a complete problem? The question asks whether some search problem in TFNP is one to which every problem in TFNP reduces by polynomial-time search reductions.

A search problem is a relation $R \subseteq \{0,1\}^* \times \{0,1\}^*$ that is polynomially balanced (there is a polynomial $p$ with $|y| \le p(|x|)$ whenever $(x, y) \in R$) and decidable in deterministic polynomial time; given $x$, the task is to find some $y$ with $(x, y) \in R$. Such an $R$ is in $\mathsf{TFNP}$ when it is total: every $x$ has some $y$ with $(x, y) \in R$. For total $R$ and $S$, a reduction from $R$ to $S$ is a pair of polynomial-time functions $f, g$ such that $(f(x), y) \in S$ implies $(x, g(x, y)) \in R$ for all $x, y$.

**Question.** Is there $S \in \mathsf{TFNP}$ such that every $R \in \mathsf{TFNP}$ reduces to $S$?

Totality is a semantic condition, not a syntactic one, so there is no evident enumeration of $\mathsf{TFNP}$ problems by their verifiers. Its syntactic subclasses, among them $\mathsf{PLS}$, $\mathsf{PPAD}$, $\mathsf{PPA}$ and $\mathsf{PPP}$, do have complete problems.

## Depends on

- [The class TFNP](../../total-search-problems/tfnp.md)
- [The class FNP](../../total-search-problems/fnp.md)
- [Search reductions](../../total-search-problems/search-red.md)

## Proof depends on

None.

## What would settle it

- Exhibiting a total search problem together with polynomial-time reductions from every $\mathsf{TFNP}$ problem to it would settle the question positively.
- A proof that no complete problem exists would imply $\mathsf{P} \ne \mathsf{NP}$: if $\mathsf{P} = \mathsf{NP}$, every $\mathsf{TFNP}$ problem is solvable in polynomial time (see [FP = FNP if and only if P = NP](../../total-search-problems/fp-eq-fnp-iff-p-eq-np.md)), so every $\mathsf{TFNP}$ problem is complete.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Megiddo and Papadimitriou show that a $\mathsf{TFNP}$ problem is not $\mathsf{FNP}$-hard unless $\mathsf{NP} = \mathsf{coNP}$ (see [Total search problems are not FNP-hard unless NP = coNP](../../total-search-problems/total-search-problems-are-not-fnp-hard-unless.md)). Johnson, Papadimitriou and Yannakakis (for $\mathsf{PLS}$) and Papadimitriou (for $\mathsf{PPAD}$, $\mathsf{PPA}$ and $\mathsf{PPP}$) define syntactic subclasses with complete problems, and Beame, Cook, Edmonds, Impagliazzo and Pitassi separate several of them relative to oracles. Goldberg and Papadimitriou propose classes of search problems whose totality is provable in a fixed system as a route to a unified theory, and Pudlák discusses the conjecture that $\mathsf{TFNP}$ has no complete problem alongside related finite incompleteness conjectures.

## Sources

- N. Megiddo and C. H. Papadimitriou, "On total functions, existence theorems and computational complexity", *Theoretical Computer Science* 81(2) (1991), 317–324, https://doi.org/10.1016/0304-3975(91)90200-L.
- D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, "How easy is local search?", *Journal of Computer and System Sciences* 37(1) (1988), 79–100, https://doi.org/10.1016/0022-0000(88)90046-3.
- C. H. Papadimitriou, "On the complexity of the parity argument and other inefficient proofs of existence", *Journal of Computer and System Sciences* 48(3) (1994), 498–532, https://doi.org/10.1016/S0022-0000(05)80063-7.
- P. Beame, S. Cook, J. Edmonds, R. Impagliazzo and T. Pitassi, "The relative complexity of NP search problems", *Journal of Computer and System Sciences* 57(1) (1998), 3–19, https://doi.org/10.1006/jcss.1998.1575.
- P. W. Goldberg and C. H. Papadimitriou, "Towards a unified complexity theory of total functions", *Journal of Computer and System Sciences* 94 (2018), 167–192, https://doi.org/10.1016/j.jcss.2017.12.003.
- P. Pudlák, "Incompleteness in the finite domain", *Bulletin of Symbolic Logic* 23(4) (2017), 405–441, https://doi.org/10.1017/bsl.2017.32.
