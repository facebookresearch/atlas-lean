# Exact cycle–clique Ramsey formula outside (3,3)

Let $R(C_m,K_n)$ be the infimum of the natural numbers $N$ such that every simple graph on $N$ labelled vertices either contains a non-induced $C_m$ or has a non-induced $K_n$ in its complement. This is the statement that for all integers $m\ge n\ge3$ with $(m,n)\ne(3,3)$,

$$
R(C_m,K_n)=(m-1)(n-1)+1.
$$

The statement also includes the classical value $R(C_3,K_3)=6$.

Erdős, Faudree, Rousseau and Schelp conjectured, as stated in Conjecture 1 of D. West's REGS problem page "Cycle-complete Ramsey numbers" (REGS 2011), that "$R(C_m,K_n)=(m-1)(n-1)+1$ when $m\ge n\ge3$, where $C_m$ is the $m$-vertex cycle, except for the case $(m,n)=(3,3)$." A proof has been claimed in an unrefereed OpenAI preprint (2026). This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- [Two-graph Ramsey number](graph-pair-ramsey.md)
- Cycle and clique containment by injective adjacency-preserving maps.

## Sources

- [Formal statement: `OAI.CycleClique.thm_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CycleCliqueRamsey.lean#L23-L28)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/189.md)
- D. West, *Cycle-complete Ramsey numbers*, REGS problem page (presented by D. Cranston, REGS 2011), Conjecture 1, attributed there to P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, "On cycle-complete graph Ramsey numbers", *J. Graph Theory* 2 (1978), no. 1, 53–64, [page](https://dwest.web.illinois.edu/regs/cyccliq.html).
- OpenAI (2026), unrefereed preprint, [paper](https://github.com/openai/math/blob/main/preprints/Cycle-clique-Ramsey-numbers-September-25-2026/Cycle-clique-Ramsey-numbers-September-25-2026.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
