# Perfect-complete three-query PCP games for $\mathrm{NEXP}$

There is a constant $0<s<1$ such that for every language $L\in\mathrm{NEXP}$ and input $x$ of length $n$, a polynomial-time verifier succinctly specifies a nonadaptive three-query PCP game

$$
G_x=(Q_x,\{0,1\},R_x,\pi_x)
$$

with $Q_x\le 2^{\mathrm{poly}(n)}$. A question in $[Q_x]$ has a $\mathrm{poly}(n)$-bit representation; the verifier samples a triple from $\pi_x$ and evaluates $R_x$ in polynomial time. Moreover,

- if $x\in L$, then $w(G_x)=1$;
- if $x\notin L$, then $w(G_x)\le s$.

For each question triple, $R_x$ accepts at most three of the eight possible binary answer triples.

## Expansion

Use the positive succinct 1-in-3-SAT instances supplied by the succinct-hardness prerequisite. Khanna–Sudan–Trevisan–Williamson apply constraints to ordered tuples of variables in Section 2, and their perfect-implementation reduction for the positive exact-one predicate preserves a constant gap at one by Section 3.2, Section 5.3, Corollary 5.13 and Theorem 5.14. Keep the questions as variables, use the fixed symmetric exact-one predicate on their three answer bits, and record polynomial-time sampling and predicate evaluation and three distinct variables per sampled clause.

## Depends on

- [Nonadaptive three-query PCP game and its value](nonadaptive-three-query-pcp-game.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [POSITIVE ONE-IN-THREE 3SAT as a decision problem](../../../np-completeness/satisfiability/satisfiability-variants/positive-one-in-three-sat-dec.md)

## Proof depends on

- [Succinct gap 1-in-3-SAT is $\mathrm{NEXP}$-hard](succinct-gap-one-in-three-3sat-is-nexp-hard.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 9(i) and its proof, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
- S. Khanna, M. Sudan, L. Trevisan, and D. P. Williamson, “The approximability of constraint satisfaction problems”, *SIAM Journal on Computing* 30(6):1863–1920, 2001, Section 2, Definitions 3.1–3.2, Section 3.2, Section 5.3, Corollary 5.13 and Theorem 5.14, [https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf](https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf).
