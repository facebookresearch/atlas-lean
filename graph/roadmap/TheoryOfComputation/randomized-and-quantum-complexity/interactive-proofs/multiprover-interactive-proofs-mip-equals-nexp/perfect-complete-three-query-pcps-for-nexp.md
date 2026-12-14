# Perfect-complete three-query PCP games for $\mathrm{NEXP}$

There is a constant $0<s<1$ such that for every language $L\in\mathrm{NEXP}$ and input $x$ of length $n$, a polynomial-time verifier succinctly specifies a nonadaptive three-query PCP game

$$
G_x=(Q_x,\{0,1\},R_x,\pi_x)
$$

with $Q_x\le 2^{\mathrm{poly}(n)}$. A question in $[Q_x]$ has a $\mathrm{poly}(n)$-bit representation; the verifier samples a triple from $\pi_x$ and evaluates $R_x$ in polynomial time. Moreover,

- if $x\in L$, then $w(G_x)=1$;
- if $x\notin L$, then $w(G_x)\le s$.

For each question triple, $R_x$ accepts at most three of the eight possible binary answer triples, so the system has free-bit complexity $\log_2 3$.

## Expansion

Turn the succinct 1-IN-3 instances into nonadaptive three-query PCP games in Ito–Kobayashi–Matsumoto's model. Record polynomial-time sampling and predicate evaluation, ensure that each sampled clause has three distinct variables, and make the monotone 1-IN-3 predicate fixed by the query triple.

## Depends on

- [Nonadaptive three-query PCP game and its value](nonadaptive-three-query-pcp-game.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Succinct gap 1-IN-3 3SAT is $\mathrm{NEXP}$-hard](succinct-gap-one-in-three-3sat-is-nexp-hard.md)
- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 9(i) and its proof, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
