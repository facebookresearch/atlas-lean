# 1-UIP conflict analysis yields an asserting, RUP, trivial-resolution clause

Iteratively resolving the conflict clause with the antecedent of its latest-assigned literal at decision level $k \ge 1$ terminates at the unique 1-UIP clause, which is asserting at level $k$, RUP with respect to $F$, and derivable by a linear-length trivial resolution derivation.

Let $M \parallel F$ be a normal CDCL conflict state at decision level $k \ge 1$ with falsified conflict clause $C^{(0)} = C_{\mathrm{conf}} \in F$. Define the *1-UIP conflict-resolution loop*: while $C^{(j)}$ contains at least two literals of decision level $k$, let $\ell$ be the literal whose complement $\bar{\ell} \in M$ was assigned latest on the trail $M$, and set $C^{(j+1)} := \mathrm{Res}(C^{(j)}, \mathrm{ante}(\bar{\ell}))$, where $\mathrm{ante}(\bar{\ell}) \in F$ is the antecedent clause that propagated $\bar{\ell}$.

**Theorem (Zhang–Madigan–Moskewicz–Malik; Beame–Kautz–Sabharwal; Pipatsrisawat–Darwiche).**

1. *Well-definedness and termination:* At every step with at least two level-$k$ literals in $C^{(j)}$, the latest-assigned literal $\bar{\ell}$ cannot be the decision literal $d_k$ (which is assigned first at level $k$), so $\mathrm{ante}(\bar{\ell})$ exists and contains only literals assigned strictly earlier than $\bar{\ell}$. Thus the maximum trail index of level-$k$ literals strictly decreases and the loop terminates in at most $|M_k|$ steps (where $M_k$ is the level-$k$ trail segment).
2. *1-UIP and asserting property:* Upon termination at $C^*$, $C^*$ contains exactly one literal $\overline{u^*}$ of decision level $k$, where $u^*$ is the unique First UIP, and every other literal of $C^*$ is falsified at some decision level strictly below $k$. Thus $C^*$ is an *asserting clause* enabling non-chronological backjumping to the second-highest decision level in $C^*$ (or level $0$ if $C^*$ is unit).
3. *Trivial resolution and RUP property:* The sequence $(C^{(0)}, C^{(1)}, \dots, C^*)$ is a trivial resolution derivation from $F$ of length at most $|M_k|$, and $C^*$ is a Reverse Unit Propagation (RUP) clause with respect to $F$.

**Proof sketch.** Every intermediate clause $C^{(j)}$ remains falsified by $M$ (resolution on $\bar{\ell}$ replaces $\ell$ by $C_{\mathrm{ante}} \setminus \{\bar{\ell}\}$, all falsified strictly earlier in $M$). Because the pivot variable is strictly decreasing in trail order, no variable is resolved twice, giving a trivial resolution derivation of length $\le |M_k|$. Upon termination, all paths from $d_k$ to $\kappa$ pass through the sole remaining level-$k$ literal $u^*$, proving $u^*$ is the First UIP. Assuming $\overline{C^*}$ makes every antecedent clause in reverse order unit, deriving conflict on $C^{(0)}$ by unit propagation, so $C^*$ is RUP.

## Depends on

- [Existence and uniqueness of the First UIP](existence-and-uniqueness-of-first-uip.md)
- [Conflict clauses and asserting clauses](../../../../propositional-logic/sat-solving/dpll-conflict-driven-clause-learning-and-solver-states/conflict-clauses-and-asserting-clauses.md)
- [Reverse unit propagation (RUP)](../../../../propositional-logic/proof-certificates/is-rup.md)
- [Resolvent of two clauses](../../../../propositional-logic/resolution/resolvent.md)

## Proof depends on

- [Existence and uniqueness of the First UIP](existence-and-uniqueness-of-first-uip.md)
- [RUP clauses have short resolution derivations](../../../../propositional-logic/sat-solving/rup-clauses-have-short-resolution-derivations.md)

## Sources

- L. Zhang, C. F. Madigan, M. H. Moskewicz, and S. Malik, "Efficient conflict driven learning in a Boolean satisfiability solver", in *ICCAD 2001*, IEEE, 2001, pp. 279–285, [doi:10.1109/ICCAD.2001.968634](https://doi.org/10.1109/ICCAD.2001.968634) (Section 3: 1-UIP resolution algorithm and asserting property).
- P. Beame, H. Kautz, and A. Sabharwal, "Towards understanding and harnessing the potential of clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004, [doi:10.1613/jair.1410](https://doi.org/10.1613/jair.1410) (Section 2.2, Proposition 1: 1-UIP clauses as trivial resolution derivations).
- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers as resolution engines", *Artificial Intelligence* 175(2):512–525, 2011, [doi:10.1016/j.artint.2010.10.002](https://doi.org/10.1016/j.artint.2010.10.002) (Section 3: asserting learning schemes and trivial resolution).
