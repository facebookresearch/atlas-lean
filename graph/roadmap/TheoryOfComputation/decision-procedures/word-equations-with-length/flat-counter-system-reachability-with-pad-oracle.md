# Reachability in flat counter systems with 1-variable-reducing cycles

In a flat counter system whose simple cycles are 1-variable-reducing, reachability between two control states under an existential Presburger condition on the initial and final counter values is decidable. It takes nondeterministic polynomial time with an oracle for existential Presburger arithmetic with divisibility, and is in NEXP.

Consider the following problem. The input consists of three parts:

- a [flat counter system each of whose simple cycles is 1-variable-reducing](flat-counter-systems-with-one-variable-reducing-cycles.md), $\mathcal C = (X, Q, \Delta)$, whose transition formulas are existential Presburger formulas;
- two control states $p, q \in Q$;
- an [existential Presburger formula](existential-presburger-arithmetic-with-divisibility.md) $\psi(\bar x, \bar y)$ with coefficients in binary.

The question is whether $(p, \mathbf v) \to^*_{\mathcal C} (q, \mathbf w)$ for some $\mathbf v, \mathbf w \in \mathbb N^X$ with $\psi(\mathbf v, \mathbf w)$ true.

1. The problem is decided by a nondeterministic polynomial-time algorithm with an oracle for the satisfiability of existential PAD formulas.
2. The problem is in [NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Depends on

- [Flat counter systems with 1-variable-reducing cycles](flat-counter-systems-with-one-variable-reducing-cycles.md)
- [Counter systems with Presburger transitions](counter-systems-with-presburger-transitions.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Accelerating a 1-variable-reducing cycle](accelerating-a-one-variable-reducing-cycle.md)
- [Existential Presburger arithmetic with divisibility is in NEXP](existential-pad-is-in-nexp.md)

## Expansion

In a flat counter system each strongly connected component of the control structure is a single state or a single simple cycle. A run from $p$ to $q$ therefore follows a path through these components, entering the $i$-th component at $v_i$ and leaving it at $v'_i$ by a transition $e_{i+1}$ to the next component. The algorithm guesses this path, $v_0 = p$, $v'_k = q$ and the transitions $e_i = (v'_{i-1}, \theta_i, v_i)$, and builds the formulas $\varphi_{v_i, v'_i}$ that accelerate each cycle. It then asks the oracle whether

$$\bigwedge_{i=0}^{k} \varphi_{v_i, v'_i}(\bar x_i, \bar x'_i) \;\wedge\; \bigwedge_{i=1}^{k} \theta_i(\bar x'_{i-1}, \bar x_i) \;\wedge\; \psi(\bar x_0, \bar x'_k)$$

is satisfiable, the vectors of variables $\bar x_i, \bar x'_i$ being existentially quantified. The path and the query have polynomial size.

An accepting run asks a single query and accepts exactly when it is satisfiable, so no negative oracle answer is used. A nondeterministic exponential-time machine therefore guesses the path, builds the query and runs the NEXP procedure for existential PAD on it, which gives statement 2.

The source states the theorem for transitions given by arbitrary Presburger formulas. Its proof conjoins the transition formulas into a query to the oracle for existential formulas, so the transitions are taken existential here. The counter systems of word equations have quantifier-free transitions.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 (signatures and skeletons) and Section 5.2 with Theorem 5.2 and its proof (the NP algorithm with a PAD oracle, and the NEXP bound from that of existential PAD).
