# Reachability in flat counter systems with 1-variable-reducing cycles

In a flat counter system whose simple cycles are 1-variable-reducing, reachability between two control states under an existential Presburger condition on the initial and final counter values is decidable. It is in NP relative to an oracle for existential Presburger arithmetic with divisibility, and in NEXP.

Consider the following problem, with its input encoded as a bitstring in a standard way. The input consists of three parts:

- a [flat counter system each of whose simple cycles is 1-variable-reducing](flat-counter-systems-with-one-variable-reducing-cycles.md), $\mathcal C = (X, Q, \Delta)$, whose transition formulas are existential Presburger formulas;
- two control states $p, q \in Q$;
- an [existential Presburger formula](existential-presburger-arithmetic-with-divisibility.md) $\psi(\bar x, \bar y)$ with coefficients in binary.

The question is whether $(p, \mathbf v) \to^*_{\mathcal C} (q, \mathbf w)$ for some $\mathbf v, \mathbf w \in \mathbb N^X$ with $\psi(\mathbf v, \mathbf w)$ true. Let $O$ be the oracle that decides the satisfiability of existential PAD formulas, encoded as bitstrings with coefficients in binary.

1. The problem is in [$\mathrm{NP}^O$](../../../complexity-classes/time-and-space-complexity-classes/npwith-oracle.md): a nondeterministic polynomial-time algorithm with oracle $O$ decides it.
2. The problem is in [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Depends on

- [Flat counter systems with 1-variable-reducing cycles](flat-counter-systems-with-one-variable-reducing-cycles.md)
- [Counter systems with Presburger transitions](counter-systems-with-presburger-transitions.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [NP relative to an oracle](../../../complexity-classes/time-and-space-complexity-classes/npwith-oracle.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Accelerating a 1-variable-reducing cycle](accelerating-a-one-variable-reducing-cycle.md)
- [Existential Presburger arithmetic with divisibility is in NEXP](existential-pad-is-in-nexp.md)

## Expansion

The source's proof follows a run through the strongly connected components of the control structure. The run enters the $i$-th component it uses at $v_i$ and leaves it at $v'_i$, with $v_0 = p$ and $v'_k = q$, and passes from one component to the next by a transition $e_i = (v'_{i-1}, \theta_i, v_i)$. The algorithm guesses this path and builds the formulas $\varphi_{v_i, v'_i}$ that accelerate the cycles. It then asks the oracle whether

$$\bigwedge_{i=0}^{k} \varphi_{v_i, v'_i}(\bar x_i, \bar x'_i) \;\wedge\; \bigwedge_{i=1}^{k} \theta_i(\bar x'_{i-1}, \bar x_i) \;\wedge\; \psi(\bar x_0, \bar x'_k)$$

is satisfiable, the vectors of variables $\bar x_i, \bar x'_i$ being existentially quantified. In the source's notation the transition $e_i$ is written $(v'_i, \theta_i, v_i)$ and the last conjunct $\psi(\bar x_1, \bar x'_k)$; along the guessed path, $e_i$ leads from $v'_{i-1}$ to $v_i$, and the initial counter values are $\bar x_0$. The source deduces statement 2 from the NEXP upper bound for existential PAD.

The source states the theorem for transitions given by arbitrary Presburger formulas. Its proof conjoins the transition formulas into a query to the oracle for existential formulas, so the transitions are taken existential here. The counter systems of word equations have quantifier-free transitions.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 (signatures and skeletons) and Section 5.2 with Theorem 5.2 and its proof (the NP algorithm with a PAD oracle, and the NEXP bound from that of existential PAD).
