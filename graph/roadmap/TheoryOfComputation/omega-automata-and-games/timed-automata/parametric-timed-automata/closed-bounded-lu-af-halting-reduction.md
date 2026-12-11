# Halting reduction for AF-emptiness of closed bounded L/U automata

The target of the reduction in André, Lime and Roux, Theorem 5.1, is AF-emptiness. Given a parametric timed automaton $A$ and a set $T$ of target locations, this asks whether the set of admissible parameter valuations $v$ for which **every maximal run** of $v(A)$ visits $T$ is empty. A maximal run starts in the initial state and either has infinitely many discrete transitions or cannot be extended by another discrete transition.

The proof obligation is to construct, from a deterministic two-counter machine $M$ started with both counters zero, a closed bounded L/U automaton $A(M)$ with three clocks, two rational parameters $a^-,a^+\in[0,1]$, and a distinguished location $q_{\rm halt}$. The required correspondence is that $M$ halts if and only if there exists an admissible valuation under which every maximal run of $A(M)$ visits $q_{\rm halt}$. The proposed witnesses have $a^-=a^+>0$; the two parameter ranges themselves are independent.

## Expansion

- Establish the entry condition for the [initial gadget](bounded-lu-af-entry-gadget.md): the first machine location must be unavoidable exactly for equal positive parameters. The [sink case](zero-lower-bound-allows-the-sink.md) addresses a zero lower bound. For $0<a^-<a^+$, the source's argument uses a delay in the intermediate location and the invariant at the exit.
- Connect initialization to the one-parameter counter encoding from the proofs of Theorems 4.1 and 4.3. At machine locations with $x=0$, counter values $c_1,c_2$ are represented by $y=1-ac_1$ and $z=1-ac_2$, with $a$ the common positive parameter value.
- Establish the simulation for maximal runs, not only reachability. The source splits the lower and upper tests in the [increment fragment](bounded-lu-af-increment-gadget.md) and uses the same approach for zero-test and decrement. The proof needs the invariants to bound delays and to exclude blocking along the simulated halting computation for a suitable common parameter value. In the reverse direction, unavoidability for a valuation must imply that the machine halts.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Initial gadget for AF-emptiness of bounded L/U automata](bounded-lu-af-entry-gadget.md)
- [A zero lower bound permits a maximal run that misses the machine entry](zero-lower-bound-allows-the-sink.md)
- [Increment gadget with split lower and upper bounds](bounded-lu-af-increment-gadget.md)
- [One-parameter counter encoding in the closed bounded EF-emptiness construction](ef-emptiness-of-closed-bounded-parametric-timed.md)
- [Two-counter machines are universal, with undecidable halting from zero counters](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- É. André, D. Lime and O. H. Roux, [“Reachability and liveness in parametric timed automata”](https://arxiv.org/pdf/2004.09171v4), *Logical Methods in Computer Science* 18(1):31 (2022), [doi:10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022). See §§2.2–2.5 for the semantics and the machine problem, the proofs of Theorems 4.1 and 4.3 (Figures 2–3) for the counter encoding, and Theorem 5.1 (Figure 5, pp. 31:23–24) for the proposed reduction.
