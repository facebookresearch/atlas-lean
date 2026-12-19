# Deterministic membership of one-clock timed languages

Given a nondeterministic timed automaton with one clock and no silent transitions, can *any* deterministic timed automaton recognize the same language? Clemente, Lasota and Piórkowski state in Theorem 1.3 that this question is undecidable. They also state that for each fixed integer $m>0$ it remains undecidable if the deterministic automaton may use only guard constants of absolute value at most $m$. In both questions the number of clocks of the deterministic automaton is unbounded.

## The language and the decision problem

- [Timed automata with reset-point semantics](reset-point-timed-automata.md)
- [Deterministic recognizers over finite nondecreasing timed words](deterministic-recognizers.md)
- [Deterministic membership of a timed language](deterministic-membership.md)
- [Totalization of deterministic timed automata](total-deterministic-recognizers.md)
- [Complementation of a deterministic timed language](deterministic-complementation.md)

The timestamps here are nondecreasing, and guards permit integer comparisons of differences of clocks. In contrast, [Finkel's finite-word model](../timed-automata-over-finite-timed-words.md) uses positive delays and diagonal-free guards. Clemente, Lasota and Piórkowski compare their result with [Finkel's determinizability theorem](../determinizability-and-complementability-of-timed.md) for two-clock inputs; their one-clock theorem is stated in their own model.

The authors distinguish the output clock bound from the output constant bound. For each fixed number $k$ of available output clocks, their Theorem 1.1 gives decidability for one-clock inputs without silent transitions, with or without a fixed constant bound. At the other boundary, §8.3.1 gives decidability with unboundedly many output clocks when the only permitted constant is zero. Their Theorem 1.5 gives undecidability for two-clock inputs and for one-clock inputs with silent transitions in the fixed-clock questions. Universality, unlike deterministic membership with unbounded output clocks, is decidable for one-clock inputs without silent transitions (§1.1).

## The reduction from counter machines

- [Four-counter finiteness with losses after an instruction](four-counter-finiteness-problem.md)
- [Untimed projection of a reversed four-counter run](reversed-run-projection.md)

Section 8.1 cites Mayr's undecidability of finiteness for four lossy counters started at zero (Theorem 8.1). The [general lossy-machine finiteness problem](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md) is related; the reduction uses the four-counter convention above.

In §8.3.1 the authors take a one-clock automaton $A$ for the *complement* of the timed reversal encodings of runs. In the conference account, let $p_0,\ldots,p_n$ be the successive locations of the machine run. The reversal encoding places $p_n$ at time zero; for $1\le i<n$, the marker $p_i$ occurs exactly one time unit after $p_{i+1}$. A surviving counter unit is represented by occurrences of the same letter one time unit apart in consecutive blocks. Reading backwards lets $A$ guess a required occurrence whose partner is missing. Lemma 8.5 states that the machine reaches finitely many configurations if and only if $L(A)$ has a deterministic timed recognizer.

The authors' full conference version (Appendix C, proof of Lemma 5.2) describes both directions: with $1+\sum_{j=1}^4 u(c_j)\le k$ throughout the reachable valuations $u$, it gives a $(k+1)$-clock deterministic recognizer for the encodings and their complement. For unbounded counters it argues that a fixed number of clocks forgets a timestamp $t$, and perturbs its matching occurrence at $t+1$ to distinguish a run encoding from a non-encoding.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://doi.org/10.46298/lmcs-18(2:9)2022), *Logical Methods in Computer Science* 18(2), article 9 (2022), [journal text](https://arxiv.org/pdf/2104.03690v4), §§1.1–1.3 (Theorems 1.1, 1.3 and 1.5), §5, §8.1 (Theorem 8.1) and §8.3.1 (Lemma 8.5).
- The same authors, [“Determinisability of One-Clock Timed Automata”](https://doi.org/10.4230/LIPIcs.CONCUR.2020.42), *CONCUR 2020*, §5.1, p. 42:13; [full conference version](https://arxiv.org/pdf/2007.09340v1), Appendix C, proof of Lemma 5.2.
- O. Finkel, [“Undecidable Problems About Timed Automata”](https://doi.org/10.1007/11867340_14), *FORMATS 2006*, pp. 187–199, [Theorem 1](https://arxiv.org/pdf/0712.1363v1).
