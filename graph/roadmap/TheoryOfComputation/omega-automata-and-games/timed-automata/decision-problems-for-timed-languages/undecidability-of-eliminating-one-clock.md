# Undecidability of eliminating one clock over finite timed words

Fix an integer $n\ge 2$. There is no algorithm that takes a timed automaton $\mathcal A$ with $n$ clocks and decides whether some timed automaton $\mathcal B$ with $n-1$ clocks accepts the same finite timed language. Equivalence means $L(\mathcal B)=L(\mathcal A)$ over the input alphabet of $\mathcal A$. The clock count $n$ is fixed before the automaton is given; only a yes-or-no answer is required, not a construction of $\mathcal B$.

Both automata may be nondeterministic. They read finite words of letters preceded by strictly positive delays, use diagonal-free clock guards without silent transitions, and accept by final states.

## Proof sketch

Finkel reduces universality for $n$-clock timed automata to this decision problem. Given the language $L$ of the input automaton, the reduction constructs the [marker language $V_n$](clock-minimization-marker-language.md) without exceeding the $n$-clock bound.

- If $L$ is universal, $V_n$ is the full timed language over the extended alphabet, so a deterministic automaton with no clocks accepts it.
- If $u\notin L$ is a finite timed word over the original alphabet, appending the fresh marker $c$ after delay $1$ leaves exactly the unit-pair language $A_n$ as possible accepted suffixes over that alphabet. Finkel uses the finitely many configurations reachable after $u\,(1,c)$ to exclude any recognizer with at most $n-1$ clocks; this is the [fixed-prefix step](fixed-prefix-clock-lower-bound.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality for finite timed words at a fixed clock bound](finite-word-universality-at-a-fixed-clock-bound.md)
- [The marker construction preserves the clock bound](clock-bound-for-the-marker-language.md)
- [Clock lower-bound obligation after a rejected prefix](fixed-prefix-clock-lower-bound.md)

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §4, Theorem 2 and its proof. The discussion immediately before the theorem distinguishes this decision question from S. Tripakis's version requiring construction of a witness.
