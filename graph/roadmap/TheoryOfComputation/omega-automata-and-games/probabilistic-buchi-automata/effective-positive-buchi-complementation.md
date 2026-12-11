# Effective complementation of a positive probabilistic Büchi language

Given a finite probabilistic Büchi automaton $A$ over a finite alphabet $\Sigma$ with rational initial and transition probabilities, one can effectively construct a probabilistic Büchi automaton $A'$ over the same alphabet such that

$$
L^{>0}(A')=\Sigma^\omega\setminus L^{>0}(A).
$$

Here $L^{>0}$ contains the infinite words for which the set of runs visiting the designated accepting states infinitely often has positive probability. Both automata use this same semantics. The source permits a missing transition for a state and letter (the run then rejects); equivalently, one may use total automata.

## Proof idea

The source first constructs an equivalent probabilistic Rabin automaton whose acceptance probability on each word is either zero or one. The dual Streett condition then recognizes the complement, and a final transformation returns to Büchi acceptance.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)

## Proof depends on

- [Rabin and Streett constructions for positive Büchi complementation](rabin-streett-complementation-steps.md)

## Sources

- C. Baier, N. Bertrand and M. Größer, [“On Decision Problems for Probabilistic Büchi Automata”](https://doi.org/10.1007/978-3-540-78499-9_21), FoSSaCS 2008, Theorem 1.
- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, Remark 3.2, Theorem 6.3 and its proof, and proof of Corollary 8.2 (totality).
