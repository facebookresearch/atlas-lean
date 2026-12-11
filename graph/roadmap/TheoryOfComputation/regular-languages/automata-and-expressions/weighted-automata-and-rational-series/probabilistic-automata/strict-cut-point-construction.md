# The strict cut-point step in Bell’s reduction

This proof obligation concerns the strict comparison in the commutative case of Bell’s Theorem 1. Starting from the probabilities that encode the Diophantine polynomial, the reduction must distinguish a zero from a positive integer value using one **strict** threshold independent of the input word.

An expansion should account for the initial distribution, the acceptance probability on each admissible word, and the treatment of the initial letter. It must track pairwise commutation and polynomial ambiguity after the change of automaton, including the exchange of final and nonfinal states when the direction of comparison is reversed.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)

## Proof depends on

- [A Diophantine zero as a non-strict cut-point](diophantine-cut-point-encoding.md)
- [Two loops with the same label characterize exponential ambiguity](exponential-ambiguity-loop-criterion.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §3.1, “Emptiness for strict cutpoints is undecidable,” equation (13) and the comparison and complementation steps following it in the [author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
