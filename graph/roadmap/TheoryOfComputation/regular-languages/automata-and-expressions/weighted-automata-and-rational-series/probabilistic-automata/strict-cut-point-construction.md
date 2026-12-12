# The strict cut-point step in Bell’s reduction

The proof obligation is to establish Bell’s strict-cut-point claim: distinguish a zero of the encoded Diophantine polynomial from a positive integer value using a single strict threshold independent of the word. For the commutative case the comparison is $f(w)<\lambda$ or $f(w)>\lambda$, and the initial distribution, pairwise commutation and polynomial ambiguity must all be accounted for. Exchanging final and nonfinal states replaces the acceptance probability $f(w)$ by $1-f(w)$ and the cut-point $\lambda$ by $1-\lambda$ to reverse the comparison.

For the bounded binary case, the obligation also includes transferring the strict comparison to the encoded words without introducing an accepting witness that was absent before encoding. The non-strict reduction alone does not discharge either obligation.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Letter-bounded languages](../../../../undecidable-problems/extended-finite-automata/is-letter-bounded.md)
- [Bounded languages](../../../../np-completeness/strings-and-puzzles/grammars-and-regular-expressions/is-bounded.md)

## Proof depends on

- [A Diophantine zero as a non-strict cut-point](diophantine-cut-point-encoding.md)
- [Two loops with the same label characterize exponential ambiguity](exponential-ambiguity-loop-criterion.md)
- [The two-letter block encoding in Bell’s reduction](binary-block-encoding.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, Theorem 1 (strict cases) and §3.1, “Emptiness for strict cutpoints is undecidable,” equation (13), and “Binary alphabets and bounded languages” in the [author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
