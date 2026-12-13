# Upper-triangular probabilistic automata are polynomially ambiguous

Let $\mathcal A$ be a probabilistic finite automaton. Suppose that in one ordering of its states every letter matrix $M_a$ is upper triangular: $(M_a)_{ij}=0$ whenever $i>j$. Then $\mathcal A$ is polynomially ambiguous.

Along any path the state indices are nondecreasing. A path returning to its starting state can therefore only visit that state, so two distinct return paths cannot read the same word. Bell applies the exponential ambiguity criterion to this observation.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)

## Proof depends on

- [Two loops with the same label characterize exponential ambiguity](exponential-ambiguity-loop-criterion.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §2.3, Lemma 6 and its proof from Theorem 5. [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
