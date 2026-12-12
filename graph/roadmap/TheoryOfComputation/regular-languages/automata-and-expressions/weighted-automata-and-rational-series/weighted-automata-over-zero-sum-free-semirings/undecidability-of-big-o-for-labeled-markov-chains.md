# The big-O problem is undecidable even for labeled Markov chains

The big-O problem for non-negative rational weighted automata is undecidable, even for labeled Markov chains. Given the automaton and two of its states $s,s'$, no algorithm decides whether there exists $C>0$ such that $f_s(w)\le C\cdot f_{s'}(w)$ for every finite word $w$, where $f_s(w)$ is the weight of $w$ from $s$.

## Depends on

- [The big-O relation on word weights](big-o-relation-on-word-weights.md)
- [Labeled Markov chains on finite words](labeled-markov-chain-on-finite-words.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Distinguishing bounded from infinite ratio variation is undecidable](bounded-versus-infinite-ratio-is-undecidable.md)
- [Finite ratio variation is equivalent to big-O](finite-ratio-variation-iff-big-o.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Theorem 4.2, first bullet, p. 40:9, with its proof in §4.1, p. 40:10.
