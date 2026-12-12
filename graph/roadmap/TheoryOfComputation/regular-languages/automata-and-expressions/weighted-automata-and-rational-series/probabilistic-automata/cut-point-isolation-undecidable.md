# Cut-point isolation for linearly ambiguous probabilistic automata is undecidable

Let $\mathcal P$ be a [linearly ambiguous probabilistic automaton](linear-ambiguity.md) over a finite alphabet, with rational transition probabilities, one initial state and a set of accepting states. Its cut-point $1/2$ is *isolated* if there is a real $\varepsilon>0$ such that

$$
\bigl|\mathcal P(w)-\tfrac12\bigr|>\varepsilon
$$

for every finite input word $w$, including the empty word, where $\mathcal P(w)$ is the acceptance probability. There is no algorithm deciding from $\mathcal P$ whether $1/2$ is isolated. In particular the isolation problem is undecidable when a rational cut-point is part of the input.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Linear ambiguity of a probabilistic automaton](linear-ambiguity.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of infinite Post correspondence for nine input letters](../../../../undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem-is-unde.md), in the form supplied by Halava and Harju's construction: both morphisms have nonempty images on every letter, and their target alphabet has four letters.
- [König's lemma for finitely branching graphs](../../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [A linearly ambiguous automaton for binary fractions](binary-fraction-automaton.md)
- A fixed-length positional encoding with a uniform gap at the first differing symbol, and the comparison of increasingly long comparable images with an infinite correspondence.
- Composition with letter-to-word morphisms and a fair choice between the two resulting automata, complementing one accepting set. The initial state for the combined automaton rejects the empty word.

## Sources

- N. Fijalkow, C. Riveros and J. Worrell, “Probabilistic automata of bounded ambiguity”, *Information and Computation* 282 (2022), 104648, <https://doi.org/10.1016/j.ic.2020.104648>; [arXiv:2205.08175v2](https://arxiv.org/abs/2205.08175v2), §3, Theorem 2 and its reduction.
- V. Halava and T. Harju, “Undecidability of infinite Post correspondence problem for instances of size 9”, *RAIRO – Theoretical Informatics and Applications* 40(4) (2006), 551–557, <https://doi.org/10.1051/ita:2006039>, Lemma 2 and Corollary 2 (the infinite correspondence instances).
