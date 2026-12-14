# Injectivity undecidability for four-state probabilistic automata

No algorithm decides whether a linearly ambiguous four-state probabilistic automaton assigns different acceptance probabilities to all distinct input words.

**Theorem.** Let $\mathcal A$ be a [probabilistic finite automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with four states and a finite input alphabet $\Sigma$. Its initial distribution $x$ may be supported on several states, its final-state indicator is $y \in \{0,1\}^4$, and each transition matrix $M_a$ is row-stochastic. The initial probabilities and the matrix entries are rational. A word $w = a_1 \cdots a_k$ has acceptance probability

$$
f_{\mathcal A}(w) = x^{\mathsf T} M_{a_1} \cdots M_{a_k} y,
$$

with the identity matrix for the empty word. The automaton is *linearly ambiguous* if the number of accepting paths on each word $w$ is bounded by a linear polynomial in $|w|$. A path starts at a state of positive initial probability, uses only transitions of positive probability, and ends at a state marked by $y$. On this class of automata, deciding whether $f_{\mathcal A}$ is injective on $\Sigma^*$ is undecidable.

Bell's reduction encodes each choice of morphism at each input letter of the mixed correspondence instance as an automaton letter. The base encodings distinguish the underlying input word from its image, so a collision corresponds to two distinct choices on the same input word with the same image. The accepting paths in the construction make at most one change of state before acceptance: they loop at one of the two initial states until taking an edge to the accepting state, and can then only loop there if they are to accept. This bounds the number of accepting paths linearly in the word length.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The mixed modification of the Post correspondence problem is undecidable](../../../../undecidable-problems/post-correspondence-problem/mixed-modification-pcp-undecidable.md)

## Sources

- P. C. Bell, “Polynomially ambiguous probabilistic automata on restricted languages”, *Journal of Computer and System Sciences* 127 (2022), 53–65, [doi:10.1016/j.jcss.2022.02.002](https://doi.org/10.1016/j.jcss.2022.02.002). In the version read, [arXiv:1902.09407v3](https://arxiv.org/abs/1902.09407v3), §§2.2–2.3 and Theorem 2 with its proof in §4.1.
