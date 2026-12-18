# Universality of loop-free nine-state integer weighted automata on infinite words is undecidable

No algorithm decides whether a finite complete nine-state integer weighted automaton on infinite words with no self-loops and a single final state distinct from the initial state accepts every infinite word.

For finite complete nondeterministic [integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md) $\mathcal{B} = (Q_{\mathcal{B}}, A, \sigma', q_0, F, \mathbb{Z})$ with nine states ($|Q_{\mathcal{B}}| = 9$), a finite input alphabet $A$, a finite complete transition relation $\sigma' \subseteq Q_{\mathcal{B}} \times A \times Q_{\mathcal{B}} \times \mathbb{Z}$ having no self-loops (for every $q \in Q_{\mathcal{B}}$, $a \in A$, and $z \in \mathbb{Z}$, $(q, a, q, z) \notin \sigma'$), initial state $q_0 \in Q_{\mathcal{B}}$, and a single final state $F = \{q_f\}$ with $q_f \neq q_0$, it is undecidable (not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)) whether $\mathcal{B}$ is [universal](is-universal.md), that is, whether $L(\mathcal{B}) = A^\omega$.

## Depends on

- [Integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md)
- [Universality](is-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Five-state error-checking integer weighted automaton for an infinite PCP instance](five-state-error-checking-automaton.md)
- [Language of the five-state error-checking automaton](error-checking-automaton-language.md)
- [The proper-prefix infinite Post correspondence problem is undecidable](proper-prefix-infinite-pcp-is-undecidable.md)

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 4.1, Lemma 6 and its proof, p. 15 (used with $F = \{q_4\}$ and $q_0 \notin F$ in Theorem 7, p. 15).
