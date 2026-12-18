# Language of the five-state error-checking automaton

An infinite word is a proper-prefix infinite solution of a Post correspondence instance if and only if it is rejected by the associated five-state error-checking integer weighted automaton.

Let $A$ and $B$ be finite alphabets with $|B| = s - 1$, fix an indexing $B = \{b_1, \dots, b_{s-1}\}$, let $g, h : A^* \to B^*$ be non-erasing morphisms of free monoids, and let $\mathcal{A}_{(g, h)}$ be the [five-state error-checking integer weighted automaton](five-state-error-checking-automaton.md) associated with $(g, h)$. For every infinite word $w \in A^\omega$, $w$ is a [proper-prefix infinite solution](proper-prefix-infinite-pcp.md) of $(g, h)$ if and only if $w \notin L(\mathcal{A}_{(g, h)})$, where $L(\mathcal{A}_{(g, h)})$ is the [language](integer-weighted-automata-on-infinite-words.md) of $\mathcal{A}_{(g, h)}$ (all words having a [run](is-run.md) with a nonempty prefix of [weight](prefix-weight.md) $0$ ending in $q_4$).

## Depends on

- [Five-state error-checking integer weighted automaton for an infinite PCP instance](five-state-error-checking-automaton.md)
- [Proper-prefix infinite Post correspondence problem](proper-prefix-infinite-pcp.md)
- [Integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md)
- [Runs of an integer weighted automaton](is-run.md)
- [Prefix weight](prefix-weight.md)

## Proof depends on

None.

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 3, Lemma 1, pp. 10–13.
