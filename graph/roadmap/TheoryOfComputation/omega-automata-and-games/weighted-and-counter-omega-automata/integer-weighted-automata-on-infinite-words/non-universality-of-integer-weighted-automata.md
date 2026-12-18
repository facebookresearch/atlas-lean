# Non-universality of integer weighted automata on infinite words is undecidable

No algorithm decides whether a finite complete integer weighted automaton on infinite words rejects some infinite word.

For finite complete nondeterministic [integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md) $\mathcal{A} = (Q, A, \sigma, q_0, F, \mathbb{Z})$ (finitely many states $Q$, a finite input alphabet $A$, a finite complete transition relation $\sigma \subseteq Q \times A \times Q \times \mathbb{Z}$, initial state $q_0 \in Q$, and final state set $F \subseteq Q$), it is undecidable (not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)) whether $\mathcal{A}$ is non-universal, that is, whether $L(\mathcal{A}) \neq A^\omega$: equivalently, whether there exists an infinite word $w \in A^\omega$ such that for every [run](is-run.md) $(q, z)$ of $\mathcal{A}$ on $w$ and every index $n \in \mathbb{N}$, whenever $q_{n+1} \in F$ the [prefix weight](prefix-weight.md) $z_0 + \dots + z_n$ is nonzero.

## Depends on

- [Integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md)
- [Runs of an integer weighted automaton](is-run.md)
- [Prefix weight](prefix-weight.md)
- [Universality](is-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of five-state integer weighted automata on infinite words is undecidable](universality-of-five-state-integer-weighted-automata.md)

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 3, Corollary 3, p. 13 (non-universality defined in Section 2, p. 5).
- Reino Niskanen, *Reachability games and related matrix and word problems*, PhD thesis, University of Liverpool, February 2018, doi:[10.17638/03018108](https://doi.org/10.17638/03018108), [PDF](https://livrepository.liverpool.ac.uk/3018108/1/201052026_Feb2018.pdf): Section 3.1, Corollary 3.3, p. 42.
