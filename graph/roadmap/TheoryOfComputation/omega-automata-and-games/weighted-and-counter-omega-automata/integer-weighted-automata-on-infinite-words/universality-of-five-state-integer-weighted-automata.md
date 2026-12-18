# Universality of five-state integer weighted automata on infinite words is undecidable

No algorithm decides whether a finite complete five-state integer weighted automaton on infinite words accepts every infinite word.

For finite complete nondeterministic [integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md) $\mathcal{A} = (Q, A, \sigma, q_0, F, \mathbb{Z})$ with five states ($|Q| = 5$), a finite input alphabet $A$, a finite transition relation $\sigma \subseteq Q \times A \times Q \times \mathbb{Z}$ that is complete (for every $q \in Q$ and $a \in A$, there exist $p \in Q$ and $z \in \mathbb{Z}$ with $(q, a, p, z) \in \sigma$), initial state $q_0 \in Q$, and final state set $F \subseteq Q$, it is undecidable (not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)) whether $\mathcal{A}$ is [universal](is-universal.md), that is, whether $L(\mathcal{A}) = A^\omega$.

## Remarks

The source's claims beyond the statement above. Halava, Harju, Niskanen and Potapov (Section 2, p. 5, Figure 1) observe that for a complete integer weighted automaton, universality on finite words (every finite word having a zero-weight run ending in a final state; the informal finite-word wording on p. 4 omits the final-state endpoint) implies universality on infinite words, whereas the converse fails, so the two universality problems are not equivalent. They also note (Section 3, p. 14) that undecidability of universality continues to hold under a Büchi-like acceptance condition requiring a computation path with infinitely many zero-weight prefixes (under which universality on finite words does not imply universality on infinite words), and (Section 5, p. 26) leave the decidability status for automata with fewer than five states open. Niskanen (2018, Section 3.1, Theorem 3.2, p. 42) subsequently proves that universality is undecidable for three-state integer weighted automata on infinite words.

## Depends on

- [Integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md)
- [Universality](is-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Five-state error-checking integer weighted automaton for an infinite PCP instance](five-state-error-checking-automaton.md)
- [Language of the five-state error-checking automaton](error-checking-automaton-language.md)
- [The proper-prefix infinite Post correspondence problem is undecidable](proper-prefix-infinite-pcp-is-undecidable.md)

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 3, Theorem 2, p. 13 (completeness in Section 2, p. 4 and Section 3, p. 7 footnote 3; remarks in Section 2, p. 5 and Figure 1, Section 3, p. 14, and Section 5, p. 26).
- Reino Niskanen, *Reachability games and related matrix and word problems*, PhD thesis, University of Liverpool, February 2018, doi:[10.17638/03018108](https://doi.org/10.17638/03018108), [PDF](https://livrepository.liverpool.ac.uk/3018108/1/201052026_Feb2018.pdf): Section 3.1, Theorem 3.2, p. 42 (the three-state result in the Remarks).
