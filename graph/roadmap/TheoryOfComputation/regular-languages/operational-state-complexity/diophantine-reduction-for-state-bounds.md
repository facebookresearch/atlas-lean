# The Diophantine reduction for polynomial state bounds

The construction of Salomaa, Salomaa and Yu connects two decision problems: Hilbert’s tenth problem, which asks whether a given integer polynomial equation has an integer solution, and the upper-bound test for regular-language operations built from intersections separated by a fresh letter. The latter test asks whether a proposed polynomial bounds the output automaton size for every tuple of regular input languages, measured by the sizes of their minimal deterministic automata.

## Expansion

Trace the reduction from the Diophantine input to the compositions and candidate polynomials in the construction. Identify how the answer to the state-bound test distinguishes the arithmetic cases, and how the languages in the construction use a fixed alphabet of at most 50 letters.

## Depends on

- [Hilbert’s tenth problem over a ring](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Compositions of intersections and marked concatenation](intersection-and-marker-compositions.md)
- [Deterministic state complexity upper bound for a language operation](state-complexity-upper-bound.md)

## Proof depends on

None.

## Sources

- Arto Salomaa, Kai Salomaa and Sheng Yu, “Undecidability of state complexity”, *International Journal of Computer Mathematics* 90 (2013), 1310–1320, [doi:10.1080/00207160.2012.704994](https://doi.org/10.1080/00207160.2012.704994). The [authors’ abstract](https://research.utu.fi/converis/portal/detail/Publication/3808860?lang=en_GB) identifies Hilbert’s tenth problem and the fixed alphabet in the construction.
- Yuan Gao, Nelma Moreira, Rogério Reis and Sheng Yu, “A Survey on Operational State Complexity”, *Journal of Automata, Languages and Combinatorics* 21, 251–310, [§5, pp. 37–38 of the author version](https://arxiv.org/pdf/1509.03254v1#page=37), on the direction of the reduction.
- Arto Salomaa, Kai Salomaa and Taylor J. Smith, “Descriptional Complexity of Finite Automata – Selected Highlights”, *Fundamenta Informaticae* 191 (2024), 231–237, [Definition 4.1 and Theorem 4.2](https://arxiv.org/pdf/2301.03708v4#page=4), for the upper-bound test.
- Jochen Koenigsmann, “Undecidability in number theory”, *Lecture Notes in Mathematics* 2111 (2014), 159–195, [§3.1](https://arxiv.org/pdf/1309.0441v1#page=21), for the original formulation of Hilbert’s tenth problem.
