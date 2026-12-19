# Safety automaton for the infinite two-counter computation language

**Lemma (Marcinkowski and Michaliszyn).** For every deterministic two-counter automaton $A$ with a single final state $q_f$ such that every configuration with state $q \neq q_f$ has a unique enabled instruction, there exists a finite-state [safety automaton on infinite words](subinterval-infinite-two-counter-language.md) over $\Sigma$ that accepts every word of its [infinite computation-encoding language](subinterval-infinite-two-counter-language.md) $L_A^d \subseteq \Sigma^\omega$, and such that any other infinite word it accepts consists of only finitely many configurations whose last configuration ends in infinitely many empty symbols.

## Depends on

- [Infinite computation-encoding language and nice words for a two-counter automaton](subinterval-infinite-two-counter-language.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The safety automaton and its encoding formula $\Phi_{L_A^d}$ also accept words consisting of only finitely many configurations whose last configuration ends in infinitely many empty symbols; forbidding such words cannot be done by a safety automaton alone and is achieved via the curve (or parabola), which forces infinitely many $X$-symbols and hence infinitely many configurations (Fundamenta Informaticae 2014, Section 4.1, p. 15, and Section 4.2, pp. 17–18; LICS 2011, Section IV-A and Section IV-B).

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 4.1, p. 15, and Section 4.2, pp. 17–18.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section IV-A and Section IV-B.
