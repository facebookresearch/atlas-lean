# The infinite two-counter computation language is recognized by a safety automaton

**Lemma (Marcinkowski and Michaliszyn).** For every two-counter automaton $A$ with a single final state $q_f$ that runs forever if $q_f$ is not reached, its [infinite computation-encoding language](subinterval-infinite-two-counter-language.md) $L_A^d \subseteq \Sigma^\omega$ is recognized by a finite-state automaton on infinite words with a safety accepting condition.

## Depends on

- [Infinite computation-encoding language and nice words for a two-counter automaton](subinterval-infinite-two-counter-language.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Because a safety automaton checks only local invariants and forbidden states, $L_A^d$ also contains infinite words that have only finitely many configurations (with the last configuration followed by infinitely many empty symbols); forbidding those words requires an additional mechanism (Fundamenta Informaticae 2014, Section 4.1, p. 15; LICS 2011, Section IV-A, p. 7).

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 4.1, p. 15.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section IV-A, p. 7.
