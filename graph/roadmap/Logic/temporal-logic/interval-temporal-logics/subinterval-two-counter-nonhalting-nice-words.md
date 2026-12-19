# Two-counter non-halting via nice infinite words

**Lemma (Marcinkowski and Michaliszyn).** Let $A$ be a deterministic two-counter automaton with initial state $q_0$ and a single final (accepting) state $q_f$ such that every configuration with state $q \neq q_f$ has a unique enabled instruction (so its unique run from $(q_0, 0, 0)$ either reaches $q_f$ in finitely many steps or runs forever without reaching $q_f$), and let $L_A^d$ be its [infinite computation-encoding language](subinterval-infinite-two-counter-language.md). The following two conditions are equivalent:

1. the unique run of $A$ starting from the initial state $q_0$ and empty counters runs forever without reaching $q_f$ (equivalently, $A$ does not accept from $(q_0, 0, 0)$);
2. there exists a nice infinite word $w \in L_A^d$ containing infinitely many $X$-symbols.

## Depends on

- [Infinite computation-encoding language and nice words for a two-counter automaton](subinterval-infinite-two-counter-language.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 4.1, Lemma 4.2, pp. 15–16, and Example 4.3, p. 16. Determinism (each non-final configuration having a unique enabled instruction, inherited from $L_A$ and $L_A^d$) is stated explicitly here so that running forever without reaching $q_f$ coincides with non-acceptance, as used on p. 15.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section IV-A, Lemma 6.
