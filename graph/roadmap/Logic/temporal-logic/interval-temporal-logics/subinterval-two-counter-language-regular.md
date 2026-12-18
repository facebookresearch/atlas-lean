# The two-counter computation language is regular

**Lemma (Marcinkowski and Michaliszyn).** For every two-counter automaton $A$, the [computation-encoding language](subinterval-two-counter-language.md) $L_A$ over its finite alphabet $\Sigma$ is regular: there exists a finite-state automaton $\mathcal{A} = \langle \Sigma, \mathcal{Q}, q^0, \mathcal{F}, \delta \rangle$ (with finite state set $\mathcal{Q}$, initial state $q^0 \in \mathcal{Q}$, accepting set $\mathcal{F} \subseteq \mathcal{Q}$, and transition relation $\delta \subseteq \mathcal{Q} \times \Sigma \times \mathcal{Q}$) whose accepted language is $L_A$.

## Depends on

- [Computation-encoding language and interesting infixes for a two-counter automaton](subinterval-two-counter-language.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 3.1, p. 7 (regularity of $L_A$ from conditions C1–C7), and Section 3.3, p. 11.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section III-A, p. 4, and Section III-C, p. 6.
