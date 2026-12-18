# Encoding a finite-state automaton in the logic of subintervals

**Lemma (Marcinkowski and Michaliszyn).** Let $\mathcal{A} = \langle \Sigma, \mathcal{Q}, q^0, \mathcal{F}, \delta \rangle$ be a finite-state automaton with finite alphabet $\Sigma$, finite state set $\mathcal{Q}$, initial state $q^0 \in \mathcal{Q}$, accepting set $\mathcal{F} \subseteq \mathcal{Q}$, and transition relation $\delta \subseteq \mathcal{Q} \times \Sigma \times \mathcal{Q}$, with $\mathcal{Q}$, $\Sigma$, and $\{L, R, s_0, s_1, s_2\}$ pairwise disjoint. There exists a formula $\psi_{\mathcal{A}}$ of the [logic of subintervals](logic-of-subintervals.md) over the propositional variables $\mathcal{Q} \cup \Sigma \cup \{L, R, s_0, s_1, s_2\}$ such that, for every finite linear order $(D, \le)$, every initial interval $[a, b] \in I(D)$, and every labeling of $\{L, R, s_0, s_1, s_2\} \cup \Sigma$ satisfying the [orientation formula](subinterval-length-orientation-formulas.md) $\Phi_{\mathrm{orient}}$ at $[a, b]$ and labeling each point subinterval of $[a, b]$ with a unique letter of $\Sigma$ (and no non-point subinterval with a letter of $\Sigma$), the following are equivalent:

1. there exists a valuation of the propositional variables in $\mathcal{Q}$ such that $\psi_{\mathcal{A}}$ holds at $[a, b]$;
2. the word over $\Sigma$ formed by the point subintervals of $[a, b]$, read from the endpoint labeled $L$ to the endpoint labeled $R$, is accepted by $\mathcal{A}$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 3.3, Lemma 3.4, pp. 10–11. The ambient assumptions from Section 3.2 (p. 9: finite linear order satisfying $\Phi_{\mathrm{orient}}$) and pairwise disjointness of the variable sets $\mathcal{Q}$, $\Sigma$, and $\{L, R, s_0, s_1, s_2\}$ are made explicit here.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section III-C, Lemma 3, pp. 5–6.
