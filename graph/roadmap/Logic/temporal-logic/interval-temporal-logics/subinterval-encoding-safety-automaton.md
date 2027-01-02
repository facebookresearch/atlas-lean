# Encoding a safety automaton on infinite words in the logic of subintervals

**Lemma (Marcinkowski and Michaliszyn).** Let $\mathcal{A}$ be a finite-state [safety automaton on infinite words](subinterval-infinite-two-counter-language.md) over a finite alphabet $\Sigma$, with finite state set $\mathcal{Q}$, initial state $q^0 \in \mathcal{Q}$, transition relation $\delta \subseteq \mathcal{Q} \times \Sigma \times \mathcal{Q}$, and rejecting set $\mathcal{R} \subseteq \mathcal{Q}$, where $\mathcal{Q}$, $\Sigma$, and $\{L, R, s_0, s_1, s_2, \mathit{nat}\}$ are pairwise disjoint. There exists a formula $\psi_{\mathcal{A}}^d$ of the [logic of subintervals](logic-of-subintervals.md) over $\mathcal{Q} \cup \Sigma \cup \{L, R, s_0, s_1, s_2, \mathit{nat}\}$ such that, for every discrete linear order $(D, \le)$, every infinite interval $[a, b] \in I(D)$, and every labeling of $\{L, R, s_0, s_1, s_2, \mathit{nat}\} \cup \Sigma$ satisfying the [discrete-infinity orientation formula](subinterval-length-orientation-formulas.md) $\Phi_{\mathrm{orient}}^d$ at $[a, b]$ in which every point subinterval satisfying $\mathit{nat}$ is labeled with a unique letter of $\Sigma$ and no other subinterval is labeled with a letter of $\Sigma$:

1. if there exists a valuation of the propositional variables in $\mathcal{Q}$ such that $\psi_{\mathcal{A}}^d$ holds at $[a, b]$, then the infinite word over $\Sigma$ formed by the point intervals of the initial $\mathbb{N}$-fragment starting at the endpoint labeled $L$ belongs to the language accepted by $\mathcal{A}$ (even when $\mathit{nat}$ also holds on other locally finite fragments of $[a, b]$);
2. conversely, if $\mathit{nat}$ holds precisely on the initial $\mathbb{N}$-fragment and that infinite word belongs to the language accepted by $\mathcal{A}$, then there exists a valuation of the propositional variables in $\mathcal{Q}$ such that $\psi_{\mathcal{A}}^d$ holds at $[a, b]$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)
- [Infinite computation-encoding language and nice words for a two-counter automaton](subinterval-infinite-two-counter-language.md)

## Proof depends on

- [Forcing infinite discrete models and orienting the initial natural-number fragment](subinterval-orientation-infinite-discrete.md)

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 4.1, p. 15 (encoding of automata on infinite words with a safety accepting condition, following Section 3.3, pp. 10–11). The ambient assumptions on $\Phi_{\mathrm{orient}}^d$, $\mathit{nat}$, and disjoint variable sets are made explicit here; clause 1 requires only inclusion of the initial $\mathbb{N}$-fragment in $\mathit{nat}$, while clause 2 uses equality.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section IV-A.
