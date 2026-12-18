# Endpoint-marking formulas in the logic of subintervals

**Lemma (Marcinkowski and Michaliszyn).** Let $U$ be a finite set of propositional variables. In models of the [logic of subintervals](logic-of-subintervals.md) over finite linear orders whose initial interval satisfies the [orientation formula](subinterval-length-orientation-formulas.md) $\Phi_{\mathrm{orient}}$ (treating the point interval labeled $L$ as the leftmost element), there exist formulas $\mathrm{mle}(U)$ and $\mathrm{mre}(U)$ of the logic of subintervals (over $U \cup \{s_0, s_1, s_2\}$) such that for every subinterval $[a, b]$ of the initial interval:

1. $M, [a, b] \models \mathrm{mle}(U)$ if and only if $U$ marks the left endpoint of $[a, b]$;
2. $M, [a, b] \models \mathrm{mre}(U)$ if and only if $U$ marks the right endpoint of $[a, b]$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 3.2, Lemma 3.3, pp. 9–10. The ambient assumption from p. 9 (finite linear order satisfying $\Phi_{\mathrm{orient}}$) and finiteness of $U$ are made explicit here.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section III-B, Lemma 2, p. 5.
