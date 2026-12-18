# Cloud in a subinterval model

**Definition (Cloud).** Let $M = (I(D), \gamma)$ be a model of the [logic of subintervals](logic-of-subintervals.md) over a finite linear order $(D, \le)$, and let $p$ be a propositional variable. Then $p$ is a *cloud* in $M$ if there exists $k \in \mathbb{N}$ such that for every interval $[a, b] \in I(D)$, $p \in \gamma([a, b])$ if and only if $[a, b]$ has [length](subinterval-length-orientation-formulas.md) $k$ (contains exactly $k + 1$ point intervals).

**Definition (Cloud formula $\Phi_{\mathrm{cloud}}$).** Using propositional variables $p$, $e$, and the left-endpoint variable $L$ of the [orientation formula](subinterval-length-orientation-formulas.md), define $\Phi_{\mathrm{cloud}}$ as the conjunction of the following three formulas:

1. $\langle D\rangle(p \wedge \langle D\rangle L)$;
2. $[G]\,(p \Rightarrow [D]\neg p)$;
3. $[G]\,(\langle D\rangle p \Rightarrow \langle D\rangle(p \wedge e) \wedge \langle D\rangle(p \wedge \neg e))$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 3.4, Definition 3.5 and the definition of $\Phi_{\mathrm{cloud}}$, p. 11.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section III-D, Definition 2 and the definition of $\Phi_{\mathrm{cloud}}$, p. 6.
