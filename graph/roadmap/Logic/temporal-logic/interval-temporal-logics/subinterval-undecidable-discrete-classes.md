# Satisfiability of the logic of subintervals over classes of discrete orders with arbitrarily long chains is undecidable

**Corollary (Marcinkowski and Michaliszyn).** Let $\mathcal{D}$ be any class of [discrete linear orders](is-discrete-2.md) that contains, for every $n > 0$, at least one chain of length greater than $n$. Then it is undecidable whether a formula of the [logic of subintervals](logic-of-subintervals.md) is [satisfiable in](satisfiable-in.md) $\mathcal{D}$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Satisfiable In](satisfiable-in.md)
- [Is Discrete](is-discrete-2.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of the logic of subintervals over strongly discrete orders is undecidable](subinterval-undecidable-strongly-discrete.md)
- [Satisfiability of the logic of subintervals over discrete orders with an infinite interval is undecidable](subinterval-undecidable-infinite-discrete.md)

## Remarks

The source's claims beyond the statement above. This unified corollary subsumes the undecidability of satisfiability of the logic of subintervals over finite linear orders, over suborders of $(\mathbb{Z}, \le)$, and over the class of all discrete linear orders (Fundamenta Informaticae 2014, Section 1.1, Theorems 1.1 and 1.2, p. 3, and Section 9, Corollary 9.1, p. 23; LICS 2011, Section I-A, Theorems 1 and 2). The result holds for both proper and strict subinterval semantics of $D$ and whether or not point intervals are included (Fundamenta Informaticae 2014, Section 6, pp. 19–20, and Section 9, p. 23; LICS 2011, Section V). It subsumes earlier undecidability results over discrete orders for the Halpern–Shoham fragments $ABE$, $BD$, $ADB$, and $A\overline{A}D$, while satisfiability of the logic of subintervals is decidable over dense orders and for the reflexive variant of $D$ over discrete orders (Fundamenta Informaticae 2014, Abstract, p. 1, Section 1, p. 2, and Section 2, p. 4; LICS 2011, Abstract and Section I). The source also proves undecidability of the logic of superintervals $\overline{D}$ over all discrete models (Fundamenta Informaticae 2014, Section 5, Theorem 5.1, pp. 18–19), NP-completeness of global satisfiability for $D$ and $\overline{D}$ versus undecidability for $D\overline{D}$ (Section 7, Propositions 7.1–7.3, pp. 20–22), and undecidability of $D\overline{D}$ over all total orders (Section 8, Proposition 8.1, pp. 22–23; LICS 2011, Section V-C, Proposition 2).

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 9, Corollary 9.1, p. 23, with remarks from Abstract, p. 1, Section 1, pp. 2–3, Section 2, p. 4, and Sections 5–8, pp. 18–23.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Abstract, Section I (Theorems 1 and 2), and Section V (Proposition 2).
