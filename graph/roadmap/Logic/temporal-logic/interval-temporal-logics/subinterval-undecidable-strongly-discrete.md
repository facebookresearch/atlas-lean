# Satisfiability of the logic of subintervals over strongly discrete orders is undecidable

**Theorem (Marcinkowski and Michaliszyn).** A linear order $(D, \le)$ is *strongly discrete* if every closed interval $[a, b]$ ($a \le b$) of $D$ contains only finitely many points. Let $\mathcal{D}$ be any class of strongly discrete linear orders that contains, for every $n > 0$, at least one chain of length greater than $n$. Then it is undecidable whether a formula of the [logic of subintervals](logic-of-subintervals.md) is [satisfiable in](satisfiable-in.md) $\mathcal{D}$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Satisfiable In](satisfiable-in.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The two-counter computation language is regular](subinterval-two-counter-language-regular.md)
- [Two-counter acceptance via equal-length interesting infixes](subinterval-two-counter-acceptance-infixes.md)
- [Endpoint-marking formulas in the logic of subintervals](subinterval-endpoint-marking-formulas.md)
- [Encoding a finite-state automaton in the logic of subintervals](subinterval-encoding-finite-automaton.md)
- [The cloud formula forces a cloud over finite linear orders](subinterval-cloud-formula.md)
- [Endpoint-marking characterization of interesting infixes](subinterval-interesting-infix-endpoints.md)

## Remarks

The source's claims beyond the statement above. Because the truth value of a formula on an interval $[a, b]$ depends only on the labeling of $[a, b]$ and its subintervals, the theorem is equivalent to undecidability of satisfiability of the logic of subintervals over the class of finite linear orders (Fundamenta Informaticae 2014, Section 1.1, p. 3), and subsumes undecidability over models that are suborders of $(\mathbb{Z}, \le)$ (LICS 2011, Section I-A, Theorem 1). In the finite satisfiability case, the set of satisfiable formulas is recursively enumerable (Fundamenta Informaticae 2014, Section 4.1, p. 15; LICS 2011, Section IV-A).

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 1.1, Theorem 1.1, p. 3, Section 3, pp. 5–14, and Section 4.1, p. 15.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section I-A, Theorem 1, Section III, and Section IV-A.
