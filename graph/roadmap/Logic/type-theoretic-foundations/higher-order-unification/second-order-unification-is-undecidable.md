# Second-order unification is undecidable

Over any signature containing a binary function constant, there is no algorithm that decides whether two simply typed λ-terms of order two can be made β-convertible by a substitution of order two.

**Theorem (Goldfarb).** For every signature of constants that contains a constant $g : \alpha \to \alpha \to \alpha$, [second-order unification](higher-order-unification-and-its-order.md) over that signature is undecidable (Spies and Forster, Corollaries 5.25 and 6.6 and Section 6, which call this Goldfarb's strongest result).

The hypothesis on the signature is needed: Spies and Forster's reduction uses constants $a : \alpha$ and $g : \alpha \to \alpha \to \alpha$ and then eliminates $a$ (Section 6.2), and they note that $g$ cannot be eliminated, since second-order unification over constants of arity at most one is decidable (Farmer).

The theorem sharpens the undecidability of third-order unification (Huet; Lucchesi). First-order unification is decidable. Second-order unification with only unary function symbols as constants (monadic second-order unification) is decidable (Farmer; Levy and Veanes also credit Zhezherun).

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP is undecidable](../../first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [The simpler Hilbert's tenth problem reduces to second-order unification](shtp-reduces-to-second-order-unification.md)
- [Adding and removing constants in n-th-order unification](changing-the-constants-of-unification.md): the constant $a$, of order one, is removed, and the other constants of the signature are added.
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- W. D. Goldfarb, "The undecidability of the second-order unification problem", *Theoretical Computer Science* 13(2):225–230, 1981, doi:[10.1016/0304-3975(81)90040-2](https://doi.org/10.1016/0304-3975(81)90040-2) (original source, cited beside the copy read).
- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, doi:[10.1145/3372885.3373832](https://doi.org/10.1145/3372885.3373832), read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 1 (history of the result), Section 5 (Goldfarb numerals, Theorem 5.23, Lemma 5.24 and Corollary 5.25, and the comparison with Goldfarb's multiplication equations) and Section 6 (constants, Section 6.2, Lemmas 6.3 and 6.5 and Corollary 6.6).
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>: Section 7, item 3 (decidability of monadic second-order unification).
- D. M. Cerna and J. Parsert, "One is all you need: Associative Second-order Unification without First-order Variables", *Logical Methods in Computer Science* 22(2), paper 3, 2026, doi:[10.46298/lmcs-22(2:3)2026](https://doi.org/10.46298/lmcs-22(2:3)2026). [Journal PDF](https://lmcs.episciences.org/17994/pdf): Section 1 (Goldfarb's theorem and the decidable monadic case).
