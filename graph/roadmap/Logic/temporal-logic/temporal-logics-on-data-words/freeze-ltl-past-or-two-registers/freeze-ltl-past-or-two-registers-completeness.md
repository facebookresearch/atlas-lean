# Completeness of freeze LTL with past or two registers on finite and infinite data words

**Theorem (Demri and Lazić, Theorems 4.2 and 5.4, Section 6).** Under the standard effective codings of [freeze LTL sentences](freeze-ltl-over-data-words.md) and [weak register automata](two-way-alternating-register-automata.md) into $\mathbb N$:

1. Over finite data words, the satisfiability problem is $\Sigma^0_1$-complete (in [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md), and every predicate in $\Sigma^0_1$ [many-one reduces](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to it) for each of the fragments $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F, \mathsf F^{-1})$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F)$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf U)$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F, \mathsf F^{-1})$, and $\mathrm{LTL}^{\downarrow}(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$. Likewise, over finite data words, the nonemptiness problem for $2\mathrm{DRA}_1$, for $1\mathrm{URA}_2$, and for $2\mathrm{ARA}$ is $\Sigma^0_1$-complete.
2. Over infinite data words, the satisfiability problem is [$\Sigma^1_1$-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) (in $\Sigma^1_1$, and every predicate in $\Sigma^1_1$ many-one reduces to it) for each of the fragments $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F, \mathsf F^{-1})$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F)$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf U)$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F, \mathsf F^{-1})$, and $\mathrm{LTL}^{\downarrow}(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$. Likewise, over infinite data words, the nonemptiness problem for $2\mathrm{URA}_1$, for $1\mathrm{URA}_2$, and for $2\mathrm{ARA}$ is $\Sigma^1_1$-complete.

## Remarks

The source's claims beyond the statement above. By contrast, for the future fragment with a single register, satisfiability for $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf U)$ and nonemptiness for $1\mathrm{ARA}_1$ are decidable over finite data words and in $\Pi^0_1$ over infinite data words (Theorem 4.4, p. 18), while already satisfiability for $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F)$ and nonemptiness for $1\mathrm{URA}_1$ are not primitive recursive over finite data words and $\Pi^0_1$-hard over infinite data words (Theorem 5.2, p. 23; Section 6, Figures 12 and 13, pp. 27–28; compare [Nonemptiness of alternating one-register automata on data ω-words is undecidable](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/nonemptiness-of-alternating-one-register.md)).

## Depends on

- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Upper complexity bounds for freeze LTL satisfiability and two-way register automata nonemptiness](upper-bounds-for-freeze-ltl-and-2ara.md)
- [Hardness of freeze LTL with past or two registers and of two-way or two-register automata](lower-bounds-for-freeze-ltl-and-register-automata.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Recognizability transfers down many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/of-many-one-reducible.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.2 (p. 5), Section 4, Theorem 4.2 (p. 17) and Theorem 4.4 (p. 18), Section 5, Theorem 5.2 (p. 23) and Theorem 5.4 (p. 25), and Section 6 with Figures 12 and 13 (pp. 27–28). A conference version appeared in *21st Annual IEEE Symposium on Logic in Computer Science (LICS 2006)*, pp. 17–26, doi:10.1109/LICS.2006.31 (not read; unverified).
