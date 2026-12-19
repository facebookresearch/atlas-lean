# Hardness of freeze LTL with past or two registers and of two-way or two-register automata

**Theorem (Demri and Lazić, Theorem 5.4).** Under the standard effective codings of [freeze LTL sentences](freeze-ltl-over-data-words.md) and [weak register automata](two-way-alternating-register-automata.md) into $\mathbb N$:

1. Over finite data words, the satisfiability problem for $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F, \mathsf F^{-1})$, the nonemptiness problem for $2\mathrm{DRA}_1$, the satisfiability problem for $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F)$, and the nonemptiness problem for $1\mathrm{URA}_2$ are $\Sigma^0_1$-hard: every predicate in [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) [many-one reduces](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to each of them.
2. Over infinite data words, the satisfiability problem for $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F, \mathsf F^{-1})$, the nonemptiness problem for $2\mathrm{URA}_1$, the satisfiability problem for $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F)$, and the nonemptiness problem for $1\mathrm{URA}_2$ are [$\Sigma^1_1$-hard](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): every predicate in $\Sigma^1_1$ many-one reduces to each of them.

## Remarks

The source's claims beyond the statement above. Demri and Lazić note that Theorem 5.4 improves earlier $\Sigma^1_1$-hardness results for $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf X^{-1}, \mathsf F, \mathsf F^{-1})$ (French 2003, Corollary 1 (not read; unverified)) and $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf U)$ (Demri, Lazić, and Nowak 2007, Theorem 3 (not read; unverified)), implies via Theorem 2.7 the undecidability of finitary nonuniversality for $1\mathrm{NRA}$ (Neven, Schwentick, and Vianu 2004, Theorem 5.1 (not read; unverified)), and recovers the undecidability of finitary nonemptiness for $2\mathrm{DRA}_1$ (David 2004, Section 7.3 (not read; unverified)) (Section 5, p. 25).

## Depends on

- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Nonemptiness of Minsky counter automata is Σ⁰₁-complete over finite words and Σ¹₁-complete over infinite words](nonemptiness-of-minsky-counter-automata.md)
- [Log-space translation from Minsky counter automata to one-register past freeze LTL and two-way one-register automata](minsky-ca-to-one-register-past-ltl-and-two-way.md)
- [Log-space translation from Minsky counter automata to two-register future freeze LTL and one-way two-register universal automata](minsky-ca-to-two-register-future-ltl-and-one-way.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 5, Theorem 5.4 and its proof (pp. 25–27).
- T. French, "Quantified propositional temporal logic with repeating states", in *TIME-ICTL 2003*, IEEE Computer Society, pp. 155–165, Corollary 1 (not read; unverified).
- S. Demri, R. Lazić, and D. Nowak, "On the freeze quantifier in Constraint LTL: Decidability and complexity", *Information and Computation* 205(1):2–24, 2007, Theorem 3 (not read; unverified).
- F. Neven, T. Schwentick, and V. Vianu, "Finite state machines for strings over infinite alphabets", *ACM Transactions on Computational Logic* 5(3):403–435, 2004, Theorem 5.1 (not read; unverified).
- C. David, *Mots et données infinies*, M.S. thesis, LIAFA, Paris, 2004, Section 7.3 (not read; unverified).
