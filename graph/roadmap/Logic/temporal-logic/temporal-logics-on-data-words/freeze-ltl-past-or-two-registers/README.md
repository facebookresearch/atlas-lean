# Freeze LTL with past or two registers on data words

Satisfiability of linear temporal logic with the freeze quantifier over data words is $\Sigma^0_1$-complete over finite data words and $\Sigma^1_1$-complete over infinite data words as soon as one register is combined with the past operator $\mathsf F^{-1}$, or two registers are used with the future operators $\mathsf X$ and $\mathsf F$ alone (Demri and Lazić, Theorems 4.2 and 5.4, Section 6, Figures 12 and 13). The upper bounds hold for the full logic $\mathrm{LTL}^{\downarrow}(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$ with any number of registers and for two-way weak alternating register automata ($2\mathrm{ARA}$), while the matching lower bounds already hold for $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F, \mathsf F^{-1})$, $\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F)$, $2\mathrm{DRA}_1$ (over finite data words), $2\mathrm{URA}_1$ (over infinite data words), and $1\mathrm{URA}_2$.

- [Data words](data-words.md)
- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Weak games and consistent signature assignments](weak-games-and-consistent-signature-assignments.md)
- [Positional determinacy and consistent signature characterization of weak games](weak-games-consistent-signature-characterization.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [Boolean closure properties of register automata](closure-properties-of-register-automata.md)
- [Log-space translation from freeze LTL to weak alternating register automata](freeze-ltl-to-register-automata.md)
- [Upper complexity bounds for freeze LTL satisfiability and two-way register automata nonemptiness](upper-bounds-for-freeze-ltl-and-2ara.md)
- [Minsky counter automata](minsky-counter-automata.md)
- [Nonemptiness of Minsky counter automata is Σ⁰₁-complete over finite words and Σ¹₁-complete over infinite words](nonemptiness-of-minsky-counter-automata.md)
- [Increment-decrement data-word encoding of Minsky counter automaton runs](increment-decrement-encoding-of-minsky-runs.md)
- [Log-space translation from Minsky counter automata to one-register past freeze LTL and two-way one-register automata](minsky-ca-to-one-register-past-ltl-and-two-way.md)
- [Log-space translation from Minsky counter automata to two-register future freeze LTL and one-way two-register universal automata](minsky-ca-to-two-register-future-ltl-and-one-way.md)
- [Hardness of freeze LTL with past or two registers and of two-way or two-register automata](lower-bounds-for-freeze-ltl-and-register-automata.md)
- [Completeness of freeze LTL with past or two registers on finite and infinite data words](freeze-ltl-past-or-two-registers-completeness.md)

The upper bounds extend the classical translation of [linear temporal logic](../../linear-temporal-logic/formula.md) into alternating automata: every sentence of $\mathrm{LTL}^{\downarrow}_n(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$ translates in logarithmic space into an equivalent weak two-way alternating register automaton in $2\mathrm{ARA}_n$ (Theorem 4.1), whose acceptance games are weak games characterized by consistent signature assignments (Theorem 2.4). The lower bounds reduce from Minsky counter automaton nonemptiness, which is $\Sigma^0_1$-complete for finite words and $\Sigma^1_1$-complete for infinite words (Theorem 2.9(a)): one register with $\mathsf F^{-1}$ (or a two-way one-register automaton) enforces an exact matching between counter decrements and earlier increments, while two registers with future operators alone (or a one-way two-register universal automaton) encode counter values as differences between two pebble classes across fixed-width blocks (Theorem 5.4).

By contrast, restricting to a single register and future modalities lowers the complexity: for finite data words, $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf U)$ satisfiability and $1\mathrm{ARA}_1$ nonemptiness are decidable (Theorem 4.4, p. 18), while already for $\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F)$ and $1\mathrm{URA}_1$ they fail to be primitive recursive (Theorem 5.2, p. 23); for infinite data words, the former problems lie in $\Pi^0_1$ (Theorem 4.4, p. 18) and the latter are $\Pi^0_1$-hard (Theorem 5.2, p. 23; compare [Nonemptiness of alternating one-register automata on data ω-words is undecidable](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/nonemptiness-of-alternating-one-register.md)).

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Sections 2.1–2.2 and 2.4–2.7 (pp. 4–14), Theorems 4.1, 4.2, and 4.4 (pp. 16–18), Theorems 5.2 and 5.4 (pp. 23–27), and Section 6 with Figures 12 and 13 (pp. 27–28). A conference version appeared in *21st Annual IEEE Symposium on Logic in Computer Science (LICS 2006)*, pp. 17–26, doi:10.1109/LICS.2006.31 (not read; unverified).
