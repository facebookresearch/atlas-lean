# Definable enumerators are programmable

Every list of tuples of positions given by a first-order selection formula and a first-order total order is computed by a first-order for-program.

**Lemma (Bojańczyk, Kiefer, Lhote).** Every definable [$k$-enumerator](k-enumerator.md) is programmable.

**Remarks.** This is the main technical result of the source. It says that a first-order formula which defines a linear order on tuples of positions of strings implicitly uses some kind of lexicographic ordering, which a for-program with nested loops can enumerate; as in Example 3, the coordinates may be taken in increasing or in decreasing order.

## Depends on

- [Enumerator of tuples of positions](k-enumerator.md)

## Proof depends on

- [Domination lemma for first-order orders on tuples](domination-lemma.md)
- [Factorisation forest theorem, aperiodic variant](factorisation-forest-theorem-aperiodic-variant.md)
- [First-order formulas are computed by first-order for-programs](first-order-formulas-are-computed-by-first-order-for-programs.md)
- [First-order rank types of strings form a finite aperiodic semigroup](first-order-rank-types-form-a-finite-aperiodic-semigroup.md)
- [Merging lemma for enumerators](merging-lemma-for-enumerators.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, Lemma 11 and its proof in Section 4.2 (induction over the heights of factorisation forests, with Claim 16), and the introduction and Example 3 for the remark on lexicographic orderings.
