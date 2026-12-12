# Polyregular functions factor through a letter-to-letter rational function

A function is polyregular, respectively a string-to-string MSO interpretation, exactly when a letter-to-letter rational function followed by a first-order polyregular function, respectively a first-order string-to-string interpretation, computes it.

**Lemma (Bojańczyk, Kiefer, Lhote).**

1. A function is [polyregular](polyregular-function.md) if and only if it is a composition of a [letter-to-letter rational function](letter-to-letter-rational-function.md) followed by a first-order polyregular function.
2. A function is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) if and only if it is a composition of a letter-to-letter rational function followed by a first-order string-to-string interpretation.

## Depends on

- [Letter-to-letter rational function](letter-to-letter-rational-function.md)
- [Polyregular function](polyregular-function.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Definable enumerators are programmable](definable-enumerators-are-programmable.md)
- [Polyregular functions are closed under composition](polyregular-functions-are-closed-under-composition.md)
- [Reachability in first-order for-programs is first-order definable](reachability-in-first-order-for-programs-is-first-order-definable.md)

## Expansion

The proofs of the two directions need results that have no page. For the right-to-left implications, the full version uses that polyregular functions contain all rational functions (M. Bojańczyk, "Polyregular functions", arXiv:1810.08760, Theorem 1.6), that rational functions are MSO interpretations of dimension $1$ (E. Filiot and P.-A. Reynier, "Transducers, logic and algebra for functions of finite words", ACM SIGLOG News 3(3), 2016, Figure 7), and that MSO interpretations are closed under pre-composition with those (end of Section 2.1 of the proceedings). For the left-to-right implications it uses Claim 10: an MSO formula selecting tuples of positions becomes first-order, on the word that a letter-to-letter rational function computes from the original. The full version states Claim 10 as the special case, for finite strings instead of infinite trees, of Theorem 2 of T. Colcombet, "A combinatorial theorem for trees" (ICALP 2007), proved by factorisation forests, and cites Theorem 3.2 of W. Kazana and L. Segoufin, "Enumeration of monadic second-order queries on trees" (ACM TOCL 14(4), 2013), for another proof. For item 1 it only sketches the step to a first-order for-program: "The main idea is that if the reachability relation is first-order definable, then one can define a first-order query which accepts consecutive produced tuples." The sketch opens "we also use Lemma 9", which is evidently a slip, and the enumerator lemma listed above (Lemma 11 in the proceedings, Lemma 12 in the full version) is the reading taken here of the lemma meant. An expansion needs pages for these results and a settled source for each.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, Lemma 9; its proof is in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), where Lemma 9 keeps its number, with the argument described under Expansion above.
