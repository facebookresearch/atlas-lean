# Polyregular functions factor through a letter-to-letter rational function

A function is polyregular, respectively a string-to-string MSO interpretation, exactly when a letter-to-letter rational function followed by a first-order polyregular function, respectively a first-order interpretation, computes it.

**Lemma (Bojańczyk, Kiefer, Lhote).**

1. A function is [polyregular](polyregular-function.md) if and only if it is a composition of a [letter-to-letter rational function](letter-to-letter-rational-function.md) followed by a first-order polyregular function.
2. A function is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) if and only if it is a composition of a letter-to-letter rational function followed by a first-order string-to-string interpretation.

## Depends on

- [Letter-to-letter rational function](letter-to-letter-rational-function.md)
- [Polyregular function](polyregular-function.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [MSO formulas become first-order after a letter-to-letter rational function](mso-formulas-are-first-order-after-a-letter-to-letter-rational-function.md)
- [Polyregular functions are closed under composition](polyregular-functions-are-closed-under-composition.md)
- [Reachability in first-order for-programs is first-order definable](reachability-in-first-order-for-programs-is-first-order-definable.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, Lemma 9; its proof is in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), where it is Lemma 9 with the same numbering, and uses factorisation forests. The right-to-left implications use that polyregular functions and MSO interpretations are closed under pre-composition with rational functions (rational functions being MSO interpretations of dimension $1$, as in Figure 7 of J. Engelfriet and H. J. Hoogeboom, "MSO definable string transductions and two-way finite-state transducers", ACM TOCL 2(2), 2001, and the paragraph on composition in Section 2.1 of the proceedings), and the left-to-right implications use Claim 10 of the full version.
