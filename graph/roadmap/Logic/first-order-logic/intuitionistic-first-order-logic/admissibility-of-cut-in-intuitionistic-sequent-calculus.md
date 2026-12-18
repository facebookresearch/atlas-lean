# Admissibility of cut in the cut-free intuitionistic first-order sequent calculus

Let $\Gamma$ be a finite set of formulas and let $\varphi$ and $\sigma$ be formulas in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md). If $\Gamma \vdash_L \varphi$ and $\Gamma, \varphi \vdash_L \sigma$, where $\vdash_L$ denotes [cut-free provability](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md), then $\Gamma \vdash_L \sigma$.

## Depends on

- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

- [Size-preserving term substitution in the cut-free intuitionistic first-order sequent calculus](term-substitution-in-cut-free-intuitionistic-sequent-calculus.md)
- [Size-preserving weakening in the cut-free intuitionistic first-order sequent calculus](weakening-in-cut-free-intuitionistic-sequent-calculus.md)

## Sources

- F. Pfenning, "Structural Cut Elimination: I. Intuitionistic and Classical Logic", *Information and Computation* 157(1–2) (2000), 84–141, doi:10.1006/inco.1999.2832, <https://www.cs.cmu.edu/~fp/papers/ic00.pdf> (published article copy with journal pagination): Section 5, Theorem 5 (pp. 98–101) and Appendix A.1 (pp. 110–120). Pfenning's calculus `G3` uses multiset antecedents (relying on contraction, Lemma 1(2) and Lemma 3(2)), repeats the principal formula in the premises of left rules, and includes primitive $\top$ and $\neg$ (whose cases do not arise on formulas without $\top$ and $\neg$); here antecedents are finite sets with contraction built into set union $\Gamma, \varphi = \Gamma \cup \{\varphi\}$, and the language has only $\bot, \wedge, \vee, \to, \forall, \exists$.
