# Admissible absolute values

Let $R$ be a Euclidean domain with strict Euclidean relation $\prec$ and an integer-valued absolute value $A$. An admissibility structure requires $A(x)<A(y)$ exactly when $x\prec y$. It also gives a function $c:\mathbb R\to\mathbb N$ with this property: for every positive $\varepsilon$, nonzero $b\in R$, and finite family $(x_i)$ in $R$, one can assign each index one of $c(\varepsilon)$ labels. If $i,j$ have the same label and $r_i,r_j$ are the respective Euclidean remainders modulo $b$, then $A(r_j-r_i)< A(b)\varepsilon$.

## Idea

This is a pigeonhole principle for division. Once the family has more members than there are labels, two distinct indices must have close remainders, no matter which nonzero modulus was chosen.

## Statements

- [Finite partitions of Euclidean remainders](finite-partitions-of-euclidean-remainders.md) — `AbsoluteValue.IsAdmissible`.

## In Mathlib

- [Admissibility of the ordinary absolute value on the integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ClassNumber/AdmissibleAbs.lean#L62 "AbsoluteValue.absIsAdmissible")
- [Admissibility of the degree absolute value on polynomials over a finite field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ClassNumber/AdmissibleCardPowDegree.lean#L250 "Polynomial.cardPowDegreeIsAdmissible")
- [Application to finite ideal class groups of integral closures in finite separable extensions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ClassNumber/Finite.lean#L353 "ClassGroup.fintypeOfAdmissibleOfFinite")
