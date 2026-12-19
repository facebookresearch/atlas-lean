# Finite partitions of Euclidean remainders

Let $R$ be a Euclidean domain with strict Euclidean relation $\prec$ and an integer-valued absolute value $A$. An admissibility structure requires $A(x)<A(y)$ exactly when $x\prec y$. It also gives a function $c:\mathbb R\to\mathbb N$ with this property: for every positive $\varepsilon$, nonzero $b\in R$, and finite family $(x_i)$ in $R$, one can assign each index one of $c(\varepsilon)$ labels. If $i,j$ have the same label and $r_i,r_j$ are the respective Euclidean remainders modulo $b$, then $A(r_j-r_i)< A(b)\varepsilon$.

## Sources

Source: Mathlib, [`AbsoluteValue.IsAdmissible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ClassNumber/AdmissibleAbsoluteValue.lean#L45 "AbsoluteValue.IsAdmissible").
