# Change of variables for functions of finite variation

Let $u \in (0, \infty]$, let $A \colon [0, u) \to \mathbb R$ be right-continuous and of [finite variation](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md) on every compact subinterval, and let $F \in C^1(\mathbb R)$. Then for every $t \in [0, u)$,

$$F(A_t) - F(A_0) = \int_{(0, t]} F'(A_{s-})\, dA_s + \sum_{0 < s \le t} \bigl(F(A_s) - F(A_{s-}) - F'(A_{s-})\, \Delta A_s\bigr),$$

with the Lebesgue–Stieltjes integral against the signed measure of $A$, the difference of the [Stieltjes measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Stieltjes.lean#L520) of two nondecreasing right-continuous functions.

## Expansion

Statement prerequisites:

- [Function of bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): finite variation.

Proof prerequisites:

No proof is written here yet.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 6.1, Theorem 6.5.
