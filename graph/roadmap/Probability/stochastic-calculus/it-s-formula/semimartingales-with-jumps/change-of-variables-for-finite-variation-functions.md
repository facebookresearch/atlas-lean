# Change of variables for functions of finite variation

Let $u \in (0, \infty]$, let $A \colon [0, u) \to \mathbb R$ be right-continuous and of [finite variation](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md) on every compact subinterval of $[0, u)$, and let $F \in C^1(\mathbb R)$. Fix $t \in [0, u)$. Then $A$ has a left limit $A_{s-}$ at every $s \in (0, t]$; write $\Delta A_s = A_s - A_{s-}$. Moreover, there are nondecreasing right-continuous functions $P, N \colon \mathbb R \to \mathbb R$ with $P - N = A$ on $[0, t]$ with the following property. Let $\mu$ be the signed measure obtained by restricting the [Stieltjes measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Stieltjes.lean#L520) of $P$ and $N$ to $(0, t]$ and taking their difference, and write $\int_{(0, t]} \cdot \, dA_s$ for integration against $\mu$. Then $s \mapsto F'(A_{s-})$ is $\mu$-integrable on $(0, t]$, the family $\bigl(F(A_s) - F(A_{s-}) - F'(A_{s-})\,\Delta A_s\bigr)$ indexed by all $s \in (0, t]$ is summable, and

$$F(A_t) - F(A_0) = \int_{(0, t]} F'(A_{s-})\, dA_s + \sum_{0 < s \le t} \bigl(F(A_s) - F(A_{s-}) - F'(A_{s-})\, \Delta A_s\bigr).$$

## Expansion

Statement prerequisites:

- [Function of bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): finite variation.

Proof prerequisites:

No proof is written here yet.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 6.1, Theorem 6.5.
