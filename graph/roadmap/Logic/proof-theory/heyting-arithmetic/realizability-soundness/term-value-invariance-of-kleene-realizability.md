# Term-value invariance of Kleene realizability

Fix a numbering $(e, x_1, \dots, x_k) \mapsto \{e\}(x_1, \dots, x_k)$ ($k \ge 1$) of the partial recursive functions satisfying the enumeration and primitive recursive $S^m_n$ properties of [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md), and interpret [Kleene realizability](../kleene-realizability-interpretation.md) using its unary ($k = 1$) application $a \mapsto \{e\}(a)$. Let $\varphi$ be a formula of the language of [Heyting arithmetic](../heyting-arithmetic.md) with at most the single variable $x$ free, and let $t$ be a closed term of that language whose value in the standard model $\mathbb{N}$ (interpreting $0$, $S$, $+$, $\cdot$ and each primitive recursive function symbol by its standard function) is $m \in \mathbb{N}$. Then for every $e \in \mathbb{N}$, $e$ realizes the closed formula $\varphi[x := t]$ if and only if $e$ realizes $\varphi[x := \underline{m}]$, where $\underline{m}$ is the [numeral](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $m$.

## Remarks

In particular, if $s$ and $t$ are closed terms of the language of HA denoting the same natural number (that is, $s = t$ is true in $\mathbb{N}$), then $e$ realizes $\varphi[x := s]$ if and only if $e$ realizes $\varphi[x := t]$. When $x$ does not occur free in $\varphi$, both substituted formulas equal $\varphi$ and the equivalence holds trivially.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Kleene realizability interpretation](../kleene-realizability-interpretation.md)
- [Numerals](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md)

## Proof depends on

- [Value of a numeral](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/realize-numeral.md)

## Sources

- J. R. Moschovakis and G. Vafeiadou, "Intuitionistic Mathematics and Logic", arXiv:2003.01935v1, <https://arxiv.org/abs/2003.01935v1> (authors' English translation of the Greek chapter in D. Anapolitanos, ed., *Stigmes kai Diarkeies*, Nefeli, 2009): Section 3.2, p. 10 (the key lemma that $n$ realizes $A(t)$ if and only if $n$ realizes $A(\underline{t})$ for every closed term $t$).
- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 6.3, Lemma 6.3(ii), p. 584 (the formalized substitution property $(x\,\underline{\mathrm{rn}}\,A)[y/t] \equiv x\,\underline{\mathrm{rn}}\,(A[y/t])$ in $\mathrm{HA}^*$).
