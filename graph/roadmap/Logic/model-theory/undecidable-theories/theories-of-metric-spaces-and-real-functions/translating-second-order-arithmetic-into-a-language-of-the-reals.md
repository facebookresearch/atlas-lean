# Translating second-order arithmetic into a language for the real numbers

Let $\mathcal L$, $\nu$, $D$ and $S$ be as in [Coding sets of natural numbers by real numbers through ternary expansions](ternary-coding-of-sets-of-naturals-by-reals.md). For each sentence $\varphi$ of [second-order arithmetic](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md) whose bound variables have been renamed so that no name is used for variables of both sorts, let $\varphi^*$ be the $\mathcal L$-sentence obtained by giving every variable the sort $R$; reading zero, successor, addition, multiplication and order as $0$, $t \mapsto t + 1$, $+$, $\times$ and the order of the real field, where $a \lt b$ abbreviates $a \ne b \wedge \exists w\,(b = a + w \times w)$; replacing each subformula $\exists x\,\psi$ or $\forall x\,\psi$ with $x$ a number variable by $\exists x\,(\nu(x) \wedge \psi)$ or $\forall x\,(\nu(x) \to \psi)$, and with $x$ a set variable by $\exists x\,(S(x) \wedge \psi)$ or $\forall x\,(S(x) \to \psi)$; and replacing each atomic formula $t \in X$ by $D(t, X)$. The map $\varphi \mapsto \varphi^*$ is primitive recursive, and in every $\mathcal L$-structure in which $R$ with $0$, $1$, $+$ and $\times$ is the field of real numbers and $\nu(x)$ holds for precisely the natural numbers $x$, the sentence $\varphi^*$ holds exactly when $\varphi$ is true in the standard model.

## Depends on

- [Second-order arithmetic and its standard model](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)
- [Coding sets of natural numbers by real numbers through ternary expansions](ternary-coding-of-sets-of-naturals-by-reals.md)

## Proof depends on

- [Coding sets of natural numbers by real numbers through ternary expansions](ternary-coding-of-sets-of-naturals-by-reals.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §3.2, the translation of second-order arithmetic and the induction on formulas, pp. 26–27. <https://arxiv.org/abs/0904.3482v3>
