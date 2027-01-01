# Ziegler's subfields of a separably closed field of finite imperfection degree

Let $p$ be a prime, let $e\ge 1$ be an integer, and let $t$ be transcendental over the field $\mathbb F_p$ of $p$ elements. Let $A$ be an algebraic closure of the rational function field $\mathbb F_p(t)$, let $u_1,\ldots,u_e$ be [algebraically independent](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) over $A$, and let $L$ be a separable closure of $A(u_1,\ldots,u_e)$. An algebraic closure is an algebraic extension that is algebraically closed; a separable closure is a separable algebraic extension that has no proper separable algebraic extension.

For each prime $q\ne p$ there exists a subfield $K_q\subseteq L$ containing $\mathbb F_p(t)$ such that:

1. The polynomial ring $\mathbb F_p[t]$ is definable with parameters in $K_q$ in the first-order language of rings: there are a ring formula $\varphi(x,\bar y)$ and a finite tuple $\bar b$ from $K_q$ for which $\mathbb F_p[t]=\{x\in K_q:K_q\models\varphi(x,\bar b)\}$.
2. For every intermediate field $K_q\subseteq H\subseteq L$ that is finite and [separable](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md) over $K_q$, the degree $[H:K_q]$ is either $1$ or divisible by $q$.

## Depends on

- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Ziegler's valuation-controlled tower](ziegler-valuation-controlled-tower.md) supplies the subfield $K_q=\bigcup_{i\ge 0}E_i$ and the rule for adjoining elements of degree prime to $q$.
- [Ziegler's definitions by $q$-th powers](ziegler-qth-power-definability.md) defines $\mathbb F_p[t]$ in the resulting field using $u_e$ as a parameter.
- [Primitive element theorem for finite separable field extensions](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md) writes $H=K_q(a)$ for some $a\in H$. The coefficients of the minimal polynomial of $a$ over $K_q$ lie in some stage of the tower, so $[E_i(a):E_i]=[H:K_q]$ at every sufficiently late stage. If $q$ does not divide this degree, a sufficiently late occurrence of $a$ in the enumeration forces $a$ into the next stage, and hence into $K_q$.

## Sources

- B. Tyrrell, “Finite undecidability in NIP fields,” *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; [arXiv:2210.12729v4](https://arxiv.org/pdf/2210.12729v4), §3, Proposition 3.1 and its proof, pp. 4 and 6–7 of the arXiv version.
