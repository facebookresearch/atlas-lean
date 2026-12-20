# Relative critical exponent of a power of the homogeneous maximal ideal

Let $K$ be a field of prime characteristic $p$ with $[K:K^p]<\infty$. For integers $n,d\ge 1$, put $R=K[x_1,\ldots,x_n]$, $\mathfrak m=(x_1,\ldots,x_n)$ and $A=\mathfrak m^d$, the ordinary ideal power. Fix an integer $n\le k\le d$. Choose positive integers $u_1,\ldots,u_n$ with sum $k$, and write $D(u)=(x_1^{u_1},\ldots,x_n^{u_n})$.

For an ideal $J$ and $q=p^e$, write $J^{[q]}=(g^q:g\in J)$. For an integer $a\ge 0$ with base-$p$ digits $a_j$, the **integer Frobenius power** is $A^{[a]}=\prod_{j\ge 0}(A^{a_j})^{[p^j]}$, with $A^{[0]}=R$. Only nonzero digits contribute factors. For each $e\ge 1$, define

$$\mu_e(u)=\max\{a\in\mathbb Z_{\ge 0}:A^{[a]}\not\subseteq D(u)^{[p^e]}\}.$$

The **relative critical exponent** is $\operatorname{crit}(A,D(u))=\lim_{e\to\infty}\mu_e(u)/p^e$.

Let $\rho_d(b)$ be the unique integer in $\{1,\ldots,d\}$ congruent to $b$ modulo $d$. Let $s$ be the first integer $e\ge 1$ for which $\rho_d(kp^e)<n$; if there is no such $e$, set $s=\infty$. Hernández, Teixeira and Witt give the following formula:

- If $s<\infty$, then $\operatorname{crit}(A,D(u))=k/d-\rho_d(kp^s)/(dp^s)$.
- If $s=\infty$, then $\operatorname{crit}(A,D(u))=k/d$.

Thus the critical exponent depends on the sum $k$, not on how that sum is distributed among the variables.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md): here $K^p$ denotes the subfield of $p$th powers, and the degree over that subfield is finite.
- [Sum, intersection and product of two ideals](../../../operations-on-ideals/sum-intersection-product-of-ideals.md) supplies the ordinary ideal multiplication used for $\mathfrak m^d$ and for the powers indexed by the digits $a_j$.
- [Frobenius power of an ideal](../bracket-power.md) gives the bracket operation at a power of $p$; in particular $D(u)^{[q]}=(x_1^{qu_1},\ldots,x_n^{qu_n})$.

## Proof depends on

- Lemma 3.10 gives $\lfloor(kp^e-n)/d\rfloor$ as the largest $a$ for which the ordinary power $A^a$ is not contained in $D(u)^{[p^e]}$.
- Lemma 3.12 identifies $\mu_e(u)$ with that ordinary-power maximum provided $\rho_d(kp^j)\ge n$ for every $1\le j<e$.
- At a finite first failure $s$, Proposition 2.4 uses a monomial $x^{p^su-v}\in A^{[\mu_s(u)]}$ with $v$ positive to bound $\mu_{s+t}(u)$ below by $p^t\mu_s(u)+\min\{p^t-1,\mu_t(v)\}$ for $t\ge 1$.
- Proposition 3.3 gives $\mu_t(v)=p^t-1$ for the auxiliary vector in that bound, since its coordinate sum is $d+\rho_d(kp^s)$ and lies between $d$ and $d+n-1$.
- Proposition 2.2 supplies the matching upper bound $\mu_{s+t}(u)\le p^t\mu_s(u)+p^t-1$.

## Expansion

A formal proof still needs the comparison between ordinary and integer Frobenius powers before the first small residue, and the monomial bounds that determine the limit after it.

## Related results

- [Generators and iteration of Frobenius powers](../generators-and-iteration.md), from [#35416](https://github.com/facebookresearch/atlas-lean/pull/35416), describes bracket powers at successive powers of $p$; it does not compute this relative exponent.

## Sources

- Daniel J. Hernández, Pedro Teixeira and Emily E. Witt, [*Frobenius powers of some monomial ideals*](https://doi.org/10.1016/j.jpaa.2019.04.015), *Journal of Pure and Applied Algebra* **224** (2020), no. 1, 66–85; Zbl 1453.13020. Locators for [arXiv:1808.09508v1](https://arxiv.org/abs/1808.09508v1): conventions and integer Frobenius powers, pp. 3–4; relative critical exponent, p. 4; Propositions 2.2 and 2.4 and Notation 2.3, p. 5; Proposition 3.3 and Setup 3.5, p. 6; Theorem 3.6 and Lemma 3.10, p. 7; Lemma 3.12 and proof of Theorem 3.6, p. 8.
