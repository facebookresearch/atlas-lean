# Relative rough-multiple density for large largest prime factors

Let $A\subseteq\mathbb Z_{\ge 2}$ be a finite primitive set, let $n>1$ be an integer outside $A$, and put $q=P(n)$ and $A_n=A\cap L_n$. For $B\subseteq\mathbb Z_{\ge 2}$ write $L_B=\bigcup_{a\in B}L_a$. For a set $S$ of positive integers, write $d(S)=\lim_{x\to\infty}x^{-1}\#\{j\in S:j\le x\}$ for its natural density when the limit exists. With natural logarithms and the Euler–Mascheroni constant $\gamma$, put $\mu_x=e^\gamma\log x\prod_{\ell<x,\,\ell\text{ prime}}(1-1/\ell)$ for real $x>1$, taking the empty product to be $1$. For each prime $s$, set $m_s=\inf_{\ell\ge s,\,\ell\text{ prime}}\mu_\ell$ and $M_s=\sup_{x\ge s}\mu_x$. Set $r_s=M_s/m_s$ for odd primes $s$ and $r_2=r_3$. If $0<v<1$ and $a<P(a)^{1+v}$ for all $a\in A_n$, then the natural densities in the following inequality exist and satisfy

$$
d(L_{A_n})\le\sqrt v\,r_q\,d(L_n).
$$

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Lichtman’s set of rough multiples](lichtman-rough-multiples.md)

## Proof depends on

- [Disjointness of shifted rough-multiple sets](lichtman-shifted-multiples-disjoint.md)
- [Explicit Mertens third theorem](../prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md)

## Sources

- J. D. Lichtman, "A proof of the Erdős primitive set conjecture", Forum of Mathematics, Pi 11 (2023), e18, doi:10.1017/fmp.2023.16, Proposition 3.3, p. 9; equation (8) and Lemma 2.4, pp. 6–7, for the Mertens normalization and envelopes.
