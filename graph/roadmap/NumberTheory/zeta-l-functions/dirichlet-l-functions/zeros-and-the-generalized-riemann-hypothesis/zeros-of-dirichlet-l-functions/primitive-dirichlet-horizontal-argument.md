# Horizontal argument change and real zeros of an auxiliary function

Let $\chi$ be a primitive complex Dirichlet character modulo an integer $q>1$ and
$\tau\in\{\chi,\overline\chi\}$. Take real $\sigma_1>1$ and $T>0$ such that no zero of
$L(s,\chi)$ with $0<\operatorname{Re}s<1$ has imaginary part $T$ or $-T$.
For a positive integer $m$, put

$$
f_m(z)=\frac{L(z+iT,\tau)^m+L(z-iT,\overline\tau)^m}{2},\qquad z\in\mathbb C.
$$

On the real axis $f_m(\sigma)=\operatorname{Re}(L(\sigma+iT,\tau)^m)$.
Let $\Delta_j$ denote the net change in a continuous argument of $L(\sigma+iT,\tau)^j$
as $\sigma$ runs from $\sigma_1$ to $1/2$, for $j=1,m$. Define $n_m$ by

$$
n_m=\left\lfloor\frac{|\Delta_m|}{\pi}\right\rfloor.
$$

There are at least $n_m$ distinct zeros of $f_m$ on the real interval $[1/2,\sigma_1]$, and

$$
\frac{n_m}{m}\le\frac{|\Delta_1|}{\pi}<\frac{n_m+1}{m}.
$$

## Depends on

- [Dirichlet character of a given modulus](../../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md)
- [The open critical strip](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Argument of a complex number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md)

## Proof depends on

- [Zeros of a primitive Dirichlet L-function have real part less than one](re-lt-one-of-lfunction-eq-zero.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- M. A. Bennett, G. Martin, K. O’Bryant and A. Rechnitzer, *Counting Zeros of Dirichlet L-Functions*, Mathematics of Computation 90 (2021), [arXiv:2005.02989v1](https://arxiv.org/abs/2005.02989v1), §2 before (2.2) and after (2.5) for the height and character conventions; §4.1, Definition 4.1 and Lemma 4.2 with its proof for the distinct points.
