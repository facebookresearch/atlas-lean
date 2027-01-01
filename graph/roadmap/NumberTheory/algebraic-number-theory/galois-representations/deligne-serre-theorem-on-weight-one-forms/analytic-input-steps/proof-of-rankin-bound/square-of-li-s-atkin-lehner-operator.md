# Square of Li's Atkin–Lehner operator at a prime dividing the level once

Let $N=pM$ with $p$ prime, $M\ge 1$ and $p\nmid M$. Let $k\ge 1$ be an integer and let
$\varepsilon_M$ be a Dirichlet character modulo $M$ with $\varepsilon_M(-1)=(-1)^k$.
Write $\varepsilon$ for the character modulo $N$ induced by $\varepsilon_M$.

Choose integers $a,b$ with $pa-Mb=1$ and put $W=\left(\begin{smallmatrix}pa&b\\ N&p\end{smallmatrix}\right)$.
For a complex-valued function $g$ on the upper half-plane, use the normalization

$$
(g\mid V_p^N)(z)=p^{k/2}(Nz+p)^{-k}g\left(\frac{paz+b}{Nz+p}\right).
$$

Here the determinant factor is $p^{k/2}$ rather than the $p^{k-1}$ of the weight-$k$ Atkin–Lehner slash by $W$.
For every cusp form $f\in S_k(N,\varepsilon)$, with the same $W$ in both applications,

$$
(f\mid V_p^N)\mid V_p^N=\varepsilon_M(p)f.
$$

The character value is taken modulo $M$, not modulo $N$.

## Depends on

- [Cusp forms of type $(k,\varepsilon)$ on $\Gamma_0(N)$](type-submodule.md)
- [Atkin–Lehner data](../../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/atkin-lehner-involutions/atkin-lehner-datum.md)
- [Atkin–Lehner slash operator](../../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/atkin-lehner-involutions/al-slash.md)

## Proof depends on

- [The transformation law for cusp forms of type $(k,\varepsilon)$](mem-type-submodule.md)
- [Determinant of an Atkin–Lehner matrix](../../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/atkin-lehner-involutions/det-mat.md)
- [Slash action of a positive scalar matrix](../../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/slash-scalar-nat-cast.md)

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 10 November 2003, §11.1, p. 94 (slash normalization)
  and p. 96, paragraph after Definition 11.1.8 (operator $W_q^M$ and its square), with exponent $1$, lower-left entry
  equal to the level and character induced from the level divided by the prime.
