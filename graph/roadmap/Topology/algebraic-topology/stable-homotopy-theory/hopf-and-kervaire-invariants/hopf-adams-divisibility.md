# The Adams–Atiyah divisibility obstruction

Fix an integer $k\ge 1$ and a based continuous map $f:S^{4k-1}\to S^{2k}$.
For its mapping cone $C_f$, write $i:S^{2k}\to C_f$ and $q:C_f\to S^{4k}$
for the inclusion of the bottom sphere and its collapse, respectively.
In reduced complex $K$-theory let $u$ be any lift along $i^*$ of a generator
on $S^{2k}$, and let $v$ be the pullback along $q^*$ of a generator on
$S^{4k}$. Use either sign convention for the integral Hopf invariant $H(f)$.

For $r=2,3$ the Adams operation satisfies

$$
\psi^r(v)=r^{2k}v,\qquad \psi^r(u)=r^k u+c_r v
$$

for integers $c_r$. Their coefficients satisfy

$$
c_2\equiv H(f)\pmod 2,\qquad
2^k(2^k-1)c_3=3^k(3^k-1)c_2.
$$

If $c_2$ is odd, then $2^k\mid 3^k-1$ and $k\in\{1,2,4\}$.

## Depends on

- [The topological mapping cone](../../../not-yet-classified/mapping-cone/mapping-cone.md)
- [Integral Hopf invariant](hopf-invariant.md)
- [Complex topological K-theory in degree zero](../complex-k-theory.md)
- [Adams operations in complex K-theory](complex-k-adams-operations.md)

## Proof depends on

- [The Hopf invariant as a square in the K-theory of the cone](hopf-cone-k-square.md)

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, Chapter 24, p. 203 (attribution), §5, pp. 213–214 (prime congruence), and §6, p. 216, proof of the first theorem. The theorem there is stated for $H(f)=\pm1$; the coefficient comparison and the divisibility step in its proof use the oddness of $c_2$.
