# Volume element and center of a nondegenerate Clifford algebra

For a nondegenerate finite-dimensional quadratic space over a field of characteristic not two, the product of an orthogonal basis defines a volume element whose square determines the signed discriminant, the simplicity, and the center of the Clifford algebra.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, and let $(V, Q)$ be a nondegenerate quadratic space of dimension $n \ge 1$ over $K$ with orthogonal basis $e_1, \dots, e_n$ ($Q(e_i) = a_i \in K^\times$, $B_Q(e_i, e_j) = 0$ for $i \ne j$). Define the **volume element** (pseudoscalar) $\omega = e_1 e_2 \cdots e_n \in C\ell^{(n)}(V, Q)$.

1. **Square and signed discriminant:** The volume element satisfies

$$
\omega^2 = (-1)^{n(n-1)/2} \prod_{i=1}^n a_i \in K^\times,
$$

whose class in $K^\times / (K^\times)^2$ is the signed discriminant $d_\pm(Q)$ of $(V, Q)$, independent of the choice of orthogonal basis. Over $\mathbb{R}$ with signature $(p, q)$ ($n = p + q$, $e_i^2 = +1$ for $i \le p$ and $-1$ for $i > p$), this gives $\omega^2 = (-1)^{(p-q)(p-q-1)/2}$.

2. **Commutation with vectors:** For every $v \in V$, $\omega v = (-1)^{n-1} v \omega$. Hence $\omega$ commutes with every element of $C\ell^+(V, Q)$ for all $n$, lies in the center $Z(C\ell(V, Q))$ when $n$ is odd, and anticommutes with $C\ell^-(V, Q)$ when $n$ is even.
3. **Simplicity and center:**
   - If $n$ is even, $C\ell(V, Q)$ is a **central simple** $K$-algebra with center $Z(C\ell(V, Q)) = K \cdot 1$, while $Z(C\ell^+(V, Q)) = K \oplus K\omega \cong K[t]/(t^2 - \omega^2)$.
   - If $n$ is odd, $Z(C\ell(V, Q)) = K \oplus K\omega \cong K[t]/(t^2 - \omega^2)$, while $C\ell^+(V, Q)$ is a **central simple** $K$-algebra with center $Z(C\ell^+(V, Q)) = K \cdot 1$. Moreover, when $\omega^2 \in (K^\times)^2$, the central idempotents $e_\pm = \frac{1}{2}(1 \pm \omega/\sqrt{\omega^2})$ split $C\ell(V, Q) \cong C\ell^+(V, Q) \times C\ell^+(V, Q)$.

## Depends on

- [Multivector grade projection in a Clifford algebra](multivector-grade-projection.md)

## Proof depends on

- [Multivector grade projection in a Clifford algebra](multivector-grade-projection.md)

## Sources

- T. Y. Lam, [*Introduction to Quadratic Forms over Fields*](https://doi.org/10.1090/gsm/067), Graduate Studies in Mathematics 67, American Mathematical Society, 2005, Ch. 5 (Clifford algebras).
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 15 (pp. 123–139).
