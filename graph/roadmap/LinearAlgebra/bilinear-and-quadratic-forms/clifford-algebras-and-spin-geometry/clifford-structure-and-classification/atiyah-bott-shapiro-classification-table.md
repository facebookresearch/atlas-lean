# Atiyah–Bott–Shapiro classification of real and complex Clifford algebras

Every real Clifford algebra $C\ell(p, q)$ is isomorphic to a matrix algebra or direct product of two matrix algebras over $\mathbb{R}$, $\mathbb{C}$, or $\mathbb{H}$ determined by $p - q \bmod 8$, and the Wedderburn type of $\mathbb{C}\ell_n$ depends only on $n \bmod 2$.

For integers $p, q \ge 0$, set $n = p + q$ and work in the positive-square convention $v^2 = +Q_{p, q}(v)$ (note that Lawson–Michelsohn's opposite sign convention swaps $p$ and $q$, sending $p - q \bmod 8$ to $q - p \bmod 8$).

1. **Complex classification (mod 2):** For every $m \ge 0$,

$$
\mathbb{C}\ell_{2m} \cong M_{2^m}(\mathbb{C}), \qquad \mathbb{C}\ell_{2m+1} \cong M_{2^m}(\mathbb{C}) \oplus M_{2^m}(\mathbb{C}).
$$

2. **Real classification (mod 8):** The algebra $C\ell(p, q)$ is isomorphic to the matrix algebra given by $p - q \bmod 8$:

| $p - q \bmod 8$ | $C\ell(p, q)$ ($n = p + q$) | Base cases ($n \le 4$) |
|---|---|---|
| $0$ | $M_{2^{n/2}}(\mathbb{R})$ | $C\ell(0,0) \cong \mathbb{R}$, $C\ell(1,1) \cong M_2(\mathbb{R})$, $C\ell(2,2) \cong M_4(\mathbb{R})$ |
| $1$ | $M_{2^{(n-1)/2}}(\mathbb{R}) \oplus M_{2^{(n-1)/2}}(\mathbb{R})$ | $C\ell(1,0) \cong \mathbb{R} \oplus \mathbb{R}$, $C\ell(2,1) \cong M_2(\mathbb{R}) \oplus M_2(\mathbb{R})$ |
| $2$ | $M_{2^{n/2}}(\mathbb{R})$ | $C\ell(2,0) \cong M_2(\mathbb{R})$, $C\ell(3,1) \cong M_4(\mathbb{R})$ |
| $3$ | $M_{2^{(n-1)/2}}(\mathbb{C})$ | $C\ell(3,0) \cong M_2(\mathbb{C})$ |
| $4$ | $M_{2^{n/2 - 1}}(\mathbb{H})$ | $C\ell(4,0) \cong M_2(\mathbb{H})$, $C\ell(0,4) \cong M_2(\mathbb{H})$ |
| $5$ | $M_{2^{(n-3)/2}}(\mathbb{H}) \oplus M_{2^{(n-3)/2}}(\mathbb{H})$ | $C\ell(0,3) \cong \mathbb{H} \oplus \mathbb{H}$ |
| $6$ | $M_{2^{n/2 - 1}}(\mathbb{H})$ | $C\ell(0,2) \cong \mathbb{H}$, $C\ell(1,3) \cong M_2(\mathbb{H})$ |
| $7$ | $M_{2^{(n-1)/2}}(\mathbb{C})$ | $C\ell(0,1) \cong \mathbb{C}$ |

3. **Even subalgebra reduction:** For $p \ge 1$, $C\ell^+(p, q) \cong C\ell(q, p - 1)$, and for $q \ge 1$, $C\ell^+(p, q) \cong C\ell(p, q - 1)$; for complex algebras ($n \ge 1$), $\mathbb{C}\ell_n^+ \cong \mathbb{C}\ell_{n-1}$.

## Depends on

- [Multivector grade projection in a Clifford algebra](multivector-grade-projection.md)

## Proof depends on

- [Real and complex Clifford algebra periodicity isomorphisms](clifford-periodicity-isomorphisms.md)
- [Volume element and center of a nondegenerate Clifford algebra](clifford-volume-element-and-center.md)

## Sources

- M. F. Atiyah, R. Bott, and A. Shapiro, [*Clifford modules*](https://doi.org/10.1016/0040-9383(64)90003-5), Topology 3, Suppl. 1 (1964), 3–38, Part I.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 16 (pp. 205–218).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 15 (pp. 123–139).
