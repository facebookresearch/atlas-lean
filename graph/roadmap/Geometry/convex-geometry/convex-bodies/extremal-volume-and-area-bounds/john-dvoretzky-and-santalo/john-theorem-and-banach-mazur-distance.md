# John's theorem and Banach–Mazur distance to the Euclidean ball

The unit ball $B_2^n$ is the John ellipsoid of a convex body $K \subset \mathbb{R}^n$ if and only if $B_2^n \subseteq K$ and weighted contact points on $\partial K \cap S^{n-1}$ decompose the identity $I_n$, yielding $E \subseteq K \subseteq x_0 + n(E - x_0)$ for any John ellipsoid $E$ centered at $x_0$ (and $\sqrt{n} E$ when $K = -K$).

Let $n \ge 1$ and let $K \subset \mathbb{R}^n$ be a compact convex body containing the unit ball $B_2^n$.

**John's characterization.** $B_2^n$ is the unique John ellipsoid of $K$ if and only if there exist an integer $m$ with $n + 1 \le m \le n(n + 3)/2$ (or $n \le m \le n(n + 1)/2$ pairs $\pm u_i$ when $K = -K$), contact points $u_1, \dots, u_m \in \partial K \cap S^{n-1}$, and positive weights $c_1, \dots, c_m > 0$ such that

$$\sum_{i=1}^m c_i u_i = 0, \qquad \sum_{i=1}^m c_i \langle x, u_i \rangle u_i = x \quad \text{for all } x \in \mathbb{R}^n.$$

(Taking traces forces $\sum_{i=1}^m c_i = n$.)

**Inclusion and Banach–Mazur bounds.** Letting $E = T(B_2^n) + x_0$ be the John ellipsoid of an arbitrary convex body $K \subset \mathbb{R}^n$ with center $x_0$, one has $E \subseteq K \subseteq x_0 + n(E - x_0)$ (sharp for simplices). When $K$ is origin-symmetric ($-K = K$), $E$ is centered at $0$ and

$$E \subseteq K \subseteq \sqrt{n}\, E,$$

so the Banach–Mazur distance from any $n$-dimensional normed space $(\mathbb{R}^n, \|\cdot\|_K)$ to $\ell_2^n$ satisfies $d_{\mathrm{BM}}(K, B_2^n) \le \sqrt{n}$ (sharp for cubes and cross-polytopes).

## Depends on

- [Existence and uniqueness of John's maximal-volume inscribed ellipsoid](john-maximal-volume-ellipsoid.md)

## Proof depends on

- [Existence and uniqueness of John's maximal-volume inscribed ellipsoid](john-maximal-volume-ellipsoid.md)
- [Support function](../../../exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md)

## Sources

- F. John, *Extremum problems with inequalities as subsidiary conditions*, in *Studies and Essays Presented to R. Courant*, Interscience, 1948, 187–204 (reprinted in [*Traces and Emergence of Nonlinear Programming*](https://doi.org/10.1007/978-3-0348-0439-4_9), Birkhäuser, 2014).
- K. Ball, [*Ellipsoids of maximal volume in convex bodies*](https://doi.org/10.1007/BF00182424), Geom. Dedicata 41 (1992), 241–250.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 2, §2.1, Theorem 2.1.3 and Corollary 2.1.4.
