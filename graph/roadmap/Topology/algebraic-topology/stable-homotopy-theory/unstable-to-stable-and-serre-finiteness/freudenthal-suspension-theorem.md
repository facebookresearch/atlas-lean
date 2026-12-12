# Freudenthal suspension theorem

For an $(r-1)$-connected pointed CW complex $X$ ($r \ge 1$), the suspension homomorphism $E \colon \pi_q(X) \to \pi_{q+1}(\Sigma X)$ is an isomorphism for $1 \le q < 2r - 1$ and a surjection for $q = 2r - 1$. In particular, for spheres $S^n$ ($n \ge 1$), $\pi_{n+k}(S^n) \to \pi_{n+k+1}(S^{n+1})$ is an isomorphism for $n \ge k + 2$ and a surjection for $n = k + 1$.

Let $(X, x_0)$ be a CW complex based at a $0$-cell $x_0$, and assume $X$ is $(r - 1)$-connected for an integer $r \ge 1$ (meaning $X$ is path-connected and $\pi_i(X, x_0) = 0$ for all $1 \le i \le r - 1$). Decompose the reduced suspension $\Sigma X = C_+ X \cup_X C_- X$ as the union of its upper and lower reduced cones intersecting along $X$. Both $(C_+ X, X)$ and $(C_- X, X)$ are $r$-connected CW pairs. Applying homotopy excision to the triad $(\Sigma X; C_+ X, C_- X)$ with $m = n = r$ and identifying $\pi_q(X) \cong \pi_{q+1}(C_+ X, X)$ via the pair long exact sequence yields:

1. $E \colon \pi_q(X, x_0) \to \pi_{q+1}(\Sigma X, *)$ is an isomorphism for all $1 \le q < 2r - 1$ and a surjection for $q = 2r - 1$.
2. Taking $X = S^n$ ($n \ge 1$, which is $(n - 1)$-connected so $r = n$) and writing $q = n + k$ ($k \ge 0$):

$$
E \colon \pi_{n+k}(S^n) \longrightarrow \pi_{n+k+1}(S^{n+1})
$$

is an isomorphism whenever $n + k < 2n - 1$, i.e. $n \ge k + 2$, and a surjection when $n = k + 1$. Therefore the groups $\pi_{n+k}(S^n)$ stabilize for $n \ge k + 2$ to the $k$-th stable homotopy group of spheres $\pi_k^s$.

## Depends on

- [Suspension homomorphism on homotopy groups](suspension-homomorphism.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Cone on a topological space](../../homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space-and-give-0.md)

## Proof depends on

- [Suspension homomorphism on homotopy groups](suspension-homomorphism.md)
- [Blakers–Massey homotopy excision theorem](homotopy-excision-theorem.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [n-connected pair of spaces](../../homotopy-theory/higher-homotopy-groups/n-connected-pair.md)

## Sources

- H. Freudenthal, [“Über die Klassen der Sphärenabbildungen I. Große Dimensionen”](https://www.numdam.org/item/CM_1938__5__299_0/), *Compositio Mathematica* **5** (1938), 299–314.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.2, Corollary 4.24, p. 360.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 11, Section 2, p. 83.
