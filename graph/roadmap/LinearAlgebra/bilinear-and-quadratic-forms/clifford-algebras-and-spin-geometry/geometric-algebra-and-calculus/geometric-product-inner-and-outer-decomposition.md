# Inner and outer decomposition of the geometric product

Let $K$ be a field of characteristic different from two and $Q$ a quadratic form on a $K$-vector space $V$, not necessarily finite-dimensional, with Clifford algebra $C\ell(V, Q)$ under the convention $a^2 = Q(a)$ for embedded vectors $a \in V$. Write $B(a, b) = \frac{1}{2}(Q(a + b) - Q(a) - Q(b))$, and let $\Phi : C\ell(V, Q) \to \Lambda(V)$ be the canonical linear isomorphism onto the exterior algebra. Define the grade projections $\langle \cdot \rangle_k$, the outer product $X \wedge Y$ and the contraction $a \lrcorner X$ of a multivector by a vector $a$ by transporting through $\Phi$ the grade projections of $\Lambda(V)$, its multiplication, and its contraction by $B(a, \cdot)$; $X$ has grade $r$ when $\Phi(X) \in \Lambda^r V$.

1. For $X, Y$ of grades $r, s$, $\langle XY \rangle_{r+s} = X \wedge Y$.
2. **Vector–vector decomposition.** For vectors $a, b \in V$,

    $$a b = B(a, b) + a \wedge b,$$

    where $\langle ab \rangle_0 = B(a, b) = \frac{1}{2}(ab + ba)$ and $\langle ab \rangle_2 = \frac{1}{2}(ab - ba)$. Moreover $a$ and $b$ commute if and only if they are linearly dependent, if and only if $a \wedge b = 0$, and they anticommute if and only if they are $Q$-orthogonal.
3. **Vector–$r$-vector decomposition.** For a vector $a$ and $X$ of grade $r \ge 0$,

    $$a X = a \lrcorner X + a \wedge X,$$

    with $\langle aX \rangle_{r-1} = a \lrcorner X = \frac{1}{2}\bigl(aX - (-1)^r X a\bigr)$ (here $r - 1$ is read as $0$ when $r = 0$, and $a \lrcorner X = 0$ for $r = 0$), $\langle aX \rangle_{r+1} = a \wedge X = \frac{1}{2}\bigl(aX + (-1)^r X a\bigr)$, and $\langle aX \rangle_k = 0$ for every other $k$.

## Related topics

- [Multivector grade projection in a Clifford algebra](../clifford-structure-and-classification/multivector-grade-projection.md): for a finite-dimensional quadratic space, transporting the grading of the exterior algebra through $\Phi_Q$ defines the grade-$k$ subspaces and the grade projections of the Clifford algebra.

## Sources

- D. Hestenes, H. Li and A. Rockwood, *New Algebraic Tools for Classical Geometry*, §1.2, pp. 3–7, <https://davidhestenes.net/geocalc/pdf/CompGeom-ch1.pdf>, for finite-dimensional real geometric algebra: (1.4)–(1.13) for the decomposition and grade projections, (1.26) and (1.29) for the parity signs, and the paragraph after Fig. 1.1 for the exterior product and linear dependence. The formulas over any field with two invertible and no dimension bound, their identification with transported exterior multiplication and contraction, the expansion $aX = a \lrcorner X + a \wedge X$ with no components in other grades, and the two equivalences for vectors in this generality are derived here.
- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 1.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 4, §4.1 (p. 85).
- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 6.
