# Cartan–Dieudonné theorem on reflection generation of orthogonal groups

Over any field of characteristic not two, every isometry of a finite-dimensional nondegenerate quadratic space $(V,Q)$ is a composition of at most $\dim V$ hyperplane reflections, with the determinant determined by the parity of the number of reflections.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a nondegenerate quadratic space of finite dimension $n = \dim_K V \ge 0$, and write $\mathrm{O}(V, Q) = \{\varphi \in \mathrm{GL}(V) : Q(\varphi(v)) = Q(v) \text{ for all } v \in V\}$ and $\mathrm{SO}(V, Q) = \{\varphi \in \mathrm{O}(V, Q) : \det(\varphi) = 1\}$.

**Theorem (Cartan–Dieudonné).** Every orthogonal transformation $\varphi \in \mathrm{O}(V, Q)$ can be written as a product

$$
\varphi = \tau_{u_1} \circ \tau_{u_2} \circ \cdots \circ \tau_{u_k}
$$

of $k \le n$ hyperplane reflections along anisotropic vectors $u_1, \dots, u_k \in V$ ($Q(u_i) \ne 0$), with the empty product representing $\mathrm{id}_V$ when $k = 0$. Here $\tau_u(v) = v - \frac{2B(u,v)}{Q(u)}\,u$ is the hyperplane reflection along an anisotropic $u$, where $B$ is the symmetric bilinear form with $B(v,v) = Q(v)$.

Moreover:

1. **Determinant parity:** $\det(\varphi) = (-1)^k$ for every factorization of $\varphi$ into $k$ hyperplane reflections, so $\varphi \in \mathrm{SO}(V, Q)$ if and only if $\varphi$ is a product of an even number of hyperplane reflections (at most $2\lfloor n/2 \rfloor$).
2. **Sharpness:** The bound $k \le n$ is sharp for every $n \ge 0$, attained by $-\mathrm{id}_V$ (which equals the product of the $n$ reflections along any orthogonal basis of $(V, Q)$ and cannot be expressed with fewer than $n$ reflections).

## Sources

- É. Cartan, *Leçons sur la théorie des spineurs*, Hermann, Paris, 1938 (English transl. *The Theory of Spinors*, Dover, 1981).
- J. Dieudonné, *Sur les groupes classiques*, Hermann, Paris, 1948.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67, AMS, 2005 (not read; unverified).
- W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften 270, Springer, 1985 (not read; unverified).

The reflection bound, determinant parity, even-length characterization and sharpness at the negative identity are proved in the linked declaration.
