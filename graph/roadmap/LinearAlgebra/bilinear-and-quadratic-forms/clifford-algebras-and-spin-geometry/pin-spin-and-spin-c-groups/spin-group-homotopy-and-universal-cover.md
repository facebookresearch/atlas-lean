# Connectedness and simple connectedness of Spin(n) and Spin^+(p, q)

For $n \ge 3$, $\mathrm{Spin}(n)$ is the unique simply connected universal double cover of $\mathrm{SO}(n)$, while in general signature $(p, q)$ the homotopy type of $\mathrm{Spin}^+(p, q)$ is controlled by its maximal compact subgroup $\bigl(\mathrm{Spin}(p) \times \mathrm{Spin}(q)\bigr)/\{\pm(1, 1)\}$.

Let $p, q \ge 0$ with $n = p + q \ge 1$.

1. **Euclidean case ($q = 0$):**
   - For $n = 1$, $\mathrm{Spin}(1) \cong \{\pm 1\}$ is discrete of order $2$.
   - For $n \ge 2$, $\mathrm{Spin}(n)$ is compact and path-connected (with $\mathrm{Spin}(2) \cong S^1$ having $\pi_1(\mathrm{Spin}(2)) \cong \mathbb{Z}$).
   - For $n \ge 3$, $\mathrm{Spin}(n)$ is **simply connected** ($\pi_1(\mathrm{Spin}(n)) = 0$), and $\widetilde{\operatorname{Ad}} : \mathrm{Spin}(n) \to \mathrm{SO}(n)$ is the universal covering homomorphism (hence $\pi_1(\mathrm{SO}(n)) \cong \mathbb{Z}/2\mathbb{Z}$).
2. **Indefinite signature ($p, q \ge 1$):** The maximal compact subgroup of $\mathrm{Spin}^+(p, q)$ is

$$
K_{p, q} = \bigl(\mathrm{Spin}(p) \times \mathrm{Spin}(q)\bigr) / \{\pm(1, 1)\},
$$

onto which $\mathrm{Spin}^+(p, q)$ deformation-retracts (Cartan–Iwasawa–Malcev decomposition). Consequently, $\mathrm{Spin}^+(p, q)$ is simply connected if and only if $\max(p, q) \ge 3$ and $\min(p, q) \le 1$ (for instance $\mathrm{Spin}^+(1, 3) \cong \mathrm{SL}(2, \mathbb{C})$); when both $p \ge 3$ and $q \ge 3$, $\pi_1(\mathrm{Spin}^+(p, q)) \cong \mathbb{Z}/2\mathbb{Z}$.

## Expansion

A proof requires establishing the following topological and Lie-theoretic prerequisites before decomposing into leaf theorem pages:

1. **Long exact homotopy sequence of a fibration:** Applied to the fiber bundle $\mathrm{Spin}(n - 1) \to \mathrm{Spin}(n) \to S^{n-1}$ ($n \ge 4$) to deduce $\pi_1(\mathrm{Spin}(n)) = 0$ inductively from the base case $\mathrm{Spin}(3) \cong S^3$.
2. **Covering-space classification of fundamental groups:** Computing $\pi_1(\mathrm{SO}(n)) \cong \mathbb{Z}/2\mathbb{Z}$ ($n \ge 3$) from the simply connected $2$-fold cover $\widetilde{\operatorname{Ad}} : \mathrm{Spin}(n) \to \mathrm{SO}(n)$ and uniqueness of universal covers.
3. **Cartan–Iwasawa–Malcev decomposition:** Existence of a strong deformation retraction of $\mathrm{Spin}^+(p, q)$ onto its maximal compact subgroup $K_{p, q} = (\mathrm{Spin}(p) \times \mathrm{Spin}(q))/\{\pm(1, 1)\}$, reducing $\pi_1(\mathrm{Spin}^+(p, q))$ to $\pi_1(K_{p, q})$.

## Depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [A simply connected smooth covering of a Lie group is a Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-groups-as-smooth-manifolds/lie-group-covering-group.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [Low-dimensional isomorphism Spin(3) ≅ SU(2)](low-dimensional-isomorphism-spin3-su2.md)
- [A simply connected smooth covering of a Lie group is a Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-groups-as-smooth-manifolds/lie-group-covering-group.md)
- [Uniqueness of simply connected covering groups](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-groups-as-smooth-manifolds/exists-unique-mul-equiv.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147) and Ch. 22 (pp. 225–244).
- F. R. Harvey, *Spinors and Calibrations*, Perspectives in Mathematics 9, Academic Press, 1990, Ch. 10 (Spin groups in indefinite signatures).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 1.
