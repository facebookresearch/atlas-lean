# Cauchy character identity in unequal rank

Let $1\le m<n$, let $D_n\in\mathrm{GL}_n(\mathbb C)$ and $D_m\in\mathrm{GL}_m(\mathbb C)$, and let $r$ be a nonnegative integer. For an integer tuple $J=(j_1,\ldots,j_m)$ with $j_1\ge\cdots\ge j_m\ge 0$, put $|J|=j_1+\cdots+j_m$ and $(J,0)=(j_1,\ldots,j_m,0,\ldots,0)\in\mathbb Z^n$. Let $\chi_J$ and $\chi_{(J,0)}$ be the characters of the irreducible [algebraic representations](../../lie-and-topological-representations/schur-weyl-duality/algebraic-representation.md) of $\mathrm{GL}_m(\mathbb C)$ and $\mathrm{GL}_n(\mathbb C)$ indexed by the [dominant weights](../../lie-and-topological-representations/schur-weyl-duality/dominant-integral-weights.md) $J$ and $(J,0)$. For a finite-dimensional complex vector space $V$, the $r$-th symmetric power $S^rV$ is the [quotient](../../../Algebra/modules/quotient-module.md) of $V^{\otimes r}$ by the span of the differences $v_1\otimes\cdots\otimes v_r-v_{\sigma(1)}\otimes\cdots\otimes v_{\sigma(r)}$ for $\sigma\in S_r$, and an operator $A$ on $V$ induces $S^r(A)$ on $S^rV$ from $A^{\otimes r}$. Let $S^r(D_n\otimes D_m)$ be the operator induced in this way by $D_n\otimes D_m$ on $S^r(\mathbb C^n\otimes\mathbb C^m)$. Then

$$
\sum_{\substack{j_1\ge\cdots\ge j_m\ge 0\\ |J|=r}}
\chi_{(J,0)}(D_n)\chi_J(D_m)
=
\operatorname{tr}\bigl(S^r(D_n\otimes D_m)\bigr).
$$

## Depends on

- [Algebraic representations of the general linear group](../../lie-and-topological-representations/schur-weyl-duality/algebraic-representation.md)
- [Determinant twists for dominant integral weights](../../lie-and-topological-representations/schur-weyl-duality/dominant-integral-weights.md)

## Proof depends on

- [$(\mathrm{GL}_m, \mathrm{GL}_n)$ duality on symmetric algebras of tensor products](../../lie-and-topological-representations/schur-weyl-duality/gl-m-gl-n-howe-duality.md)

## Expansion

- Prove that in the decomposition $S(\mathbb C^m\otimes\mathbb C^n)\cong\bigoplus_\lambda V_m^\lambda\otimes V_n^\lambda$ the summand indexed by $\lambda$ lies in the homogeneous component of degree $|\lambda|$ (not covered in Cogdell, 2004, Lecture 7).

## Sources

- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL(n)*, in *Lectures on Automorphic L-functions*, Fields Institute Monographs 20, American Mathematical Society, 2004; [author's version](https://people.math.osu.edu/cogdell.1/fields-www.pdf), Lecture 7, §3.
