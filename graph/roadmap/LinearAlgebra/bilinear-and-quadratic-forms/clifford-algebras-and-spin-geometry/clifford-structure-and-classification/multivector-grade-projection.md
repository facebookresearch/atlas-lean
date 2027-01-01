# Multivector grade projection in a Clifford algebra

Let $K$ be a field of characteristic other than two, $V$ a $K$-vector space of any dimension and $Q$ a quadratic form on $V$, possibly degenerate. Write $C\ell(V,Q)$ for the Clifford algebra with $v^2=Q(v)\,1$ and $\Lambda(V)$ for the exterior algebra. The polar form is $B_Q(u,v)=\tfrac12(Q(u+v)-Q(u)-Q(v))$.

The canonical vector-space isomorphism $\Phi_Q:C\ell(V,Q)\to\Lambda(V)$ sends $1$ to $1$ and takes left multiplication by $v\in V$ to the operator

$$
c_v(w)=v\wedge w+i_{B_Q(v,\cdot)}(w),
$$

where $i$ denotes left interior multiplication by the indicated linear functional.

For each integer $k\ge 0$, let $p_k$ be the [degree projection](../../../../RingTheory/algebras-and-differentials/de-rham-complexes-and-connections/de-rham/projection.md) from $\Lambda(V)$ to $\Lambda^k V$ and $j_k$ the inclusion of that exterior power. The **grade-$k$ projection** is the $K$-linear endomorphism of $C\ell(V,Q)$ given by

$$
\langle x\rangle_k=\Phi_Q^{-1}\bigl(j_k(p_k(\Phi_Q(x)))\bigr).
$$

Thus the projected multivector lies in the **$k$-vector subspace** $C\ell^{(k)}(V,Q)=\Phi_Q^{-1}(\Lambda^k V)$, viewed inside the Clifford algebra.

## Remarks

The source's claims beyond the statement above. The following properties are separate results in `MathlibExt.LinearAlgebra.CliffordAlgebra.GradeProjection`:

- The Chevalley operator satisfies $c_v^2=Q(v)\,\mathrm{id}_{\Lambda(V)}$. For pairwise $B_Q$-orthogonal vectors $v_1,\ldots,v_k$, the isomorphism sends $v_1\cdots v_k$ to $v_1\wedge\cdots\wedge v_k$, including the empty product (`equivExterior_chevalley_action` and `equivExterior_prod_of_pairwise_orthogonal`).
- If $n=\dim_K V$ is finite, the grades above $n$ vanish and $C\ell(V,Q)=\bigoplus_{k=0}^n C\ell^{(k)}(V,Q)$ as vector spaces. The projection fixes its own summand and kills the others. The [even subalgebra and odd subspace](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/even-odd-eq-parity-piece.md) are the direct sums of the even and odd grades, respectively (`grade_decomposition`).
- In finite dimension, the [grade involution](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/grade-involution-even-odd.md), reversion and Clifford conjugation act on $C\ell^{(k)}(V,Q)$ by the respective scalars $(-1)^k$, $(-1)^{k(k-1)/2}$ and $(-1)^{k(k+1)/2}$ (`grade_involutions`).

## Sources

- N. Bourbaki, *Éléments de mathématique: Algèbre, Chapitre 9*, Springer, 2007, §9 (Algèbres de Clifford).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 3 (pp. 33–49) and Ch. 14 (pp. 188–194).
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton Mathematical Series 38, Princeton University Press, 1989, Ch. I (pp. 7–76; note Lawson–Michelsohn use $v^2 = -Q(v)$).
