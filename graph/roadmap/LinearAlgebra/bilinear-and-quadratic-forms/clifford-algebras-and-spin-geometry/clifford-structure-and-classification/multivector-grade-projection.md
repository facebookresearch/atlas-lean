# Multivector grade projection in a Clifford algebra

Transporting the natural $\mathbb{Z}$-grading of the exterior algebra across the canonical vector-space isomorphism $\Phi_Q : C\ell(V, Q) \xrightarrow{\sim} \Lambda(V)$ defines the grade-$k$ subspaces and grade projection operators on a Clifford algebra.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a finite-dimensional quadratic space over $K$ with polar symmetric bilinear form $B_Q(u, v) = \frac{1}{2}(Q(u + v) - Q(u) - Q(v))$, and let $C\ell(V, Q)$ be its Clifford algebra under the positive-square convention $v^2 = Q(v)\cdot 1$ for $v \in V$.

1. **Chevalley–Riesz vector-space isomorphism:** Using left interior multiplication $i_{B_Q(v, \cdot)}$ on the exterior algebra $\Lambda(V)$, the map $v \mapsto (w \mapsto v \wedge w + i_{B_Q(v, \cdot)}(w))$ squares to $Q(v)\,\mathrm{id}_{\Lambda(V)}$ and therefore induces a canonical $K$-linear isomorphism $\Phi_Q : C\ell(V, Q) \xrightarrow{\sim} \Lambda(V)$ satisfying $\Phi_Q(1) = 1$ and $\Phi_Q(v_1 \cdots v_k) = v_1 \wedge \cdots \wedge v_k$ for pairwise $B_Q$-orthogonal vectors $v_1, \dots, v_k \in V$.
2. **Grade-$k$ subspace and projection:** For each integer $k \ge 0$, the **$k$-vector subspace** is $C\ell^{(k)}(V, Q) = \Phi_Q^{-1}(\Lambda^k V)$, yielding the direct-sum decomposition $C\ell(V, Q) = \bigoplus_{k=0}^{\dim V} C\ell^{(k)}(V, Q)$. The **$k$-grade projection** $\langle \cdot \rangle_k : C\ell(V, Q) \to C\ell^{(k)}(V, Q)$ is the corresponding linear projection onto $C\ell^{(k)}(V, Q)$.
3. **Compatibility with $\mathbb{Z}/2$-grading and conjugations:** The even subalgebra and the odd subspace satisfy $C\ell^+(V, Q) = \bigoplus_{k\text{ even}} C\ell^{(k)}(V, Q)$ and $C\ell^-(V, Q) = \bigoplus_{k\text{ odd}} C\ell^{(k)}(V, Q)$. On $C\ell^{(k)}(V, Q)$, the grade involution acts by $\alpha(x) = (-1)^k x$, the reversion by $\tilde{x} = (-1)^{k(k-1)/2} x$, and Clifford conjugation by $\bar{x} = (-1)^{k(k+1)/2} x$.

## Depends on

- [Even Odd eq parity Piece](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/even-odd-eq-parity-piece.md)
- [Grade Involution even Odd](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/grade-involution-even-odd.md)

## Proof depends on

- [Even Odd eq parity Piece](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/even-odd-eq-parity-piece.md)
- [Grade Involution even Odd](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/grade-involution-even-odd.md)

## Sources

- N. Bourbaki, *Éléments de mathématique: Algèbre, Chapitre 9*, Springer, 2007, §9 (Algèbres de Clifford).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 3 (pp. 33–49) and Ch. 14 (pp. 188–194).
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton Mathematical Series 38, Princeton University Press, 1989, Ch. I (pp. 7–76; note Lawson–Michelsohn use $v^2 = -Q(v)$).
