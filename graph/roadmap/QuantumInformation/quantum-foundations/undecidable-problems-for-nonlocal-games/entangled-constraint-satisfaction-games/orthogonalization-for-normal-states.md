# Orthogonalization for normal states

Let $H$ be a complex Hilbert space and $M\subseteq B(H)$ a [von Neumann algebra](../../../../Analysis/operator-algebras/von-neumann-algebras/concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md), where $B(H)$ is the algebra of bounded linear operators on $H$. Let $\varphi:M\to\mathbb C$ be a normal [state](../../states-and-measurements-on-operator-algebras/algebraic-states-and-state-dependent-norm.md): it is positive, complex linear, continuous in the [ultraweak topology](../../../../Analysis/operator-algebras/representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/ultraweak-topology.md) and satisfies $\varphi(1)=1$.

Fix an integer $m\ge 1$ and a real number $\eta>0$. Suppose the positive elements $b_1,\ldots,b_m\in M$ form a [measurement](../../states-and-measurements-on-operator-algebras/algebraic-measurements-and-agreement.md) with

$$
\sum_{j=1}^m b_j=1,
\qquad
\varphi\left(\sum_{j=1}^m b_j^2\right)>1-\eta.
$$

Then there are projections $p_1,\ldots,p_m$ in the same algebra $M$, meaning $p_j=p_j^*=p_j^2$, such that

$$
\sum_{j=1}^m p_j=1,
\qquad
\varphi\left(\sum_{j=1}^m (b_j-p_j)^2\right)<9\eta.
$$

See also [orthogonalization in a full matrix algebra](../../states-and-measurements-on-operator-algebras/orthogonalization-of-measurements.md).

## Depends on

- [Concrete von Neumann algebras](../../../../Analysis/operator-algebras/von-neumann-algebras/concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [States on star-ordered algebras](../../states-and-measurements-on-operator-algebras/algebraic-states-and-state-dependent-norm.md)
- [Ultraweak topology](../../../../Analysis/operator-algebras/representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/ultraweak-topology.md)
- [Measurements and projective measurements](../../states-and-measurements-on-operator-algebras/algebraic-measurements-and-agreement.md)

## Proof depends on

- [Banach–Alaoglu–Bourbaki theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Krein–Milman theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md)
- [Square root by the continuous functional calculus](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)
- [Spectral resolution and measurable calculus](../../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Polar decomposition](../../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Murray–von Neumann equivalence of projections](../../../../Algebra/not-yet-classified/projection/murray-von-neumann-equivalent.md)

## Expansion

- The decomposition into semifinite and type III summands and the existence of a normal centre-valued trace on a finite von Neumann algebra (de la Salle, §§2–3).
- For finite $M$ with centre-valued trace $E$, existence of projections $r_j$ commuting with $b_j$ such that $\sum_j E(r_j)=1$ and $\varphi(\sum_j r_j b_j)\ge 1-\eta$ (Lemma 3.1).
- In the same finite setting, polar decomposition of $x\in M$ with prescribed initial and final projections $p,q\in M$ when $xp=qx=x$ and $E(p)=E(q)$ (Lemma 3.2).
- Approximation of the identity by finite projections in a semifinite algebra and convergence of normal-state evaluations of compressed products (§4, including Lemma 4.1).
- In a type III algebra, ultraweak approximation of the identity by projections whose complements are equivalent to the identity (Lemma 5.1).

## Sources

- M. de la Salle, *Orthogonalization of positive operator valued measures*, Comptes Rendus. Mathématique 360 (2022), 549–560; read as arXiv:2103.14126v2, §1, pp. 1–2 (measurements and Theorem 1.2), §2, p. 4 (normal states and projections), and §§3–5, pp. 4–10 (proof).
