# Atiyah–Segal axioms for topological quantum field theories

An $n$-dimensional oriented topological quantum field theory (TQFT) over a field $\mathbb{F}$ is a symmetric monoidal functor $Z : \mathbf{nCob} \to \mathbf{Vect}_{\mathbb{F}}$ from the category of closed oriented $(n-1)$-manifolds and oriented $n$-cobordisms to finite-dimensional $\mathbb{F}$-vector spaces.

Let $n \ge 1$ be an integer and let $\mathbb{F}$ be a field. The **oriented $n$-dimensional cobordism category** $\mathbf{nCob}$ is the symmetric monoidal category whose objects are closed oriented smooth $(n-1)$-manifolds $\Sigma$, whose morphisms $[M] : \Sigma_0 \to \Sigma_1$ are diffeomorphism classes (relative to the boundary) of compact oriented smooth $n$-manifolds $M$ with oriented boundary $\partial M \cong \overline{\Sigma}_0 \sqcup \Sigma_1$, whose composition is gluing along common boundary components, whose identity morphisms are cylinders $[\Sigma \times [0,1]]$, and whose symmetric monoidal structure is disjoint union $\sqcup$ with monoidal unit $\emptyset$.

An **$n$-dimensional oriented TQFT over $\mathbb{F}$** is a symmetric monoidal functor

$$
Z : (\mathbf{nCob}, \sqcup, \emptyset) \longrightarrow (\mathbf{Vect}_{\mathbb{F}}, \otimes_{\mathbb{F}}, \mathbb{F}).
$$

Concretely, $Z$ assigns to every closed oriented $(n-1)$-manifold $\Sigma$ a vector space $Z(\Sigma)$ (the **state space**), to every oriented cobordism $M : \Sigma_0 \to \Sigma_1$ an $\mathbb{F}$-linear map $Z(M) : Z(\Sigma_0) \to Z(\Sigma_1)$ invariant under orientation-preserving diffeomorphisms fixing the boundary, and natural isomorphisms $Z(\Sigma_1 \sqcup \Sigma_2) \cong Z(\Sigma_1) \otimes_{\mathbb{F}} Z(\Sigma_2)$ and $Z(\emptyset) \cong \mathbb{F}$, satisfying gluing $Z(M_2 \circ M_1) = Z(M_2) \circ Z(M_1)$ and $Z(\Sigma \times [0,1]) = \mathrm{id}_{Z(\Sigma)}$.

Because every object $\Sigma \in \mathbf{nCob}$ is dualizable with dual $\overline{\Sigma}$ (using bent cylinders as evaluation and coevaluation), every state space $Z(\Sigma)$ is automatically finite-dimensional over $\mathbb{F}$, with canonical duality $Z(\overline{\Sigma}) \cong Z(\Sigma)^*$, and a closed oriented $n$-manifold $M : \emptyset \to \emptyset$ is mapped to a scalar partition function $Z(M) \in \operatorname{End}_{\mathbb{F}}(\mathbb{F}) \cong \mathbb{F}$; in particular, $Z(\Sigma \times S^1) = \dim_{\mathbb{F}} Z(\Sigma)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [M. Atiyah, *Topological quantum field theory*, Publ. Math. IHÉS 68 (1988), 175–186, Section 2](https://doi.org/10.1007/bf02698547)
- [J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, LMS Student Texts 59, Cambridge University Press (2004), Chapter 1](https://doi.org/10.1017/CBO9780511615443)
