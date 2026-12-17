# Viterbo restriction functor for Liouville subdomains

An exact codimension-$0$ embedding of Liouville domains induces both Viterbo's ring homomorphism on symplectic cohomology and the Abouzaid–Seidel $A_\infty$ Viterbo restriction functor between wrapped Fukaya categories.

Let $(W_{\mathrm{in}}, \lambda_{\mathrm{in}}) \hookrightarrow (W, \lambda)$ be a codimension-$0$ exact symplectic embedding of $2n$-dimensional Liouville domains such that $\lambda|_{W_{\mathrm{in}}} = \lambda_{\mathrm{in}} + df$ for a smooth function $f : W_{\mathrm{in}} \to \mathbb R$ (a **Liouville subdomain**), with $2c_1(W) = 0$.

1. **Closed-string Viterbo transfer map:** Using step-shaped Hamiltonians that are small on $W_{\mathrm{in}}$ and steep on $W \setminus W_{\mathrm{in}}$, the action filtration separates orbits inside $W_{\mathrm{in}}$ from orbits in the complement, yielding a canonical unital graded ring homomorphism (Viterbo transfer map)

$$
SH^*(W) \longrightarrow SH^*(W_{\mathrm{in}})
$$

that is functorial under composition of Liouville subdomain inclusions and compatible with classical cohomology restriction $H^*(W) \to H^*(W_{\mathrm{in}})$.

2. **Open-string Viterbo restriction functor (Abouzaid–Seidel):** Let $\mathcal W(W; W_{\mathrm{in}}) \subset \mathcal W(\widehat W)$ denote the full $A_\infty$-subcategory of admissible exact Lagrangian branes $L \subset \widehat W$ that intersect $\partial W_{\mathrm{in}}$ transversely in a Legendrian submanifold, are conical (invariant under the Liouville flow of $\lambda_{\mathrm{in}}$) in a collar neighborhood of $\partial W_{\mathrm{in}}$, and satisfy $\lambda|_L = df_L$ with $f_L$ locally constant near $\partial W_{\mathrm{in}}$. Then there exists a cohomologically unital $A_\infty$-functor

$$
\mathcal R : \mathcal W(W; W_{\mathrm{in}}) \longrightarrow \mathcal W(\widehat W_{\mathrm{in}})
$$

sending each brane $L$ to the completion of $L \cap W_{\mathrm{in}}$, acting as a quotient by exterior Reeb chords at the level of step-shaped action filtrations, and intertwining closed-string Viterbo restriction with the closed–open maps.

## Depends on


- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](symplectic-cohomology-of-a-liouville-domain.md)
- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Exact, graded, and Spin Lagrangian branes](exact-graded-and-spin-lagrangian-branes.md)

## Proof depends on


- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](symplectic-cohomology-of-a-liouville-domain.md)
- [Integrated maximum principle for wrapped Floer curves](maximum-principle-for-wrapped-floer-solutions.md)
- [Hamiltonians adapted to a Liouville subdomain](two-boundary-restriction-hamiltonian.md)
- [Radial construction of a two-boundary restriction Hamiltonian](radial-restriction-hamiltonian-exists.md)
- [Interior and exterior Hamiltonian chords for restriction](interior-exterior-hamiltonian-chords.md)
- [Small-parameter vertices of a cascade form a rooted subtree](small-parameter-cascade-subtree.md)

## Expansion

- **Neck-stretching and step-shaped Hamiltonians:** The adapted Hamiltonian and its radial construction give a two-boundary profile for a subdomain with the restricted primitive. Construct the cofinal admissible family on the completion with the required linear behavior at both boundaries, justify its use for the exact embeddings in the statement, and prove the no-escape estimate separating curves confined to the inner domain from those entering the exterior.
- **Subcomplex filtration by interior chords:** The decomposition of generators into interior and exterior chords does not control polygon counts. For weights at or above the required threshold and sufficiently small rescaling parameter $\rho$, establish that a polygon whose output is an interior chord has only interior inputs and has image in the rescaled inner domain $M^{\mathrm{in},\rho}$ (Abouzaid–Seidel, Lemma 7.4 and equation (99)). Use the resulting vanishing of interior-output terms with an exterior input to justify the $A_\infty$-ideal of exterior chords and identify the quotient with the inner wrapped category in a model where this holds. The full restriction functor includes continuation corrections and is not in general the bare projection.
- **Popsicle moduli and continuation cascades:** The small-parameter subtree property supplies the combinatorial split used in the cascade construction. Construct and compactify the relevant popsicle and cascade moduli spaces, derive the continuation corrections and their functor identities, and establish the claimed $A_\infty$ quasi-equivalence between the neck-stretched and standard models. Distinguish that comparison from the extension in §5.1 from a high-weight subcategory, and reconcile the statement's object hypotheses with the stronger relative exactness condition in §4.1.

## Sources

- C. Viterbo, *Functors and computations in Floer homology with applications, I*, Geom. Funct. Anal. 9 (1999), 985–1033, §1 and §3, [doi:10.1007/s000390050106](https://doi.org/10.1007/s000390050106).
- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, Theorem 1.1 and §5, [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
