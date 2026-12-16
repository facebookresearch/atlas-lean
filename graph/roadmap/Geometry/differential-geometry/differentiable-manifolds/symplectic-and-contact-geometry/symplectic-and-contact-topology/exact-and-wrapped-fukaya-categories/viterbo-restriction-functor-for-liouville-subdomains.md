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

## Proof depends on

- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](symplectic-cohomology-of-a-liouville-domain.md)
- [Integrated maximum principle for wrapped Floer curves](maximum-principle-for-wrapped-floer-solutions.md)

## Expansion

An expansion of Viterbo restriction into intermediate results requires:

- **Neck-stretching and step-shaped Hamiltonians:** constructing a cofinal family of admissible Hamiltonians on $\widehat W$ that are linear on both $\partial W_{\mathrm{in}}$ and $\partial W$, and proving the no-escape lemma separating curves in $W_{\mathrm{in}}$ from curves entering $W \setminus W_{\mathrm{in}}$;
- **Subcomplex filtration by interior chords:** proving that for sufficiently long cylindrical necks along $\partial W_{\mathrm{in}}$, all rigid polygons with inputs in $W_{\mathrm{in}}$ remain inside $W_{\mathrm{in}}$, making the exterior chords an $A_\infty$-sub-ideal whose quotient is $\mathcal W(\widehat W_{\mathrm{in}})$;
- **Popsicle moduli and continuation cascades:** constructing the $A_\infty$ quasi-equivalence between the neck-stretched model and the standard wrapped Fukaya category (Abouzaid–Seidel 2010 §5).

## Sources

- C. Viterbo, *Functors and computations in Floer homology with applications, I*, Geom. Funct. Anal. 9 (1999), 985–1033, §1 and §3, [doi:10.1007/s000390050106](https://doi.org/10.1007/s000390050106).
- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, Theorem 1.1 and §5, [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
