# Langlands–Shelstad fundamental lemma (Ngô's theorem)

For an unramified reductive group $G$ over a non-archimedean local field $F$ of characteristic $0$ and an unramified elliptic endoscopic group $H$, the Langlands–Shelstad fundamental lemma equates $SO_{\gamma_H}(\mathbf{1}_{K_H})$ with $\Delta(\gamma_H, \gamma_G)\,O_{\gamma_G}^{\kappa}(\mathbf{1}_{K_G})$.

Let $F$ be a non-archimedean local field of characteristic $0$ with ring of integers $\mathcal{O}_F$. Let $\mathbf{G}$ be an unramified connected reductive group over $F$ with hyperspecial maximal compact subgroup $K_G = \mathcal{G}(\mathcal{O}_F)$, and let $(\mathbf{H}, s, \eta)$ be an **unramified elliptic endoscopic datum** for $\mathbf{G}$, with hyperspecial maximal compact subgroup $K_H = \mathcal{H}(\mathcal{O}_F)$ of $\mathbf{H}(F)$. Let $\Delta(\gamma_H, \gamma_G) = \Delta_{IV} \Delta_0$ (evaluated at $(\gamma_H, \gamma_G)$) be the full unramified-normalized Langlands–Shelstad transfer factor (including the Weyl discriminant ratio $\Delta_{IV} = |D_G(\gamma_G)|_F^{1/2} / |D_H(\gamma_H)|_F^{1/2}$ so that it pairs with unnormalized orbital integrals) relating matching strongly regular semisimple elements $\gamma_H \in \mathbf{H}(F)$ and $\gamma_G \in \mathbf{G}(F)$ (with $\gamma_H$ strongly $G$-regular).

**Theorem (Langlands–Shelstad Fundamental Lemma: Ngô, Waldspurger, Hales).**

1. **Unit-element fundamental lemma (characteristic $0$: Ngô 2010; Waldspurger 1997, 2006).** For every strongly $G$-regular semisimple element $\gamma_H \in \mathbf{H}(F)$ matching a strongly regular semisimple element $\gamma_G \in \mathbf{G}(F)$,

    $$SO_{\gamma_H}(\mathbf{1}_{K_H}) = \Delta(\gamma_H, \gamma_G)\,O_{\gamma_G}^{\kappa}(\mathbf{1}_{K_G}),$$

    and if $\gamma_H$ does not match any element of $\mathbf{G}(F)$, then $SO_{\gamma_H}(\mathbf{1}_{K_H}) = 0$.
2. **Full spherical Hecke algebra fundamental lemma (Hales 1995; Waldspurger 1997).** Letting $b$ from $\mathcal{H}(\mathbf{G}(F), K_G)$ to $\mathcal{H}(\mathbf{H}(F), K_H)$ be the dual-group pullback on spherical Hecke algebras induced by the $L$-embedding $\eta \colon {}^L H \to {}^L G$ via the Satake isomorphism, for every $f \in \mathcal{H}(\mathbf{G}(F), K_G)$ and matching $(\gamma_H, \gamma_G)$ with $\gamma_H$ strongly $G$-regular and $\gamma_G$ strongly regular semisimple,

    $$SO_{\gamma_H}(b(f)) = \Delta(\gamma_H, \gamma_G)\,O_{\gamma_G}^{\kappa}(f).$$

3. **Lie-algebra fundamental lemma over function fields (Ngô 2010).** Over a local function field $\mathbb{F}_q((t))$ of characteristic $p > 2 h_G$ (where $h_G$ is the Coxeter number of $\mathbf{G}$), the analogous identity holds for the Lie-algebra orbital integrals of $\mathbf{1}_{\mathfrak{g}(\mathcal{O}_F)}$ and $\mathbf{1}_{\mathfrak{h}(\mathcal{O}_F)}$.

Proof architecture: Ngô proved the Lie-algebra fundamental lemma over $\mathbb{F}_q((t))$ ($p > 2 h_G$) via the support theorem for the Hitchin fibration; Waldspurger proved characteristic transfer from large positive characteristic to characteristic $0$ (including small residual characteristics) and reduction from groups to Lie algebras, while Hales reduced the full spherical Hecke algebra statement to the unit element (and Waldspurger 2008 extended the framework to twisted endoscopy).

## Expansion

Break into: (1) definition of endoscopic data $(\mathbf{H}, s, \eta)$ and the Langlands–Shelstad transfer factor $\Delta(\gamma_H, \gamma_G) = \Delta_{IV} \Delta_0$; (2) Lie-algebra version of the fundamental lemma and Waldspurger's reduction from groups and spherical Hecke algebras to the unit element on Lie algebras; (3) Waldspurger's characteristic-transfer theorem from $\mathbb{F}_q((t))$ to characteristic $0$ (and nonstandard transfer of Cluckers–Loeser); (4) local–global geometrization interpreting Lie-algebra orbital integrals as point counts on affine Springer fibers; and (5) Ngô's Hitchin fibration, product formula, and perverse-sheaf support theorem proving the Lie-algebra fundamental lemma over function fields.

## Depends on

- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](orbital-integrals-and-shalika-germs.md), for $\kappa$-orbital integrals $O_\gamma^\kappa$ and stable orbital integrals $SO_\gamma$
- [Arthur–Selberg invariant trace formula](arthur-selberg-invariant-trace-formula.md), for the stabilization context and global trace-formula transfer
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the spherical Hecke algebra homomorphism $b$ via the Satake isomorphism
- [Stabilization of the trace formulas for unitary groups and their twisted comparison group](../stabilization-of-trace-formulas-for-unitary-groups.md), for stabilization of trace formulas for unitary groups
- [The twisted trace formula and the fundamental lemma for cyclic base change of GLₙ](../automorphic-representations-of-gl-n/twisted-trace-formula-and-fundamental-lemma-for-base-change.md), for the twisted base-change fundamental lemma comparison

## Proof depends on

- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](orbital-integrals-and-shalika-germs.md), for orbital and stable orbital integrals on $G$ and $H$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for reducing the full spherical Hecke version to the unit element
- [Arthur–Selberg invariant trace formula](arthur-selberg-invariant-trace-formula.md), for global stabilization arguments in Waldspurger's reduction

## Sources

- B. C. Ngô, "Le lemme fondamental pour les algèbres de Lie", Publ. Math. IHÉS 111 (2010), 1–169, Théorème 1.11.1 ([DOI](https://doi.org/10.1007/s10240-010-0026-7)).
- J.-L. Waldspurger, "Endoscopie et changement de caractéristique", J. Inst. Math. Jussieu 5 (2006), 423–525, Théorème 1.4 ([DOI](https://doi.org/10.1017/S1474748006000041)).
- T. C. Hales, "On the fundamental lemma for standard endoscopy: reduction to unit elements", Canad. J. Math. 47 (1995), 974–994 ([DOI](https://doi.org/10.4153/CJM-1995-051-9)).
- J.-L. Waldspurger, "Le lemme fondamental implique le transfert", Compositio Math. 105 (1997), 153–236 ([DOI](https://doi.org/10.1023/A:1000103112268)).
- J.-L. Waldspurger, "L'endoscopie tordue n'est pas si tordue", Mem. Amer. Math. Soc. 194 (2008), no. 908 (twisted endoscopy extension) ([DOI](https://doi.org/10.1090/memo/0908)).
- R. P. Langlands and D. Shelstad, "On the definition of transfer factors", Math. Ann. 278 (1987), 219–271 ([DOI](https://doi.org/10.1007/BF01458070)).
