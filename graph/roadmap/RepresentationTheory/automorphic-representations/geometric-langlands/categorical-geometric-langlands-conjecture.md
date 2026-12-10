# Arinkin–Gaitsgory categorical geometric Langlands conjecture

The Arinkin–Gaitsgory categorical geometric Langlands conjecture predicts a Hecke-compatible equivalence of dg-categories between $D$-modules on $\mathrm{Bun}_G$ and ind-coherent sheaves with nilpotent singular support on the derived stack $\mathrm{LocSys}_{\widehat{G}}(X)$.

Let $X$ be a smooth projective connected curve over $\mathbb{C}$ and let $G$ be a connected reductive algebraic group over $\mathbb{C}$ with Langlands dual group $\widehat{G}$. Denote by $\mathrm{D\text{-}mod}(\mathrm{Bun}_G)$ the cocomplete dg-category of $D$-modules on the moduli stack $\mathrm{Bun}_G$, and by $\mathrm{LocSys}_{\widehat{G}}(X)$ the derived algebraic stack of de Rham $\widehat{G}$-local systems ($\widehat{G}$-bundles with flat connection) on $X$.

Because $\mathrm{LocSys}_{\widehat{G}}(X)$ is a quasi-smooth derived stack (it is singular at reducible local systems), its category of ind-coherent sheaves $\mathrm{IndCoh}(\mathrm{LocSys}_{\widehat{G}}(X))$ is strictly larger than $\mathrm{QCoh}(\mathrm{LocSys}_{\widehat{G}}(X))$ and admits a singular support filtration inside the scheme of singularities $\mathrm{Sing}(\mathrm{LocSys}_{\widehat{G}}(X))$, whose points over a de Rham local system $E$ are pairs $(E, A)$ where $A \in H^0_{\mathrm{dR}}(X, \hat{\mathfrak{g}}_E^*)$ is a horizontal section of the coadjoint local system (dual to the obstruction space $H^2_{\mathrm{dR}}(X, \hat{\mathfrak{g}}_E)$). Let $\mathcal{N} \subset \mathrm{Sing}(\mathrm{LocSys}_{\widehat{G}}(X))$ denote the **global nilpotent cone** consisting of pairs $(E, A)$ where $A$ is nilpotent, and let $\mathrm{IndCoh}_{\mathcal{N}}(\mathrm{LocSys}_{\widehat{G}}(X))$ be the full dg-subcategory of ind-coherent sheaves whose singular support lies in $\mathcal{N}$.

**Conjecture (Categorical geometric Langlands equivalence, Arinkin–Gaitsgory 2015).** There exists an equivalence of cocomplete dg-categories

$$\mathbb{L}_G \colon \mathrm{D\text{-}mod}(\mathrm{Bun}_G) \xrightarrow{\;\sim\;} \mathrm{IndCoh}_{\mathcal{N}}\bigl(\mathrm{LocSys}_{\widehat{G}}(X)\bigr)$$

satisfying:

1. **Hecke–spectral compatibility.** $\mathbb{L}_G$ intertwines the Hecke functors $H_V$ on $\mathrm{D\text{-}mod}(\mathrm{Bun}_G)$ ($V \in \mathrm{Rep}(\widehat{G})$) with tensoring by the tautological vector bundle $\mathcal{V}_X$ on $\mathrm{LocSys}_{\widehat{G}}(X) \times X$; in particular, the skyscraper sheaf at an irreducible local system $E$ maps under $\mathbb{L}_G^{-1}$ to a Hecke eigensheaf with eigenvalue $E$.
2. **Whittaker normalization.** $\mathbb{L}_G$ sends the Poincaré (Whittaker) sheaf $\mathrm{Poinc}_{!}$ on $\mathrm{Bun}_G$ to the structure sheaf $\mathcal{O}_{\mathrm{LocSys}_{\widehat{G}}(X)}$.
3. **Eisenstein and constant-term compatibility.** $\mathbb{L}_G$ intertwines geometric Eisenstein series and constant-term functors for parabolic subgroups $P \subset G$ with spectral pushforward and pullback along $\mathrm{LocSys}_{\widehat{P}}(X) \to \mathrm{LocSys}_{\widehat{G}}(X)$.

Why $\mathrm{IndCoh}_{\mathcal{N}}$ is required: Arinkin and Gaitsgory showed that the naive equivalence with $\mathrm{QCoh}(\mathrm{LocSys}_{\widehat{G}}(X))$ fails for every non-abelian $G$ (e.g. already for $G = \mathrm{PGL}_2$, where the constant $D$-module on $\mathrm{Bun}_G$ does not correspond to a quasi-coherent sheaf on $\mathrm{LocSys}_{\mathrm{SL}_2}(X)$); imposing the nilpotent singular support condition $\mathcal{N}$ resolves this obstruction precisely.

## Expansion

Break into: (1) derived algebraic stack $\mathrm{LocSys}_{\widehat{G}}(X)$ and its classical/derived tangent complex and singular support space $\mathrm{Sing}(\mathrm{LocSys}_{\widehat{G}}(X))$; (2) the dg-category $\mathrm{IndCoh}_{\mathcal{N}}(\mathrm{LocSys}_{\widehat{G}}(X))$ of ind-coherent sheaves with nilpotent singular support (Arinkin–Gaitsgory 2015); (3) Gaitsgory's spectral action of $\mathrm{QCoh}(\mathrm{LocSys}_{\widehat{G}}(X))$ on $\mathrm{D\text{-}mod}(\mathrm{Bun}_G)$ via geometric Satake and Hecke functors; (4) construction of the Whittaker / Poincaré sheaf and compatibility with geometric Eisenstein series; and (5) compatibility with parabolic Eisenstein series and constant-term functors.

## Depends on

- [Hecke correspondences, Hecke functors, and Hecke eigensheaves on Bun_G](hecke-correspondences-and-eigensheaves.md), for Hecke functors $H_V$ and Hecke eigensheaves on $\mathrm{Bun}_G$
- [Geometric Satake equivalence (Mirković–Vilonen)](geometric-satake-equivalence.md), for the geometric Satake equivalence powering the spectral action
- [Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization](moduli-stack-bun-g-and-adelic-uniformization.md), for the moduli stack $\mathrm{Bun}_G$

## Proof depends on

- [Hecke correspondences, Hecke functors, and Hecke eigensheaves on Bun_G](hecke-correspondences-and-eigensheaves.md), for the Hecke-compatibility condition
- [Geometric Satake equivalence (Mirković–Vilonen)](geometric-satake-equivalence.md), for defining the monoidal action of $\mathrm{Rep}(\widehat{G})$

## Sources

- D. Arinkin and D. Gaitsgory, "Singular support of coherent sheaves and the geometric Langlands conjecture", Selecta Math. (N.S.) 21 (2015), 1–199, §11, Conjecture 11.2.2 ([DOI](https://doi.org/10.1007/s00029-014-0167-5)).
- D. Gaitsgory, "Outline of the proof of the geometric Langlands conjecture for GL(2)", Astérisque 370 (2015), 1–112 ([Numdam](https://www.numdam.org/item/AST_2015__370__1_0/)).
