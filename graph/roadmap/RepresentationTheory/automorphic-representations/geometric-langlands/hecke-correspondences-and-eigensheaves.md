# Hecke correspondences, Hecke functors, and Hecke eigensheaves on Bun_G

The Hecke correspondence $\mathrm{Hecke}_G \to \mathrm{Bun}_G \times \mathrm{Bun}_G \times X$ and geometric Satake define Hecke functors $H_V$ on sheaves over $\mathrm{Bun}_G$; a Hecke eigensheaf for a $\widehat{G}$-local system $E$ satisfies coherent isomorphisms $H_V(\mathcal{F}) \simeq \mathcal{F} \boxtimes V_E$.

Let $X$ be a smooth projective geometrically connected curve over an algebraically closed field $k$, and let $G$ be a split connected reductive group over $k$ with Langlands dual group $\widehat{G}$.

**Definition (Hecke stack, Hecke functors, and Hecke eigensheaves).**

1. **Hecke correspondence.** The **Hecke stack** $\mathrm{Hecke}_G$ parametrizes quadruples $(\mathcal{P}_1, \mathcal{P}_2, x, \beta)$ consisting of two $G$-bundles $\mathcal{P}_1, \mathcal{P}_2 \in \mathrm{Bun}_G$, a point $x \in X$, and an isomorphism $\beta$ identifying $\mathcal{P}_1$ and $\mathcal{P}_2$ on $X \setminus \{x\}$. It sits in the correspondence diagram

    $$\mathrm{Bun}_G \xleftarrow{\;h^\leftarrow\;} \mathrm{Hecke}_G \xrightarrow{\;h^\rightarrow \times \pi_X\;} \mathrm{Bun}_G \times X,$$

    whose fibers over $(\mathcal{P}_2, x)$ are non-canonically isomorphic to the affine Grassmannian $\mathrm{Gr}_G$.
2. **Hecke functors.** For every finite-dimensional algebraic representation $V \in \mathrm{Rep}(\widehat{G})$, let $\mathcal{A}_V \in \mathrm{Perv}_{L^+G}(\mathrm{Gr}_G)$ be the corresponding perverse sheaf under the geometric Satake equivalence $\mathcal{S}_{\mathrm{geom}}$. Pulling back along $h^\leftarrow$, twisting by $\mathcal{A}_V$ along the fibers of $\mathrm{Hecke}_G$, and pushing forward along $h^\rightarrow \times \pi_X$ defines the **Hecke functor**

    $$H_V \colon D(\mathrm{Bun}_G) \longrightarrow D(\mathrm{Bun}_G \times X)$$

    (in the setting of $D$-modules over $k = \mathbb{C}$, or $\ell$-adic sheaves over $k = \overline{\mathbb{F}}_q$), compatible with tensor products via $H_{V_1 \otimes V_2} \simeq (H_{V_1} \times \mathrm{id}) \circ H_{V_2}$ along the diagonal $X \hookrightarrow X \times X$.
3. **Hecke eigensheaf.** Let $E$ be a $\widehat{G}$-local system on $X$ (a de Rham $\widehat{G}$-bundle with flat connection when $k = \mathbb{C}$, or an $\ell$-adic $\widehat{G}$-local system when $k = \overline{\mathbb{F}}_q$), and for $V \in \mathrm{Rep}(\widehat{G})$ let $V_E = E \times^{\widehat{G}} V$ be the associated vector bundle with flat connection (resp. local system) on $X$. A nonzero object $\mathcal{F} \in D(\mathrm{Bun}_G)$ is a **Hecke eigensheaf with eigenvalue $E$** if it is equipped with isomorphisms

    $$\phi_V \colon H_V(\mathcal{F}) \xrightarrow{\;\sim\;} \mathcal{F} \boxtimes V_E \qquad (V \in \mathrm{Rep}(\widehat{G}))$$

    that are functorial in $V$ and compatible with the monoidal structure on $\mathrm{Rep}(\widehat{G})$.

Landmark existence result (Frenkel–Gaitsgory–Vilonen 2002 for $\ell$-adic sheaves over $\overline{\mathbb{F}}_q$, combined with Gaitsgory 2004 for $D$-modules over $\mathbb{C}$): for $G = \mathrm{GL}_n$, every irreducible rank-$n$ local system $E$ on $X$ admits a nonzero cuspidal Hecke eigensheaf $\mathrm{Aut}_E$ on $\mathrm{Bun}_{\mathrm{GL}_n}$ (constructed via Whittaker sheaves and Laumon's sheaf on the moduli of coherent sheaves).

## Depends on

- [Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization](moduli-stack-bun-g-and-adelic-uniformization.md), for the moduli stack $\mathrm{Bun}_G$
- [Geometric Satake equivalence (Mirković–Vilonen)](geometric-satake-equivalence.md), for attaching the perverse sheaf $\mathcal{A}_V$ to each $V \in \mathrm{Rep}(\widehat{G})$

## Proof depends on

- [Geometric Satake equivalence (Mirković–Vilonen)](geometric-satake-equivalence.md), for compatibility of Hecke functors $H_V$ with tensor products in $\mathrm{Rep}(\widehat{G})$
- [Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization](moduli-stack-bun-g-and-adelic-uniformization.md), for the smooth geometry of $\mathrm{Bun}_G$ and the Hecke stack

## Sources

- E. Frenkel, D. Gaitsgory, and K. Vilonen, "On the geometric Langlands conjecture", J. Amer. Math. Soc. 15 (2002), 367–417, §1 and Theorem 1.1 ([DOI](https://doi.org/10.1090/S0894-0347-01-00388-5)).
- D. Gaitsgory, "On a vanishing conjecture appearing in the geometric Langlands correspondence", Ann. of Math. (2) 160 (2004), 617–682, Theorem 1.2 (vanishing theorem completing the $D$-module case over $\mathbb{C}$) ([DOI](https://doi.org/10.4007/annals.2004.160.617)).
- E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced Mathematics 103, Cambridge University Press, 2007, Chapter 1, §1.3 and Chapter 9 ([DOI](https://doi.org/10.1017/CBO9780511618796)).
