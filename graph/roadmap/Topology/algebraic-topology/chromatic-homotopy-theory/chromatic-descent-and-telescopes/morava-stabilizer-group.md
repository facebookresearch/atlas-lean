# Morava stabilizer group

For a prime $p$ and height $n \ge 1$, the Morava stabilizer group $\mathbb{S}_n = \operatorname{Aut}_{\mathbb{F}_{p^n}}(\Gamma_n)$ is the profinite automorphism group of the height-$n$ Honda formal group law over $\mathbb{F}_{p^n}$, isomorphic to the unit group $\mathcal{O}_{D_n}^\times$ of the maximal order in the central division algebra of Hasse invariant $1/n$ over $\mathbb{Q}_p$.

Fix a prime $p$ and an integer $n \ge 1$, and let $\Gamma_n$ be the height-$n$ Honda formal group law over $\mathbb{F}_{p^n}$ (characterized as the unique $p$-typical formal group law over $\mathbb{F}_{p^n}$ whose $p$-series is $[p]_{\Gamma_n}(x) = x^{p^n}$).

1. The **Morava stabilizer group** is the full group of formal group law automorphisms of $\Gamma_n$ over $\mathbb{F}_{p^n}$:

$$
\mathbb{S}_n = \operatorname{Aut}_{\mathbb{F}_{p^n}}(\Gamma_n),
$$

with normal pro-$p$ subgroup the **strict Morava stabilizer group** $\mathbb{S}_n^1 = \{f \in \mathbb{S}_n : f(x) \equiv x \pmod{x^2}\}$ of strict automorphisms. By Dieudonné–Lubin–Tate theory (Ravenel, Appendix 2, Section A2.2), $\operatorname{End}_{\mathbb{F}_{p^n}}(\Gamma_n) \cong \mathcal{O}_{D_n} = W(\mathbb{F}_{p^n})\langle S \rangle / (S^n - p, \, S a - a^\sigma S)$ (the maximal order of the central division algebra $D_n$ over $\mathbb{Q}_p$ of Hasse invariant $1/n$, where $\sigma$ lifts the Frobenius), identifying $\mathbb{S}_n \cong \mathcal{O}_{D_n}^\times$ and $\mathbb{S}_n^1 \cong 1 + S\mathcal{O}_{D_n}$ as compact $p$-adic analytic profinite groups.
2. The **extended Morava stabilizer group** incorporates the Galois automorphisms of the residue field:

$$
\mathbb{G}_n = \mathbb{S}_n \rtimes \operatorname{Gal}(\mathbb{F}_{p^n}/\mathbb{F}_p),
$$

which acts continuously on the Lubin–Tate universal deformation ring $W(\mathbb{F}_{p^n})[[u_1, \dots, u_{n-1}]]$.

## Depends on

- [Height of a formal group law](../../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)
- [Strict isomorphisms of formal group laws](../../complex-oriented-cohomology/formal-group-isomorphisms.md)
- [p-typical formal group laws](../../complex-oriented-cohomology/p-typical-formal-groups.md)
- [Morava E-theory](../morava-e-theory.md)

## Proof depends on

- [Height of a formal group law](../../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)
- [Strict isomorphisms of formal group laws](../../complex-oriented-cohomology/formal-group-isomorphisms.md)
- [p-typical formal group laws](../../complex-oriented-cohomology/p-typical-formal-groups.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Appendix 2, Section A2.2.
- P. G. Goerss and M. J. Hopkins, [“Moduli spaces of commutative ring spectra”](https://doi.org/10.1017/CBO9780511529955.009), in *Structured Ring Spectra*, LMS Lecture Note Series **315**, Cambridge University Press, 2004, Section 7.
