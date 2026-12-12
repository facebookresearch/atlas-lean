# Morava change-of-rings theorem

For every prime $p$ and height $n \ge 1$, the Morava change-of-rings theorem identifies the $v_n$-periodic Adams–Novikov $\operatorname{Ext}$ groups $\operatorname{Ext}_{BP_*BP}^{s,t}(BP_*, v_n^{-1} BP_* / I_n)$ with the continuous cohomology $H_c^s(\mathbb{G}_n; \mathbb{F}_{p^n}[u^{\pm 1}])_t$ of the extended Morava stabilizer group ($|u| = -2$).

Fix a prime $p$ and height $n \ge 1$, and let $I_n = (p, v_1, \dots, v_{n-1}) \subset BP_* = \mathbb{Z}_{(p)}[v_1, v_2, \dots]$ be the $n$-th invariant prime ideal (with $v_0 = p$). Let $K(n)_* = \mathbb{F}_p[v_n^{\pm 1}]$ with $|v_n| = 2(p^n - 1)$, and let $\Sigma(n) = K(n)_* \otimes_{BP_*} BP_*BP \otimes_{BP_*} K(n)_*$ be the Hopf algebroid of automorphisms of the Honda formal group law over $\mathbb{F}_p$.

1. **Change of rings:** for every $BP_*BP$-comodule $M$ that is annihilated by $I_n$ and on which $v_n$ acts invertibly, there is a natural isomorphism

$$
\operatorname{Ext}_{BP_*BP}^{s,t}(BP_*, M) \xrightarrow{\;\sim\;} \operatorname{Ext}_{\Sigma(n)}^{s,t}\bigl(K(n)_*, K(n)_* \otimes_{BP_*} M\bigr).
$$

2. **Stabilizer cohomology identification:** let $(E_n)_*/\mathfrak{m} \cong \mathbb{F}_{p^n}[u^{\pm 1}]$ ($|u| = -2$, $v_n = u^{-(p^n-1)}$) carry its canonical continuous action of $\mathbb{G}_n = \mathbb{S}_n \rtimes \operatorname{Gal}(\mathbb{F}_{p^n}/\mathbb{F}_p)$, where $\mathbb{S}_n = \mathcal{O}_{D_n}^\times$ acts on $u$ via its residue projection to $\mathbb{F}_{p^n}^\times$. Taking $M = v_n^{-1} BP_* / I_n$ identifies

$$
\operatorname{Ext}_{BP_*BP}^{s,t}(BP_*, v_n^{-1} BP_* / I_n) \cong H_c^s\bigl(\mathbb{G}_n; \mathbb{F}_{p^n}[u^{\pm 1}]\bigr)_t \cong H_c^s\bigl(\mathbb{S}_n; \mathbb{F}_{p^n}[u^{\pm 1}]\bigr)_t^{\operatorname{Gal}(\mathbb{F}_{p^n}/\mathbb{F}_p)}
$$

in every internal degree $t \in \mathbb{Z}$ (capturing all even degrees, including classes in degree $t = 2(p - 1)$ for $n \ge 2$).

This computes the $E_1$-term of the chromatic spectral sequence converging to the Adams–Novikov $E_2$-page $\operatorname{Ext}_{BP_*BP}^{s,t}(BP_*, BP_*)$.

## Expansion

Break the proof into: (1) geometric/stacky interpretation of the flat Hopf algebroid $(BP_*, BP_*BP)$ presenting the moduli stack of $p$-typical formal group laws and its closed substack $\operatorname{Spec}(v_n^{-1} BP_* / I_n)$ of exact height $n$; (2) proof that every height-$n$ formal group law over an algebraically closed field of characteristic $p$ is isomorphic to the Honda formal group law $\Gamma_n$ (Lazard's classification theorem); (3) equivalence of comodule categories over the induced Hopf algebroid $\Sigma(n)$ and discrete $\mathbb{G}_n$-representations after étale descent to $\mathbb{F}_{p^n}$; and (4) derivation of the resulting $\operatorname{Ext}$ isomorphism.

## Depends on

- [Morava stabilizer group](morava-stabilizer-group.md)
- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md)
- [Height strata in p-typical coordinates](../height-strata.md)
- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md)

## Proof depends on

- [Morava stabilizer group](morava-stabilizer-group.md)
- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md)
- [Height strata in p-typical coordinates](../height-strata.md)
- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md)

## Sources

- H. R. Miller and D. C. Ravenel, [“Morava stabilizer algebras and the localization of Novikov's $E_2$-term”](https://doi.org/10.1215/S0012-7094-77-04420-9), *Duke Mathematical Journal* **44** (1977), 433–447, Section 2.
- J. Morava, [“Noetherian localisations of categories of cobordism comodules”](https://doi.org/10.2307/1971192), *Annals of Mathematics* **121** (1985), 1–39.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 6, Section 6.2.
