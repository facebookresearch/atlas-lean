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

The graded presentation of $\Sigma(n)$ gives the specialization at $v_n=1$, and conjugation recovers the periodic grading on the specialized algebra. For the ungraded comparison, put $q=p^n$ and $S(n)=\Sigma(n)/(v_n-1)=\mathbb{F}_p[t_1,t_2,\ldots]/(t_k^q-t_k:k>0)$, with $t_0=1$. Let $F_n$ be the $p$-typical Honda formal group law over $\mathbb{F}_q$ with $[p]_{F_n}(x)=x^q$, and give its strict automorphism group $U_n$ the topology of congruence modulo powers of the maximal ideal of $\operatorname{End}_{\mathbb{F}_q}(F_n)$. For an ungraded $S(n)$-comodule $N$, the discrete module $N_q=N\otimes_{\mathbb{F}_p}\mathbb{F}_q$ carries the continuous action obtained by evaluating the scalar-extended coaction at the coordinates $t_k(g)\in\mathbb{F}_q$ of $g(x)=\sum_{k\ge0}^{F_n}t_k(g)x^{p^k}$, with $t_0(g)=1$ and addition taken in $F_n$. Ravenel, Theorem 6.2.3 and Corollary 6.2.4 (pp. 195–196), identifies $\operatorname{Ext}_{S(n)}^s(\mathbb{F}_p,N)\otimes_{\mathbb{F}_p}\mathbb{F}_q$ with $H_c^s(U_n;N_q)$ for $s\ge0$. The remaining steps are to justify change of rings using the exact-height stratum and Honda classification, track the conjugation weights on coefficient cochains, restore the integer grading using $u$, and prove Galois descent to the extended stabilizer.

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
- [Presentation of the graded Morava stabilizer algebra](morava-stabilizer-algebra-presentation.md)
- [Specializing Morava stabilizer Ext at v_n = 1](morava-stabilizer-ext-specialization.md)
- [Profinite duality for the strict Morava stabilizer](strict-morava-stabilizer-hopf-duality.md)
- [The grading of the Morava stabilizer algebra from conjugation](morava-stabilizer-grading-from-conjugation.md)

## Sources

- H. R. Miller and D. C. Ravenel, [“Morava stabilizer algebras and the localization of Novikov's $E_2$-term”](https://doi.org/10.1215/S0012-7094-77-04420-9), *Duke Mathematical Journal* **44** (1977), 433–447, Section 2.
- J. Morava, [“Noetherian localisations of categories of cobordism comodules”](https://doi.org/10.2307/1971192), *Annals of Mathematics* **121** (1985), 1–39.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 6, Section 6.2.
