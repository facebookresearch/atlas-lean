# Bennequin–Eliashberg (Thurston–Bennequin) inequality

In any tight contact three-manifold, the sum of the Thurston–Bennequin number and the absolute value of the rotation number of a null-homologous Legendrian knot is bounded above by minus the Euler characteristic of any Seifert surface it bounds.

Let $(M, \xi)$ be a **tight**, co-oriented contact $3$-manifold, and let $L \subset (M, \xi)$ be an oriented null-homologous Legendrian knot bounding an embedded compact connected oriented Seifert surface $\Sigma \subset M$ of genus $g \ge 0$ (so $\chi(\Sigma) = 1 - 2g$).

Then the classical invariants satisfy the **Bennequin–Eliashberg inequality**

$$
\operatorname{tb}(L) + \bigl|\operatorname{rot}(L, [\Sigma])\bigr| \le -\chi(\Sigma) = 2g - 1.
$$

In particular, every Legendrian unknot in a tight contact $3$-manifold satisfies $\operatorname{tb}(L) \le -1$. Tightness is essential: the boundary $\partial D_{\mathrm{OT}}$ of an overtwisted disk is a Legendrian unknot bounding a disk ($\chi(D_{\mathrm{OT}}) = 1$) with $\operatorname{tb}(\partial D_{\mathrm{OT}}) = 0 > -1$, violating the inequality immediately.

## Depends on

- [Overtwisted disks and the tight versus overtwisted dichotomy](tight-and-overtwisted-contact-three-manifolds.md)
- [Bennequin's theorem on the tightness of standard contact $\mathbb{R}^3$ and $S^3$](bennequin-tightness-of-standard-contact-r3-and-s3.md)
- [Legendrian submanifolds, Legendrian knots, and front/Lagrangian projections](legendrian-submanifolds-and-legendrian-knots.md)
- [Thurston–Bennequin number and rotation number of a Legendrian knot](thurston-bennequin-and-rotation-numbers.md)

## Proof depends on

- [Overtwisted disks and the tight versus overtwisted dichotomy](tight-and-overtwisted-contact-three-manifolds.md)
- [Thurston–Bennequin number and rotation number of a Legendrian knot](thurston-bennequin-and-rotation-numbers.md)
- [Signed index formula for a characteristic foliation](signed-index-formula-for-characteristic-foliations.md)
- [Vanishing Thurston–Bennequin number for a single boundary sign](vanishing-thurston-bennequin-number-for-a-single-boundary-sign.md)
- [Giroux–Fuchs cancellation of a same-sign elliptic–hyperbolic pair](giroux-fuchs-characteristic-foliation-cancellation.md)

## Expansion


An expansion of Eliashberg's characteristic-foliation proof factors into:

- **Generic perturbation of $\Sigma$ rel $\partial\Sigma = L$:** making $\Sigma_\xi$ Morse–Smale with elliptic ($e_\pm$) and hyperbolic ($h_\pm$) singularities of positive and negative sign;
- **Poincaré–Hopf index relations:** establishing $\chi(\Sigma) = (e_+ - h_+) + (e_- - h_-)$ and $\operatorname{rot}(L, [\Sigma]) = (e_+ - h_+) - (e_- - h_-)$ (and modifying $\Sigma$ near $L$ to track $\operatorname{tb}(L)$ via boundary singularities);
- **Giroux–Eliashberg elimination lemma in a tight contact $3$-manifold:** eliminating every positive elliptic singularity paired with a hyperbolic singularity (and symmetrically negative ones) without creating an overtwisted disk, forcing $e_+ - h_+ \le 0$ and $e_- - h_- \le 0$, which yields the Bennequin–Eliashberg inequality (Eliashberg 1992; Geiges, §4.6).

The signed index formula relates the counts of isolated, nondegenerate elliptic and hyperbolic singularities to the Euler characteristic and Euler number for a closed surface or a surface whose boundary curve is everywhere transverse to the contact planes (Eliashberg, §3.1, Proposition 3.1.1, p. 172). The boundary vanishing criterion treats a smooth Legendrian boundary whose singularities all have the same sign (§3.2, Proposition 3.2.2, p. 173). The Giroux–Fuchs lemma cancels a same-sign pair joined by a trajectory in the interior or along the smooth Legendrian boundary; in the latter case the boundary stays fixed (§3.3, Lemma 3.3.1, p. 173). The proof still requires a boundary calculation relating the counts to both Legendrian invariants for a general Seifert surface and a global argument using tightness to bound the relevant signed counts. Local cancellation alone does not establish that the required pairs exist.

## Sources

- Y. Eliashberg, *Contact 3-manifolds twenty years since J. Martinet's work*, Ann. Inst. Fourier 42 (1992), 165–192, Theorem 2.2.1, [doi:10.5802/aif.1288](https://doi.org/10.5802/aif.1288).
- D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque 107–108 (1983), 87–161, [Numdam](https://www.numdam.org/item/AST_1983__107-108__87_0/).
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Theorem 4.6.36 (The Bennequin–Eliashberg inequality in tight contact $3$-manifolds).
