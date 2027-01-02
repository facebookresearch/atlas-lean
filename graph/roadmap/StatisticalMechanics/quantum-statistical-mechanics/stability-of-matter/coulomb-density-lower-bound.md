# Density lower bound for kinetic energy and Coulomb repulsion

There are constants $A,B>0$ such that for all positive integers $N,q$ the following holds for every trace-one mixed state $\Gamma$ of $N$ fermions with $q$ spin states in three dimensions and finite kinetic energy $T_\Gamma$. Write $\rho=\rho_\Gamma$ for the number density and $P_\Gamma$ for the joint spatial probability density. With kinetic operator $\sum_i(-\Delta_{r_i})$, let

$$
W_\Gamma=\int_{(\mathbb R^3)^N}\left(\sum_{1\le i<j\le N}\frac{1}{|r_i-r_j|}\right)
P_\Gamma(r_1,\ldots,r_N)\,dr_1\cdots dr_N,
$$

where the sum is zero for $N=1$. Then

$$
T_\Gamma+W_\Gamma\ \ge\ A q^{-2/3}\int_{\mathbb R^3}\rho^{5/3}
+D(\rho,\rho)-B\int_{\mathbb R^3}\rho^{4/3},
\qquad
D(\rho,\rho)=\frac12\iint_{\mathbb R^3\times\mathbb R^3}\frac{\rho(r)\rho(r')}{|r-r'|}\,dr\,dr'.
$$

There is no external potential or nuclear repulsion in this bound. The negative term estimates the indirect energy, not just the exchange energy of a determinant.

## Depends on

- [Density and kinetic energy of a fermionic ensemble](fermionic-ensemble-density.md).
- [Thomas–Fermi energy functional](thomas-fermi-energy-functional.md): the convention for $D$ and its finiteness on nonnegative $L^1\cap L^{5/3}$ densities.

## Proof depends on

- [Lieb–Thirring bound for mixed fermionic states with spin](lieb-thirring-mixed-states.md): the positive density term and $L^{5/3}$ integrability.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): use exponents $2,2$ on $\rho^{1/2}$ and $\rho^{5/6}$ for the $L^{4/3}$ condition.
- [Lieb–Oxford inequality](../../../Chemistry/quantum-chemistry-and-spectroscopy/density-functional-theory/lieb-oxford-inequality.md): applied to the symmetric probability with density $P_\Gamma$.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, [*Universal Functionals in Density Functional Theory*](https://arxiv.org/abs/1912.10424v4), arXiv:1912.10424v4, §§2.2–2.3, (9), (12) and the comparison following (14), §§4.1–4.2, (32), (35), §5.1, (56), §5.3, Theorem 19, (66), and §6, first display on p. 39. This is the fixed-particle-number case of the combination of the two bounds for $d=3$, $s=1$. In applying them separately, the kinetic coefficient is doubled relative to the authors' $-\Delta/2$ convention; the Coulomb terms are unchanged.
