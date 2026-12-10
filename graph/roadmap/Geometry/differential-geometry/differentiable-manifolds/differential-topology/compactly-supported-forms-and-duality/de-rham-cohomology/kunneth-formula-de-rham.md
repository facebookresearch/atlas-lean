# Künneth formula for de Rham cohomology

For smooth manifolds $M$ and $N$ where at least one has a finite good open cover, the external wedge product $\pi_M^* \alpha \wedge \pi_N^* \beta$ identifies $H^k_{\mathrm{dR}}(M \times N)$ with the direct sum of tensor products of the de Rham cohomologies of $M$ and $N$.

Let $M$ and $N$ be Hausdorff, second-countable smooth manifolds without boundary, and assume that $M$ admits a finite good open cover (a finite cover by open sets all of whose nonempty finite intersections are diffeomorphic to Euclidean space; every compact smooth manifold admits such a cover). Let $\pi_M : M \times N \to M$ and $\pi_N : M \times N \to N$ be the coordinate projections.

Then for every integer $k \ge 0$, the external wedge product $([\alpha], [\beta]) \mapsto [\pi_M^* \alpha \wedge \pi_N^* \beta]$ induces a canonical linear isomorphism

$$\bigoplus_{p + q = k} H^p_{\mathrm{dR}}(M) \otimes_{\mathbb{R}} H^q_{\mathrm{dR}}(N) \xrightarrow{\;\sim\;} H^k_{\mathrm{dR}}(M \times N).$$

The finite good cover hypothesis ensures that the Mayer–Vietoris induction on the number of open sets terminates in finitely many steps.

## Depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Mayer–Vietoris sequences for de Rham cohomology](mayer-vietoris-for-de-rham-cohomology.md)

## Proof depends on

- [Mayer–Vietoris sequences for de Rham cohomology](mayer-vietoris-for-de-rham-cohomology.md)
- [Poincaré lemma for de Rham cohomology of Euclidean space](poincare-lemma-euclidean.md)
- [Homotopy invariance of de Rham cohomology](homotopy-invariance-of-de-rham-cohomology.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §5, Theorem 5.8, pp. 47–50.
