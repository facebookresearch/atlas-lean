# Hill–Hopkins–Ravenel Kervaire invariant one theorem

For every integer $j \ge 7$, equivalently every dimension $n = 2^{j+1} - 2 \ge 254$, the class $h_j^2 \in \operatorname{Ext}_{\mathcal{A}_2}^{2, 2^{j+1}}(\mathbb{F}_2, \mathbb{F}_2)$ is not a permanent cycle in the mod-$2$ Adams spectral sequence, and consequently no closed stably framed smooth $n$-manifold of Kervaire invariant one exists.

Let $j \ge 7$ be an integer, so $n = 2^{j+1} - 2 \ge 254$. Then:

1. The element $h_j^2 \in \operatorname{Ext}_{\mathcal{A}_2}^{2, 2^{j+1}}(\mathbb{F}_2, \mathbb{F}_2)$ supports a nonzero differential in the mod-$2$ Adams spectral sequence for the sphere spectrum.
2. Equivalently, by Browder's theorem, the Kervaire–Arf invariant homomorphism $\Phi \colon \Omega_{2^{j+1}-2}^{\mathrm{fr}} \cong \pi_{2^{j+1}-2}^s \to \mathbb{Z}/2$ is identically zero for every $j \ge 7$.

Together with Browder's dimension restriction and classical existence in dimensions $2, 6, 14, 30, 62$, this leaves only $j = 6$ ($n = 126$) outside the scope of the Hill–Hopkins–Ravenel nonexistence range $j \ge 7$.

## Expansion

Break the Hill–Hopkins–Ravenel proof into its five equivariant pillars for the cyclic group $G = C_8$: (1) construction of the $C_8$-equivariant commutative ring spectrum $\Omega = D^{-1} N_{C_2}^{C_8} MU_{\mathbb{R}}$ via the multiplicative Hill–Hopkins–Ravenel norm of Real cobordism $MU_{\mathbb{R}}$ and inversion of an equivariant periodicity class $D$, together with the **Detection Theorem** showing that the image of any Kervaire-invariant-one element $\theta_j$ ($j > 2$) in $\pi_{2^{j+1}-2}(\Omega^{hC_8})$ is nonzero; (2) the **Slice Theorem** computing the equivariant slice filtration of $N_{C_2}^{C_8} MU_{\mathbb{R}}$ and its slice spectral sequence; (3) the **Homotopy Fixed Point Theorem** proving that the canonical map $\Omega^{C_8} \to \Omega^{hC_8}$ is an equivalence (linking categorical and homotopy fixed points); (4) the **Gap Theorem** proving $\pi_k(\Omega^{C_8}) = 0$ for $-3 \le k \le -1$ (in particular $\pi_{-2}(\Omega^{C_8}) = 0$); and (5) the **Periodicity Theorem** proving $\pi_*(\Omega^{C_8})$ is $256$-periodic, so for every $j \ge 7$, $2^{j+1} - 2 \equiv -2 \pmod{256}$ forces $\pi_{2^{j+1}-2}(\Omega^{hC_8}) \cong \pi_{2^{j+1}-2}(\Omega^{C_8}) = 0$, contradicting detection.

## Depends on

- [Browder theorem on the Kervaire invariant](browder-kervaire-invariant-criterion.md)
- [Existence of framed manifolds of Kervaire invariant one in dimensions 2, 6, 14, 30, and 62](classical-kervaire-invariant-existence.md)
- [Complex cobordism](../../complex-oriented-cohomology/complex-cobordism.md)
- [Ring spectra](../ring-spectra.md)

## Proof depends on

- [Browder theorem on the Kervaire invariant](browder-kervaire-invariant-criterion.md)
- [Complex cobordism](../../complex-oriented-cohomology/complex-cobordism.md)
- [Ring spectra](../ring-spectra.md)
- [Orthogonal spectra](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/orthogonal-spectra.md)

## Sources

- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, [“On the nonexistence of elements of Kervaire invariant one”](https://doi.org/10.4007/annals.2016.184.1.1), *Annals of Mathematics* **184** (2016), 1–262, Theorem 1.1, Theorem 1.2, and Sections 9–11.
