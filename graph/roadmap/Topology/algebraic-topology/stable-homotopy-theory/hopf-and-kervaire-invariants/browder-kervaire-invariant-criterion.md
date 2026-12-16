# Browder theorem on the Kervaire invariant

The Kervaire invariant homomorphism $\Phi \colon \pi_{4k+2}^s \to \mathbb{Z}/2$ vanishes unless $4k + 2 = 2^{j+1} - 2$ for some integer $j \ge 1$. In dimension $n = 2^{j+1} - 2$, there exists a closed framed smooth $n$-manifold of Kervaire invariant one if and only if $h_j^2 \in \operatorname{Ext}_{\mathcal{A}_2}^{2, 2^{j+1}}(\mathbb{F}_2, \mathbb{F}_2)$ is a permanent cycle in the mod-$2$ Adams spectral sequence.

Let $n = 4k + 2$ ($k \ge 0$) and let $\Phi \colon \Omega_n^{\mathrm{fr}} \cong \pi_n^s \to \mathbb{Z}/2$ be the Kervaire–Arf invariant homomorphism.

1. **Dimension restriction:** if $n + 2$ is not a power of $2$, then $\Phi(\alpha) = 0$ for every $\alpha \in \pi_n^s$.
2. **Adams spectral sequence detection:** for every integer $j \ge 1$ and $n = 2^{j+1} - 2$, a class $\theta_j \in \pi_{2^{j+1}-2}^s$ has $\Phi(\theta_j) = 1$ if and only if $\theta_j$ is detected in Adams filtration $2$ by the nonzero class

$$
h_j^2 \in \operatorname{Ext}_{\mathcal{A}_2}^{2, 2^{j+1}}(\mathbb{F}_2, \mathbb{F}_2)
$$

(in particular, $h_1^2$ and $h_2^2$ detect $\eta^2$ and $\nu^2$, respectively). Consequently, a framed $(2^{j+1} - 2)$-manifold of Kervaire invariant $1$ exists if and only if $h_j^2$ survives to $E_\infty^{2, 2^{j+1}}$ (that is, $d_r(h_j^2) = 0$ for all $r \ge 2$).

## Expansion

Decompose Browder's proof into: (1) construction of the Wu-orientation spectrum $MO\langle v_{2k+2} \rangle$ and its Thom space $T(\xi)$ whose universal quadratic refinement is given by the functional primary operation $\operatorname{Sq}^{2k+2}$; (2) proof that when $2k + 2$ is not a power of $2$, decomposing $\operatorname{Sq}^{2k+2}$ via the Adem relations forces the functional $\operatorname{Sq}^{2k+2}$ (and hence $\Phi$) to vanish; (3) computation of the mod-$2$ Adams $E_2$-term of the fiber of $BO\langle v_{2k+2} \rangle \to BO$ showing $h_j^2$ is the unique filtration-$2$ obstruction to null-cobordism with trivial Kervaire invariant; and (4) verification that $h_j^2$ survives precisely when $\Phi$ is surjective in stem $2^{j+1} - 2$.

## Depends on

- [Kervaire–Arf invariant of a framed manifold](kervaire-invariant-framed-manifold.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)

## Proof depends on

- [Kervaire–Arf invariant of a framed manifold](kervaire-invariant-framed-manifold.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)
- [Pontryagin–Thom isomorphism for framed cobordism](../spectra-and-the-stable-homotopy-category/spectra-and-framed-bordism/pontryagin-thom-framed-bordism.md)

## Sources

- W. Browder, [“The Kervaire invariant of framed manifolds and its generalization”](https://doi.org/10.2307/1970686), *Annals of Mathematics* **90** (1969), 157–186, Theorem 6.1 and Corollary 6.2.
- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, [“On the nonexistence of elements of Kervaire invariant one”](https://doi.org/10.4007/annals.2016.184.1.1), *Annals of Mathematics* **184** (2016), 1–262, Section 1.
