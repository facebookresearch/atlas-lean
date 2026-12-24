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

1. Construct the Wu-orientation spectrum $MO\langle v_{2k+2} \rangle$ and the Thom space $T(\xi)$, and describe the universal quadratic refinement using the functional $\operatorname{Sq}^{2k+2}$.
2. When $2k+2$ is not a power of $2$, establish the vanishing of $\Phi$ using the Adem decomposition of $\operatorname{Sq}^{2k+2}$.
3. Compute the Adams $E_2$-term for the fiber of $BO\langle v_{2k+2} \rangle \to BO$ and relate the resulting cobordism obstruction to the sphere calculation. For $2k+2=2^j$, identify the value of the filtration-two edge homomorphism on each $\alpha\in\pi_n^s$ with $\Phi(\alpha)h_j^2$.

## Depends on

- [Kervaire–Arf invariant of a framed manifold](kervaire-invariant-framed-manifold.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)
- [The mod-2 Adams E2-page of the sphere through filtration two](adams-e2-through-filtration-two.md)

## Proof depends on

- [Kervaire–Arf invariant of a framed manifold](kervaire-invariant-framed-manifold.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)
- [Pontryagin–Thom isomorphism for framed cobordism](../spectra-and-framed-bordism/pontryagin-thom-framed-bordism.md)
- [Mod-2 Steenrod squares](../steenrod-algebra-and-adams-spectral-sequence/steenrod-squares.md)
- [The mod-2 Adams E2-page of the sphere through filtration two](adams-e2-through-filtration-two.md)
- [The filtration-two edge homomorphism in the mod-2 Adams spectral sequence](adams-filtration-two-edge.md)

## Sources

- W. Browder, [“The Kervaire invariant of framed manifolds and its generalization”](https://doi.org/10.2307/1970686), *Annals of Mathematics* **90** (1969), 157–186, Theorem 6.1 and Corollary 6.2.
- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, [“On the nonexistence of elements of Kervaire invariant one”](https://doi.org/10.4007/annals.2016.184.1.1), *Annals of Mathematics* **184** (2016), 1–262, Section 1.
- H. Miller, [*Kervaire invariant one (after M. A. Hill, M. J. Hopkins, and D. C. Ravenel)*](https://math.mit.edu/~hrm/papers/bourbaki-kervaire.pdf), Séminaire Bourbaki, Exp. 1029, *Astérisque* **348** (2012), §§1.2–1.3, Theorem 1.1 and the opening of §1.3, pp. 1029–04 to 1029–05 of the author's November 2010 text, for detection via the edge homomorphism and the permanent cycle criterion.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Theorem 3.4.4(a), p. 87, for the equivalence between survival and existence.
