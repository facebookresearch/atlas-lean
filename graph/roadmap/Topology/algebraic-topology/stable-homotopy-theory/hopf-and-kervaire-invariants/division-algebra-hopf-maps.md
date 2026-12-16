# Division-algebra Hopf maps in dimensions 1, 2, 4, and 8

The four real normed division algebras $\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}$ of dimensions $n = 1, 2, 4, 8$ yield the real, complex, quaternionic, and octonionic Hopf maps $S^{2n-1} \to S^n$, whose mapping cones are the projective planes $\mathbb{RP}^2, \mathbb{CP}^2, \mathbb{HP}^2, \mathbb{OP}^2$ and whose mod-$2$ (and for $n = 2, 4, 8$ integral) Hopf invariants equal $\pm 1$.

For each normed division algebra $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}\}$ of real dimension $n \in \{1, 2, 4, 8\}$, the multiplication $\mu \colon S^{n-1} \times S^{n-1} \to S^{n-1}$ on unit elements feeds into the Hopf construction

$$
h_{\mathbb{K}} \colon S^{2n-1} \cong S^{n-1} * S^{n-1} \longrightarrow \Sigma S^{n-1} \cong S^n,
$$

yielding four locally trivial sphere bundles (for $\mathbb{R}, \mathbb{C}, \mathbb{H}$ principal bundles and for $\mathbb{O}$ a fiber bundle over $S^8 \cong \mathbb{OP}^1$). Because division-algebra multiplication on $S^{n-1} \times S^{n-1} \to S^{n-1}$ has bidegree $(1, 1)$ (restricting to homeomorphisms of degree $\pm 1$ on each factor), Hopf's bidegree formula for the Hopf construction gives $|H(h_{\mathbb{K}})| = 1$ for $n \in \{2, 4, 8\}$:

1. **$n = 1$ ($\mathbb{R}$):** the real Hopf fibration $S^0 \hookrightarrow S^1 \xrightarrow{\eta_{\mathbb{R}}} S^1$ (the degree-$2$ map $z \mapsto z^2$ on $S^1$), with mapping cone $\mathbb{RP}^2$ on which $\operatorname{Sq}^1(x) = x^2 \neq 0$ in $H^*(\mathbb{RP}^2; \mathbb{F}_2)$, detecting $h_0 \in \operatorname{Ext}_{\mathcal{A}_2}^{1,1}(\mathbb{F}_2, \mathbb{F}_2)$.
2. **$n = 2$ ($\mathbb{C}$):** the complex Hopf map $\eta \colon S^3 \to S^2$ with mapping cone $\mathbb{CP}^2$ and integral Hopf invariant $H(\eta) = \pm 1$, detecting $h_1 \in \operatorname{Ext}_{\mathcal{A}_2}^{1,2}(\mathbb{F}_2, \mathbb{F}_2)$.
3. **$n = 4$ ($\mathbb{H}$):** the quaternionic Hopf map $\nu \colon S^7 \to S^4$ with mapping cone $\mathbb{HP}^2$ and integral Hopf invariant $H(\nu) = \pm 1$, detecting $h_2 \in \operatorname{Ext}_{\mathcal{A}_2}^{1,4}(\mathbb{F}_2, \mathbb{F}_2)$.
4. **$n = 8$ ($\mathbb{O}$):** the octonionic Hopf map $\sigma \colon S^{15} \to S^8$ with mapping cone the Cayley projective plane $\mathbb{OP}^2$ and integral Hopf invariant $H(\sigma) = \pm 1$, detecting $h_3 \in \operatorname{Ext}_{\mathcal{A}_2}^{1,8}(\mathbb{F}_2, \mathbb{F}_2)$.

## Depends on

- [Integral Hopf invariant](hopf-invariant.md)
- [Mod-2 Steenrod detection of the Hopf invariant](hopf-invariant-mod-two-steenrod.md)
- [Complex Hopf fibration and higher homotopy of the 2-sphere](../unstable-to-stable-and-serre-finiteness/complex-hopf-fibration.md)

## Proof depends on

- [Integral Hopf invariant](hopf-invariant.md)
- [Mod-2 Steenrod detection of the Hopf invariant](hopf-invariant-mod-two-steenrod.md)
- [Complex Hopf fibration and higher homotopy of the 2-sphere](../unstable-to-stable-and-serre-finiteness/complex-hopf-fibration.md)
- [The integral cohomology ring of finite complex projective space](../../homology-cohomology/singular-cohomology-and-cup-products/projective-space-cohomology.md)

## Sources

- H. Hopf, [“Über die Abbildungen von Sphären auf Sphären niedrigerer Dimension”](https://doi.org/10.4064/fm-25-1-427-440), *Fundamenta Mathematicae* **25** (1935), 427–440.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.B, pp. 428–429.
