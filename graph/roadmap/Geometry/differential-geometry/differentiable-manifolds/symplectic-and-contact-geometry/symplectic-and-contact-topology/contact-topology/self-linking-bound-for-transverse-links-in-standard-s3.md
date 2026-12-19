# Bennequin's self-linking bound for transverse links in standard contact $S^3$

Let $F_0$ be the standard [contact structure](contact-manifold-and-contact-structure.md) on $S^3 = \{(z_0, z_1) \in \mathbb C^2 : |z_0|^2 + |z_1|^2 = 1\}$, oriented by $\alpha_{\mathrm{std}} \wedge d\alpha_{\mathrm{std}}$, the field of planes orthogonal to the fibres of the [Hopf fibration](../../../../../../Topology/algebraic-topology/stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/complex-hopf-fibration.md), and let $\Gamma \subset S^3$ be a link transverse to $F_0$ on which the standard contact form $\alpha_{\mathrm{std}} = \tfrac12\sum_{j=1}^2 (x_j\,dy_j - y_j\,dx_j)$ is everywhere positive, or everywhere negative, on the oriented tangent of $\Gamma$ (an *ascending*, or *descending*, link). The *self-linking number* $\ell(\Gamma)$ is the linking number of $\Gamma$ with the link obtained by pushing $\Gamma$ slightly along a nowhere-vanishing section of $F_0$. With $\chi(\Gamma)$ the largest Euler characteristic of a [Seifert surface](../../../../../../Topology/knot-theory/slice-genus-and-categorified-applications/seifert-surface-and-three-genus.md) of $\Gamma$ without closed components, not necessarily connected,

$$
\ell(\Gamma) \le -\chi(\Gamma).
$$

## Depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](../../../../../../Topology/knot-theory/slice-genus-and-categorified-applications/seifert-surface-and-three-genus.md)
- [Complex Hopf fibration and higher homotopy of the 2-sphere](../../../../../../Topology/algebraic-topology/stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/complex-hopf-fibration.md)

## Proof depends on

- [Bennequin's inequality for closed braids](bennequin-inequality-for-closed-braids.md)
- [Transverse links in standard contact $S^3$ are transversely isotopic to links nearly tangent to the Hopf fibres](transverse-links-in-standard-s3-near-hopf-fibres.md)

## Expansion

- Prove that $\ell(\Gamma)$ does not depend on the choice of nowhere-vanishing section of $F_0$ (Bennequin, n° 17, Proposition 5).
- Prove that the self-linking number $\ell(\Gamma)$ is invariant under isotopy through links transverse to $F_0$ (stated without proof in Bennequin, n° 17).
- Prove that an ascending link $\Gamma$ that is $C^1$-close to the Hopf fibre $\{z_1 = 0\}$ satisfies $\ell(\Gamma) = c(\Gamma) - n(\Gamma)$, where $n(\Gamma)$ is the number of points of $\Gamma$ with a given value of $\theta_0 = \arg z_0$ and $c(\Gamma)$ is the linking number of $\Gamma$ with its translate along a constant direction of the $z_1$-plane (used without proof in Bennequin, n° 25, citing n° 16).
- Prove that an ascending link whose tangent is close to the Hopf fibre direction is transversely isotopic to an ascending link $C^1$-close to the fibre $\{z_1 = 0\}$ (not covered in Bennequin).
- Prove that the inequality $|c| \le n - \chi$ for closed braids around the $z$-axis of $\mathbb R^3$ transfers, through $S^3 = \mathbb R^3 \cup \{\infty\}$, to ascending links $\Gamma$ that are $C^1$-close to the Hopf fibre $\{z_1 = 0\}$, with $n(\Gamma)$ the number of points of $\Gamma$ with a given value of $\theta_0 = \arg z_0$ and $c(\Gamma)$ the linking number of $\Gamma$ with its translate along a constant direction of the $z_1$-plane (stated without proof in Bennequin, n° 9).
- Prove that reversing the orientation of every component of $\Gamma$ exchanges ascending and descending links and leaves $\ell(\Gamma)$ and $\chi(\Gamma)$ unchanged (Bennequin, n° 17, Proposition 5).

## Sources

- D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque 107–108 (1983), 87–161, [Numdam](https://www.numdam.org/item/AST_1983__107-108__87_0/), Théorème 11 (n° 16, n° 17 and n° 25).
