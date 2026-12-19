# Lee canonical orientation generators

Each orientation $o$ of a link diagram $D$ determines an explicit cycle $\mathfrak{s}_o$ in $C_{\mathrm{Lee}}(D)$ supported on the oriented resolution $D_o$, constructed by assigning the diagonal basis elements $a = X + 1$ and $b = X - 1$ to the Seifert circles of $D_o$ according to a parity coloring.

Let $D$ be a diagram of an oriented link $L$, and let $o$ be any choice of orientation on the components of $L$ (possibly differing from the fixed orientation of $L$). Let $\alpha_o \in \{0,1\}^c$ be the oriented smoothing state of $(D, o)$, so that $D_{\alpha_o}$ is the disjoint union of oriented Seifert circles of $(D, o)$.

For each Seifert circle $C$ of $D_{\alpha_o}$, define its *parity* $\mathrm{par}_o(C) \in \mathbb{Z}/2\mathbb{Z}$ following Rasmussen (Section 2.4) by adding the number of circles of $D_{\alpha_o}$ strictly enclosing $C$ (equivalently, the mod-$2$ intersection count of a generic ray from a point of $C$ to $\infty$ in $\mathbb{R}^2$ with all circles of $D_{\alpha_o} \setminus \{C\}$) to the orientation bit of $C$ ($1$ if $C$ has the standard counterclockwise orientation, $0$ if $C$ is oriented clockwise), modulo $2$:

$$
\mathrm{par}_o(C) \equiv |\{C' \in \pi_0(D_{\alpha_o}) \setminus \{C\} : C' \text{ encloses } C\}| + \mathbf{1}_{C \text{ counterclockwise}} \pmod 2.
$$

Assign to each circle $C$ the label

$$
\ell_o(C) = \begin{cases} a = X + 1 & \text{if } \mathrm{par}_o(C) = 0, \\ b = X - 1 & \text{if } \mathrm{par}_o(C) = 1. \end{cases}
$$

The *canonical Lee generator* associated to $o$ is the tensor

$$
\mathfrak{s}_o = \bigotimes_{C \in \pi_0(D_{\alpha_o})} \ell_o(C) \in V_{\alpha_o}(D; \mathbb{Q}) \subset C_{\mathrm{Lee}}(D).
$$

At every crossing of $D$ where $\alpha_o$ has a $0$-smoothing (i.e. every $o$-positive crossing), the two adjacent arcs belong to Seifert circles of *opposite* parity colors ($a$ and $b$). Since $m_{\mathrm{Lee}}(a \otimes b) = m_{\mathrm{Lee}}(b \otimes a) = 0$, every outgoing edge map from $\alpha_o$ annihilates $\mathfrak{s}_o$, proving directly that $d_{\mathrm{Lee}}(\mathfrak{s}_o) = 0$.

## Depends on

- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)
- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md)

## Proof depends on

- [Lee's filtered Frobenius algebra deformation](lee-filtered-frobenius-algebra.md)

## Sources

- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 4.4, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.4, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
