# Witt towers of enhanced oscillator representations

Let $F$, $\psi$, $D$, $\epsilon$, the $\epsilon$-Hermitian space $U$, the group $\bar G(U)$ and the monoid $\widehat{W}^+_U$ of [enhanced oscillator representations](enhanced-oscillator-representations.md) be as there. For $\sigma = (V, \omega) \in \widehat{W}^+_U$, put $\dim \sigma = \dim_D V$, and let $\operatorname{rank} \sigma$ be the split rank of $V$, the largest dimension of a totally isotropic $D$-subspace of $V$; $\sigma$ is anisotropic when $\operatorname{rank} \sigma = 0$.

Let $H$ be the hyperbolic plane among $-\epsilon$-Hermitian left $D$-vector spaces, of dimension $2$ and split rank $1$, and $e_1, e_2$ a basis of isotropic vectors of $H$, so that $U \otimes_D H = (U \otimes e_1) \oplus (U \otimes e_2)$ is a complete polarization. The hyperbolic plane of $\widehat{W}^+_U$ is $H_U = (H, \omega_U)$, where $\omega_U$ is the representation of $\bar J_U(H)$ on the Schwartz–Bruhat space $\mathcal{S}(U \otimes e_1)$ in which $(x_0 + y_0, t) \in \mathrm{H}(U \otimes_D H)$, with $x_0 \in U \otimes e_1$, $y_0 \in U \otimes e_2$ and $t \in F$, acts, for the product of the Heisenberg group fixed on the page of [enhanced oscillator representations](enhanced-oscillator-representations.md), by

$$\bigl((x_0 + y_0, t) \cdot \phi\bigr)(x) = \phi(x + x_0)\, \psi\bigl(t + \langle 2x + x_0, y_0 \rangle\bigr) \qquad (x \in U \otimes e_1),$$

and $\bar g \in \bar G(U)$ acts by $(\bar g \cdot \phi)(x \otimes e_1) = \phi(g^{-1}(x) \otimes e_1)$ for $x \in U$, with $g$ the image of $\bar g$ in $G(U)$.

Two elements $\sigma_1, \sigma_2 \in \widehat{W}^+_U$ are Witt equivalent when $\sigma_1 + m_1 H_U = \sigma_2 + m_2 H_U$ for some integers $m_1, m_2 \ge 0$. The equivalence classes are the Witt towers in $\widehat{W}^+_U$; $W_U$ is the set of these towers.

## Depends on

- [Enhanced oscillator representations](enhanced-oscillator-representations.md)
- [Stone–von Neumann theorem for Heisenberg groups over local fields](../stone-von-neumann-theorem.md), for Schwartz–Bruhat functions and the Schrödinger model, written there for the product with $\tfrac12$

## Proof depends on

- [Stone–von Neumann theorem for Heisenberg groups over local fields](../stone-von-neumann-theorem.md), for the irreducibility of the Schrödinger model when $F$ is non-archimedean (its item 3)

## Expansion

A good expansion adds a page stating the smooth form of the Stone–von Neumann theorem for Heisenberg groups over archimedean $F$, for moderate growth smooth Fréchet representations, which the source cites from du Cloux (§7.2, p. 43).

## Sources

- B. Sun and C.-B. Zhu, Conservation relations for local theta correspondence, arXiv:1204.2969v3 (2014), <https://arxiv.org/abs/1204.2969v3>; the arXiv listing states that the paper is to appear in J. Amer. Math. Soc. (listing read 2026-12-29): §1.3, p. 4, for the split rank and the hyperbolic plane $H$; §1.2, equation (3), p. 3, for the action of the Heisenberg group; §1.4, equation (5), the hyperbolic plane $H_U$ and Definition 1.9, p. 6, with $\dim \sigma$ and $\operatorname{rank} \sigma$ just after it; §7.1–7.2, pp. 42–44, which keep these definitions in the archimedean case.
- F. du Cloux, Représentations tempérées des groupes de Lie nilpotents, J. Funct. Anal. 85 (1989), 420–457, for the smooth Stone–von Neumann theorem over archimedean $F$, cited in Sun and Zhu, §7.2, p. 43 (not read; unverified).
