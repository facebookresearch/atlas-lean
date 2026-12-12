# Goldberg–Sachs theorem

In a four-dimensional vacuum region with nowhere-zero Weyl tensor, a null direction field is tangent to a geodesic, shear-free null congruence exactly when it is a repeated principal null direction of the Weyl tensor. The theorem links a differential-geometric property of light rays to the algebraic type of the curvature, and it is the main tool for finding algebraically special vacuum solutions such as the Kerr metric.

Setting: Let $(M, g)$ be a four-dimensional Lorentzian manifold and $U \subseteq M$ an open set on which $R_{ab} = 0$ and the Weyl tensor $C_{abcd}$ vanishes nowhere. Let $k^a$ be a smooth nowhere-vanishing null vector field on $U$, completed to a null tetrad $(k^a, n^a, m^a, \bar m^a)$ with $k_a n^a = -1$ and $m_a \bar m^a = 1$. The integral curves of $k^a$ form a geodesic congruence if $k^b \nabla_b k^a$ is proportional to $k^a$, equivalently $\kappa = m^a k^b \nabla_b k_a = 0$, and the congruence is shear-free if moreover $\sigma = m^a m^b \nabla_b k_a = 0$. The vector $k^a$ is a repeated principal null direction of the Weyl tensor if

$$C_{abc[d} k_{e]} k^b k^c = 0,$$

equivalently $\Psi_0 = C_{abcd} k^a m^b k^c m^d = 0$ and $\Psi_1 = C_{abcd} k^a n^b k^c m^d = 0$ in the tetrad above.

**Theorem (Goldberg–Sachs 1962).** Under these hypotheses, the integral curves of $k^a$ form a geodesic shear-free null congruence on $U$ if and only if $k^a$ is a repeated principal null direction of the Weyl tensor at every point of $U$. In particular, $U$ admits a geodesic shear-free null congruence if and only if it admits a smooth null direction field that is a repeated principal null direction of the Weyl tensor at every point; in that case the Weyl tensor is algebraically special (Petrov type II, D, III or N) on $U$.

## Depends on

- [Petrov classification of the Weyl tensor](petrov-classification-of-weyl-tensor.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Geodesic motion and proper time](../../physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md)

## Proof depends on

- [Petrov classification of the Weyl tensor](petrov-classification-of-weyl-tensor.md)
- [Differential Bianchi identity for Lorentzian curvature](../../physical-cosmology/general-relativity-foundations/differential-bianchi-identity.md)

## Expansion

1. Set up the Newman–Penrose formalism: null tetrads, the twelve spin coefficients (including $\kappa$ and $\sigma$), the five Weyl scalars $\Psi_0, \dots, \Psi_4$, and the transformation of these quantities under null rotations about $k^a$.
2. Prove the equivalence between the tensorial condition $C_{abc[d} k_{e]} k^b k^c = 0$ and $\Psi_0 = \Psi_1 = 0$.
3. Write the vacuum Ricci identities and Bianchi identities in Newman–Penrose form; in vacuum the Bianchi identities are first-order equations for the $\Psi_k$ with coefficients given by spin coefficients.
4. Direct implication: if $\kappa = \sigma = 0$, combine the Ricci identity for $D\sigma$ and the Bianchi identities to show $\Psi_0 = 0$ and then $\Psi_1 = 0$.
5. Converse implication: if $\Psi_0 = \Psi_1 = 0$, the Bianchi identities give algebraic relations of the form $\kappa \Psi_2 = 0$ and $\sigma \Psi_2 = 0$, together with analogous relations involving $\Psi_3$ and $\Psi_4$ when $\Psi_2 = 0$; a case analysis over the algebraically special types, using that the Weyl tensor is nonzero, yields $\kappa = \sigma = 0$.
6. Translate back from the Newman–Penrose quantities to the invariant statement about congruences and Petrov types.

## Sources

- J. N. Goldberg, R. K. Sachs, *A theorem on Petrov types*, Acta Physica Polonica **22** (Supplement), 13–23 (1962); republished as a Golden Oldie in General Relativity and Gravitation **41** (2), 433–444 (2009). doi:10.1007/s10714-008-0722-5. The main theorem relating shear-free geodesic null congruences and repeated principal null directions in vacuum.
- E. T. Newman, R. Penrose, *An approach to gravitational radiation by a method of spin coefficients*, Journal of Mathematical Physics **3** (3), 566–578 (1962). doi:10.1063/1.1724257. The spin-coefficient formalism in which the proof is carried out.
- R. Penrose, W. Rindler, *Spinors and Space-Time. Volume 1: Two-Spinor Calculus and Relativistic Fields*, Cambridge University Press (1984). ISBN 0-521-24527-3. Two-spinor calculus underlying the Newman–Penrose formalism.
