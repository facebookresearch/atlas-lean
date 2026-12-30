# Partons and quantum chromodynamics

Why can a quark scatter weakly at short distances even though no isolated quark is observed? Start with what carries color, then use the running coupling to decide where a perturbative calculation can be trusted. This module assumes Dirac spinors, matrix commutators and the QED covariant derivative.

For the group notation, specialize the [special unitary group](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-special-unitary-group.md) to three complex coordinates; compactness itself is not needed here.

## 1. What carries color?

The color group $SU(3)$ consists of unitary $3\times3$ complex matrices of determinant one. For each flavor, a quark has a color index in the fundamental representation $\mathbf 3$: its color column transforms as $q\mapsto Uq$. An antiquark carries the conjugate representation $\bar{\mathbf 3}$. A color rotation mixes the three components of one flavor; it does not turn an up quark into a down quark. A singlet is unchanged by every color rotation. For instance, contracting a quark with an antiquark gives a singlet because $U^\dagger U=1$.

Write the gauge potential as $G_\mu=\sum_{a=1}^{8}G_\mu^a T^a$, with Hermitian generators $T^a=\lambda^a/2$ and $\operatorname{tr}(T^a T^b)=\delta^{ab}/2$. There are eight gluon components, not nine: the Hermitian $3\times3$ matrices have nine real parameters and tracelessness removes one. Their color representation is the adjoint: under a **constant** color rotation the matrix transforms as $G_\mu\mapsto U G_\mu U^\dagger$. For a local rotation the potential also has a derivative term; it is the field strength that transforms by conjugation alone.

- [Quadratic Casimir of the quark color representation](color-casimir-fundamental.md)
- [Singlet and octet color components of a quark–antiquark pair](color-channel-projections.md)
- [Color factors for quark–antiquark exchange](color-exchange-eigenvalues.md)

## 2. Where QCD differs from QED

With $D_\mu=\partial_\mu-i g_s G_\mu$, the QCD field strength is

$$
G_{\mu\nu}=\partial_\mu G_\nu-\partial_\nu G_\mu-i g_s[G_\mu,G_\nu].
$$

Take constant potentials $G_1=T^1$, $G_2=T^2$. The first two Gell-Mann generators obey $[T^1,T^2]=iT^3$, so the derivative terms vanish but $G_{12}=g_sT^3$. For an Abelian $U(1)$ potential the same constant-field test gives zero: the commutator vanishes identically. In QCD the cross term and the commutator squared in $\operatorname{tr}(G_{\mu\nu}G^{\mu\nu})$ give three- and four-gluon interactions. The Maxwell kinetic term has no corresponding photon self-interaction. [Tong, *The Standard Model*, ch. 3, Eqs. (3.1)–(3.8)](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf) fixes these sign and generator conventions; the [Particle Data Group, §9.1](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf) identifies the representations and vertices.

## 3. From color to scale

The renormalization scale $\mu_R$ specifies where the renormalized coupling $\alpha_s=g_s^2/(4\pi)$ is evaluated. For a process with hard momentum scale $Q$, take $\mu_R=Q$ here. At one loop gluons contribute to antiscreening and quarks to screening. With three active flavors the gluon contribution wins: the coupling decreases as $Q$ increases. The sign and coefficient come from a quantum loop calculation, not from counting gluon components or evaluating the classical commutator.

- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [The one-loop coupling solves the truncated beta equation](one-loop-beta-equation.md)
- [A positive one-loop solution determines its scale](one-loop-scale-from-solution.md)
- [Evolving a one-loop coupling from a reference measurement](one-loop-reference-step.md)
- [Correctness of the one-loop reference step](one-loop-reference-step-correctness.md)
- [Ultraviolet limit of the fixed-flavor one-loop coupling](one-loop-ultraviolet-limit.md)

Use the worked comparison on the coupling definition page to predict what changes between $10\Lambda$ and $100\Lambda$. Then take the opposite limit, $Q\downarrow\Lambda$. Why can the same formula justify a calculation in the first case but not establish confinement in the second? [MIT 8.701, lesson 5.5](https://ocw.mit.edu/courses/8-701-introduction-to-nuclear-and-particle-physics-fall-2020/01d68c3696027c2d6090f2d49e6673b5_jC96H8qT3DQ.pdf) compares screening in QED and QCD; [Tong, §§3.1.1 and 3.1.5](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf) separates perturbative running from the physics of confinement.

## 4. Optional application: what must be fitted?

- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)
- [Leading-order splitting functions for parton distributions](leading-order-splitting-functions-for-parton-distributions.md)
- [Leading-logarithmic scale dependence of parton distributions](leading-logarithmic-evolution-of-parton-moments.md)

Read the hard-scattering model first. It combines incoming quark densities, a quark–quark scattering cross section and fragmentation into the observed hadron; the running coupling alone supplies none of those distributions. Then read the moment-evolution page: evolution relates moments at two scales **given** their values at a reference scale and an evolution matrix. Its historical four-flavor choice is separate from the three-flavor exercise. See [Field and Feynman, §IV A, Eq. (4.1), p. 2601](https://authors.library.caltech.edu/records/sh6yj-zya21) and [Feynman, Field and Fox, §III B, Eqs. (3.4)–(3.5), pp. 3324–3325](https://authors.library.caltech.edu/records/a8xmb-q6107).

## Singlet and octet color components of a quark–antiquark pair

- [Partons and quantum chromodynamics](singlet-octet-color-components.md)
