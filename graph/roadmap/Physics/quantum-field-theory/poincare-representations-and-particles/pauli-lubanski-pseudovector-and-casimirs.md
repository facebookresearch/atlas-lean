# Pauli–Lubanski pseudovector and the Poincaré Casimir invariants

The Pauli–Lubanski operator $W^\mu = -\tfrac12 \varepsilon^{\mu\nu\rho\sigma} M_{\nu\rho} P_\sigma$ is orthogonal to $P^\mu$, commutes with the translations and transforms as a four-vector. $P_\mu P^\mu$ and $W_\mu W^\mu$ commute with every generator; they equal $m^2$ and $-m^2 s(s+1)$ for mass $m > 0$ and spin $s$, and $W^\mu = h P^\mu$ for helicity $h$.

**Conventions.** As in [the Poincaré Lie algebra page](relativistic-angular-momentum-tensor.md): metric $\eta = \operatorname{diag}(+1, -1, -1, -1)$, $U(a, 1) = e^{i P \cdot a}$, and generators $P^\mu$, $M^{\mu\nu} = -M^{\nu\mu}$ obeying

$$
[P^\mu, M^{\rho\sigma}] = i\left(\eta^{\mu\rho} P^\sigma - \eta^{\mu\sigma} P^\rho\right), \qquad [M^{\mu\nu}, M^{\rho\sigma}] = i\left(\eta^{\nu\rho} M^{\mu\sigma} - \eta^{\mu\rho} M^{\nu\sigma} - \eta^{\nu\sigma} M^{\mu\rho} + \eta^{\mu\sigma} M^{\nu\rho}\right).
$$

The Levi-Civita symbol $\varepsilon^{\mu\nu\rho\sigma}$ is totally antisymmetric with $\varepsilon^{0123} = +1$, hence $\varepsilon_{0123} = -1$. All operator identities below hold on the Gårding domain $\mathcal{D}_G$ of a strongly continuous unitary representation $U$ of $\widetilde{\mathcal{P}}_+^\uparrow = \mathbb{R}^{1,3} \rtimes \mathrm{SL}(2, \mathbb{C})$, which every generator maps into itself.

**Definition.** The **Pauli–Lubanski pseudovector** is

$$
W^\mu = -\tfrac12\, \varepsilon^{\mu\nu\rho\sigma} M_{\nu\rho} P_\sigma ,
$$

and the order of $M_{\nu\rho}$ and $P_\sigma$ does not matter, because $\varepsilon^{\mu\nu\rho\sigma} [M_{\nu\rho}, P_\sigma] = 0$.

**Theorem.** On $\mathcal{D}_G$:

1. **Orthogonality:** $W_\mu P^\mu = P^\mu W_\mu = 0$.
2. **Translation invariance:** $[P^\mu, W^\nu] = 0$.
3. **Vector transformation law:** $[M^{\mu\nu}, W^\rho] = i\left(\eta^{\nu\rho} W^\mu - \eta^{\mu\rho} W^\nu\right)$, the same law as $[M^{\mu\nu}, P^\rho] = i\left(\eta^{\nu\rho} P^\mu - \eta^{\mu\rho} P^\nu\right)$.
4. **Casimir invariants:** $C_1 = P_\mu P^\mu$ and $C_2 = W_\mu W^\mu$ commute with every $P^\mu$ and every $M^{\mu\nu}$.
5. **Components:** with the angular momentum $J^j = \tfrac12 \varepsilon^{jkl} M^{kl}$ and boost generators $K^j = M^{0j}$ ($j, k, l \in \{1, 2, 3\}$, $\varepsilon^{123} = 1$),

    $$
    W^0 = \sum_{j} J^j P^j, \qquad W^j = P^0 J^j + \sum_{k, l} \varepsilon^{jkl} K^k P^l .
    $$

6. **Values on the irreducible positive-energy representations** of [Wigner's classification](wigner-little-groups-and-classification.md):
   - on the massive representation of mass $m > 0$ and spin $s \in \{0, \tfrac12, 1, \tfrac32, \dots\}$, $C_1 = m^2$ and $C_2 = -m^2 s(s+1)$ (as multiples of the identity);
   - on the massless representation of helicity $h \in \tfrac12 \mathbb{Z}$, $C_1 = C_2 = 0$ and $W^\mu = h P^\mu$ for $\mu = 0, 1, 2, 3$.

By items 5 and 6, on the helicity-$h$ representation $\sum_j J^j P^j = h P^0$, so $h$ is the component of angular momentum along the direction of motion.

## Depends on

- [Relativistic angular momentum tensor and the Poincaré Lie algebra](relativistic-angular-momentum-tensor.md)
- [Wigner classification of positive-energy particle representations](wigner-little-groups-and-classification.md)

## Proof depends on

- [Relativistic angular momentum tensor and the Poincaré Lie algebra](relativistic-angular-momentum-tensor.md)
- [Wigner classification of positive-energy particle representations](wigner-little-groups-and-classification.md)

## Sources

- S. Weinberg, *The Quantum Theory of Fields, Vol. I: Foundations*, Cambridge University Press, 1995. https://doi.org/10.1017/CBO9781139644167, §2.5 (one-particle states, little groups, spin and helicity).
- M. Maggiore, *A Modern Introduction to Quantum Field Theory*, Oxford University Press, 2005, Chapter 2 (the Pauli–Lubanski four-vector and the Casimir operators of the Poincaré group, metric $(+,-,-,-)$).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 22 (spin and the Pauli–Lubanski vector).
