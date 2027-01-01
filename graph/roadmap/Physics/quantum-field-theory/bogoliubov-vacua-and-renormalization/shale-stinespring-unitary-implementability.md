# Shale–Stinespring criterion for unitary implementability of Bogoliubov transformations

A Bogoliubov transformation $b(f) = a(Uf) + a^*(Vf)$ is implemented by a unitary operator on Fock space, $\mathcal{U}\, a(f)\, \mathcal{U}^* = \overline{b(f)}$ with the closure of $b(f)$ on the right, if and only if its antilinear part $V$ is Hilbert–Schmidt. This equivalence holds for both bosons and fermions (Lill, §1 and §3.2); Penrose (Chapter 26 (not read; unverified)) states the resulting uniqueness up to a phase of the implementer and transformed vacuum.

**Setting.** Let $\mathcal{H}$ be a complex separable Hilbert space and $T = U + V$ a bosonic or fermionic [Bogoliubov transformation](bogoliubov-transformations-on-fock-space.md) on $\mathcal{H}$, with $U$ bounded linear, $V$ bounded antilinear, and transformed operators $b(f) = a(Uf) + a^*(Vf)$ on the Fock space $\mathcal{F}_+(\mathcal{H})$ (bosons) or $\mathcal{F}_-(\mathcal{H})$ (fermions). The antilinear operator $V$ is **Hilbert–Schmidt** if

$$
\sum_{n} \| V e_n \|^2 < \infty
$$

for one, equivalently every, orthonormal basis $(e_n)$ of $\mathcal{H}$; the sum equals $\operatorname{Tr}(V^* V)$, the trace of the positive linear operator $V^*V$. In coordinates this is the [Hilbert–Schmidt condition](../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md) on the matrix $(\langle e_m, V e_n \rangle)$.

A unitary $\mathcal{U}$ on the Fock space **implements** $T$ if $\mathcal{U}$ maps the domain of each closed operator $a(f)$ onto the domain of the closure of $b(f)$ and

$$
\mathcal{U}\, a(f)\, \mathcal{U}^* = \overline{b(f)} \qquad \text{for every } f \in \mathcal{H},
$$

where the bar denotes closure (in the fermionic case $b(f)$, defined on finite-particle vectors, is bounded, and $\overline{b(f)}$ is its unique bounded extension to the whole Fock space).

**Theorem.** In both the bosonic and the fermionic case:

1. (Lill, §1, p. 3, and §3.2.) $T$ is implemented by some unitary $\mathcal{U}$ on the Fock space if and only if $V$ is Hilbert–Schmidt, that is $\operatorname{Tr}(V^*V) < \infty$.
2. (As stated in Penrose, Chapter 26 (not read; unverified).) If $\mathcal{U}_1$ and $\mathcal{U}_2$ both implement $T$, then $\mathcal{U}_2 = c\, \mathcal{U}_1$ for some $c \in \mathbb{C}$ with $|c| = 1$.
3. (As stated in Penrose, Chapter 26 (not read; unverified).) When $V$ is Hilbert–Schmidt, the vector $\mathcal{U}\Omega$ is the unique (up to a phase) unit vector annihilated by every $\overline{b(f)}$.

When $V$ is not Hilbert–Schmidt, the representation $f \mapsto \overline{b(f)}$ on the given Fock space is not unitarily equivalent to the Fock representation $f \mapsto a(f)$, and no unit vector of this Fock space is annihilated by every $\overline{b(f)}$. The vacuum of the $b$-operators then lies in the Hilbert space of another representation of the canonical commutation or anticommutation relations, inequivalent to the first.

## Depends on

- [Bogoliubov transformations of the canonical commutation and anticommutation relations](bogoliubov-transformations-on-fock-space.md)
- [Hilbert–Schmidt operator on ℓ²](../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md)

## Proof depends on

- [Bogoliubov transformations of the canonical commutation and anticommutation relations](bogoliubov-transformations-on-fock-space.md)
- [Hilbert–Schmidt operator on ℓ²](../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md)

## Expansion

A good breakdown separates:

- the construction of symmetric and antisymmetric Fock spaces with closed creation and annihilation operators, and the irreducibility of the Fock representation;
- the Hilbert–Schmidt theory of antilinear operators and the polar and Takagi-type normal forms of $U$ and $V$ for symplectic and orthogonal transformations;
- the sufficiency direction for invertible $U$: the explicit Gaussian vacuum $\exp\big(-\tfrac12 \sum_{m,n} K_{mn}\, a^*(e_m) a^*(e_n)\big)\Omega$, normalized, with $K$ built from $V$ and $U^{-1}$, and its normalizability exactly when $V$ is Hilbert–Schmidt; for singular fermionic $U$, treat the occupied modes separately and use the Gaussian construction on the remaining modes;
- the necessity direction: finiteness of $\operatorname{Tr}(V^*V)$ for a $b$-vacuum in Fock space, together with the fermionic Pfaffian variant;
- the dichotomy that non-implementable transformations give representations disjoint from the Fock one.

A good breakdown of this node includes pages for Fock spaces with their creation and annihilation operators, and for Hilbert–Schmidt operators on an abstract separable Hilbert space, including antilinear ones.

## Sources

- S. Lill, "Implementing Bogoliubov transformations beyond the Shale–Stinespring condition", *Journal of Statistical Physics* 192 (2025), 44 ([arXiv:2204.13407v2](https://arxiv.org/abs/2204.13407v2)), §1 (p. 3) and §§3.1–3.2.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 26 (not read; unverified).
