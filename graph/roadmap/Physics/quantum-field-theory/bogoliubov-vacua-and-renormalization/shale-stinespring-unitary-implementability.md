# Shale–Stinespring criterion for unitary implementability of Bogoliubov transformations

A Bogoliubov transformation $b(f) = a(Uf) + a^*(Vf)$ is implemented by a unitary operator on Fock space, $\mathcal{U}\, a(f)\, \mathcal{U}^* = b(f)$, if and only if its antilinear part $V$ is Hilbert–Schmidt. This holds for bosons (Shale 1962) and for fermions (Shale–Stinespring 1965); the implementer is then unique up to a phase.

**Setting.** Let $\mathcal{H}$ be a complex separable Hilbert space and $T = U + V$ a bosonic or fermionic [Bogoliubov transformation](bogoliubov-transformations-on-fock-space.md) on $\mathcal{H}$, with $U$ bounded linear, $V$ bounded antilinear, and transformed operators $b(f) = a(Uf) + a^*(Vf)$ on the Fock space $\mathcal{F}_+(\mathcal{H})$ (bosons) or $\mathcal{F}_-(\mathcal{H})$ (fermions). The antilinear operator $V$ is **Hilbert–Schmidt** if

$$
\sum_{n} \| V e_n \|^2 < \infty
$$

for one, equivalently every, orthonormal basis $(e_n)$ of $\mathcal{H}$; the sum equals $\operatorname{Tr}(V^* V)$, the trace of the positive linear operator $V^*V$. In coordinates this is the [Hilbert–Schmidt condition](../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md) on the matrix $(\langle e_m, V e_n \rangle)$.

A unitary $\mathcal{U}$ on the Fock space **implements** $T$ if $\mathcal{U}$ maps the domain of each closed operator $a(f)$ onto the domain of the closure of $b(f)$ and

$$
\mathcal{U}\, a(f)\, \mathcal{U}^* = \overline{b(f)} \qquad \text{for every } f \in \mathcal{H},
$$

where the bar denotes closure (in the fermionic case all operators are bounded and no closure is needed).

**Theorem (Shale 1962; Shale–Stinespring 1965).** In both the bosonic and the fermionic case:

1. $T$ is implemented by some unitary $\mathcal{U}$ on the Fock space if and only if $V$ is Hilbert–Schmidt, that is $\operatorname{Tr}(V^*V) < \infty$.
2. If $\mathcal{U}_1$ and $\mathcal{U}_2$ both implement $T$, then $\mathcal{U}_2 = c\, \mathcal{U}_1$ for some $c \in \mathbb{C}$ with $|c| = 1$.
3. When $V$ is Hilbert–Schmidt, the vector $\mathcal{U}\Omega$ is the unique (up to a phase) unit vector annihilated by every $\overline{b(f)}$.

When $V$ is not Hilbert–Schmidt, the representation $f \mapsto b(f)$ is not unitarily equivalent to the Fock representation $f \mapsto a(f)$, so the two vacua define inequivalent representations of the canonical commutation or anticommutation relations.

## Depends on

- [Bogoliubov transformations of the canonical commutation and anticommutation relations](bogoliubov-transformations-on-fock-space.md)
- [Hilbert–Schmidt operator on ℓ²](../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md)

## Proof depends on

- [Bogoliubov transformations of the canonical commutation and anticommutation relations](bogoliubov-transformations-on-fock-space.md)
- [Hilbert–Schmidt operator on ℓ²](../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md)

## Expansion

A good breakdown separates:

- the construction of symmetric and antisymmetric Fock spaces with closed creation and annihilation operators, and the irreducibility of the Fock representation (which gives uniqueness up to a phase);
- the Hilbert–Schmidt theory of antilinear operators and the polar and Takagi-type normal forms of $U$ and $V$ for symplectic and orthogonal transformations;
- the sufficiency direction: the explicit Gaussian vacuum $\exp\big(-\tfrac12 \sum_{m,n} K_{mn}\, a^*(e_m) a^*(e_n)\big)\Omega$, normalized, with $K$ built from $V$ and $U^{-1}$, and its normalizability exactly when $V$ is Hilbert–Schmidt;
- the necessity direction: the expected number of $a$-particles in a $b$-vacuum equals $\operatorname{Tr}(V^*V)$, which must be finite, together with the fermionic Pfaffian variant;
- the dichotomy that non-implementable transformations give representations disjoint from the Fock one.

The missing prerequisites are Fock spaces with their creation and annihilation operators, and Hilbert–Schmidt operators on an abstract separable Hilbert space, including antilinear ones.

## Sources

- D. Shale, "Linear symmetries of free boson fields", *Transactions of the American Mathematical Society* 103 (1962), 149–167.
- D. Shale and W. F. Stinespring, "Spinor representations of infinite orthogonal groups", *Journal of Mathematics and Mechanics* 14 (1965), 315–322.
- J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*, Cambridge University Press, 2013. https://doi.org/10.1017/CBO9780511894541, chapters on bosonic and fermionic Bogoliubov transformations and the Shale and Shale–Stinespring theorems.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 26 (inequivalent vacua in quantum field theory).
