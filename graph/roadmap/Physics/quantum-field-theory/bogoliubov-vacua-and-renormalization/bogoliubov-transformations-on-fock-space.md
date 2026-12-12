# Bogoliubov transformations of the canonical commutation and anticommutation relations

A Bogoliubov transformation is a real-linear change of creation and annihilation operators, $b(f) = a(Uf) + a^*(Vf)$ with $U$ linear and $V$ antilinear, that preserves the canonical commutation relations (bosons) or anticommutation relations (fermions). It does so exactly when $U^*U - V^*V = I$, $U^*V = V^*U$ (bosons) or $U^*U + V^*V = I$, $U^*V + V^*U = 0$ (fermions).

**Setting.** Let $\mathcal{H}$ be a complex separable Hilbert space with inner product $\langle f, g \rangle$, antilinear in $f$ and linear in $g$. Let $\mathcal{F}_\pm(\mathcal{H})$ be the symmetric ($+$, bosons) or antisymmetric ($-$, fermions) Fock space over $\mathcal{H}$, with vacuum $\Omega$, finite-particle subspace $\mathcal{F}_{\mathrm{fin}}$, and creation and annihilation operators $a^*(f)$, $a(f)$ for $f \in \mathcal{H}$: $a^*(f)$ is linear in $f$, $a(f) = a^*(f)^*$ is antilinear in $f$, $a(f)\Omega = 0$, and on $\mathcal{F}_{\mathrm{fin}}$

$$
[a(f), a^*(g)] = \langle f, g \rangle, \quad [a(f), a(g)] = 0 \quad (\text{bosons}); \qquad \{a(f), a^*(g)\} = \langle f, g \rangle, \quad \{a(f), a(g)\} = 0 \quad (\text{fermions}).
$$

In the fermionic case $a(f)$ and $a^*(f)$ are bounded with norm $\|f\|$. For a bounded antilinear operator $V$ on $\mathcal{H}$, its adjoint is the bounded antilinear operator $V^*$ with $\langle V f, g \rangle = \langle V^* g, f \rangle$ for all $f, g$; then $V^*V$ and $U^*V$ (for bounded linear $U$) are respectively linear and antilinear.

**Definition.** Let $U$ be a bounded linear and $V$ a bounded antilinear operator on $\mathcal{H}$, and let $T = U + V$, a bounded real-linear operator on $\mathcal{H}$.

- $T$ is a **bosonic Bogoliubov transformation** if $T$ is bijective and

    $$
    U^* U - V^* V = I, \qquad U^* V = V^* U .
    $$

- $T$ is a **fermionic Bogoliubov transformation** if $T$ is bijective and

    $$
    U^* U + V^* V = I, \qquad U^* V + V^* U = 0 .
    $$

The **transformed operators** are, on $\mathcal{F}_{\mathrm{fin}}$,

$$
b(f) = a(Uf) + a^*(Vf), \qquad b^*(f) = a^*(Uf) + a(Vf), \qquad f \in \mathcal{H};
$$

$b(f)$ is antilinear and $b^*(f)$ linear in $f$, and $b^*(f) \subseteq b(f)^*$.

**Proposition.** For bounded linear $U$ and bounded antilinear $V$, the operators $b(f), b^*(f)$ satisfy the canonical commutation relations $[b(f), b^*(g)] = \langle f, g \rangle$, $[b(f), b(g)] = 0$ on $\mathcal{F}_{\mathrm{fin}}$ for all $f, g \in \mathcal{H}$ if and only if $U^*U - V^*V = I$ and $U^*V = V^*U$; they satisfy the canonical anticommutation relations $\{b(f), b^*(g)\} = \langle f, g \rangle$, $\{b(f), b(g)\} = 0$ if and only if $U^*U + V^*V = I$ and $U^*V + V^*U = 0$. The identity $T = I$ ($U = I$, $V = 0$) gives $b = a$, and when $V \neq 0$ the vector $\Omega$ is not annihilated by every $b(f)$: the $b$-vacuum differs from the $a$-vacuum.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. N. Bogoliubov, "On a new method in the theory of superconductivity", *Il Nuovo Cimento* 7 (1958), 794–805.
- J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*, Cambridge University Press, 2013. https://doi.org/10.1017/CBO9780511894541, chapters on Fock spaces, the canonical commutation and anticommutation relations, and Bogoliubov transformations.
- F. A. Berezin, *The Method of Second Quantization*, Academic Press, 1966 (linear canonical transformations of creation and annihilation operators).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 26 (vacua and creation and annihilation operators in quantum field theory).
