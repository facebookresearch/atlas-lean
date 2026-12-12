# Energy is nonnegative in unitary representations of the super-Poincaré algebra

In every unitary representation of the four-dimensional $\mathcal{N}=1$ super-Poincaré algebra, the energy is a sum of squares, $H=\frac14\sum_\alpha(Q_\alpha Q_\alpha^\dagger+Q_\alpha^\dagger Q_\alpha)$, so $\langle\psi,H\psi\rangle\ge0$, with equality exactly for states annihilated by every $Q_\alpha$ and $Q_\alpha^\dagger$.

**Setting.** Let $\mathcal{H}$, $U$, $\mathcal{D}$ and $Q_1,Q_2$ be a unitary representation of the [$\mathcal{N}=1$ super-Poincaré algebra](super-poincare-lie-superalgebra.md), in the conventions of that page: metric $\eta=\mathrm{diag}(1,-1,-1,-1)$, $\sigma^\mu$ the identity followed by the [Pauli matrices](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md), translations $U(a)=e^{ia^\mu P_\mu}$, $\bar Q_{\dot\alpha}=Q_\alpha^\dagger$ on the dense invariant domain $\mathcal{D}$, and energy operator $H=P^0=P_0$.

**Theorem.**

1. On $\mathcal{D}$,

    $$
    H=\frac14\sum_{\alpha=1}^{2}\big(Q_\alpha Q_\alpha^\dagger+Q_\alpha^\dagger Q_\alpha\big).
    $$

2. For every $\psi\in\mathcal{D}$,

    $$
    \langle\psi,H\psi\rangle=\frac14\sum_{\alpha=1}^{2}\big(\|Q_\alpha^\dagger\psi\|^2+\|Q_\alpha\psi\|^2\big)\ge0,
    $$

    with equality if and only if $Q_\alpha\psi=Q_\alpha^\dagger\psi=0$ for $\alpha=1,2$.
3. If $\mathcal{D}$ is a core for the self-adjoint operator $H$, the spectrum of $H$ lies in $[0,\infty)$.

Item 1 follows by summing the bracket $\{Q_\alpha,\bar Q_{\dot\beta}\}=2\sigma^\mu_{\alpha\dot\beta}P_\mu$ over $\dot\beta=\dot\alpha$: $\sum_\alpha\{Q_\alpha,\bar Q_{\dot\alpha}\}=2\,\mathrm{tr}(\sigma^\mu)P_\mu=4P_0$, because the Pauli matrices are traceless and $\mathrm{tr}\,\sigma^0=2$. The theorem concerns representations of the algebra; it asserts nothing about whether supersymmetry is realized in nature.

## Depends on

- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md)
- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md)

## Proof depends on

- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md)
- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md)

## Sources

- J. Wess and J. Bagger, *Supersymmetry and Supergravity*, 2nd edition, Princeton University Press, 1992, Chapters I–II.
- S. Weinberg, *The Quantum Theory of Fields, Vol. III: Supersymmetry*, Cambridge University Press, 2000, Chapter 25.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.2–31.3.
