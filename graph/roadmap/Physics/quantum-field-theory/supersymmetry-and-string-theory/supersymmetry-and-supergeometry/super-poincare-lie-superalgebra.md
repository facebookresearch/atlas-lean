# Four-dimensional N = 1 super-Poincaré Lie superalgebra

The $\mathcal{N}=1$ super-Poincaré algebra is the Lie superalgebra whose even part is the complexified Poincaré algebra and whose odd part is a pair of Weyl spinors $Q_\alpha$, $\bar Q_{\dot\beta}$ with $\{Q_\alpha,\bar Q_{\dot\beta}\}=2\sigma^\mu_{\alpha\dot\beta}P_\mu$. In every unitary representation the energy $P^0$ is a sum of squares, hence nonnegative.

**Conventions.** Minkowski space is $\mathbb{R}^4$ with metric $\eta=\mathrm{diag}(1,-1,-1,-1)$; indices $\mu,\nu\in\{0,1,2,3\}$ are raised and lowered with $\eta$, and repeated indices are summed. The matrices $\sigma^\mu=(\sigma^0,\sigma^1,\sigma^2,\sigma^3)$ are the $2\times2$ identity followed by the three Pauli matrices, as on [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md); $\sigma^\mu_{\alpha\dot\beta}$ is the entry in row $\alpha\in\{1,2\}$ and column $\dot\beta\in\{\dot1,\dot2\}$. Let $\mathfrak{p}=\mathfrak{so}(1,3)\ltimes\mathbb{R}^4$ be the Poincaré Lie algebra, with $P_0,\dots,P_3$ the basis of the abelian ideal of translations, and $\mathfrak{p}_{\mathbb{C}}$ its complexification. Through the covering homomorphism $SL(2,\mathbb{C})\to SO^+(1,3)$, $A\mapsto\Lambda(A)$, defined by $A\,(x_\mu\sigma^\mu)\,A^\dagger=(\Lambda(A)x)_\mu\sigma^\mu$ for $x\in\mathbb{R}^4$, the Lorentz algebra $\mathfrak{so}(1,3)$ is identified with $\mathfrak{sl}(2,\mathbb{C})$ regarded as a real Lie algebra.

**Definition.** The four-dimensional $\mathcal{N}=1$ super-Poincaré algebra is the complex Lie superalgebra $\mathfrak{s}=\mathfrak{s}_{\bar0}\oplus\mathfrak{s}_{\bar1}$ with even part $\mathfrak{s}_{\bar0}=\mathfrak{p}_{\mathbb{C}}$ and odd part $\mathfrak{s}_{\bar1}=S\oplus\bar S$, where $S$ has basis $Q_1,Q_2$ and $\bar S$ has basis $\bar Q_{\dot1},\bar Q_{\dot2}$, and whose super-bracket is as follows.

1. On $\mathfrak{s}_{\bar0}$ it is the Lie bracket of $\mathfrak{p}_{\mathbb{C}}$.
2. Translations act trivially on the odd part: $[P_\mu,Q_\alpha]=[P_\mu,\bar Q_{\dot\beta}]=0$.
3. The odd–odd brackets are symmetric and given by

    $$
    \{Q_\alpha,Q_\beta\}=0,\qquad \{\bar Q_{\dot\alpha},\bar Q_{\dot\beta}\}=0,\qquad \{Q_\alpha,\bar Q_{\dot\beta}\}=2\,\sigma^\mu_{\alpha\dot\beta}\,P_\mu .
    $$

4. The Lorentz algebra acts on $S$ and on $\bar S$ by the unique representations for which the bracket in item 3 is $\mathfrak{so}(1,3)$-equivariant; $S$ and $\bar S$ are then the two inequivalent two-dimensional irreducible representations of $\mathfrak{sl}(2,\mathbb{C})$, the left- and right-handed Weyl spinors. Uniqueness holds because $\mathfrak{sl}(2,\mathbb{C})$ equals its own derived algebra, so it has no nonzero one-dimensional representation that could be added to one factor and subtracted from the other.

With these brackets the super-Jacobi identity holds, so $\mathfrak{s}$ is a Lie superalgebra containing $\mathfrak{p}_{\mathbb{C}}$ as its even part. The real form relevant to unitary representations has $Q_\alpha^*=\bar Q_{\dot\alpha}$ and the real Poincaré generators.

**Unitary representations.** A unitary representation of $\mathfrak{s}$ is a Hilbert space $\mathcal{H}$, a strongly continuous unitary representation $U$ of the universal cover of the Poincaré group with translations $U(a)=e^{ia^\mu P_\mu}$, and a dense subspace $\mathcal{D}\subseteq\mathcal{H}$ that is invariant under $U$ and under operators $Q_1,Q_2$ such that the adjoints $Q_\alpha^\dagger$ also map $\mathcal{D}$ into itself, $\bar Q_{\dot\alpha}$ acts as $Q_\alpha^\dagger$ on $\mathcal{D}$, and the brackets above hold on $\mathcal{D}$ with $P_\mu$ the self-adjoint generators restricted to $\mathcal{D}$. The energy is $H=P^0=P_0$.

**Positivity of the energy.** In every unitary representation,

$$
H=\frac14\sum_{\alpha=1}^{2}\big(Q_\alpha Q_\alpha^\dagger+Q_\alpha^\dagger Q_\alpha\big)\quad\text{on }\mathcal{D},
$$

because $\sum_\alpha\{Q_\alpha,\bar Q_{\dot\alpha}\}=2\,\mathrm{tr}(\sigma^\mu)P_\mu=4P_0$, the Pauli matrices being traceless and $\mathrm{tr}\,\sigma^0=2$. Hence, for every $\psi\in\mathcal{D}$,

$$
\langle\psi,H\psi\rangle=\frac14\sum_{\alpha=1}^{2}\big(\|Q_\alpha^\dagger\psi\|^2+\|Q_\alpha\psi\|^2\big)\ge0,
$$

with equality if and only if $Q_\alpha\psi=Q_\alpha^\dagger\psi=0$ for $\alpha=1,2$. If $\mathcal{D}$ is a core for $H$, the spectrum of $H$ lies in $[0,\infty)$.

The statement concerns the algebra and its representations only: it asserts nothing about whether supersymmetry is realized in nature. The extended algebras with $\mathcal{N}$ pairs of spinor generators appear in the [Haag–Łopuszański–Sohnius theorem](haag-lopuszanski-sohnius-theorem.md).

## Depends on

- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md)

## Proof depends on

- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.2–31.3.
- J. Wess and J. Bagger, *Supersymmetry and Supergravity*, 2nd edition, Princeton University Press, 1992, Chapters I–II (in the conventions $\eta=\mathrm{diag}(-1,1,1,1)$, $\sigma^0=-1$ used there).
- S. Weinberg, *The Quantum Theory of Fields, Vol. III: Supersymmetry*, Cambridge University Press, 2000, Chapter 25.
