# Chiral decomposition of the Dirac Lagrangian and the origin of fermion masses

Splitting a Dirac field into chiral halves $\psi_L, \psi_R$ separates the kinetic term into two Weyl terms, while the mass term $m(\bar\psi_L \psi_R + \bar\psi_R \psi_L)$ couples the halves. When $\psi_L$ and $\psi_R$ carry inequivalent gauge representations, as in $\mathrm{SU}(2)_L \times \mathrm{U}(1)_Y$, a bare mass breaks gauge invariance and a Yukawa coupling to a Higgs doublet restores it.

**Setting.** Minkowski space $\mathbb{R}^{1,3}$ carries the metric $\eta = \operatorname{diag}(+1, -1, -1, -1)$. Let $\gamma^0, \dots, \gamma^3$ be $4 \times 4$ complex matrices with $\gamma^\mu \gamma^\nu + \gamma^\nu \gamma^\mu = 2 \eta^{\mu\nu} I$, $\gamma^0$ Hermitian and $\gamma^j$ anti-Hermitian, and set

$$
\gamma_5 = i \gamma^0 \gamma^1 \gamma^2 \gamma^3, \qquad P_L = \tfrac12 (I - \gamma_5), \qquad P_R = \tfrac12 (I + \gamma_5).
$$

Then $\gamma_5^2 = I$, $\gamma_5^\dagger = \gamma_5$ and $\gamma_5 \gamma^\mu = -\gamma^\mu \gamma_5$, so $P_L, P_R$ are complementary orthogonal projections of rank $2$ with $\gamma^\mu P_L = P_R \gamma^\mu$. For a finite-dimensional complex inner-product space $V$ and a smooth field $\psi : \mathbb{R}^{1,3} \to \mathbb{C}^4 \otimes V$, write $\bar\psi = \psi^\dagger (\gamma^0 \otimes I_V)$, $\psi_L = P_L \psi$, $\psi_R = P_R \psi$, and $\bar\psi_L = \overline{(\psi_L)} = \bar\psi P_R$, $\bar\psi_R = \bar\psi P_L$ (projections acting on the $\mathbb{C}^4$ factor). The components $\psi_L$, $\psi_R$ correspond to the two two-spinor fields of [the two-spinor Dirac equation](../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/two-spinor-dirac-equation.md).

**Theorem.**

1. **Kinetic term:** pointwise on $\mathbb{R}^{1,3}$,

    $$
    \bar\psi\, i \gamma^\mu \partial_\mu \psi = \bar\psi_L\, i \gamma^\mu \partial_\mu \psi_L + \bar\psi_R\, i \gamma^\mu \partial_\mu \psi_R ,
    $$

    so the massless Dirac Lagrangian is the sum of two independent Weyl Lagrangians.
2. **Mass term:** for $m \in \mathbb{R}$, $m \bar\psi \psi = m (\bar\psi_L \psi_R + \bar\psi_R \psi_L)$, since $\bar\psi_L \psi_L = \bar\psi_R \psi_R = 0$; the mass couples opposite chiralities.
3. **Gauge invariance:** let $G$ be a compact Lie group with unitary representations $\rho_L$ on $V_L$ and $\rho_R$ on $V_R$, and let $\psi_L$, $\psi_R$ take values in $P_L\mathbb{C}^4 \otimes V_L$ and $P_R\mathbb{C}^4 \otimes V_R$. A gauge transformation is a smooth $g : \mathbb{R}^{1,3} \to G$ acting by $\psi_L \mapsto \rho_L(g) \psi_L$, $\psi_R \mapsto \rho_R(g) \psi_R$.
    - Each kinetic term $\bar\psi_X\, i \gamma^\mu D^X_\mu \psi_X$ ($X = L, R$) with $D^X_\mu = \partial_\mu + d\rho_X(A_\mu)$ is gauge invariant when the $\mathfrak{g}$-valued gauge field transforms by $A_\mu \mapsto g A_\mu g^{-1} - (\partial_\mu g) g^{-1}$.
    - For a linear map $M : V_R \to V_L$, the mass term $\bar\psi_L M \psi_R + \bar\psi_R M^\dagger \psi_L$ is invariant under all gauge transformations if and only if $\rho_L(h) M = M \rho_R(h)$ for every $h \in G$.
4. **Electroweak case:** take $G = \mathrm{SU}(2) \times \mathrm{U}(1)$, $V_L = \mathbb{C}^2$ with $\rho_L(U, z) = z^{-1} U$ and $V_R = \mathbb{C}$ with $\rho_R(U, z) = z^{-2}$, for $U \in \mathrm{SU}(2)$ and $z \in \mathrm{U}(1)$. With hypercharge $Y$ defined as half the exponent of $z$, these are a lepton doublet $L = (\nu_L, e_L)^T$ of hypercharge $Y = -\tfrac12$ and a singlet $e_R$ of hypercharge $Y = -1$.
    - The only intertwiner $M : V_R \to V_L$ is $M = 0$, so no nonzero bare mass term for the electron is gauge invariant.
    - For a Higgs field $\Phi : \mathbb{R}^{1,3} \to \mathbb{C}^2$ transforming as $\Phi \mapsto z U \Phi$ (hypercharge $Y = \tfrac12$) and a Yukawa coupling $y > 0$, the term $-y(\bar L \Phi\, e_R + \bar e_R\, \Phi^\dagger L)$ is gauge invariant. At the constant value $\Phi = (0, v/\sqrt2)^T$ with $v > 0$ it equals $-m_e \bar\psi \psi$ for $\psi = e_L + e_R$, with electron mass $m_e = y v / \sqrt2$.

## Depends on

- [Two-spinor form of the Dirac equation](../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/two-spinor-dirac-equation.md)

## Proof depends on

None.

## Sources

- M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley, 1995, §3.2 (chiral projections, Weyl spinors and the chiral form of the Dirac Lagrangian) and §20.2 (fermion masses from Yukawa couplings in the Glashow–Weinberg–Salam theory).
- S. Weinberg, "A model of leptons", *Physical Review Letters* 19 (1967), 1264–1266. https://doi.org/10.1103/PhysRevLett.19.1264
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 25 (the zigzag picture of the electron and chiral electroweak interactions).
