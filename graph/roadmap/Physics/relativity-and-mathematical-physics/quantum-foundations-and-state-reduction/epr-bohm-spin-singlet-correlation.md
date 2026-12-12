# EPR–Bohm spin-singlet correlation

**Theorem.** For the two-qubit singlet state and unit vectors $\mathbf a, \mathbf b \in \mathbb{R}^3$, $\langle\psi^-|(\mathbf a\cdot\boldsymbol\sigma)\otimes(\mathbf b\cdot\boldsymbol\sigma)|\psi^-\rangle = -\mathbf a\cdot\mathbf b$: spin outcomes are perfectly anticorrelated for $\mathbf a = \mathbf b$, and suitable settings violate Bell's 1964 inequality.

Setting. $\sigma_x, \sigma_y, \sigma_z$ are the Pauli matrices on $\mathbb{C}^2$ with computational basis $|0\rangle, |1\rangle$ (eigenvectors of $\sigma_z$ with eigenvalues $+1$, $-1$), $\boldsymbol\sigma = (\sigma_x, \sigma_y, \sigma_z)$, and for $\mathbf a \in \mathbb{R}^3$, $\mathbf a\cdot\boldsymbol\sigma = a_x\sigma_x + a_y\sigma_y + a_z\sigma_z$. The **singlet** is the Bell state

$$
|\psi^-\rangle = \frac{1}{\sqrt 2}\big( |01\rangle - |10\rangle \big) \in \mathbb{C}^2 \otimes \mathbb{C}^2
$$

of [Bell basis and maximally entangled states](../../../QuantumInformation/quantum-foundations/bell-basis-and-maximally-entangled-states.md). For a unit vector $\mathbf a$, $\mathbf a\cdot\boldsymbol\sigma$ has eigenvalues $\pm 1$ with spectral projections $\Pi^{\pm}_{\mathbf a} = \frac12(I \pm \mathbf a\cdot\boldsymbol\sigma)$: the measurement of spin along $\mathbf a$ in units of $\hbar/2$.

1. (Rotational invariance.) For every unitary $U \in SU(2)$, $(U \otimes U)|\psi^-\rangle = |\psi^-\rangle$; equivalently $(\mathbf a\cdot\boldsymbol\sigma \otimes I + I \otimes \mathbf a\cdot\boldsymbol\sigma)|\psi^-\rangle = 0$ for all $\mathbf a \in \mathbb{R}^3$.
2. (Correlation.) For all $\mathbf a, \mathbf b \in \mathbb{R}^3$,

    $$
    \langle \psi^- | (\mathbf a\cdot\boldsymbol\sigma) \otimes (\mathbf b\cdot\boldsymbol\sigma) | \psi^- \rangle = -\, \mathbf a \cdot \mathbf b ,
    $$

    and each local expectation vanishes: $\langle\psi^-|(\mathbf a\cdot\boldsymbol\sigma)\otimes I|\psi^-\rangle = \langle\psi^-|I\otimes(\mathbf b\cdot\boldsymbol\sigma)|\psi^-\rangle = 0$.
3. (Joint outcome probabilities.) For unit vectors $\mathbf a, \mathbf b$ and signs $s, t \in \{+1, -1\}$, the probability that Alice obtains $s$ along $\mathbf a$ and Bob obtains $t$ along $\mathbf b$ is

    $$
    \langle \psi^- | \Pi^{s}_{\mathbf a} \otimes \Pi^{t}_{\mathbf b} | \psi^- \rangle = \frac{1 - s t\, \mathbf a\cdot\mathbf b}{4} .
    $$

    Each marginal is $\frac12$, and for $\mathbf a = \mathbf b$ the outcomes are opposite with probability $1$ (perfect anticorrelation).
4. (Violation of Bell's inequality.) The correlation function $P(\mathbf a, \mathbf b) = -\mathbf a\cdot\mathbf b$ is perfectly anticorrelated at equal settings, the hypothesis of [Bell's 1964 inequality](../../../QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/bell-1964-inequality.md), but violates its conclusion $|P(\mathbf a, \mathbf b) - P(\mathbf a, \mathbf c)| \le 1 + P(\mathbf b, \mathbf c)$: for coplanar unit vectors with $\angle(\mathbf a, \mathbf b) = \angle(\mathbf b, \mathbf c) = \pi/3$ and $\angle(\mathbf a, \mathbf c) = 2\pi/3$, the left side is $1$ and the right side is $\frac12$. Hence no local hidden-variable model in the sense of that page reproduces these quantum correlations.

## Depends on

- [Bell basis and maximally entangled states](../../../QuantumInformation/quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Bell's 1964 inequality for perfectly anticorrelated hidden variables](../../../QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/bell-1964-inequality.md)

## Proof depends on

- [Bell basis and maximally entangled states](../../../QuantumInformation/quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Bell's 1964 inequality for perfectly anticorrelated hidden variables](../../../QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/bell-1964-inequality.md)

## Remarks

Part 2 follows from part 1: $(\mathbf a\cdot\boldsymbol\sigma \otimes \mathbf b\cdot\boldsymbol\sigma)|\psi^-\rangle = -(I \otimes (\mathbf b\cdot\boldsymbol\sigma)(\mathbf a\cdot\boldsymbol\sigma))|\psi^-\rangle$, and $(\mathbf b\cdot\boldsymbol\sigma)(\mathbf a\cdot\boldsymbol\sigma) = (\mathbf a\cdot\mathbf b) I - i(\mathbf a \times \mathbf b)\cdot\boldsymbol\sigma$ with $\langle\psi^-|I\otimes\sigma_k|\psi^-\rangle = 0$. Bohm recast the argument of Einstein, Podolsky and Rosen in this spin form, and Bohm and Aharonov discussed its experimental realization; the bound violated here is Bell's original one, and the CHSH and Tsirelson bounds are treated on the Bell-inequality page.

## Sources

- A. Einstein, B. Podolsky and N. Rosen, "Can quantum-mechanical description of physical reality be considered complete?", *Physical Review* 47 (1935), 777–780. https://doi.org/10.1103/PhysRev.47.777
- D. Bohm, *Quantum Theory*, Prentice-Hall, 1951, Chapter 22 (the paradox of Einstein, Rosen and Podolsky, in terms of spin).
- D. Bohm and Y. Aharonov, "Discussion of experimental proof for the paradox of Einstein, Rosen, and Podolsky", *Physical Review* 108 (1957), 1070–1076. https://doi.org/10.1103/PhysRev.108.1070
- J. S. Bell, "On the Einstein Podolsky Rosen paradox", *Physics Physique Fizika* 1 (1964), 195–200. https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press, 2000, §2.6 (EPR and the Bell inequality).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §23.4 (Bohm-type EPR experiments).
