# Weyl displacement operators and phase-space commutation relations

On a single bosonic mode $L^2(\mathbb{R})$ with $[\hat{q}, \hat{p}] = i$, the unitary Weyl displacement operators $D(\alpha) = \exp(\alpha \hat{a}^\dagger - \bar{\alpha} \hat{a})$ obey $D(\alpha) D(\beta) = e^{\frac{1}{2}(\alpha\bar{\beta} - \bar{\alpha}\beta)} D(\alpha + \beta)$ and generate coherent states $|\alpha\rangle = D(\alpha)|0\rangle$.

Let $\mathcal{H} = L^2(\mathbb{R})$ be the Hilbert space of a single bosonic mode with densely defined self-adjoint position and momentum quadratures $\hat{q}, \hat{p}$ satisfying $[\hat{q}, \hat{p}] = i$ on the Schwartz space $\mathcal{S}(\mathbb{R})$, and ladder operators $\hat{a} = \frac{1}{\sqrt{2}}(\hat{q} + i\hat{p})$, $\hat{a}^\dagger = \frac{1}{\sqrt{2}}(\hat{q} - i\hat{p})$ satisfying $[\hat{a}, \hat{a}^\dagger] = I$.

**(1) Weyl displacement operator and factorization.** (Hall 2013, Section 14.2, Theorem 14.8) For every complex amplitude $\alpha = \frac{u + i v}{\sqrt{2}} \in \mathbb{C}$ ($u, v \in \mathbb{R}$), the *Weyl displacement operator* is the unitary operator

$$
D(\alpha) = \exp\bigl(\alpha \hat{a}^\dagger - \bar{\alpha} \hat{a}\bigr) = \exp\bigl(-i u \hat{p} + i v \hat{q}\bigr) = e^{i u v / 2}\, e^{-i u \hat{p}}\, e^{i v \hat{q}},
$$

which acts on wavefunctions $\psi \in L^2(\mathbb{R})$ by $(D(\alpha)\psi)(x) = e^{i v(x - u/2)} \psi(x - u)$ and shifts the quadratures as $D(\alpha)^\dagger \hat{q} D(\alpha) = \hat{q} + u$ and $D(\alpha)^\dagger \hat{p} D(\alpha) = \hat{p} + v$.

**(2) Weyl commutation relation and coherent states.** For all $\alpha, \beta \in \mathbb{C}$ with $\alpha = \frac{u_1 + i v_1}{\sqrt{2}}$ and $\beta = \frac{u_2 + i v_2}{\sqrt{2}}$,

$$
D(\alpha)\, D(\beta) = e^{\frac{1}{2}(\alpha\bar{\beta} - \bar{\alpha}\beta)}\, D(\alpha + \beta) = e^{\alpha\bar{\beta} - \bar{\alpha}\beta}\, D(\beta)\, D(\alpha),
$$

equivalently $e^{-i u_1 \hat{p}} e^{i v_2 \hat{q}} = e^{-i u_1 v_2} e^{i v_2 \hat{q}} e^{-i u_1 \hat{p}}$. Acting on the Fock vacuum $|0\rangle$ yields the *coherent state* $|\alpha\rangle = D(\alpha)|0\rangle = e^{-|\alpha|^2/2} \sum_{n=0}^\infty \frac{\alpha^n}{\sqrt{n!}}|n\rangle$ with overlap $\langle \beta | \alpha \rangle = \exp\bigl(-\frac{1}{2}|\alpha|^2 - \frac{1}{2}|\beta|^2 + \bar{\beta}\alpha\bigr)$.

## Depends on

- [Inner product of two coherent states](../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/inner-fock-coherent-fock-coherent.md)
- [Orthonormality of harmonic oscillator eigenstates](../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)

## Proof depends on

- [Inner product of two coherent states](../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/inner-fock-coherent-fock-coherent.md)

## Sources

- B. C. Hall, *Quantum Theory for Mathematicians*, Graduate Texts in Mathematics 267, Springer, 2013, Section 14.2, Theorem 14.8. <https://doi.org/10.1007/978-1-4614-7116-5>
- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*, Phys. Rev. A 64 (2001), 012310, Section IV. <https://doi.org/10.1103/PhysRevA.64.012310>
