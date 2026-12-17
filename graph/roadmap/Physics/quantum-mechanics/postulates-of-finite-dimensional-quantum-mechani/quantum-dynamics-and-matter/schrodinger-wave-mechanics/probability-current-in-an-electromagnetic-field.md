# Probability current and continuity equation in an electromagnetic field

For a solution of the Schrödinger equation of a charged particle in given scalar and vector potentials, the probability density and the probability current satisfy the local continuity equation.

**Theorem.** Let $U\subseteq\mathbb R^3$ be open and $I\subseteq\mathbb R$ an open interval, and let $m,\hbar>0$ and $q\in\mathbb R$. Let $\varphi:I\times U\to\mathbb R$ be continuous and $A:I\times U\to\mathbb R^3$ continuous with continuous first partial derivatives in the space variables. Let $\psi:I\times U\to\mathbb C$ have continuous partial derivatives $\partial_t\psi$, $\partial_j\psi$ and $\partial_j\partial_k\psi$, and satisfy

$$
i\hbar\,\partial_t\psi=\frac1{2m}\,(-i\hbar\nabla-qA)\cdot(-i\hbar\nabla-qA)\,\psi+q\varphi\,\psi
$$

on $I\times U$, where the operator expands to $-\hbar^2\Delta\psi+i\hbar q\,\nabla\cdot(A\psi)+i\hbar q\,A\cdot\nabla\psi+q^2|A|^2\psi$. Define

$$
\rho=|\psi|^2,\qquad J=\frac1m\operatorname{Re}\big(\overline\psi\,(-i\hbar\nabla-qA)\psi\big) .
$$

Then

$$
\partial_t\rho+\nabla\cdot J=0\qquad\text{on }I\times U .
$$

## Remarks

**The source's claims beyond the statement above.** Feynman, Leighton and Sands, Vol. III, Section 21-2: "Equation (21.11) shows that the probability is conserved locally. If a particle disappears from one region it cannot appear in another without something going on in between." and "Only if some of the probability approaches the boundary can some of it leak out. We can say that it only gets out by moving through the surface—and that is local conservation."

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-1, 21-2 and 21-3 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S2)); the source writes the Schrödinger equation in a magnetic field, derives the equation of continuity for the probability, and distinguishes the kinetic from the canonical momentum. The conservation law is the source's Eq. (21.11), §21-2: "Equation (21.11) shows that the probability is conserved locally." The page assumes in addition the continuity and differentiability hypotheses on $\varphi$, $A$ and $\psi$ stated above, which the source leaves implicit.
