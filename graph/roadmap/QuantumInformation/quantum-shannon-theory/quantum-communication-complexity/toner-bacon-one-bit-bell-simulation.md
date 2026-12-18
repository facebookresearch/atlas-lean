# Toner–Bacon: one bit of communication simulates projective measurements on a singlet

Toner and Bacon showed that the correlations of arbitrary projective measurements on a maximally entangled pair of qubits can be reproduced exactly by a local hidden-variable model in which the parties exchange a single bit of classical communication.

**Theorem (Toner–Bacon, 2003).** Let $|\psi^-\rangle = (|01\rangle - |10\rangle)/\sqrt{2}$ and, for unit vectors $\vec a, \vec b \in \mathbb{R}^3$, let Alice and Bob measure $\vec a \cdot \vec \sigma$ and $\vec b \cdot \vec \sigma$ with outcomes $\alpha, \beta \in \{\pm 1\}$, so that $\mathbb{E}[\alpha] = \mathbb{E}[\beta] = 0$ and $\mathbb{E}[\alpha\beta] = -\vec a \cdot \vec b$. There is a protocol in which Alice and Bob share two independent uniformly random unit vectors $\vec\lambda_1, \vec\lambda_2 \in S^2$, Alice outputs $\alpha = -\mathrm{sgn}(\vec a \cdot \vec \lambda_1)$ and sends the single bit $c = \mathrm{sgn}(\vec a \cdot \vec\lambda_1)\,\mathrm{sgn}(\vec a \cdot \vec\lambda_2)$ to Bob, and Bob outputs $\beta = \mathrm{sgn}\bigl(\vec b \cdot (\vec\lambda_1 + c \vec\lambda_2)\bigr)$, which reproduces exactly the joint distribution of $(\alpha, \beta)$ for every $\vec a, \vec b$.

## Expansion

The marginals are uniform by symmetry of the shared vectors. The correlation $\mathbb{E}[\alpha\beta]$ is computed by integrating over the sphere: conditioning on $c$ reflects $\vec\lambda_2$ into the hemisphere determined by $\vec a \cdot \vec\lambda_1$, and the resulting integral of sign functions equals $-\vec a \cdot \vec b$ by an explicit geometric computation. Since binary outcomes with zero means are determined by their correlation, the full joint distribution is reproduced.

Key unstated prerequisites needed before this node is ready for formalization:

- Spin measurements on the singlet and their correlation $-\vec a \cdot \vec b$.
- Integration of sign functions of inner products over the uniform measure on $S^2$.
- Local hidden-variable models with communication.

## Depends on

- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Classical CHSH bound](../../quantum-foundations/the-chsh-game/chsh-le-three.md)

## Proof depends on

- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Classical CHSH bound](../../quantum-foundations/the-chsh-game/chsh-le-three.md)

## Sources

- B. F. Toner and D. Bacon, “Communication Cost of Simulating Bell Correlations”, *Physical Review Letters* 91(18) (2003), 187904, [doi:10.1103/physrevlett.91.187904](https://doi.org/10.1103/physrevlett.91.187904) (protocol and proof of the main result in the letter).
