# Bell's 1964 inequality for perfectly anticorrelated hidden variables

**Theorem (Bell 1964).** In a local hidden-variable model of two spin measurements with outcomes $\pm 1$ that are perfectly anticorrelated at equal settings, the correlation function satisfies $|P(a, b) - P(a, c)| \le 1 + P(b, c)$ for all settings $a, b, c$; the quantum singlet correlation $-a \cdot b$ violates it.

Setting. $(\Lambda, \mu)$ is a probability space. For each unit vector $a \in S^2$, $A(a, \cdot)$ and $B(a, \cdot)$ are measurable functions $\Lambda \to \{-1, 1\}$, the outcomes of Alice's and Bob's measurements along $a$, and $P(a, b) = \int_\Lambda A(a, \lambda)\, B(b, \lambda)\, d\mu(\lambda)$.

1. If $B(b, \lambda) = -A(b, \lambda)$ and $B(c, \lambda) = -A(c, \lambda)$ for $\mu$-almost every $\lambda$, then $|P(a, b) - P(a, c)| \le 1 + P(b, c)$.
2. The function $P_{\mathrm{QM}}(a, b) = -a \cdot b$ violates this bound: for coplanar unit vectors with $\angle(a, b) = \angle(b, c) = \pi/3$ and $\angle(a, c) = 2\pi/3$, the left side is $1$ and the right side is $\tfrac12$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Using $B = -A$ at $b$ and $c$ and $A(b, \lambda)^2 = 1$: $P(a, b) - P(a, c) = -\int A(a)A(b)\big(1 - A(b)A(c)\big)\, d\mu$, whose absolute value is at most $\int (1 - A(b)A(c))\, d\mu = 1 + P(b, c)$. The quantum value $-a \cdot b$ for spin measurements on the singlet state is a separate fact of quantum mechanics, cited here, not proved.

Three results are often conflated:

- Bell (1964): this inequality, which needs perfect anticorrelation, so it does not tolerate the imperfect correlations of a real experiment.
- Clauser, Horne, Shimony and Holt (1969): for $\pm 1$ outcomes and no perfect-correlation assumption, $|E(a, b) + E(a, b') + E(a', b) - E(a', b')| \le 2$. Its algebraic core is `CHSH_inequality_of_comm` in [`Mathlib/Algebra/Star/CHSH.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L115) at the linked revision (CHSH tuples in a commutative ordered $\ast$-ring), and its game form, classical value $3/4$, is the planned page [classical and entangled values of the CHSH game](../the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md).
- Tsirelson (1980): quantum correlations satisfy the bound $2\sqrt 2$ instead of $2$. At the same linked revision, `tsirelson_inequality` in [`Mathlib/Algebra/Star/CHSH.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L164) proves it for CHSH tuples in an ordered $\ast$-algebra; the version for states and contractions is the planned page [Tsirelson's inequality for states](tsirelson-inequality-for-states.md); attainment by explicit $4 \times 4$ matrices is [Tsirelson's bound is attained](../tsirelson-bound-tight.md).

## Sources

- J. S. Bell, "On the Einstein Podolsky Rosen paradox", Physics Physique Fizika 1 (1964), 195–200. https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195
- J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, "Proposed experiment to test local hidden-variable theories", Physical Review Letters 23 (1969), 880–884. https://doi.org/10.1103/PhysRevLett.23.880
- B. S. Cirel'son (Tsirelson), "Quantum generalizations of Bell's inequality", Letters in Mathematical Physics 4 (1980), 93–100. https://doi.org/10.1007/BF00417500
