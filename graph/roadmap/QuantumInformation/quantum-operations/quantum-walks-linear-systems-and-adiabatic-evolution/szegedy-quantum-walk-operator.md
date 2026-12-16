# Szegedy quantum walk operator

For a finite Markov chain with transition matrix $P$ on a finite nonempty state space $X$, Szegedy's quantum walk is the unitary operator $W_P = R_B R_A$ on $\mathbb{C}^X \otimes \mathbb{C}^X$ formed by the product of reflections about the subspaces spanned by the outgoing transition superpositions $|x\rangle|\psi_x\rangle$ and their swapped counterparts.

Let $X$ be a finite nonempty set and let $P = (P_{xy})_{x,y \in X}$ be a row-stochastic transition matrix ($P_{xy} \ge 0$, $\sum_{y \in X} P_{xy} = 1$ for every $x \in X$). Define for each $x \in X$ the unit vector

$$
|\psi_x\rangle = \sum_{y \in X} \sqrt{P_{xy}}\,|y\rangle \in \mathbb{C}^X,
$$

and define the two isometries $A, B : \mathbb{C}^X \to \mathbb{C}^X \otimes \mathbb{C}^X$ by

$$
A|x\rangle = |x\rangle \otimes |\psi_x\rangle, \qquad B|y\rangle = |\phi_y\rangle \otimes |y\rangle,
$$

where for a single symmetric/reversible chain with stationary distribution $\pi$ ($\pi_x P_{xy} = \pi_y P_{yx}$), $|\phi_y\rangle = |\psi_y\rangle$ (more generally, for a pair of stochastic matrices $(P, Q)$, $|\phi_y\rangle = \sum_{x \in X} \sqrt{Q_{yx}}\,|x\rangle$). Let $\Pi_A = A A^\dagger$ and $\Pi_B = B B^\dagger$ be the orthogonal projectors onto $\operatorname{ran}(A)$ and $\operatorname{ran}(B)$, and let $R_A = 2\Pi_A - I$ and $R_B = 2\Pi_B - I$ be the corresponding reflections. The *Szegedy quantum walk operator* is the unitary

$$
W_P = R_B R_A = (2\Pi_B - I)(2\Pi_A - I) \in U(\mathbb{C}^X \otimes \mathbb{C}^X).
$$

Equivalently, using the swap operator $S(|x\rangle \otimes |y\rangle) = |y\rangle \otimes |x\rangle$, the single-step walk $U_P = S(2\Pi_A - I)$ satisfies $U_P^2 = W_P$ when $P = Q$.

## Depends on

- [Unitary evolution and elementary gates](../../quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Grover iterate](../../../ComputerScience/quantum-algorithms/grover-s-algorithm/grover-iterate.md)

## Proof depends on

None.

## Sources

- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, Proc. 45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), 32–41, Section 3. <https://doi.org/10.1109/FOCS.2004.53>
- F. Magniez, A. Nayak, J. Roland and M. Santha, *Search via quantum walk*, SIAM J. Comput. 40 (2011), 142–164, Section 2.2. <https://doi.org/10.1137/090745854>
