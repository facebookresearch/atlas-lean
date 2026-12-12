# Polynomial-time computation of exact Nash equilibria in bimatrix games

Is there a deterministic polynomial-time algorithm that, given a bimatrix game with rational payoffs, outputs a Nash equilibrium? Since finding one is PPAD-complete, such an algorithm exists if and only if every problem in PPAD is solvable in polynomial time.

A bimatrix game is a pair of matrices $A,B\in\mathbb{Q}^{m\times n}$, encoded in binary. Let $\Delta_m$ be the set of probability vectors in $\mathbb{R}^m$. A pair $(x,y)\in\Delta_m\times\Delta_n$ is a Nash equilibrium if

$$
x^{\top}Ay\ge e_i^{\top}Ay\quad\text{and}\quad x^{\top}By\ge x^{\top}Be_j\qquad\text{for all }i\in[m],\ j\in[n].
$$

Every bimatrix game has a Nash equilibrium with rational entries whose bit length is polynomial in the input size, for instance one found by the Lemke–Howson method. The question asks whether some deterministic algorithm, on every input $(A,B)$, outputs such an equilibrium in time polynomial in the bit length of $(A,B)$. In complexity terms it asks whether $\mathsf{PPAD}\subseteq\mathsf{FP}$, the class of search problems solvable in polynomial time: the two-player Nash problem lies in PPAD and is PPAD-complete, so the two questions have the same answer.

## What would settle it

A polynomial-time algorithm for two-player Nash equilibria, or for any other PPAD-complete problem, settles it positively. An unconditional proof that some PPAD problem has no polynomial-time algorithm settles it negatively; that would imply $\mathsf{P}\ne\mathsf{NP}$, because PPAD consists of total search problems with polynomially checkable solutions.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Chen, Deng and Teng prove the two-player problem PPAD-complete, after Daskalakis, Goldberg and Papadimitriou did so for games with at least three players. The Lemke–Howson method takes exponentially many steps on some games (Savani and von Stengel). No unconditional superpolynomial lower bound for any PPAD problem is known.

## Depends on

- [Nash equilibrium of a bimatrix game](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md)

## Proof depends on

- [Computing a Nash equilibrium of a two-player game is PPAD-complete](../../nash-s-theorem/complexity-of-nash-equilibria-ppad-and-cls/two-player-nash-ppad-complete.md)
- [Two-player Nash equilibrium is in PPAD](../../bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/two-player-nash-equilibrium-is-in-ppad.md)

## Background

- [Indistinguishability obfuscation implies hardness of finding Nash equilibria](../../../../ComputerScience/cryptography/public-key/obfuscation-and-witness-encryption/puncturable-prfs-and-punctured-programming/io-implies-ppad-hardness.md)

## Sources

- Christos H. Papadimitriou, "On the Complexity of the Parity Argument and Other Inefficient Proofs of Existence", *Journal of Computer and System Sciences* 48(3) (1994), https://doi.org/10.1016/S0022-0000(05)80063-7.
- Constantinos Daskalakis, Paul W. Goldberg and Christos H. Papadimitriou, "The Complexity of Computing a Nash Equilibrium", *SIAM Journal on Computing* 39(1) (2009), https://doi.org/10.1137/070699652.
- Xi Chen, Xiaotie Deng and Shang-Hua Teng, "Settling the Complexity of Computing Two-Player Nash Equilibria", *Journal of the ACM* 56(3) (2009), https://doi.org/10.1145/1516512.1516516.
- Rahul Savani and Bernhard von Stengel, "Hard-to-Solve Bimatrix Games", *Econometrica* 74(2) (2006), https://doi.org/10.1111/j.1468-0262.2006.00667.x.
