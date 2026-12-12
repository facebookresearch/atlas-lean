# Reichardt–Unger–Vazirani: classical command of quantum systems via sequential CHSH rigidity

Reichardt, Unger and Vazirani proved that two non-communicating devices playing many CHSH games in sequence with nearly optimal statistics must, on a randomly chosen block of games, be close to ideal EPR pairs measured with the ideal CHSH observables, and used this to let a classical verifier command and verify quantum computation by entangled provers.

**Theorem (Reichardt–Unger–Vazirani, 2013).** A strategy for $n$ sequential CHSH games consists of Hilbert spaces $H_A$, $H_B$, $H_C$ (the last for the environment), an initial state $|\psi\rangle \in H_A \otimes H_B \otimes H_C$, and for each game $j$ and each $D \in \{A, B\}$ reflections $R^D_\alpha(h^D_{j-1})$ on $H_D$, $\alpha \in \{0, 1\}$, which may depend on that prover's own earlier questions and answers $h^D_{j-1}$; in game $j$ independent uniform questions $a_j, b_j \in \{0, 1\}$ are asked and the answers are the outcomes of $R^A_{a_j}$ and $R^B_{b_j}$. Game $j$ with transcript $h_{j-1}$ is $\varepsilon$-structured if its CHSH correlation value, conditioned on $h_{j-1}$, is at least $2\sqrt2 - \varepsilon$, and the strategy is $\varepsilon$-structured if for every $j$ the transcript $H_{j-1}$ makes game $j$ $\varepsilon$-structured with probability at least $1 - \varepsilon$. An ideal strategy is one for which there are isometries $I^D : H_D \to (\mathbb{C}^2)^{\otimes n} \otimes H'_D$ with $(I^A \otimes I^B)|\psi\rangle = |\psi^*\rangle^{\otimes n} \otimes |\psi'\rangle$, $|\psi^*\rangle = (|00\rangle + |11\rangle)/\sqrt2$, and $R^D_\alpha(h^D_{j-1}) = I^{D\dagger} (R^D_\alpha)_j I^D$ for the ideal CHSH reflections acting on the $j$-th qubit. A strategy $\tilde S$ $\zeta$-simulates $S$ if, for every $j$ and both $D \in \{A, B\}$, the states of prover $D$'s space together with its transcript register after $j$ games under $S$ and under $\tilde S$ are within trace distance $\zeta$; $S$ is $\zeta$-ideal if some ideal strategy $\zeta$-simulates an isometric extension of $S$ (one obtained by applying local isometries $X^A \otimes X^B$).

1. (Rigidity.) There is an absolute constant $\kappa_* > 1$ such that every $\varepsilon$-structured strategy for $n$ sequential CHSH games is $\kappa_* n^{\kappa_*} \varepsilon^{1/\kappa_*}$-ideal.
2. (Block test.) Let $\alpha \ge 16\kappa_*^2$, $n \ge 100$ and $N \ge n^{\alpha - 1}$. The provers play $N$ consecutive blocks of $n$ games, $W$ is the total number of games won, and the verifier accepts if $W \ge \cos^2(\pi/8) Nn - \frac{1}{2\sqrt2}\sqrt{Nn\log(Nn)}$. If the provers use an ideal strategy for all $Nn$ games, the verifier accepts with probability at least $1 - n^{-\alpha/4}$. If the verifier accepts with probability at least $1 - \varepsilon$, then for a block index $K$ chosen uniformly from $\{1, \dots, N\}$, the probability, over $K$ and over the play of the first $(K-1)n$ games, that the provers' strategy for block $K$ is $n^{-\alpha/(32\kappa_*)}$-ideal is at least $1 - \varepsilon - n^{-\alpha/8}$.
3. (Verified computation, a separate consequence.) Building state and process tomography and computation by teleportation on part 2, every language with a $k$-prover quantum interactive proof of three turns, inverse-polynomial completeness–soundness gap and a single uniformly random broadcast classical bit as the verifier's message lies in $\mathrm{MIP}^*$ with $k + 2$ provers. Hence $\mathrm{QMIP} = \mathrm{MIP}^*$, and for $k = 0$, every language in $\mathrm{BQP}$ has a blind two-prover protocol with a classical polynomial-time verifier and polynomial-time quantum honest provers.

## Expansion

Single-game robust rigidity shows that an $\varepsilon$-structured CHSH game is, up to local isometries, close to the ideal one with an error polynomial in $\varepsilon$, and has nearly anticommuting observables on each side (the source's Lemma 4.2). Part 1 is proved in three steps: replace the strategy by one in which every game is played with ideal CHSH reflections on some qubit, up to a history-dependent local unitary (a single-qubit ideal strategy); then show that the qubits used in successive games can be taken in tensor product (a multi-qubit ideal strategy); and finally remove the residual dependence on the history, each step losing a polynomial factor in $n$ and a root of $\varepsilon$. Part 2 follows from a martingale concentration argument: if many blocks were far from ideal, the total number of wins would fall below the threshold except with small probability. Part 3 uses tested blocks for tomography of resource states prepared by one prover and for computation by teleportation by the other, interleaved at random so that the provers cannot tell which sub-protocol is running.

Key unstated prerequisites needed before this node is ready for formalization:

- The CHSH game and single-round robust rigidity with explicit error dependence.
- Sequential strategies with history-dependent reflections, transcripts, and the simulation distance between strategies.
- Martingale concentration for sequences of games.
- State and process tomography from tested EPR pairs, and computation by teleportation.

## Depends on

- [Robust rigidity of near-optimal CHSH observables](../states-and-measurements-on-operator-algebras/robust-chsh-rigidity.md)
- [Classical and entangled values of the CHSH game](../the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md)

## Proof depends on

- [Robust rigidity of near-optimal CHSH observables](../states-and-measurements-on-operator-algebras/robust-chsh-rigidity.md)
- [Classical and entangled values of the CHSH game](../the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md)

## Sources

- B. W. Reichardt, F. Unger and U. Vazirani, “Classical command of quantum systems”, *Nature* 496(7446) (2013), 456–460, [doi:10.1038/nature12035](https://doi.org/10.1038/nature12035) (Supplementary Information, Theorem B.5 (rigidity theorem for sequential CHSH games)).
- B. W. Reichardt, F. Unger and U. Vazirani, “A classical leash for a quantum system: Command of quantum systems via rigidity of CHSH games”, full version, [arXiv:1209.0448](https://arxiv.org/abs/1209.0448) (Definitions 4.1, 5.2–5.6 and 5.37; Theorem 5.7 (main rigidity theorem); Theorem 5.39 (block test); Theorem 7.2 and Corollary 7.3 ($\mathrm{QMIP} = \mathrm{MIP}^*$)).
