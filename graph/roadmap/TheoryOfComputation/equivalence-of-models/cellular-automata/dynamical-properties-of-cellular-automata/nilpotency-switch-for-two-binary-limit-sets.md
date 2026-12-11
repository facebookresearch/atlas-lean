# A nilpotency switch for two binary limit sets

Let $G_0,G_1$ be nonsurjective one-dimensional cellular automata on $\{0,1\}$ with a common quiescent state $q$. Let $N$ be a one-dimensional cellular automaton on a finite alphabet with a spreading state $\theta$. From these data one can construct two binary cellular automata $F_0,F_1$ such that:

- If $N$ is nilpotent, then $\Omega_{F_0}=\Omega_{G_0}$ and $\Omega_{F_1}=\Omega_{G_1}$.
- If $N$ is not nilpotent, then $\Omega_{F_0}=\Omega_{F_1}$.

The construction uses the same binary coding for both automata. After naming the common quiescent state $0$, the authors choose, for each $i$, a word $u_i$ forbidden in the image of $G_i$. They restrict both automata to the subshift $\Sigma$ forbidding the single word $1u_0u_1 1$. Each restriction has the same limit set as its original automaton.

When $N$ is not nilpotent, both limit sets contain $\Sigma$. The proof of Lemma 4.2 uses a further fact about $\Lambda$, the configurations consisting of an aligned run of codewords with zeros outside it: $F_0(x)=F_1(x)$ for every $x\in\Lambda$. In the paper's decomposition, the contribution to each limit set besides $\Sigma$ comes from this common restriction to $\Lambda$. This is the step that identifies the two limit sets, not just their common upper bound $\Sigma\cup\Lambda$.

## Depends on

- [The limit set of a cellular automaton](limit-set-of-a-cellular-automaton.md)
- [Quiescent states and configurations](../finite-periodic-and-garden-of-eden-configurations.md)
- [Spreading states of a cellular automaton](spreading-states.md)
- [Nilpotency of a cellular automaton](../is-nilpotent.md)

## Proof depends on

- [The image of a cellular automaton is a subshift](../group-foundations/image-is-a-subshift.md)
- [Every subshift is determined by its forbidden patterns](../group-foundations/subshifts-and-forbidden-patterns.md)
- [Binary simulation of a partial cellular automaton](binary-simulation-for-limit-sets.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 448, Lemma 4.2 and its proof, using the binary local rule and Lemmas 3.4–3.6 of the published §3.
