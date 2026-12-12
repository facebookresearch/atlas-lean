# Binary simulation of a partial cellular automaton

Guillon and Richard's simulator $\Delta_{G,N,S}$ has binary cells. Its data are a partial cellular automaton $G:\Sigma\to\Sigma$, an automaton $N$ with a spreading state $\theta$, and a firing squad $S$. Here $G$ is the restriction of a global map to a binary subshift of finite type $\Sigma$ that it preserves: $G(\Sigma)\subseteq\Sigma$. In §3 the subshift $\Sigma$ forbids one word beginning and ending in $1$.

On words from $\Sigma$ the local rule applies $G$. On encoded blocks it simulates $N$ and $S$ while retaining a word of $\Sigma$; the firing state releases that word. The default output is $0$. The code carries a block of $\Sigma$ together with one state from each of the two simulated automata.

## Expansion

The proof needs the four cases of the local rule and the behavior of their preimages (Lemmas 3.2–3.3). For the limit-set calculation, let $\Lambda$ consist of one aligned run of codewords, finite or infinite at either end, with zeros outside the run. Lemma 3.4 bounds the simulator's limit set by $\Sigma\cup\Lambda$. Lemma 3.5 identifies it with $\Omega_G=\bigcap_{j\ge0}G^j(\Sigma)$ when $N$ is nilpotent; Lemma 3.6 gives the inclusion of $\Sigma$ in the simulator's limit set when $N$ is not nilpotent.

For the pair of simulators in Lemma 4.2 (p. 448), the construction must also account for their common action on $\Lambda$: the two simulators use the same code and their restrictions to $\Lambda$ agree.

## Depends on

- [The limit set of a cellular automaton](limit-set-of-a-cellular-automaton.md)
- [Subshifts of finite type](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Spreading states of a cellular automaton](spreading-states.md)
- [Nilpotency of a cellular automaton](../is-nilpotent.md)

## Proof depends on

- [Block coding outside a proper binary subshift](block-coding-for-a-proper-binary-subshift.md)
- [The firing squad used in the binary simulation](firing-squad-for-limit-set-simulation.md)
- [The spreading-state criterion for nilpotency](spreading-state-occurrence-criterion.md)
- [Compactness of configuration spaces](../group-foundations/topology-of-group-configuration-spaces.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, pp. 443–448: partial automata in §1, the four-case local rule on pp. 445–446, and Lemmas 3.1–3.6 in the published §3.
