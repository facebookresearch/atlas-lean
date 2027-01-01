# Cut and glue of branching processes and imitable cuts

Replacing the future of one cut of a branching process by a copy of the future of another cut with the same marking gives the cut and glued process, and in a winning strategy the one cut is imitable by the other when the result is again a winning strategy.

Let $B$ and $B'$ be [branching processes](petri-games-and-winning-strategies.md) with nets $(\mathcal P_B, \mathcal T_B, \mathit{pre}_B, \mathit{post}_B, \mathit{In}_B)$ and $(\mathcal P_{B'}, \mathcal T_{B'}, \mathit{pre}_{B'}, \mathit{post}_{B'}, \mathit{In}_{B'})$, and let cuts and futures be as in [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md).

- *Cut.* $B - B'$ has places $\mathcal P_B \setminus (\mathcal P_{B'} \setminus \mathit{In}_{B'})$, transitions $\mathcal T_B \setminus \mathcal T_{B'}$, the preset and postset maps of $B$ restricted to these transitions, and initial marking $\mathit{In}_B$.
- *Glue.* $B + B'$ has places $\mathcal P_B \cup \mathcal P_{B'}$ and transitions $\mathcal T_B \cup \mathcal T_{B'}$, each transition of $B$ keeping its preset and postset in $B$ and every other transition those it has in $B'$, and initial marking $\mathit{In}_B$.
- *Isomorphism.* Two branching processes of a net $N_0$ are *isomorphic* if some bijective homomorphism from the net of one onto the net of the other commutes with their maps to $N_0$.
- *Cut and glued process.* Let $B = (N, \pi)$ be a branching process of a safe net $N_0$ in which every transition produces at least one place, and let $C_1, C_2$ be cuts of $B$ with $\pi(C_1) = \pi(C_2)$. Let $\mathrm{Fut}(B, C_1)'$ be the copy of $\mathrm{Fut}(B, C_1)$ obtained by renaming its nodes as follows, from causes to effects. Each place of $C_1$ is renamed to the place of $C_2$ with the same image under $\pi$. If the preset of a transition $t$ of $\mathrm{Fut}(B, C_1)$ has been renamed to the preset of a transition $u$ of $\mathrm{Fut}(B, C_2)$ with $\pi(u) = \pi(t)$, then $t$ is renamed to $u$, and each place that $t$ produces to the place with the same image under $\pi$ that $u$ produces. Every other node is renamed to a node that does not occur in $B$. Then $B_{C_1 \to C_2}$ is $B - \mathrm{Fut}(B, C_2) + \mathrm{Fut}(B, C_1)'$ without the nodes of $B - \mathrm{Fut}(B, C_2)$ that have, in $B$, a causal predecessor that is not a node of $B - \mathrm{Fut}(B, C_2) + \mathrm{Fut}(B, C_1)'$. It is unique up to isomorphism; its map to $N_0$ is that of $B$ on the nodes kept from $B$ and that of $\mathrm{Fut}(B, C_1)$, through the renaming, on the copy.
- *Imitable cut.* For a winning strategy $\sigma$ for a [Petri game](petri-games-and-winning-strategies.md) and cuts $C_1, C_2$ of $\sigma$ with the same image under its homomorphism, $C_2$ is *imitable* by $C_1$ if $\sigma_{C_1 \to C_2}$ is a winning strategy.

## Remarks

The source's claims beyond the statement above. Neither $B - B'$ nor $B + B'$ need be a branching process, while $B_{C_1 \to C_2}$ is one whenever $\pi(C_1) = \pi(C_2)$ (§3, pp. 121–122).

Nodes of $\mathrm{Fut}(B, C_2)$ keep their names where possible because a transition outside $\mathrm{Fut}(B, C_2)$ can have a place of $\mathrm{Fut}(B, C_2)$ in its preset. For example, let $N_0$ have the initial marking $\{p, q\}$ and four transitions, leading from $p$ to $p_1$, from $p$ to $p_2$, from $q$ to $q_1$ and from $\{p_2, q_1\}$ to $r$; it is its own unfolding $B$. The last known cut of the first transition is $C = \{p_1, q\}$. The last transition is in conflict with $p_1$, so it is not in $\mathrm{Fut}(B, C)$, but its preset contains the place $q_1$ of $\mathrm{Fut}(B, C)$. With the names above, $\mathrm{Fut}(B, C)' = \mathrm{Fut}(B, C)$ and $B_{C \to C} = B$. With new names for all nodes outside $C$, the place $q_1$ would be missing, and the result would not be a net.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md)

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: isomorphisms of branching processes (§2, p. 117); the standing assumption that all Petri nets are safe (§2, p. 116); the cut and the glue operations, the cut and glued process, and Definition 3.1 of imitable cuts (§3, pp. 121–122). Conventions: the names of the copied nodes and the removal of nodes that lose a causal predecessor are fixed here as above, for the reason given in the Remarks. <https://arxiv.org/abs/2310.01000v1>
