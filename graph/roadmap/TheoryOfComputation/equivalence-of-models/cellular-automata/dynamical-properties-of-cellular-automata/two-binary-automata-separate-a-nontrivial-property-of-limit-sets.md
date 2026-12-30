# Two binary automata with a common quiescent state separate a nontrivial property of limit sets

**Lemma (Guillon and Richard).** Let $\mathcal P$ be a set of subsets of $\{0, 1\}^{\mathbb Z}$ such that some nonsurjective cellular automaton on the alphabet $\{0, 1\}$ has its limit set in $\mathcal P$ and some other nonsurjective cellular automaton on $\{0, 1\}$ does not. Then there are two cellular automata $G_0$ and $G_1$ on $\{0, 1\}$ and a state $q \in \{0, 1\}$, quiescent for both, such that $\Omega_{G_0} \in \mathcal P$ and $\Omega_{G_1} \notin \mathcal P$. Here a cellular automaton on $\{0, 1\}$ is a one-dimensional automaton of [cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md) with states $0$ and $1$; the *limit set* of $G$ is $\Omega_G = \bigcap_{j \in \mathbb N} G^j(\{0, 1\}^{\mathbb Z})$, and a state $q$ is *quiescent* for $G$ if the local rule of $G$ maps the word $q \cdots q$ to $q$.

## Expansion

A good expansion adds, from a settling source, pages for what the proof of Lemma 4.1 uses and the wiki lacks:

- a nonsurjective cellular automaton on $\{0, 1\}$ for which both states are quiescent, such as a minimum automaton (p. 8);
- the equality $\Omega_{G^k} = \Omega_G$ for every $k \ge 1$ (p. 3);
- the existence of a quiescent state for some power of an automaton, through the images of uniform configurations, which for two states gives a quiescent state of $G^2$ (p. 3).

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

- [Curtis–Hedlund–Lyndon theorem on $\mathbb{Z}^d$](../curtis-hedlund-lyndon-theorem-on-z-d.md): the square $G^2 = G \circ G$ of an automaton $G$, being continuous and shift-commuting, is again a cellular automaton.

## Sources

- P. Guillon and G. Richard, *Revisiting the Rice theorem of cellular automata*, STACS 2010, LIPIcs 5, pp. 441–452, [doi:10.4230/LIPIcs.STACS.2010.2474](https://doi.org/10.4230/LIPIcs.STACS.2010.2474) (not read; unverified); read in [arXiv:1001.0253v4](https://arxiv.org/abs/1001.0253v4), whose numbering and pages are used: Lemma 4.1 with its proof (p. 8); Definitions 1.2 and 1.3, the quiescent states, and the remarks on powers, uniform configurations and limit sets (p. 3).
