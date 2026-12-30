# Succinct symmetric game networks and memoryless strategies

**Succinct networks.** A *succinct symmetric game network* consists of a tuple $\mathcal P=\langle G,(\alpha_j)_{j < k},\equiv,\varphi\rangle$ and an initial configuration for each number of players, from which an $n$-player game network $\mathcal P^n$ on the configurations $\mathrm{States}^n$ is obtained for every $n\ge k$. Its parts are the following.

- $G$ is a one-player arena, as for [symmetric game networks](symmetric-game-networks-with-partial-observation.md), whose states are labelled by sets of atomic propositions.
- Each *neighbour map* $\alpha_j$ assigns to every $n$ a map $\alpha_j(n)$ from the players $0,\dots,n-1$ to themselves, given symbolically, for instance by an arithmetic expression in $j$, $n$ and the player $i$; the player $\alpha_j(n)(i)$ is the $j$-th neighbour of player $i$.
- The *observation template* $\equiv$ is an equivalence relation on $\mathrm{States}^k\times\mathbb N^{\mathrm{States}}$. In $\mathcal P^n$, two configurations $t$ and $t'$ are $\equiv_i$-equivalent when $\big((t_{\alpha_j(n)(i)})_{j < k},(\#_s(t))_{s\in\mathrm{States}}\big)\equiv\big((t'_{\alpha_j(n)(i)})_{j < k},(\#_s(t'))_{s\in\mathrm{States}}\big)$, where $t_m$ is the state of player $m$ in $t$ and $\#_s(t)$ is the number of players whose state in $t$ is $s$.
- The *objective template* $\varphi$ is a [formula of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md) over two kinds of atoms: $p_j$, for an atomic proposition $p$ used in the labels of $G$ and $j < k$; and $\#_s\sim c$ and $\#_s-\#_{s'}\sim c$, for states $s$ and $s'$, a natural number $c$ and a comparison $\sim$ among $<$, $\le$, $=$, $\ge$ and $>$. For player $i$ of $\mathcal P^n$, the atom $p_j$ holds in a configuration $t$ when the label of $t_{\alpha_j(n)(i)}$ contains $p$, and a counting atom holds in $t$ when the counts $\#_s(t)$ and $\#_{s'}(t)$ compare as it says. The objective of player $i$ is the set of plays that [satisfy](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md) $\varphi$ read in this way.
- The initial configuration is a function sending each $n\ge k$ to a configuration in $\mathrm{States}^n$. It can be given by a list of states, each paired with a Boolean condition on $n$ and $i$, the last condition being always true; player $i$ of $\mathcal P^n$ then starts in the first listed state whose condition holds for $n$ and $i$.

Each $\mathcal P^n$ is required to be a symmetric game network, that is, to have a symmetric representation. For instance, to let every player observe exactly the states of its two neighbours on a ring, take $k=2$, $\alpha_0(n)(i)=i-1$ and $\alpha_1(n)(i)=i+1$, both modulo $n$, and let $\equiv$ relate two tuples when their first two entries agree.

**Memoryless strategies.** A strategy in an $n$-player game network is *memoryless* when the action it chooses after a history depends only on the last configuration of that history, so that it amounts to a map from $\mathrm{States}^n$ to the set of actions.

## Depends on

- [Symmetric game networks with partial observation](symmetric-game-networks-with-partial-observation.md)
- [Formulas of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)

## Proof depends on

None.

## Sources

- Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric graph games with partial observation", *Information and Computation* 254, pp. 238–258, 2017, doi:[10.1016/j.ic.2016.10.010](https://doi.org/10.1016/j.ic.2016.10.010) (not read; unverified); read in the authors' copy on their laboratory's publication server, <http://www.lsv.fr/Publis/PAPERS/PDF/BMV-ic16.pdf> (the version its footer dates July 6, 2016, as submitted to the journal), whose numbering is used here: Section 5, pp. 30–32 (succinct symmetric game networks, the labelled arena, the networks $\mathcal P^n$, the ring-neighbour example and the initial configuration), and Section 4.3, p. 29 (memoryless strategies as maps from $\mathrm{States}^n$ to actions).
