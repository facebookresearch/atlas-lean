# Stochastic tree game arenas and branching plays

A stochastic tree game arena extends the arena of a turn-based stochastic game by branching states, at which a play splits into independent copies that continue side by side; an outcome is then a tree of positions instead of a single path.

**Arena.** A *stochastic tree game arena* is a tuple $\mathcal A=\langle (S,E),(S_1,S_2,S_N,B),\pi\rangle$ made of a directed graph $(S,E)$ whose set $S$ of states is countable, a partition of $S$ into four parts (the states of Player 1, the states of Player 2, the probabilistic states of Nature, and the branching states), and a map $\pi$ giving each $s\in S_N$ a discrete probability distribution $\pi(s)\colon S\to[0,1]$ (its values sum to $1$) whose support is contained in $E(s)=\{s' : (s,s')\in E\}$. A state $s$ with $E(s)=\emptyset$ is *terminal*.

**Paths.** For a finite path $\vec s$ in $(S,E)$, write $\mathrm{first}(\vec s)$ and $\mathrm{last}(\vec s)$ for its first and last states, $\vec s\trianglelefteq\vec t$ when $\vec s$ is a prefix (not necessarily proper) of the finite or infinite path $\vec t$, and $\vec s.\vec t$ for the concatenation when $\mathrm{first}(\vec t)\in E(\mathrm{last}(\vec s))$. A *completed path* is an infinite path or a finite path ending in a terminal state; $\mathcal P$ is the set of completed paths. For each finite path $\vec s$, the set $O_{\vec s}$ of completed paths having $\vec s$ as a prefix is open, and these sets form a base of the topology on $\mathcal P$.

**Trees.** A *tree* in $\mathcal A$ is a set $T$ of finite paths that is closed under taking prefixes and contains exactly one path of length one, $(s)$; its state $s$ is the *root* $\mathrm{root}(T)$, and a node $\vec s\in T$ is labelled by $\mathrm{last}(\vec s)$. A node $\vec s$ *branches uniquely* in $T$ when $\mathrm{last}(\vec s)$ is terminal or $\vec s$ has exactly one child in $T$, and it *branches fully* in $T$ when $\vec s.s\in T$ for every $s\in E(\mathrm{last}(\vec s))$.

**Branching plays.** A *branching play* is a tree $T$ in which every node whose last state lies in $S_1\cup S_2\cup S_N$ branches uniquely and every node whose last state lies in $B$ branches fully; $\mathcal{BP}$ is the set of branching plays. For a finite tree $F$, let $O_F$ be the set of branching plays containing $F$; these sets form a base of the topology on $\mathcal{BP}$. A *Markov branching play* is a tree in which every node whose last state lies in $S_1\cup S_2$ branches uniquely and every node whose last state lies in $S_N\cup B$ branches fully: the players' choices are fixed, while all of Nature's possible moves are kept.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Mio, "Probabilistic modal μ-calculus with independent product", *Logical Methods in Computer Science* 8(4:18) (2012), doi:[10.2168/LMCS-8(4:18)2012](https://doi.org/10.2168/LMCS-8(4:18)2012), read in the journal's own version posted as arXiv:1211.1511v2: §4, the opening paragraph (the arena), Definitions 4.1–4.6, pp. 10–11, with Definition 2.1, p. 5 (discrete probability distributions).
