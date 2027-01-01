# Reachability games on additive cost register automata

In a reachability game on an additive cost register automaton, the system picks an input symbol at each step and the
environment chooses a transition on that symbol if one exists. The system aims to reach an accepting state whose output
is within a budget.

**Games.** Let $\mathbb{D}$ be a set with a zero $0$, an addition $+$ and a relation $\le$ (the source takes $\mathbb{D} = \mathbb{N}$
or $\mathbb{D} = \mathbb{Z}$ with the usual order and writes $\mathrm{ACRA}(\mathbb{D})$). A *reachability game* over $\mathbb{D}$
consists of a finite set $Q$ of states, nonempty finite sets $\Sigma$ of input symbols and $V$ of registers, a start state
$q_0 \in Q$, a transition relation $\delta \subseteq Q \times \Sigma \times Q$, a register update
$\mu(t) : V \to V \times \mathbb{D}$ for each transition $t = (q, a, q') \in \delta$, and an output function $\nu$ that gives each
state either an output instruction in $V \times \mathbb{D}$ or none. The states with an output instruction are the accepting
states; there may be none. Update constants, output constants and budgets all lie in $\mathbb{D}$.

A configuration is a pair $(q, \mathrm{val})$ of a state and a valuation $\mathrm{val} : V \to \mathbb{D}$; the initial
configuration is $(q_0, 0)$, with every register $0$. A step on a symbol $a$ goes from $(q, \mathrm{val})$ to any
$(q', \mathrm{val}')$ with $t = (q, a, q') \in \delta$ and $\mathrm{val}'(u) = \mathrm{val}(v) + c$ for every register $u$, where
$\mu(t)(u) = (v, c)$: every register is updated at once from the old valuation. A configuration $(q, \mathrm{val})$ is a
*target* for a budget $k \in \mathbb{D}$ if $\nu(q) = (v, c)$ for some instruction with $\mathrm{val}(v) + c \le k$.

A *strategy* $\theta$ maps the states $q_0' q_1' \cdots q_{n-1}'$ visited so far, in order, and the current state $q_n'$ to the
next symbol; the environment then chooses the step on that symbol. A play $\gamma_0, \gamma_1, \ldots$ *follows* $\theta$ if each
$\gamma_{i+1}$ is reached from $\gamma_i$ by a step on the symbol that $\theta$ chooses from the states of
$\gamma_0, \ldots, \gamma_{i-1}$ and of $\gamma_i$. The strategy *wins with budget $k$* from a configuration $\gamma$ if

1. every infinite play from $\gamma$ that follows $\theta$ visits a target for $k$, and
2. every finite play $\gamma = \gamma_0, \ldots, \gamma_n$ that follows $\theta$, such that no step from $\gamma_n$ exists on the
   symbol that $\theta$ chooses there, has a target for $k$ among $\gamma_0, \ldots, \gamma_n$.

A play is won once it visits a target, whatever follows. The system *has a winning strategy with budget $k$* if some strategy
wins with budget $k$ from the initial configuration.

## Sources

- R. Alur and M. Raghothaman, *Decision problems for additive regular functions*, [arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), 2013: Section 5, pp. 21–22, especially Definition 10 on p. 22 ($\mathrm{ACRA}(\mathbb{D})$ reachability games, runs, strategies and winning with a budget). The system may stop at an accepting state (p. 21). Definition 10 quantifies over all consistent runs without an explicit maximality condition. Here clause 2 tests only finite plays that cannot continue on the chosen symbol. The arXiv listing names ICALP 2013. Conference edition: *Automata, Languages, and Programming (ICALP 2013), Part II*, Lecture Notes in Computer Science 7966, pp. 37–48, Springer, 2013, doi:10.1007/978-3-642-39212-2_7 (not read; unverified).
