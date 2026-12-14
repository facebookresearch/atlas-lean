# Reachability games on additive cost register automata

An additive cost register automaton reads a word deterministically while updating registers by copy-and-add instructions
and outputs a register plus a constant; in the game version the system picks input symbols, the environment picks among
transitions, and the system wants to reach an accepting state with output within a budget.

**Automata.** Let $\mathbb{D}$ have an addition operation and a distinguished zero, as in $\mathbb{N}$ or $\mathbb{Z}$. An *additive cost register automaton* (ACRA) $M = (Q, \Sigma, V, \delta, \mu, q_0, F, \nu)$ has a finite set $Q$ of states, a
finite input alphabet $\Sigma$, a finite set $V$ of registers, a transition function $\delta : Q \times \Sigma \to Q$, a register update function
$\mu : Q \times \Sigma \times V \to V \times \mathbb{D}$, a start state $q_0$, a nonempty set $F$ of accepting states and an output function
$\nu : F \to V \times \mathbb{D}$. On reading $a$ in state $q$, each register $u$ with $\mu(q, a, u) = (v, c)$ receives the old value of $v$ plus $c$
(the update $u := v + c$, without tests). Starting with all registers $0$, the automaton maps a word to $\mathrm{val}(v) + c$ if it ends in a
state $q_f \in F$ with $\nu(q_f) = (v, c)$, and to "undefined" otherwise. The model is written $\mathrm{ACRA}(\mathbb{D})$.

**Games.** Equip $\mathbb{D}$ with a comparison relation $\le$. An $\mathrm{ACRA}(\mathbb{D})$ *reachability game* is played on $G = (Q, \Sigma, V, \delta, \mu, q_0, F, \nu)$ as above except that
$\delta \subseteq Q \times \Sigma \times Q$ is a relation, $\mu : \delta \times V \to V \times \mathbb{D}$ updates registers per transition, the
set $F$ of accepting states, where $\nu$ is defined, may be empty, and $\Sigma$ and $V$ are nonempty. In
configuration $(q, \mathrm{val})$ the system chooses a symbol $a$ and the environment chooses a transition $q \to^a q'$ in $\delta$, which updates
the registers simultaneously from their old values. A strategy sees the earlier control states in order and the current one, and chooses the next symbol. A strategy is *winning with budget* $k \in \mathbb{D}$ from a
configuration if every infinite consistent play and every finite consistent play that cannot extend under the next chosen symbol visits a target, including at the starting or last configuration. A target is a configuration $(q_i,\mathrm{val}_i)$ with $q_i\in F$, output instruction $\nu(q_i)=(v,c)$ and $\mathrm{val}_i(v)+c\le k$. The problem asks whether the system has such a strategy starting at $q_0$ with all registers zero.

## Sources

- R. Alur and M. Raghothaman, "Decision problems for additive regular functions", in *Automata, Languages, and Programming (ICALP 2013), Part II*, Lecture Notes in Computer Science 7966, pp. 37–48, Springer, 2013, doi:10.1007/978-3-642-39212-2_7; locators follow arXiv:1304.7029v1: Definition 1 (ACRAs) in Section 2 and Definition 10 ($\mathrm{ACRA}(\mathbb{D})$ reachability games) at the start of Section 5.
