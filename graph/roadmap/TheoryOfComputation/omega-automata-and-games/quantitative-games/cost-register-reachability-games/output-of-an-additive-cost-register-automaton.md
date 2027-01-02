# Output of an additive cost register automaton

An additive cost register automaton reads a word deterministically while updating its registers by copy-and-add
instructions, and outputs a register plus a constant when the word ends in an accepting state.

**Definition.** Let $\mathbb{D}$ be a set with a zero $0$ and an addition $+$ (the source takes $\mathbb{D} = \mathbb{Z}$). An
*additive cost register automaton* over $\mathbb{D}$ consists of finite sets $Q$ of states, $\Sigma$ of input symbols and $V$ of
registers, a start state $q_0 \in Q$, a transition function $\delta : Q \times \Sigma \to Q$, a register update function
$\mu : Q \times \Sigma \times V \to V \times \mathbb{D}$, and an output function $\nu$ that gives each state either an output
instruction in $V \times \mathbb{D}$ or none. The states with an output instruction are the accepting states, and at least one
state is accepting; since an output instruction names a register, $V$ is nonempty.

A configuration is a pair $(q, \mathrm{val})$ of a state $q$ and a valuation $\mathrm{val} : V \to \mathbb{D}$. Reading $a \in \Sigma$
in $(q, \mathrm{val})$ leads to $(\delta(q, a), \mathrm{val}')$, where $\mathrm{val}'(u) = \mathrm{val}(v) + c$ for each register $u$
with $\mu(q, a, u) = (v, c)$: every register is updated at once from the old valuation, so no instruction sees a value
written by another instruction of the same step.

The automaton maps a word $w \in \Sigma^*$ to an output in $\mathbb{D}$ or to "undefined". It starts in $(q_0, 0)$, with every
register $0$, and reads $w$ letter by letter, ending in a configuration $(q_f, \mathrm{val}_f)$; the empty word ends in
$(q_0, 0)$. The output of $w$ is $\mathrm{val}_f(v) + c$ if $\nu(q_f) = (v, c)$, and undefined if $q_f$ has no output
instruction.

## Sources

- R. Alur and M. Raghothaman, *Decision problems for additive regular functions*, [arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), 2013: Definition 1 in Section 2, p. 4 (ACRAs over $\mathbb{Z}$, their configurations, steps and the function they implement). The arXiv listing names ICALP 2013. Conference edition: *Automata, Languages, and Programming (ICALP 2013), Part II*, Lecture Notes in Computer Science 7966, pp. 37–48, Springer, 2013, doi:10.1007/978-3-642-39212-2_7 (not read; unverified).
