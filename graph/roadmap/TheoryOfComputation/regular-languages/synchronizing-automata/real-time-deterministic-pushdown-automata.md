# Real-time deterministic pushdown and one-counter automata

A real-time deterministic pushdown automaton reads one input letter at each step and, as a function of its state, the letter and the top stack symbol, moves to a new state and replaces that symbol by a word; a deterministic one-counter automaton is one with a single stack symbol besides the bottom symbol.

**Definition.** A *(real-time) deterministic pushdown automaton* (DPDA) is a tuple $M = (Q, \Sigma, \Gamma, \delta, q_0, \bot, F)$, where $Q$ is a finite set of states, $\Sigma$ and $\Gamma$ are finite input and stack alphabets, $q_0 \in Q$ is the initial state, $F \subseteq Q$ is the set of final states, $\bot \in \Gamma$ is the bottom symbol, and

$$
\delta : Q \times \Sigma \times \Gamma \to Q \times \Gamma^*
$$

is a transition function, defined on every triple; there are no $\varepsilon$-transitions. The bottom symbol may only be the lowest symbol of the stack: if $\delta(q, a, \gamma) = (q', \gamma')$ and $\bot$ occurs in $\gamma'$, then it occurs only as the first letter of $\gamma'$, and $\gamma = \bot$.

A *configuration* is a pair $(q, \upsilon) \in Q \times \Gamma^*$, the top of the stack being the last letter of $\upsilon$. For a letter $\sigma \in \Sigma$ and a stack content $\upsilon = \upsilon_1 \cdots \upsilon_n$ with $n \ge 1$,

$$
(q, \upsilon_1 \cdots \upsilon_n) \xrightarrow{\sigma} (q', \upsilon_1 \cdots \upsilon_{n-1} \gamma) \quad \text{when } \delta(q, \sigma, \upsilon_n) = (q', \gamma).
$$

A configuration with an empty stack has no successor, so a run stops once its stack becomes empty, for instance when a step replaces the bottom symbol by the empty word. For a word $w = \sigma_1 \cdots \sigma_k \in \Sigma^*$, $(q, \upsilon) \xrightarrow{w} (q', \upsilon')$ means that the steps for $\sigma_1, \dots, \sigma_k$ lead from $(q, \upsilon)$ to $(q', \upsilon')$, and $\xrightarrow{\varepsilon}$ leaves each configuration as it is. The sequence of configurations from $(q, \bot)$ to $(q', \upsilon')$ is the *run* of $w$ starting in $q$ and ending in $q'$; it exists exactly when no step is due from an empty stack. The language of $M$ is

$$
L(M) = \{ w \in \Sigma^* : (q_0, \bot) \xrightarrow{w} (q_f, \gamma) \text{ for some } q_f \in F \text{ and } \gamma \in \Gamma^* \},
$$

acceptance by a final state whatever the stack content.

$M$ is a *deterministic one-counter automaton* (DCA) if $\Gamma \setminus \{\bot\}$ has exactly one element, written $1$, so that $\Gamma = \{1, \bot\}$. A DCA can test its counter for zero by checking whether $\bot$ is on top of the stack.

## Sources

- H. Fernau, P. Wolf and T. Yamakami, "Synchronizing deterministic push-down automata can be really hard", *Information and Computation* 295, 2023, article 105089, doi:[10.1016/j.ic.2023.105089](https://doi.org/10.1016/j.ic.2023.105089); read as arXiv:2005.01381v3, whose numbering is used here: Section 2, the definitions of DPDAs, configurations, runs and $L(M)$ (p. 3), and of DCAs (p. 4).
