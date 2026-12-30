# Strategies for global window formulas that follow a two-counter machine

A *nondeterministic two-counter machine* $\mathcal C$ is given here by finitely many steps $\tau$ between instructions $1,\dots,n$, each with a source, a target and one of the operations $\mathrm{inc}_c$, $\mathrm{dec}_c$, $\mathrm{pos}_c$, $\mathrm{zero}_c$ on a counter $c\in\{1,2\}$: increase $c$; decrease $c$, possible only if $c>0$; do nothing, possible only if $c>0$; do nothing, possible only if $c=0$. A *computation* is an infinite sequence of steps that starts at instruction $1$ with both counters $0$; it is *recurring* if its steps have the source $1$ infinitely often. Assume that every instruction is the source of some step.

Let $M_{\mathcal C}$ be the [Markov decision process](../markov-decision-processes-and-adversaries.md) with the following states:

- an initial state $\iota$, in which there is one action for each step $\tau$ with source $1$, leading to $g^0_\tau$;
- for each step $\tau$ two states $g_\tau$ and $g^0_\tau$, both labeled $\mathsf g_\tau$, the second one also labeled $\mathsf{init}$; each has a single action, which leads with probability $\frac14$ each to $\alpha_1$, $\alpha_2$, $\alpha_3$ and $\gamma_j$, where $j$ is the target of $\tau$;
- for each instruction $j$ a state $\gamma_j$, in which there is one action for each step $\tau'$ with source $j$, leading to $g_{\tau'}$;
- for $c=1,2,3$ a state $\alpha_c$ with two actions *yes* and *no*, leading to a state $y_c$ labeled $\mathsf p_c$ and to a state $e$ without label; $y_c$ leads to $e$, and $e$ to itself.

Then one can compute from $\mathcal C$ a flat non-strict window formula $\Phi$ and a flat window formula $\Phi^+$, which uses one strict inequality for each step, such that:

1. some strategy makes $M_{\mathcal C}$ satisfy $\forall\mathbf G\,\Phi$ if and only if $\mathcal C$ has a computation;
2. some strategy makes $M_{\mathcal C}$ satisfy $\forall\mathbf G\,\Phi^+$ if and only if $\mathcal C$ has a recurring computation.

Strategies are history-dependent and randomized, and flat window formulas are as on [the page on finite approximations](global-window-synthesis-by-finite-approximations.md).

## Depends on

- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)
- [Synthesis for flat non-strict global window formulas is decided by finite approximations in the negative case](global-window-synthesis-by-finite-approximations.md), for flat window formulas

## Expansion

Compare the gadgets with those of the cited theorems, which store both counters in one probability. The proof gives the two formulas explicitly.

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, "Strategy Synthesis for Global Window PCTL", in *49th International Colloquium on Automata, Languages, and Programming (ICALP 2022)*, Leibniz International Proceedings in Informatics 229, Schloss Dagstuhl, 2022, pp. 115:1–115:20, doi:[10.4230/LIPIcs.ICALP.2022.115](https://doi.org/10.4230/LIPIcs.ICALP.2022.115); in the numbering of arXiv:2204.14107v1, Theorems 37 and 38, Section 4 (not read; unverified), for the idea of storing counters in probabilities chosen by the strategy.
- The process, the formulas and both equivalences are derived here.
