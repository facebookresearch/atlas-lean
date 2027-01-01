# One-counter automata

A one-counter automaton is a tuple $\mathcal A=(Q,q_I,\delta,F)$ where $Q$ is a [finite set](../../../SetTheory/finite-sets/finite-set.md) of states, $q_I\in Q$ is the initial state, $F\subseteq Q$ is the set of accepting states and $\delta\subseteq Q\times L\times Q$ is the transition relation over the instruction set $L=\{\mathtt{inc},\mathtt{dec},\mathtt{ifzero}\}$.

A counter valuation is an element of $\mathbb N$, and a configuration of $\mathcal A$ is a pair in $Q\times\mathbb N$. The initial configuration is the pair $(q_I,0)$.

The automaton $\mathcal A$ induces a transition system $(Q\times\mathbb N,\to)$ with $(q,n)\to(q',n')$ if and only if one of the following holds: $(q,\mathtt{inc},q')\in\delta$ and $n'=n+1$; $(q,\mathtt{dec},q')\in\delta$ and $n'=n-1$ with $n'\in\mathbb N$; $(q,\mathtt{ifzero},q')\in\delta$ and $n=n'=0$.

A [finite run](../../../ComputerScience/process-calculi/labelled-transition-systems/finite-run.md) is a finite sequence $(q_0,n_0)\to(q_1,n_1)\to\cdots\to(q_f,n_f)$ and an [infinite run](../../../ComputerScience/process-calculi/labelled-transition-systems/omega-run.md) is an infinite sequence $(q_0,n_0)\to(q_1,n_1)\to\cdots$, where $(q_0,n_0)$ is the initial configuration. A finite run may consist of the initial configuration alone. A finite run is accepting when its last state $q_f$ is in $F$. An infinite run is accepting when it contains an accepting state infinitely often, the Büchi acceptance condition.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Demri, R. Lazić and A. Sangnier, "Model checking memoryful linear-time logics over one-counter automata", *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010, doi:[10.1016/j.tcs.2010.02.021](https://doi.org/10.1016/j.tcs.2010.02.021); read in arXiv:0810.5517v2 ([arXiv](https://arxiv.org/abs/0810.5517v2)), whose numbering is used: §2.1 (one-counter automata).
