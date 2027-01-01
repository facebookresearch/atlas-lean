# Containment of weighted finite automata

A weighted finite automaton $A=(Q,\Sigma,\delta,q_0)$ consists of a finite state set $Q$, a finite alphabet $\Sigma$, a finite transition table $\delta\subseteq Q\times\Sigma\times\mathbb{N}\times Q$, and an initial state $q_0\in Q$. A transition $(p,a,r,p')\in\delta$ reads the letter $a$, moves from $p$ to $p'$, and earns reward $r$. A run on $w\in\Sigma^*$ starts at $q_0$ and follows transitions reading exactly the letters of $w$, in order. There is no final-state restriction. The reward of a run is the sum of its transition rewards. The empty word has the empty run with reward zero.

The word value $L(A,w)$ is the maximum reward of any run of $A$ on $w$ if such a run exists. If there is no run, set $L(A,w)=\bot$, where $\bot$ is smaller than every natural number. Write $L(A)$ for the function sending $w$ to $L(A,w)$. For two automata $A$ and $B$ over the same alphabet $\Sigma$, **containment**, written $L(A)\subseteq L(B)$, means $L(A,w)\le L(B,w)$ for every $w\in\Sigma^*$, with $\bot\le\bot$. In particular, having a run of reward zero is different from having no run.

## Remarks

The bottom value makes the no-run case explicit in the maximum-over-runs definition. The definition number refers to the 2014 extended arXiv preprint of the LICS paper.

## Sources

- P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version (2014)](https://arxiv.org/html/1304.4104v2), §7, Definition 19 and the containment definition immediately following it.
