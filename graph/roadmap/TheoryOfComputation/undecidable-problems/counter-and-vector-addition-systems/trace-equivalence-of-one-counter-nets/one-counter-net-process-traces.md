# Traces of one-counter net processes

A one-counter net $N=(Q,\mathrm{Act},\delta)$ has a finite set $Q$ of control states, a finite action alphabet $\mathrm{Act}$, and a transition relation $\delta\subseteq Q\times\mathrm{Act}\times\{-1,0,1\}\times Q$. A configuration, also called a process, is a pair $(p,m)\in Q\times\mathbb{N}$. There is an $a$-step from $(p,m)$ to $(p',m')$ exactly when there is an update $u\in\{-1,0,1\}$ with $(p,a,u,p')\in\delta$ and $m'=m+u\ge 0$, interpreting the sum in the integers. In particular, an update of $-1$ is disabled at zero, but there are no transitions enabled only at zero.

For a finite word $w\in\mathrm{Act}^*$, a path labeled $w$ consists of one step for each letter of $w$, in order; the path labeled by the empty word has length zero. The **trace set** $T_N(p,m)$ consists of the words labeling paths starting at $(p,m)$. Every ending configuration is allowed, so the empty word is always a trace.

## Depends on

- [Counter nets](../primality-of-counter-nets/counter-nets.md) — the general model, specialized here to one counter and unit updates.

## Remarks

The definition and section numbers refer to the 2014 extended arXiv preprint of the LICS paper.

## Sources

- P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version (2014)](https://arxiv.org/html/1304.4104v2), §2, Definition 1, and the opening of §7.
