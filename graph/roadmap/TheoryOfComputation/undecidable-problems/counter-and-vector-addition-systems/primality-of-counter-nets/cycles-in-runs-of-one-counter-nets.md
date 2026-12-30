# Cycles in runs of one-counter nets

Let $\mathcal V=(\Sigma,Q,Q_0,\delta,F)$ be a $1$-dimensional [counter net](counter-nets.md),
and let $\rho=(q_0,v_0),\dots,(q_n,v_n)$ be a run of $\mathcal V$ on a word
$w=\sigma_1\cdots\sigma_n$, with counter values $v_0,\dots,v_n\in\mathbb N$. The *effect* of
$\rho$ is $\operatorname{eff}(\rho)=v_n-v_0$.

For $0\le s< t\le n$, the sequence $(q_s,v_s),\dots,(q_t,v_t)$ is an *infix* of $\rho$; it reads
$\sigma_{s+1}\cdots\sigma_t$, and its effect is $v_t-v_s$. An infix is a *cycle* if its first
and last states agree, $q_s=q_t$, and a cycle is *simple* if no infix
$(q_{s'},v_{s'}),\dots,(q_{t'},v_{t'})$ with $s\le s'< t'\le t$ and $(s',t')\ne(s,t)$ is a
cycle. A cycle is a *$>0$ cycle*, a *$\ge0$ cycle* or a *$<0$ cycle* when its effect is
positive, non-negative or negative. The run $\rho$ *traverses* a cycle if it has one, and, when
$w=uxv$, it traverses a cycle *while reading* $x$ if it has a cycle
$(q_s,v_s),\dots,(q_t,v_t)$ with $|u|\le s< t\le|u|+|x|$.

A *simple cycle of $\mathcal V$ on a letter* $\sigma\in\Sigma$ is a sequence of transitions
$(p_1,\sigma,e_1,p_2),(p_2,\sigma,e_2,p_3),\dots,(p_\ell,\sigma,e_\ell,p_1)$ of $\mathcal V$
through pairwise distinct states $p_1,\dots,p_\ell$, with $\ell\ge1$; its *length* is $\ell$
and its *effect* is $e_1+\dots+e_\ell$.

## Depends on

- [Counter nets](counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: effects of runs, cycles, simple cycles and the classes $>0$, $\ge0$ and $<0$ of infixes of runs of $1$-CNs, Section 2, p. 4; simple cycles on one letter, Lemma 3, p. 8; traversing a cycle while reading part of a word, Section 4.3, p. 9.
