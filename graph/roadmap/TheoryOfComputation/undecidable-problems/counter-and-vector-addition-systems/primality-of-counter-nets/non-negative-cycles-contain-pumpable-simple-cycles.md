# A $\ge0$ or $>0$ cycle on one letter contains a pumpable simple cycle

Let $\mathcal V=(\Sigma,Q,Q_0,\delta,F)$ be a $1$-dimensional [counter net](counter-nets.md),
let $\sigma\in\Sigma$, and let $\pi=(q_0,c_0),\dots,(q_n,c_n)$, with $n\ge1$, be a run of
$\mathcal V$ on $\sigma^n$ that is a [$\ge0$ cycle](cycles-in-runs-of-one-counter-nets.md) (respectively
a $>0$ cycle): $q_n=q_0$ and $c_n\ge c_0$ (respectively $c_n>c_0$). Then there are positions
$0\le i_1<\dots< i_k\le n$ of $\pi$ whose states $q_{i_1},\dots,q_{i_k}$ are, in this order,
the states of a [simple cycle](cycles-in-runs-of-one-counter-nets.md) of $\mathcal V$ on $\sigma$ with
some effect $e\ge0$ (respectively $e>0$). This simple cycle can be pumped at position $i_1$:
for every $m\in\mathbb N$, following $\pi$ up to position $i_1$, traversing the simple cycle
$m$ times and then taking the remaining transitions of $\pi$ gives a run $\pi_m$ of
$\mathcal V$ on $\sigma^{n+mk}$ with $\operatorname{eff}(\pi_m)=\operatorname{eff}(\pi)+me$.

## Depends on

- [Counter nets](counter-nets.md)
- [Cycles in runs of one-counter nets](cycles-in-runs-of-one-counter-nets.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links three steps that the
proof uses and no page states: removing from a run a cycle of negative effect, or in the $>0$
case of effect at most $0$, leaves a run whose counter values after that cycle are no smaller;
the simple cycle that the induction gives for the shortened run starts at a position
$i_1\le j_1$, where $j_1$, the start of the removed cycle, is the last position whose state
occurs again later; and a simple cycle that can be pumped in the shortened run at a position no later than the
removed cycle can also be pumped there in the original run.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: Lemma 3 and its proof, pp. 8–9.
