# Long one-letter runs of a one-counter net traverse $\ge0$ cycles

Let $\mathcal V=(\Sigma,Q,Q_0,\delta,F)$ be a $1$-dimensional [counter net](counter-nets.md),
and fix a letter $\sigma\in\Sigma$ and a configuration $(q,n)$ of $\mathcal V$. Some
$N\in\mathbb N$ has the following property: for all $N'\ge N$, every run of $\mathcal V$ that
starts in $(q,n)$ and reads $\sigma^{N'}$ has a [$\ge0$ cycle](cycles-in-runs-of-one-counter-nets.md).

## Depends on

- [Counter nets](counter-nets.md)
- [Cycles in runs of one-counter nets](cycles-in-runs-of-one-counter-nets.md)

## Proof depends on

- [Without $>0$ cycles, a one-letter run of a one-counter net stays bounded](runs-without-positive-cycles-stay-bounded.md):
  a run with no $\ge0$ cycle keeps its counter at most $n+W|Q|$, where $W$ is the largest
  positive effect of a transition of $\mathcal V$, or $0$ when no transition has a positive effect.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links three steps of the
proof derived here that have no page: in a run with no $\ge0$ cycle, the counter values at the
successive visits of one state strictly decrease; a strictly decreasing sequence of natural
numbers whose first term is at most $B$ has at most $B+1$ terms; and a run in which each of the
$|Q|$ states occurs at most $B+1$ times has at most $|Q|(B+1)$ configurations.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: Lemma 2 and its proof, p. 8. Almagor, Avni, Sinclair-Banks and Yeshurun supply Lemma 2 (p. 8); its proof as printed covers nets with a positive-effect transition; for nets with none, where $W$ is taken as $0$, the printed bound can be too small, and the proof with the repaired bound is derived here.
