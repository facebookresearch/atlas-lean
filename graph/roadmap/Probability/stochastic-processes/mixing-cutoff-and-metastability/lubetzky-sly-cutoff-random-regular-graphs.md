# Lubetzky-Sly cutoff for random walk on random regular graphs

For fixed $d\ge3$, simple random walk on a uniformly random $d$-regular graph mixes abruptly: its total-variation distance drops from near one to near zero in a window of order $\sqrt{\log n}$.

**Theorem (Lubetzky–Sly).** Fix an integer $d\ge3$ and let $G_n$ be a uniformly random $d$-regular graph on $n$ vertices (with $nd$ even). For simple random walk on $G_n$ let $d_n(t)=\max_{x}\|P^t(x,\cdot)-\pi\|_{\mathrm{TV}}$, where $\pi$ is the uniform distribution. Let $\Lambda_d=2\sqrt{d(d-1)}/(d-2)^{3/2}$. Then for every fixed $\lambda\in\mathbb R$, with $t_n(\lambda)=\bigl\lfloor\tfrac{d}{d-2}\log_{d-1}n+\lambda\sqrt{\log_{d-1}n}\bigr\rfloor$,

$$d_n\bigl(t_n(\lambda)\bigr)\xrightarrow{\ \Pr\ }\Pr\bigl(Z>\lambda/\Lambda_d\bigr)\qquad(n\to\infty),$$

where the convergence is in probability over the random graph and $Z$ is a standard Gaussian; in particular the walk has total-variation cutoff at $\tfrac{d}{d-2}\log_{d-1}n$ with window $O(\sqrt{\log n})$. The non-backtracking walk on $G_n$, viewed as a Markov chain on oriented edges with uniform stationary law, has cutoff at $\log_{d-1}(dn)$ with a window of constant order, with high probability.

## Expansion

Define cutoff and windows for sequences of chains and the configuration model of random regular graphs. Show that random regular graphs are locally tree-like with high probability, so the walk's distance from its start behaves like a biased walk on the d-regular tree. Analyse the non-backtracking walk first through a careful count of paths in the configuration model, then transfer to simple random walk by projecting its trajectory onto non-backtracking paths. The Gaussian window comes from the central limit theorem for the distance travelled by the tree walk.

## Depends on

- [Cutoff for a family of distance profiles](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/has-cutoff.md)
- [Total variation distance of functions on a finite set](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/tv-dist.md)

## Proof depends on

- [Cutoff for a family of distance profiles](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/has-cutoff.md)
- [Total variation distance of functions on a finite set](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/tv-dist.md)

## Sources

- E. Lubetzky and A. Sly, Cutoff phenomena for random walks on random regular graphs, Duke Mathematical Journal 153 (2010), 475-510, Theorems 1 and 2, <https://doi.org/10.1215/00127094-2010-029>.
