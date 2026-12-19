# The size-biased Galton–Watson tree and its spine

Let $p_k=\mathbb P(L=k)$ be an offspring law on $\mathbb N=\{0,1,2,\ldots\}$ with
$0<m=\mathbb EL<\infty$. Work on the
[labelled and marked tree spaces](ulam-harris-labelled-galton-watson-trees-and-pro.md),
with ordinary tree law $P=\mathrm{GW}$, finite-level sigma-fields
$\mathcal F_n$, and [martingale](galton-watson-martingale/normalized-galton-watson-martingale.md)
$W_n=Z_n/m^n$. Here $Z_n$ is the number of vertices at level $n$.
The size-biased offspring law is $\mathbb P(\widehat L=k)=kp_k/m$.

There exists a marked-tree law $Q_*$ obtained by giving each successive
spine vertex an independent $\widehat L$ number of children, choosing one
uniformly to continue the spine, and giving every nonspine child an
independent ordinary Galton–Watson descendant tree. All these choices are
independent except for the displayed parent-child construction.
For a finite truncation $t$ and a vertex $v$ at level $n$, let $[t]_n$ be
the set of trees whose first $n$ levels are $t$, and let $[t;v]_n$ be the
set of marked trees whose tree lies in $[t]_n$ and whose spine passes
through $v$. Then

$$Q_*([t;v]_n)=m^{-n}P([t]_n),\qquad
 Q|_{\mathcal F_n}=W_nP|_{\mathcal F_n},$$

where $Q$ forgets the mark. Conditional on the unmarked first $n$ levels,
the spine vertex at level $n$ is uniform on its $Z_n$ vertices,
$Q_*$-almost surely. Such levels are nonempty since $\widehat L\ge1$.
The off-spine count $Z_n-1$ starts at zero and has Galton–Watson reproduction
with immigration $Y_n=\widehat L_n-1$ at level $n\ge1$.
The immigration sequence is iid and independent of all off-spine
reproduction. The distinguished individual itself is not an immigrant.

## Depends on

- [Labelled and marked Galton–Watson trees](ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [The Galton–Watson martingale](galton-watson-martingale/normalized-galton-watson-martingale.md)

## Proof depends on

- [Kolmogorov extension theorem](../../foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 12.1, printed pp. 414–416, equations (12.1)–(12.3), Figure 12.1, Exercise 12.5 (posed as an exercise there) and the off-spine immigration discussion.
