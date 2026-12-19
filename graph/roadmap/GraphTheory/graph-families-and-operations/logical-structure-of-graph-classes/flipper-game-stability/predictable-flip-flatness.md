# Predictable flip-flatness

Let $\mathcal C$ be a monadically stable class of graphs and let $r\in\mathbb N$. For a graph $G$, write $\mathcal O(G)$ for the set of linear orders on $V(G)$. Then there are an unbounded non-decreasing function $\alpha_r:\mathbb N\to\mathbb N$, a bound $\lambda_r\in\mathbb N$ and two maps $\mathrm{FF}_r$ and $\mathrm{Predict}_r$ with the following properties.

1. $\mathrm{FF}_r$ assigns to every $G\in\mathcal C$, every ${\preceq}\in\mathcal O(G)$ and every finite set $X\subseteq V(G)$ a pair $(Y,\mathcal F)$. Here $\mathcal F$ is a set of at most $\lambda_r$ atomic flips on $G$, and $Y$ is a subset of $X$ with exactly $\alpha_r(|X|)$ elements that is distance-$r$ independent in $G\oplus\mathcal F$.
2. $\mathrm{Predict}_r$ assigns to every $G\in\mathcal C$, every ${\preceq}\in\mathcal O(G)$ and every $Z\subseteq V(G)$ with $|Z|=5$ a set of atomic flips on $G$.
3. (Prediction.) For all $G\in\mathcal C$, ${\preceq}\in\mathcal O(G)$, finite $X\subseteq V(G)$ and $Z\subseteq V(G)$ with $|Z|=5$: if $(Y,\mathcal F)=\mathrm{FF}_r(G,\preceq,X)$ and $Z\subseteq Y$, then $\mathcal F=\mathrm{Predict}_r(G,\preceq,Z)$.

The map $\mathrm{Predict}_r$ is not required to return at most $\lambda_r$ flips on a 5-element set $Z$ that lies in no such $Y$. When $\alpha_r(|X|)<5$, condition 3 says nothing about $X$. Taking $X$ finite is this page's convention, since the source applies $\alpha_r$ to $|X|$; the graphs themselves need not be finite (§2, p. 128:7).

Thus any five vertices of the scattered set $Y$, together with $G$ and the order $\preceq$, determine the flips that scatter $Y$.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)
- [Atomic flips](atomic-flips.md)
- [Flip-flat graph classes](flip-flatness.md)

## Proof depends on

- [Flip-flatness characterizes monadic stability](flip-flatness-and-stability.md)

## Expansion

The source proves this theorem only in its full version. That proof chooses the flip set of $\mathrm{FF}_r$ in a somewhat minimal way with respect to $\preceq$, using the combinatorial tools that Dreier, Mählmann, Siebertz and Toruńczyk developed for flip-flatness (p. 128:15). An expansion reads that proof and gives the combinatorial lemmas it uses their own pages.

## Remarks

The source's claims beyond the statement above.

- Ordinary flip-flatness already gives bounds $\alpha_r$, $\lambda_r$ and a map with the properties of $\mathrm{FF}_r$ (p. 128:15).
- For finite $G$, given $G$, $\preceq$ and $Z$, the set $\mathrm{Predict}_r(G,\preceq,Z)$ can be computed in time $O_{\mathcal C,r}(|V(G)|^2)$, with a factor depending only on $\mathcal C$ and $r$ (Theorem 20, p. 128:15).
- Prediction implies *canonicity*: if $(Y,\mathcal F)=\mathrm{FF}_r(G,\preceq,X)$, $(Y',\mathcal F')=\mathrm{FF}_r(G,\preceq,X')$ and $|Y\cap Y'|\ge 5$, then $\mathcal F=\mathcal F'$, since both equal $\mathrm{Predict}_r(G,\preceq,Z)$ for a 5-element $Z\subseteq Y\cap Y'$ (p. 128:15).

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §4, Theorem 20 (Predictable flip-flatness) and the discussion after it, pp. 128:14–15. The source proves Theorem 20 in its full version, the same authors' arXiv:2301.13735 (not read; unverified).
