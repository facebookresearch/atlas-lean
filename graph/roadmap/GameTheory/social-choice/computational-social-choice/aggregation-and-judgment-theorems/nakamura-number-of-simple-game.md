# Nakamura number of a simple game

The Nakamura number of a simple game is the smallest number of winning coalitions whose intersection is empty; it measures how many alternatives majority-type dominance can handle before cycles become possible.

**Setting.** Let $N$ be a finite nonempty set of voters. A *simple game* is a pair $G=(N,\mathcal W)$ where $\mathcal W\subseteq 2^N$ is a nonempty family of *winning coalitions* that is monotone ($S\in\mathcal W$ and $S\subseteq T\subseteq N$ imply $T\in\mathcal W$) and satisfies $\emptyset\notin\mathcal W$. Monotonicity and nonemptiness give $N\in\mathcal W$.

**Definition (Nakamura number).** The *collegium* of $G$ is $\bigcap_{S\in\mathcal W}S$, and $G$ is *collegial* when the collegium is nonempty. The Nakamura number of $G$ is

$$
\nu(G)=\begin{cases}\min\{\,|\mathcal V| : \mathcal V\subseteq\mathcal W,\ \bigcap_{S\in\mathcal V}S=\emptyset\,\} & \text{if } G \text{ is not collegial},\ +\infty & \text{if } G \text{ is collegial}.\end{cases}
$$

Since $\emptyset\notin\mathcal W$, every finite value satisfies $2\le\nu(G)\le |N|$; the value $\nu(G)=2$ holds exactly when two disjoint coalitions are winning. For the $k$-of-$n$ rule with $k<n$ one has $\nu=\lceil n/(n-k)\rceil$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Nakamura (1979), The vetoers in a simple game with ordinal preferences, International Journal of Game Theory 8, 55-61](https://doi.org/10.1007/bf01763051)
