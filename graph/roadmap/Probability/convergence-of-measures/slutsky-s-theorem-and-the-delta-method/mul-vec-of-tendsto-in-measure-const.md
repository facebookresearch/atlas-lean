# Slutsky's theorem for a random matrix times a random vector

Let $k,m$ be nonnegative
integers. For each $n \in \mathbb N$, let $A_n$ be a real $k \times m$ random matrix and $Y_n$
a random vector in $\mathbb R^m$ on the same probability space $(\Omega_n,P_n)$. Let $B$ be a
fixed real $k \times m$ matrix and $Z$ a random vector in $\mathbb R^m$ on any probability
space. All entries and coordinates are measurable up to null sets. No independence is assumed.

Suppose $Y_n$ converges in distribution to $Z$ and $A_n$ converges in probability to $B$:
for every $\varepsilon > 0$,

$$P_n\{\|A_n-B\|_{\max} \ge \varepsilon\} \longrightarrow 0,$$

where the norm is the largest absolute entry, or zero for an empty matrix. Then $A_nY_n$
converges in distribution to $BZ$ as $n \to \infty$. An empty sum is zero, and for $k=0$
the output space has just one vector.

## Sources

- A. W. van der Vaart, *Asymptotic Statistics* (1998), Chapter 2 (Slutsky's lemma) (not read; unverified).
