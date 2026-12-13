# Power-law degree tail of preferential attachment

In the Bollobás–Riordan–Spencer–Tusnády preferential attachment process $G_m^{(t)}$ with fixed integer $m \ge 1$, the fraction of vertices of degree $k \ge m$ converges in probability as $t \to \infty$ to $p_k = \frac{2m(m+1)}{k(k+1)(k+2)}$, which has asymptotic tail $2m(m + 1) k^{-3}$.

## Statement

Fix an integer $m \ge 1$, and for each $t \ge 1$ and $k \ge m$ let $N_k(t)$ denote the number of vertices of total degree $k$ in $G_m^{(t)}$. Define

$$
p_k = \frac{2m(m + 1)}{k(k + 1)(k + 2)} \qquad (k \in \mathbb{Z},\; k \ge m).
$$

Then, for every fixed $\varepsilon > 0$,

$$
\mathbb{P}\left(\forall k \in [m, m + t^{1/15}],\; (1 - \varepsilon) p_k \le \frac{N_k(t)}{t} \le (1 + \varepsilon) p_k\right) \to 1 \qquad (t \to \infty).
$$

Moreover, for every fixed integer $k \ge m$, $N_k(t) / t \xrightarrow{\mathbb{P}} p_k$ as $t \to \infty$, and $k^3 p_k \to 2m(m+1)$ as $k \to \infty$.

## Expansion

Statement prerequisites:

- [Barabási–Albert preferential attachment model](barabasi-albert-preferential-attachment-model.md)

Proof prerequisites:

- [Barabási–Albert preferential attachment model](barabasi-albert-preferential-attachment-model.md)

## Sources

- B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, ["The degree sequence of a scale-free random graph process"](https://doi.org/10.1002/rsa.1009), *Random Structures & Algorithms* 18 (2001), no. 3, 279–290, Theorem 1.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 8.
