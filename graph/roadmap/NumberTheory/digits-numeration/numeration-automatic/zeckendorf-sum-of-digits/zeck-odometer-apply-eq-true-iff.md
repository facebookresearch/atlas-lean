# The one-step Zeckendorf odometer digit rule

Let $T$ be the Zeckendorf odometer. For a
binary sequence $x$ and $k \in \mathbb{N}$, $(T x)_k = 1$ if and only if either $k$ is the least
index $i \ge 2$ with $x_i = x_{i+1} = 0$, or $x_k = 1$ and there is such an index $i < k$.
