# Decomposable functions and collapsing distributions

A function of $n$ input pairs is decomposable if it is computed from the values of one primitive function on the coordinates, and an input distribution is collapsing if on its support every coordinate alone decides the value.

Let $\mathcal X$ and $\mathcal Y$ be finite sets, $L \subseteq \mathcal X \times \mathcal Y$ and $n \ge 1$; an input $(\mathbf x, \mathbf y) \in L^n$ has coordinates $(x_j, y_j) \in L$.

- A function $f : L^n \to \{0, 1\}$ is *decomposable with primitive $h$* if $f(\mathbf x, \mathbf y) = g(h(x_1, y_1), \dots, h(x_n, y_n))$ for some $h : L \to \{0, 1\}$ and $g : \{0, 1\}^n \to \{0, 1\}$.
- For $\mathbf w \in L^n$, $j \in [n]$ and $u \in L$, $\mathrm{embed}(\mathbf w, j, u)$ is $\mathbf w$ with its $j$-th component replaced by $u$; this is applied to $\mathbf x$ and $\mathbf y$ separately.
- An input $(\mathbf x, \mathbf y) \in L^n$ is *collapsing* for such an $f$ if $f(\mathrm{embed}(\mathbf x, j, u), \mathrm{embed}(\mathbf y, j, v)) = h(u, v)$ for every $j \in [n]$ and every $(u, v) \in L$, and a distribution on $L^n$ is *collapsing* for $f$ if every input in its support is.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 5, Definitions 5.2, 5.3 and 5.4.
