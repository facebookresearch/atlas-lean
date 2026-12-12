# Half-line oscillation modulus for Euclidean-valued paths

Let $d\ge1$ be an integer, let $x\in D([0,\infty),\mathbb R^d)$ be càdlàg, and let $S,\delta>0$. With $|\cdot|$ the maximum norm on $\mathbb R^d$, define

$$
w'(x,\delta,S)=\inf_{(t_i)}\max_{1\le i\le n}\sup_{s,t\in[t_{i-1},t_i)} |x(s)-x(t)|,
$$

where the infimum runs over finite partitions with $n\ge1$, $0=t_0<t_1<\cdots<t_n<\infty$, $t_{n-1}<S\le t_n$, and $t_i-t_{i-1}>\delta$ for every $i$. The last endpoint may be later than $S$ and the last interval is half-open. In the [endpoint-aware variant](../endpoint-aware-modulus-w-t-of-finite-valued-cadl.md) the last interval instead closes at a prescribed terminal time.

## Depends on

- [Local Skorokhod J1 topology on the half-line](local-j1-metric.md)

## Proof depends on

None.

## Sources

- R. J. Williams, [*Summary of results on path spaces and convergence in distribution for stochastic processes*](https://mathweb.ucsd.edu/~williams/courses/m28917/pathspaceconv.pdf), October 2, 2017, §A, (1), p. 3, and §C.2, Definition C.1, p. 6.
