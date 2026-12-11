# Ethier–Kurtz half-line oscillation modulus

Let $(E,r)$ be a metric space, $x\in D_E[0,\infty)$, and $S,\delta>0$. The half-line oscillation modulus is

$$
w'_{\rm EK}(x,\delta,S)=\inf_{(t_i)}\max_{1\le i\le n}\sup_{s,t\in[t_{i-1},t_i)} r(x(s),x(t)),
$$

where the infimum runs over finite partitions with $n\ge1$, $0=t_0<t_1<\cdots<t_n<\infty$, $t_{n-1}<S\le t_n$, and $t_i-t_{i-1}>\delta$ for every $i$. The last endpoint may be later than $S$ and the last interval is half-open. This is not the endpoint-aware modulus with last interval closed at a fixed terminal time.

## Depends on

- [Skorokhod J1 metric on the half-line](local-j1-metric.md)

## Proof depends on

None.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986; 2005 reprint), Chapter 3, §6, equation (6.2), p. 122 ([page image](https://www.cmat.edu.uy/~mordecki/digital-library/Ethier-Kurtz-Markov-Processes-Characterization-and-Convergence%282005%29.pdf#page=132)).
