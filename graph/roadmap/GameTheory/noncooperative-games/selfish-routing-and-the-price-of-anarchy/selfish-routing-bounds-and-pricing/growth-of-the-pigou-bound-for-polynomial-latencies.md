# Growth of the Pigou bound for polynomial latencies

For each nonnegative integer $d$, consider the class of latency functions $c(x)=\sum_{i=0}^d a_i x^i$ on $[0,\infty)$ with nonnegative real coefficients. Let $\alpha_d$ be its [Pigou bound](pigou-bound-of-a-class-of-latency-functions.md) viewed as a real number, with $\infty$ mapped to $0$. As $d\to\infty$,

$$
\alpha_d = \Theta(d / \ln d).
$$

That is, there are real constants $A,B>0$ such that $A\,d/\ln d\le\alpha_d\le B\,d/\ln d$ for all sufficiently large integers $d$.

## Sources

- Tim Roughgarden, "The Price of Anarchy is Independent of the Network Topology", Journal of Computer and System Sciences, 2003.
