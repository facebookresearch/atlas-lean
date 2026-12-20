# A single dyadic sampler works for every bounded test with a rounded sample budget

There is an absolute $C>0$. Let a supplied simple regular graph on $m$-bit vertices have
degree $2^b$, decidable adjacency, and centered contraction bound $\lambda\le\varepsilon/2$.
Use a bijective $b$-bit numbering of each neighborhood, $0\lt \varepsilon$ and $0\lt \delta\le1$.
For $n=\max(1,\lceil 4\ln(2/\delta)/(C\varepsilon^2)\rceil)$ samples, exactly $m+(n-1)b$
seed bits give a uniform start and $n-1$ independent uniform labels; the difference $n-1$ is
nonnegative. For every real $[0,1]$-valued test the fraction of seeds having absolute error
at least $\varepsilon$ is at most $\delta$, as is the one-sided upper-tail fraction. The
sampling map does not depend on the test. The sample count is less than the unrounded
quantity plus one. This assumes the indicated graph at the requested accuracy.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorems 4.22–4.23, pp. 98–101: regular digraph walks give an asymptotic sampler by powering to small contraction. Here the existing simple-graph Chernoff bound supplies the absolute coefficient; the finite bit sampler and ceiling are proved for a supplied sufficiently mixing graph, without assuming that graph powers remain simple.
