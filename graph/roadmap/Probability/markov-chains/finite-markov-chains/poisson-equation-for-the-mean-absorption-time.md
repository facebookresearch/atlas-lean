# Poisson equation for the mean absorption time

Let $P$ be a [stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md) on the finite state space $S=\{0,1,\dots,M\}$, and let $\mathbb P_x$ and
$\mathbb E_x$ denote the [law on path space](../construction-of-markov-chains/markov-chain-measure.md) and the expectation of its Markov chain started at $x$.
Let $A\subseteq S$ be a set of states, and suppose that the first entry time
$T=\inf\{n\ge 0:X_n\in A\}$ (with $\inf\emptyset=\infty$) is finite $\mathbb P_x$-almost surely for every state $x$.
Then $k(x)=\mathbb E_x T$ is finite for every $x$, and $k$ is the
unique real-valued function on $S$ satisfying

$$k(x)=1+\sum_{y\in S}P(x,y)k(y)\quad(x\notin A),\qquad
k(a)=0\quad(a\in A).$$

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Exercise 5.2.11(i)–(iii), p. 281](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=289), is the source of the statement: it asks for the equation for the finite mean first-entry time and for uniqueness with zero boundary data. Its hypotheses are that the complement of $A$ is finite and that the chain enters $A$ with positive probability from every state outside $A$; the statement above, under almost-sure entry from every state, is derived here.
