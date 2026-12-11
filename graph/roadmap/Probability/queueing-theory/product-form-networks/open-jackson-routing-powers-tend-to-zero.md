# Powers of the internal routing matrix of an open Jackson network tend to zero

For an open Jackson network with internal routing matrix $P$, every entry of $P^n$ tends to $0$:

$$
\lim_{n\to\infty}(P^n)_{ij}=0\qquad(1\le i,j\le N).
$$

Here $(P^n)_{ij}$ is the probability that a customer who has just entered station $i$ is at station $j$ after completing $n$ services. Consider the routing chain of one customer on $\{0,1,\ldots,N\}$: from station $i$ it moves to station $j$ with probability $p_{ij}$ and to the exterior $0$ with probability $p_{i0}$, and it stays at $0$ once there. Because every station has a positive-probability path to the exterior, this chain is absorbing, with transient states $1,\ldots,N$ and transient-to-transient block $P$. The statement says that from every station the chain is absorbed at $0$ with probability one.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md): the model, its internal routing matrix and the route from every station to the exterior.

## Proof depends on

- [Absorption is certain when every state reaches the absorbing set](../../markov-chains/absorption-probabilities-of-finite-markov-chains/sum-lim-under-pow-apply-eq-one.md): applied to the routing chain with the exterior made absorbing.

## Sources

- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, AMS (1997), [authors' free Dartmouth PDF, May 17, 2003 version](https://chance.dartmouth.edu/teaching_aids/books_articles/probabilityccc_book/book-5-17-03.pdf), §11.2: Definitions 11.1–11.2, p. 416, for absorbing chains and transient states; the canonical form, p. 417, whose transient block of $P^n$ is $Q^n$; and Theorem 11.3, p. 417: in an absorbing chain the process is absorbed with probability one, that is $Q^n\to0$.
- R. Durrett, *Essentials of Stochastic Processes*, 2nd ed., Springer (2012), [author's almost final version of December 2011](https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf), §4.6, Example 4.28, p. 147: assumption (A) that a customer entering at any station can leave the system, and $p^n(i,j)$ as the probability that a customer entering at $i$ is at $j$ after completing $n$ services.
