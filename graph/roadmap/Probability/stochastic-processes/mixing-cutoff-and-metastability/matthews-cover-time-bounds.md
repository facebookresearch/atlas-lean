# Matthews' bounds on cover times

The expected cover time of a finite Markov chain is at most the maximal hitting time times a harmonic number, with a matching lower bound over subsets.

**Theorem (Matthews).** Let $(X_t)_{t\ge0}$ be an irreducible Markov chain on a finite set $S$ with $|S|=n\ge2$, let $\tau_y=\inf\{t\ge0:X_t=y\}$ and let $t_{\mathrm{cov}}=\max_{y\in S}\tau_y$ be the cover time. Put $t_{\mathrm{hit}}=\max_{x,y\in S}\mathbb E_x[\tau_y]$ and, for $A\subseteq S$ with $|A|\ge2$, $t_{\min}^A=\min_{x,y\in A,\,x\ne y}\mathbb E_x[\tau_y]$. With $H_k=\sum_{j=1}^{k}1/j$, for every $x\in S$,

$$\mathbb E_x[t_{\mathrm{cov}}]\le t_{\mathrm{hit}}\,H_{n-1},\qquad \mathbb E_x[t_{\mathrm{cov}}]\ge t_{\min}^A\,H_{|A|-1}\quad\text{for every }A\subseteq S\text{ with }|A|\ge2 .$$

## Expansion

Order the states uniformly at random, independently of the chain, and consider the times at which each state in this random order becomes the last visited among those already listed. Show that the k-th state is the last of the first k to be visited with probability 1/k. Bound the extra time needed after each such event by the maximal hitting time using the strong Markov property, which gives the harmonic sum. The lower bound follows the same scheme restricted to A with minimal hitting times.

## Depends on

- [Cover probability of simple random walk](../../random-walks/recurrence-and-walks-on-graphs-and-groups/cover-times-of-random-walks-on-graphs/cover-prob.md)

## Proof depends on

- [Cover probability of simple random walk](../../random-walks/recurrence-and-walks-on-graphs-and-groups/cover-times-of-random-walks-on-graphs/cover-prob.md)
- [Strong Markov property for a.s.-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)

## Sources

- P. Matthews, Covering problems for Markov chains, Annals of Probability 16 (1988), 1215-1228, <https://doi.org/10.1214/aop/1176991686>.
- D. A. Levin and Y. Peres, Markov Chains and Mixing Times, 2nd ed., American Mathematical Society (2017), Chapter 11, Theorem 11.2, <https://doi.org/10.1090/mbk/107>.
