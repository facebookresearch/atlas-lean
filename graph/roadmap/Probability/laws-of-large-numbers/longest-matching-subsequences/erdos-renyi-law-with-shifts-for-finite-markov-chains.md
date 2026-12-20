# Erdős–Rényi law with shifts for finite Markov chains

Let $(X_i)_{i\ge1}$ and $(Y_i)_{i\ge1}$ be independent irreducible aperiodic Markov chains on the same finite alphabet, with common transition matrix $P$ and the same initial distribution. Write $M_n$ for the longest exact contiguous match between their length-$n$ prefixes, allowing independent shifts in the two words. Let $p$ be the Perron root of the entrywise square $Q=(P_{ij}^2)$, and assume $0<p<1$. Then for every $\varepsilon>0$, almost surely,

$$-4-\varepsilon < \frac{M_n-2\log_{1/p}n}{\log_{1/p}\log_{1/p}n} < 1+\varepsilon$$

for all sufficiently large $n$. In particular $M_n/\log_{1/p}n\to2$ almost surely.

## Depends on

- [Longest Match](longest-match-shifts/longest-match.md)
- [Finite-state Markov chain with a given transition matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducible stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Collision probabilities for two copies of a finite Markov chain](markov-word-collision-probability.md)

## Proof depends on

- [Strong Markov property for a.s.-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Functions of disjoint blocks of independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [First moment method](../../../Combinatorics/probabilistic-combinatorics/first-and-second-moment-methods/measure-real-one-le-le-integral.md)
- [Second moment method](../../../Combinatorics/probabilistic-combinatorics/first-and-second-moment-methods/measure-real-eq-zero-le-variance-div-sq.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Proof

Put $\ell(n)=\log_{1/p}n$ and $m=\lfloor 2\ell(n)+b\log_{1/p}\ell(n)\rfloor$ for a fixed real $b$. For the upper bound, sum the uniform bound $Cp^m$ over the at most $n^2$ pairs of window starts. This gives a bound of order $\ell(n)^{-b}$; along $n_k=\lfloor(1/p)^k\rfloor$ it is summable for $b>1$.

For the lower bound, fix a letter $a$. For each state $i$, irreducibility gives an integer $t_i\ge1$ with $(P^{t_i})_{ia}>0$, including when $i=a$. Thus from every state there is probability at least $\eta=\min_i(P^{t_i})_{ia}>0$ of hitting $a$ within the next $L=\max_i t_i$ steps. By conditioning at successive deterministic multiples of $L$, the chance of no hit in $kL$ steps is at most $(1-\eta)^k$. This gives almost-sure finiteness and finite mean for the positive-time hit, by summing the tail probabilities of its integer length.

After the first visit to $a$, the strong Markov property makes the excursions i.i.d. in each chain. Each excursion includes its starting $a$ but excludes the next return. If their mean length is $\mu$, the i.i.d. strong law applied to the lengths implies that the time of the $r$-th completed excursion divided by $r$ tends almost surely to $\mu$. The finite initial delay contributes zero to this limit. Choose any fixed $\alpha\in(0,1/\mu)$; eventually almost surely both prefixes contain at least $\lfloor\alpha n\rfloor$ completed excursions. In each infinite sequence group consecutive excursions in blocks of $m$ and take the first $m$ letters of each block, which has length at least $m$. Before imposing the prefix cutoff these words are independent within each of the two families and each has the length-$m$ law started at $a$: the initial $m$ letters do not extend beyond the first $m$ excursions. Use the deterministic number $u=\lfloor\alpha n/m\rfloor$ of blocks in each family, then intersect with the eventual prefix-cutoff event.

Let $q(w)$ be the distribution of one such word, and let $Z$ count equal pairs from the two lists of $u$ words. Write $s_2=\sum_w q(w)^2$ and $s_3=\sum_w q(w)^3$. By the collision estimate, $s_2\asymp p^m$, so $\mathbb E Z=u^2s_2\asymp \ell(n)^{-2-b}$. Distinct indicators with neither word shared are independent. The diagonal contribution to the variance is at most $\mathbb E Z$, and the pairs sharing just one word contribute at most $2u^3s_3\le 2(\mathbb E Z)^{3/2}$, since $s_3\le s_2^{3/2}$. The second-moment bound gives $\mathbb P(Z=0)=O(\ell(n)^{1+b/2})$ for $b<-4$, which is summable along the same $n_k$. Borel–Cantelli and the eventual prefix-cutoff event give the lower bound. Monotonicity of $M_n$ fills the gaps between consecutive $n_k$: the corresponding values of $\ell(n)$ differ by at most a bounded amount, negligible on the $\log_{1/p}\ell(n)$ scale. Choosing the two $b$ values strictly inside the indicated $\varepsilon$ margins gives the stated open interval.

## Sources

- R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Adv. Math. **55** (1985), 13–23, p. 14 (shared law), and Theorem 3, pp. 18–20 (regeneration at a fixed letter, the second moment, and almost-sure interpolation). <https://doi.org/10.1016/0001-8708(85)90003-9> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-058.pdf)).
