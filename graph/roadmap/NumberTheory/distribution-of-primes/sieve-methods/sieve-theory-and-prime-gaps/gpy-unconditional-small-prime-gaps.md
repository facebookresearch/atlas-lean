# Goldston–Pintz–Yıldırım unconditional theorem on small gaps between primes

Consecutive primes exhibit arbitrarily small gaps relative to the average spacing $\log p_n$: unconditionally, $\liminf_{n \to \infty} (p_{n+1} - p_n)/\log p_n = 0$.

Let $p_1 = 2 < p_2 = 3 < p_3 = 5 < \cdots$ be the sequence of prime numbers in increasing order. Then unconditionally,

$$
\liminf_{n \to \infty} \frac{p_{n+1} - p_n}{\log p_n} = 0.
$$

That is, for every $\eta > 0$ there exist infinitely many indices $n \ge 1$ such that $p_{n+1} - p_n < \eta \log p_n$. This was the breakthrough unconditional theorem of Goldston, Pintz, and Yıldırım (2009, Theorem 2), obtained from every level of distribution $\theta < \tfrac{1}{2}$ supplied by the Bombieri–Vinogradov theorem together with one-dimensional GPY sieve weights averaged over admissible $k$-tuples of diameter $H \asymp \eta \log N$ (later strengthened to bounded prime gaps by [Zhang's 2014 bound](../../prime-gaps-short-intervals/bounded-gaps-between-primes/zhang2014-upper-bound.md) and the [Maynard–Tao theorem](../../prime-gaps-short-intervals/bounded-gaps-between-primes/frequently-nth-prime-add-sub-le-of-exist.md)).

## Depends on

- [Prime gap](../../prime-gaps-short-intervals/prime-gaps/prime-gap.md)

## Proof depends on


- [Prime gap](../../prime-gaps-short-intervals/prime-gaps/prime-gap.md)
- [Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights](gpy-one-dimensional-sieve-weights.md)
- [Admissible finite sets of integers](../../prime-patterns/hardy-littlewood-prime-tuples-conjecture/is-admissible-finset.md)
- [Bombieri–Vinogradov theorem](../../primes-in-progressions/bombieri-vinogradov-theorem/bombieri-vinogradov.md)
- [GPY detection principle over dyadic ranges](../gpy-maynard-sieve/infinite-lt-prime-shift-count-of-eventua.md)
- [Dyadic second moment of the GPY sieve weight](gpy-dyadic-normalization.md)

## Expansion

1. Use the [dyadic second moment](gpy-dyadic-normalization.md) to normalize the squared GPY weights. Its additive error is uniform over the shift sets in the averaging range, and for a fixed admissible set it gives the relative asymptotic of Proposition 1.
2. Establish both dyadic prime-weighted estimates of Proposition 2, with $\theta(m)=\log m$ for prime $m$ and $0$ otherwise. Use Bombieri–Vinogradov for the moduli through $R^2\le N^{1/2-\varepsilon}$, taking $R=N^{1/4-\varepsilon/2}$. For shifts inside $\mathcal H$, summing the main terms and normalizing by the second moment times $\log N$ gives the factor $\frac{2k}{k+2\ell+1}\frac{2\ell+1}{\ell+1}\frac{\log R}{\log N}$. For shifts $1\le h_0\le H$ outside $\mathcal H$, evaluate the main term with $\mathfrak S(\mathcal H\cup\{h_0\})$ and the same logarithmic degree as the second moment. These outside shifts give an additional positive contribution after averaging.
3. With $H=\lfloor\eta\log N\rfloor$, use Gallagher’s singular-series average for both $k$ and $k+1$ shifts. For each fixed size $j$, the sum over ordered distinct $j$-tuples is asymptotic to $H^j$ by (3.7), while the sum over unordered $j$-element sets is asymptotic to $H^j/j!$ by (10.5). In the outside-shift sum, count each $(k+1)$-element set once for each of its $k+1$ choices of distinguished shift $h_0$.
4. For each fixed $\eta>0$, make the averaged sum in (3.5) positive using (3.8)–(3.10): take $\varepsilon$ sufficiently small, then fix a sufficiently large $k$ with $\ell=\lfloor\sqrt{k}/2\rfloor$ before sending $N$ to infinity. The inside-shift factor together with the averaged outside contribution $H/\log N$ must exceed $1$. Apply prime detection on the dyadic range to obtain at least two primes in $(n,n+H]$ for arbitrarily large $n$, and pass to consecutive primes to obtain the gap bound.

## Sources

- D. A. Goldston, J. Pintz, and C. Y. Yıldırım, *Primes in tuples I*, [Ann. of Math. (2) 170 (2009), no. 2, 819–862](https://doi.org/10.4007/annals.2009.170.819), Theorem 2, p. 821.
