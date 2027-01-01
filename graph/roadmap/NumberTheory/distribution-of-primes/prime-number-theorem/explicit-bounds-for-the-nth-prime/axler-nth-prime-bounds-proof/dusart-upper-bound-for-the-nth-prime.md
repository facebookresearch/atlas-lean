# Dusart's upper bound for the $n$th prime with constant $2$

Write $p_n$ for the $n$th prime in increasing order, starting with $p_1=2$, and use natural logarithms. For every integer $n\ge 688383$,

$$
p_n\le n\left(\log n+\log\log n-1+\frac{\log\log n-2}{\log n}\right).
$$

## Depends on

- [The $m$-th prime, counted from one](../../../prime-gaps-short-intervals/bonse-s-inequality/prime-nth.md), for $p_n$.
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for $\log$.

## Proof depends on

- [Zhang–Xiong upper bounds for the $n$th prime](../nth-prime-lt-mul-log-sub-corollary-two.md), with $k=2$, for $n\ge3278841$
- [Dusart's bound with constant $2$ from a bound in the logarithm](dusart-bound-from-a-bound-in-the-logarithm.md)
- [Finite range of Dusart's upper bound for the $n$th prime](dusart-upper-bound-finite-range.md)

## Expansion

The steps of a proof have pages, listed above. It uses an explicit bound for the $n$th prime in terms of its logarithm, which rests on later estimates for $\vartheta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ than those of Dusart. It remains to formalize the computation for the finite range, and to compare the proof with the one of Dusart's Proposition 5.15.

## Sources

- C. Axler, [*New Estimates for the $n$th Prime Number*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.pdf#page=3), Journal of Integer Sequences 22 (2019), Article 19.4.2, p. 3, (1.10) and the range just below it, lines 147–152 of [the journal's LaTeX source](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex). Axler attributes the estimate to Dusart.
- P. Dusart, [*Explicit estimates of some functions over primes*](https://doi.org/10.1007/s11139-016-9839-4), The Ramanujan Journal 45 (2018), Proposition 5.15 (not read; unverified), cited through Axler.
