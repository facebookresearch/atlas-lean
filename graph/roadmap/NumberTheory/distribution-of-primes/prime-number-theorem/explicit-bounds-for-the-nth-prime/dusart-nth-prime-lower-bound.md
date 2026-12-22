# Dusart's lower bound for the $n$th prime with constant $2.1$

Number the primes in increasing order starting at $p_1=2$ and let $\log$ denote the natural logarithm. For every integer $n\ge 3$,

$$
p_n\ge n\left(\log n+\log\log n-1+\frac{\log\log n-2.1}{\log n}\right).
$$

## Depends on

- [The $m$-th prime, counted from one](../../prime-gaps-short-intervals/bonse-s-inequality/prime-nth.md), for $p_n$
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for $\log$

## Proof depends on

The proof inputs are to be identified under Expansion.

## Expansion

Identify the precise estimates for Chebyshev's function $\vartheta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ used for the lower bound. Separate the comparison at the $n$th prime from the estimates it needs, tracking the constant $2.1$ and accounting for the full range starting at $n=3$.

## Sources

- C. Axler, [*New Estimates for the $n$th Prime Number*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.pdf#page=3), Journal of Integer Sequences 22 (2019), Article 19.4.2, p. 3, (1.11) and the range immediately below it, lines 148–156 of [the journal's LaTeX source](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex). Axler attributes the bound to Dusart.
- P. Dusart, [*Explicit estimates of some functions over primes*](https://doi.org/10.1007/s11139-016-9839-4), The Ramanujan Journal 45 (2018), Proposition 5.16 (not read; unverified), cited through Axler.
