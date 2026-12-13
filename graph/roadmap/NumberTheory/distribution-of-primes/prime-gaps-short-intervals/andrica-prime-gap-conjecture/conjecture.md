# Conjecture

Every consecutive pair of primes satisfies Andrica’s strict square-root bound.

**Open conjecture.** Write the prime numbers in increasing order as $p_1=2$, $p_2=3$, $p_3=5$, and so on. Andrica asks whether, for every integer $n\ge 1$,

$$
\sqrt{p_{n+1}}-\sqrt{p_n}<1.
$$

The square roots are real. The question is about every pair of consecutive primes, not just infinitely many pairs.

## Related results

[Bertrand's postulate for consecutive primes](../bonse-s-inequality/bonse-nth-succ-lt.md) gives the proved bound $p_{n+1}<2p_n$. It bounds the ratio of consecutive primes, whereas Andrica asks for a bound on the difference of their square roots.

A useful next step is to describe the finite range checked using maximal prime gaps in §6 of Visser's paper, with its endpoint. A finite check does not establish the inequality for every $n$.

## Depends on

- [Consecutive primes](../prime-gaps/are-consecutive-primes.md): $p_n$ and $p_{n+1}$ have no prime strictly between them.

## Proof depends on

None: the inequality is posed as a conjecture, not asserted as a theorem.

## Sources

- Dorin Andrica, “Note on a conjecture in prime number theory,” *Studia Universitatis Babeș–Bolyai Mathematica* 31, no. 4 (1986), 44–48. Original conjecture.
- Marek Wolf, [*A Note on the Andrica Conjecture*](https://arxiv.org/abs/1010.3945v1), §1, equation (1): the strict inequality for successive primes.
- Matt Visser, [“Variants on Andrica’s Conjecture with and without the Riemann Hypothesis”](https://doi.org/10.3390/math6120289), *Mathematics* 6 (2018), 289, §6: numerical verification over a finite range.
