# Hilbert's eighth problem

Hilbert's eighth problem, "Problems of prime numbers", is a list of questions about the distribution of the primes. It asks for the following, in this order.

1. **The Riemann hypothesis.** To prove that the zeros of the zeta function $\zeta(s)$ all have real part $\tfrac12$, except the negative even integers. This is the [statement of the Riemann hypothesis](../../zeta-l-functions/riemann-zeta/riemann-hypothesis-statement.md); the page [Riemann hypothesis](../../zeta-l-functions/riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/riemann-hypothesis.md) treats it as a result.
2. **The error term in the prime number theorem.** With that proof in hand, to examine Riemann's formula for the number $\pi(x)$ of primes below $x$, and to decide whether $\pi(x) - \operatorname{li}(x)$ grows no faster than the power $x^{1/2}$, where $\operatorname{li}$ is the logarithmic integral. Von Koch showed in 1901 that the Riemann hypothesis implies $\pi(x) = \operatorname{li}(x) + O(\sqrt{x} \log x)$; the [prime number theorem](../prime-number-theorem/prime-number-theorem/prime-number-theorem.md), $\pi(x) \sim x / \log x$, gives the main term with no estimate of the error. Hilbert asks further whether the occasional condensation of the primes that is noticed in counting them is due to the terms of Riemann's formula that depend on the first complex zeros of $\zeta(s)$.
3. **Goldbach's problem.** Whether every even number is the sum of two primes: [Goldbach's conjecture](goldbach-conjecture.md).
4. **Twin primes.** Whether there are infinitely many pairs of primes with difference $2$: the [twin prime conjecture](twin-prime-conjecture.md).
5. **Linear equations in primes.** More generally, whether a linear equation $a x + b y + c = 0$ with given integer coefficients, prime to one another, always has solutions in prime numbers $x$ and $y$. Goldbach's problem is the case $x + y = n$ and the twin prime question concerns $x - y = 2$. As Hilbert words it the question needs conditions on the coefficients, since $x + y = n$ with $n$ odd has a solution in primes only when $n - 2$ is prime.
6. **Prime ideals.** To carry the results on the distribution of the rational primes over to the prime ideals of a number field $k$, through the study of the function $\zeta_k(s) = \sum_{\mathfrak{j}} n(\mathfrak{j})^{-s}$, the sum being over the nonzero ideals $\mathfrak{j}$ of the ring of integers of $k$ and $n(\mathfrak{j})$ the norm. This is the Dedekind zeta function of $k$.

The problem has no single statement, and this page states none: the statements are on the pages linked above. The reading of the third item as a statement about even numbers at least $4$ is the standard one; the English translation of the lecture says "every integer".

Items 3 and 4 are open. On item 4, the [smallest gap between consecutive primes that occurs infinitely often](../prime-gaps-short-intervals/prime-gaps/prime-gap-liminf-eq-two-iff.md) is $2$ exactly when the twin prime conjecture holds, and it is known to be finite, by Zhang's theorem; the bounds are in [bounded gaps between primes](../prime-gaps-short-intervals/bounded-gaps-between-primes/README.md). The [Hardy–Littlewood prime tuples conjecture](../prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-prime-tuple-conjecture.md) predicts how often each pattern of primes occurs and contains a quantitative form of item 4. On item 6, the [Chebotarev density theorem](../../algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md) describes how the prime ideals of a number field are distributed among the classes of Frobenius elements.

## Depends on

- [Statement of the Riemann hypothesis](../../zeta-l-functions/riemann-zeta/riemann-hypothesis-statement.md)
- [Riemann hypothesis](../../zeta-l-functions/riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/riemann-hypothesis.md)
- [Goldbach's conjecture](goldbach-conjecture.md)
- [Twin prime conjecture](twin-prime-conjecture.md)
- [The liminf of prime gaps is two exactly when there are infinitely many twin primes](../prime-gaps-short-intervals/prime-gaps/prime-gap-liminf-eq-two-iff.md)
- [Hardy–Littlewood prime-tuple conjecture](../prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-prime-tuple-conjecture.md)
- [Chebotarev density theorem](../../algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md)
- [Prime number theorem](../prime-number-theorem/prime-number-theorem/prime-number-theorem.md)

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 8, pp. 456–457. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- H. von Koch, *Sur la distribution des nombres premiers*, Acta Math. 24 (1901), 159–182.
- G. H. Hardy and J. E. Littlewood, *Some problems of 'Partitio numerorum'; III: On the expression of a number as a sum of primes*, Acta Math. 44 (1923), 1–70.
- Y. Zhang, *Bounded gaps between primes*, Ann. of Math. 179 (2014), 1121–1174.
- N. Tschebotareff, *Die Bestimmung der Dichtigkeit einer Menge von Primzahlen, welche zu einer gegebenen Substitutionsklasse gehören*, Math. Ann. 95 (1926), 191–228, for the density theorem.
- H. L. Montgomery, *Problems concerning prime numbers (Hilbert's problem 8)*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 307–310.
