# Upper bound for linear prime pairs

Fix positive integers $a,b$ with $\gcd(a,b)=1$ and $2\mid ab$. For real $x\ge 2$ put

$$
\pi_{a,b}(x)=\#\{p\le x : p\text{ and } ap+b\text{ are prime}\}.
$$

There is a constant $C_{a,b}>0$, independent of $x$, such that for every real $x\ge 2$,

$$
\pi_{a,b}(x)\le C_{a,b}\frac{x}{(\log x)^2},
$$

where $\log$ is the natural logarithm.

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Simultaneous integer congruences for coprime moduli](../../../congruences/covering-systems/minimum-modulus-of-covering-systems/exists-lift-mod-eq.md)
- [The solution class modulo the product](../../../congruences/congruences-modular-arithmetic/counting-solutions-of-congruences/simultaneous-congruence-modulo-pairwise-coprime/the-solution-class-modulo-the-product.md)
- [A difference of ceilings counts integer solutions](../../../congruences/congruences-modular-arithmetic/counting-solutions-of-congruences/counting-a-residue-class-in-a-half-open-interval/a-difference-of-ceilings-counts-integer-solution.md)
- [Selberg level sum](../../../distribution-of-primes/sieve-methods/selberg-sieve/level-sum.md): at level $R=\lfloor x^{1/24}\rfloor$ it is at least a constant times $(\log x)^2$ for large $x$.
- [Selberg's upper bound with the optimal level weights](../../../distribution-of-primes/sieve-methods/selberg-sieve/sifted-sum-le-total-mass-div-level-sum-a.md): sift the values $n(an+b)$ with $1\le n\le x$ by the primes $p\le R$; the density at $p$ is $1/p$ if $p\mid ab$ and $2/p$ otherwise.
- [Error bound for the Selberg level weights](../../../distribution-of-primes/sieve-methods/selberg-sieve/level-weights-err-sum-le.md): the error is at most $R^{12}\le\sqrt x$.
- [Harmonic numbers at the floor track the logarithm](../../../special-numbers/harmonic-numbers/harmonic-numbers-and-the-euler-mascheroni-consta/is-big-o-harmonic-floor-sub-log-sub-eule.md)

## Sources

- Samuel S. Wagstaff, Jr., [*Sum of Reciprocals of Germain Primes*](https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.pdf), Journal of Integer Sequences 24 (2021), Article 21.9.5, §2, pp. 2–3, for the definition of $\pi_{a,b}$ and the counting estimate quoted in the proof of Theorem 1, first displayed estimate.
- Wagstaff attributes the estimate to H. Halberstam and H.-E. Richert, *Sieve Methods*, Academic Press (1974), Theorem 3.12 (not read; unverified).
- The [Selberg level sum](../../../distribution-of-primes/sieve-methods/selberg-sieve/level-sum.md) fixes the convention for the sieve level.
