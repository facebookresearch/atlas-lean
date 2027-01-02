# Behrend's logarithmic-density bound for primitive sets

For every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$, the partial reciprocal sum satisfies $\sum_{a \in A,\, a \le x} \frac{1}{a} \ll \frac{\log x}{\sqrt{\log\log x}}$ uniformly for $x \ge 3$, so every primitive set has logarithmic density zero.

There exists an absolute constant $c > 0$ such that for every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$ and every real number $x \ge 3$,

$$
\sum_{\substack{a \in A \\ a \le x}} \frac{1}{a} \le c\, \frac{\log x}{\sqrt{\log\log x}}.
$$

Consequently, every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$ has logarithmic density zero ($\lim_{x \to \infty} \frac{1}{\log x} \sum_{a \in A,\, a \le x} \frac{1}{a} = 0$) and lower asymptotic density zero, even though Besicovitch (1934) showed its upper asymptotic density can be arbitrarily close to $\tfrac{1}{2}$.

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Logarithmic density](../../additive-number-theory/natural-and-logarithmic-density/has-log-density.md)
- [Lower density](../../additive-number-theory/natural-and-logarithmic-density/lower-density.md)
- [Upper density](../../additive-number-theory/natural-and-logarithmic-density/upper-density.md)

## Proof depends on

- [Primitive-set reciprocal sums on multiplicative intervals](primitive-set-reciprocal-sums-on-multiplicative-intervals.md): take $Q=N$ for the sum over $(1,N]$.

## Expansion

Pass from integer to real cutoffs, and compare lower asymptotic density with logarithmic density by partial summation. For the separate upper-density assertion, give Besicovitch's construction using a union of intervals and extract its elements minimal under divisibility.

## Related results

- [Sharpness of Behrend's bound on a prime-factor layer](sharpness-of-behrends-bound-on-a-prime-factor-layer.md)
- [Explicit Mertens third theorem](../prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md): an alternative product estimate for large prime cutoffs.

## Sources

- R. Ahlswede, L. H. Khachatrian and A. Sárközy, *On the density of primitive sets*, J. Number Theory 109 (2004), 319–361, author copy, [(1.2), p. 2](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/178.pdf#page=2), and [Theorem 3, (2.9), p. 6](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/178.pdf#page=6).
- R. Ahlswede and L. H. Khachatrian, *Classical Results on Primitive and Recent Results on Cross-Primitive Sequences*, in *The Mathematics of Paul Erdős I*, Springer (1997), 104–116, author copy, [Theorems II–III, p. 4](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/116.pdf#page=4), and [(1.8) and Theorems VI–VII, p. 5](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/116.pdf#page=5).
- F. Behrend, *On sequences of numbers not divisible one by another*, [J. London Math. Soc. (1) 10 (1935), 42–44](https://doi.org/10.1112/jlms/s1-10.1.42) (not read; unverified).
- H. Halberstam and K. F. Roth, [*Sequences*](https://doi.org/10.1007/978-1-4613-8227-0), 2nd ed., Springer (1983), Chapter V, Theorem 1, pp. 241–244 (not read; unverified).
