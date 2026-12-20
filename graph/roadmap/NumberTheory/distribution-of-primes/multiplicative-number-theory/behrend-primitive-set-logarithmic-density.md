# Behrend's logarithmic-density bound for primitive sets

For every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$, the partial reciprocal sum satisfies $\sum_{a \in A,\, a \le x} \frac{1}{a} \ll \frac{\log x}{\sqrt{\log\log x}}$ uniformly for $x \ge 3$, so every primitive set has logarithmic density zero.

There exists an absolute constant $c > 0$ such that for every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$ and every real number $x \ge 3$,

$$
\sum_{\substack{a \in A \\ a \le x}} \frac{1}{a} \le c\, \frac{\log x}{\sqrt{\log\log x}}.
$$

Consequently, every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$ has logarithmic density zero ($\lim_{x \to \infty} \frac{1}{\log x} \sum_{a \in A,\, a \le x} \frac{1}{a} = 0$) and lower asymptotic density zero, even though Besicovitch (1934) showed its upper asymptotic density can be arbitrarily close to $\tfrac{1}{2}$. The rate $O(\log x / \sqrt{\log\log x})$ is sharp up to the constant $c$, as witnessed by the primitive set $\{n \le x : \Omega(n) = \lfloor \log\log x \rfloor\}$.

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)

## Proof depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Explicit bounds for the Mertens product $\prod_{p \le x} (1 - 1/p)$](../prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md)

## Expansion

Break the proof into: (1) decomposing positive integers $n \le x$ into disjoint chains of the form $m \cdot p_1 p_2 \cdots p_r$ or grouping elements of $A \cap [2, x]$ by the number of prime factors $\Omega(n)$ (with multiplicity); (2) showing via Sperner's theorem on the divisibility lattice (or Behrend's original averaging over prime-factorization chains) that the maximum reciprocal weight of an antichain on $k$ prime factors is concentrated near $\Omega(n) = \lfloor \log\log x \rfloor$; and (3) bounding the local concentration probability $\frac{1}{\log x} \sum_{n \le x,\, \Omega(n) = k} \frac{1}{n} \ll (\log\log x)^{-1/2}$ uniformly in $k$ via the Sathe–Selberg / Stirling estimate for $\frac{(\log\log x)^k}{k!}$.

## Sources

- F. Behrend, *On sequences of numbers not divisible one by another*, [J. London Math. Soc. (1) 10 (1935), 42–44](https://doi.org/10.1112/jlms/s1-10.1.42).
- H. Halberstam and K. F. Roth, [*Sequences*](https://doi.org/10.1007/978-1-4613-8227-0), 2nd ed., Springer (1983), Chapter V, Theorem 1, pp. 241–244.
