# Sharpness of Behrend's bound on a prime-factor layer

Let $\Omega(n)$ count prime factors of a positive integer $n$ with multiplicity, with $\Omega(1)=0$.

For real $x\ge 3$ put $Q=N=\lfloor x\rfloor$. For each positive integer $t$, the layer

$$
A_t(N)=\{n\in\mathbb N:1<n\le N,\ \Omega(n)=t\}
$$

is primitive. There are absolute constants $b,L>0$ such that for all sufficiently large $x$ some positive integer $t$ satisfies both

$$
|t-\log\log Q|<L\sqrt{\log\log Q}
\qquad\text{and}\qquad
\sum_{n\in A_t(N)}\frac1n > b\,\frac{\log Q}{\sqrt{\log\log Q}}.
$$

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)

## Proof depends on

- [Converting a weighted sum to an integral of partial sums](../../arithmetic-functions/abel-summation-with-a-differentiable-weight/converting-a-weighted-sum-to-an-integral-of-part.md): partial summation for the reciprocal weights on integers greater than one.

## Expansion

Show that a proper multiple has strictly more prime factors counted with multiplicity. Establish the concentration estimate of Lemma 6 and the reciprocal-mass estimate (5.22) for the window (5.23). Bound the number of layers in that window and select one of maximal reciprocal mass.

## Remarks

The source's claims beyond the statement above.

Ahlswede, Khachatrian and Sárközy, in the [closing remark of §5, p. 22 of the author copy](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/178.pdf#page=22), suggest that $t=\lfloor\log\log Q\rfloor$ itself gives the lower bound for large $Q$. They do not prove that specific choice there.

## Related results

- [Behrend's logarithmic-density bound for primitive sets](behrend-reciprocal-sum-bound-and-density-consequences.md): the matching upper bound.

## Sources

- R. Ahlswede, L. H. Khachatrian and A. Sárközy, *On the density of primitive sets*, J. Number Theory 109 (2004), 319–361, author copy, [§1, p. 2](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/178.pdf#page=2), for $\Omega$, and [§5, Lemma 6, (5.21)–(5.23) and the following pigeonhole argument, pp. 21–22](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/178.pdf#page=21), for the layer construction and lower bound with $Q=N$.
