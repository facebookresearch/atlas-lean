# Counting base-2 Fermat pseudoprimes

For real $x\ge 1$, let $P_2(x)$ count the composite positive integers $n\le x$ with
$2^{n-1}\equiv 1\pmod n$. For each integer $k\ge 2$ there is a real
$X_k>1$ such that for every real $x\ge X_k$,

$$
P_2(x)\le \frac{3x}{(\log x)^k},
$$

where $\log$ denotes the natural logarithm.

## Depends on

- [Composite numbers](../../../primes-primality/composite-numbers/is-composite.md)
- [Counting function of a set](../../../../Combinatorics/additive-combinatorics/additive-bases/exact-additive-complements/counting-function.md) at $\lfloor x\rfloor$
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Order of a residue](../../../congruences/congruences-modular-arithmetic/primitive-roots-and-orders/mul-ord-mod-eq-order-of-nat-cast.md)
- [Smooth-number counting function](../../../distribution-of-primes/multiplicative-number-theory/smooth-number-counting-function.md)
- [Sum of a convergent real geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

For $y=(\log x)^{3k+2}$ and all sufficiently large $x$, the missing estimates are:

- The bound $\Psi(x,y)\le x/(\log x)^k$ for the count of $y$-smooth positive integers up to $x$.
- The bound $2x/(\log x)^k$ for the count of base-2 Fermat pseudoprimes up to $x$ with a prime factor greater than $y$.

## Sources

- Mathlib, [`Nat.FermatPsp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/FermatPsp.lean#L54-L67), for the pseudoprime convention at base $2$ only. The counting bound is derived here.
