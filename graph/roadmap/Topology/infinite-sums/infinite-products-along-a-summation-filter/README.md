# Infinite products along a summation filter

Let $I$ be a set, $M$ a commutative monoid with a topology, and $L$ a filter on finite subsets of $I$. A family $f:I\to M$ has product $a\in M$ along $L$ if the map sending $s$ to $\prod_{i\in s} f(i)$ tends to $a$ along $L$. Without a specified filter one uses the filter of eventual containment of each finite subset.

## Idea

To test a neighbourhood of the proposed unconditional product, first choose a finite core. Every finite product containing that core must land in the neighbourhood, whatever other indices were included. A different filter changes which finite sets eventually have to pass the test; for a sequence it can select just the initial intervals.

## Statements

- [Convergence of finite partial products (`HasProd`)](convergence-of-finite-partial-products.md)

## In Mathlib

- [With continuous multiplication, multiplying two convergent families termwise multiplies their limits along the same filter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L314 "HasProd.mul")
