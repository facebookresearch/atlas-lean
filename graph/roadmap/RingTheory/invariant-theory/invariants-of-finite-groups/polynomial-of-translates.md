# The polynomial of the translates of a ring element

Let $G$ be a finite group acting on a commutative ring $A$ with identity by ring automorphisms. For $a\in A$ define the polynomial of its translates by

$$
P_a(T)=\prod_{g\in G}\bigl(T-g(a)\bigr)\quad\text{in }A[T].
$$

There is one factor for each group element: equal translates are not identified.

## Remarks

Mathlib uses the [characteristic polynomial of the action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Basic.lean#L103 "MulSemiringAction.charpoly") for this product.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (10.22), p. 63, solution pp. 193–194 (the polynomial formed from the conjugates).
- The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.1, <https://stacks.math.columbia.edu/tag/0BRF>, proof (the product for an element lifting an invariant).
