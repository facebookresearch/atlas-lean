# Partial recursive functions are λ-definable

Every [partial recursive function](../partial-recursive-functions.md) $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$, $n \in \mathbb{N}$, is [λ-definable](lambda-definable-partial-functions.md): some closed λ-term $F$ satisfies $F\, \underline{x_1} \cdots \underline{x_n} =_\beta \underline{f(x_1, \dots, x_n)}$ whenever $f(x_1, \dots, x_n)$ is defined, and $F\, \underline{x_1} \cdots \underline{x_n}$ has no β-normal form whenever it is undefined, where $\underline{k}$ is the Church numeral of $k$.

## Depends on

- [Partial recursive functions](../partial-recursive-functions.md)
- [λ-definable partial functions](lambda-definable-partial-functions.md)

## Proof depends on

- [Fixed point theorem for the λ-calculus](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/fixed-point-theorem-for-the-lambda-calculus.md)
- [Solvable terms are those with a head normal form](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/solvability-and-bohm-s-theorem/solvable-terms-are-those-with-a-head-normal-form.md)
- [A standard form for partial recursive functions](standard-form-of-partial-recursive-functions.md)
- [Primitive recursive functions are λ-definable](primitive-recursive-is-lambda-definable.md)

## Expansion

This node is still to be broken down. A good expansion states and links the steps of Krivine's results that carry a function in the [standard form](standard-form-of-partial-recursive-functions.md) $f = g \circ (\mu^n h)$, with $g$ and $h$ [primitive recursive and so λ-definable](primitive-recursive-is-lambda-definable.md), to a representation of $f$. Krivine calls a term that represents a partial function with an unsolvable term at each undefined value a *strong* representation of it (p. 32):

- for total functions, representation and strong representation coincide (p. 32), so $g$ and $h$ are strongly represented;
- closure of strong representability under minimization of partial functions (Lemmas 2.12–2.14 and Proposition 2.15, with Curry's fixed point combinator, Proposition 2.9), which gives a strong representation of $\mu^n h$;
- closure of strong representability under composition of partial functions (Lemmas 2.5–2.7 and Proposition 2.8), which gives one of $g \circ (\mu^n h)$;
- that a term that is not solvable has no head normal form (Theorem 2.3) and so no β-normal form, so that a strong representation is a representation.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 140 (every partial recursive function is λ-definable, with a reference to J. R. Hindley and J. P. Seldin, *Lambda-Calculus and Combinators: An Introduction*, Cambridge University Press, 2008, Chapter 4).
- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 2, Theorem 2.4, with the notions of representation and strong representation on p. 32, and its proof on pp. 32–37 (Lemmas 2.5–2.7, Proposition 2.8, Proposition 2.9, Lemmas 2.12–2.14 and Proposition 2.15).
