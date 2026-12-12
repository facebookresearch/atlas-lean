# Minimization of a total λ-definable function

Let $n \in \mathbb{N}$ and let $f : \mathbb{N}^{n+1} \to \mathbb{N}$ be a total function such that for every $\vec a \in \mathbb{N}^n$ there is $a \in \mathbb{N}$ with $f(\vec a, a) = 0$, so that its [minimization](../partial-recursive-functions.md) $\mu^n f : \mathbb{N}^n \to \mathbb{N}$ is total. Write $\vec x$ for $x_1 \dots x_n$ and $\underline{0}$ for the Church numeral of $0$. If a closed term $F$ [represents](lambda-definable-partial-functions.md) $f$, then $\mu^n f$ is represented by

$$\lambda \vec x.\ Y\, \bigl(\lambda z\, \vec x\, x.\ \mathrm{If}\, (\mathrm{Eq}_0\, (F\, \vec x\, x))\, x\, (z\, \vec x\, (\mathrm{Succ}\, x))\bigr)\, \vec x\, \underline{0},$$

where $Y = \lambda f.\, (\lambda x.\, f\, (x\, x))\, (\lambda x.\, f\, (x\, x))$ is [Curry's fixed point combinator](../../../ComputerScience/programming-language-semantics/models-of-the-untyped-lambda-calculus/y.md), $\mathrm{If}$ is the term of [conditional on Church booleans](conditional-on-church-booleans.md), $\mathrm{Eq}_0$ that of [test for zero on Church numerals](test-for-zero-on-church-numerals.md), and $\mathrm{Succ} = \lambda x_1\, f\, x.\, f\, (x_1\, f\, x)$ the term of [the basic functions are λ-definable](basic-functions-are-lambda-definable.md).

## Depends on

- [Partial recursive functions](../partial-recursive-functions.md)
- [λ-definable partial functions](lambda-definable-partial-functions.md)
- [The paradoxical combinator $Y$](../../../ComputerScience/programming-language-semantics/models-of-the-untyped-lambda-calculus/y.md)
- [Conditional on Church booleans](conditional-on-church-booleans.md)
- [Test for zero on Church numerals](test-for-zero-on-church-numerals.md)
- [The basic functions are λ-definable](basic-functions-are-lambda-definable.md)

## Proof depends on

- [Fixed point theorem for the λ-calculus](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/fixed-point-theorem-for-the-lambda-calculus.md)
- [Conditional on Church booleans](conditional-on-church-booleans.md)
- [Test for zero on Church numerals](test-for-zero-on-church-numerals.md)
- [The basic functions are λ-definable](basic-functions-are-lambda-definable.md)

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 138 (minimization as a fixed point equation) and slide 139 (the representing term).
