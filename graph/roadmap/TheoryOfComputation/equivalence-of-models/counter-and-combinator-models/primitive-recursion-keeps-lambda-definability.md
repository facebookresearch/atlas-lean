# Primitive recursion of total λ-definable functions

Let $n \in \mathbb{N}$. Let $f : \mathbb{N}^n \to \mathbb{N}$ and $g : \mathbb{N}^{n+2} \to \mathbb{N}$ be total functions that closed terms $F$ and $G$ [represent](lambda-definable-partial-functions.md), and let $h = \rho^n(f, g) : \mathbb{N}^{n+1} \to \mathbb{N}$ be the function defined from them by [primitive recursion](../primitive-recursive-functions.md), so that $h(\vec a, 0) = f(\vec a)$ and $h(\vec a, a + 1) = g(\vec a, a, h(\vec a, a))$ for all $\vec a \in \mathbb{N}^n$ and $a \in \mathbb{N}$. Write $\vec x$ for $x_1 \dots x_n$. Then $h$ is represented by

$$Y\, \bigl(\lambda z\, \vec x\, x.\ \mathrm{If}\, (\mathrm{Eq}_0\, x)\, (F\, \vec x)\, (G\, \vec x\, (\mathrm{Pred}\, x)\, (z\, \vec x\, (\mathrm{Pred}\, x)))\bigr),$$

where $Y = \lambda f.\, (\lambda x.\, f\, (x\, x))\, (\lambda x.\, f\, (x\, x))$ is [Curry's fixed point combinator](../../../ComputerScience/programming-language-semantics/models-of-the-untyped-lambda-calculus/y.md), $\mathrm{If}$ is the term of [conditional on Church booleans](conditional-on-church-booleans.md), $\mathrm{Eq}_0$ that of [test for zero on Church numerals](test-for-zero-on-church-numerals.md), and $\mathrm{Pred}$ that of [predecessor on Church numerals](predecessor-on-church-numerals.md).

## Depends on

- [λ-definable partial functions](lambda-definable-partial-functions.md)
- [Primitive recursive functions](../primitive-recursive-functions.md)
- [The paradoxical combinator $Y$](../../../ComputerScience/programming-language-semantics/models-of-the-untyped-lambda-calculus/y.md)
- [Conditional on Church booleans](conditional-on-church-booleans.md)
- [Test for zero on Church numerals](test-for-zero-on-church-numerals.md)
- [Predecessor on Church numerals](predecessor-on-church-numerals.md)

## Proof depends on

- [Fixed point theorem for the λ-calculus](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/fixed-point-theorem-for-the-lambda-calculus.md)
- [Conditional on Church booleans](conditional-on-church-booleans.md)
- [Test for zero on Church numerals](test-for-zero-on-church-numerals.md)
- [Predecessor on Church numerals](predecessor-on-church-numerals.md)

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slides 126–129 (primitive recursion as a fixed point equation, and the strategy), slide 135 (Curry's $Y$ and $Y\, M =_\beta M\, (Y\, M)$) and slide 136 (the representing term).
