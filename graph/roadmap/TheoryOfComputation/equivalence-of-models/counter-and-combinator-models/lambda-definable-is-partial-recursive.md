# λ-definable partial functions are partial recursive

Every [λ-definable](lambda-definable-partial-functions.md) partial function $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$, $n \in \mathbb{N}$, is [partial recursive](../partial-recursive-functions.md).

## Depends on

- [λ-definable partial functions](lambda-definable-partial-functions.md)
- [Partial recursive functions](../partial-recursive-functions.md)

## Proof depends on

- [Leftmost normalization for relational normal forms](../../../ComputerScience/programming-language-semantics/normal-forms-of-the-untyped-lambda-calculus/leftmost-of-normal.md)
- [Named, de Bruijn and locally nameless lambda terms](../../../ComputerScience/type-systems-and-lambda-calculi/normalization-by-evaluation-and-binders/syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)
- [Consequences of the Church–Rosser theorem](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/consequences-of-the-church-rosser-theorem.md)

## Expansion

This node is still to be broken down. A good expansion states and links:

- a coding of λ-terms as numbers for which constructing and deconstructing terms are register-machine computable functions of the codes (Pitts, slide 141);
- a register-machine interpreter for normal-order β-reduction (slide 141), which on $F\, \underline{x_1} \cdots \underline{x_n}$ reaches the β-normal form exactly when there is one, and then reads off the number it denotes;
- that every register-machine computable partial function of $n$ arguments is partial recursive (slides 99–100); for one argument and unlimited register machines, the graph states it as [a URM-computable partial function is partial recursive](../unlimited-register-machines/partrec-of-computable.md), with Mathlib's `Partrec`;
- the bridge between Mathlib's `Partrec`, which that page uses, and the $n$-argument class $\mathrm{PR}$ used here.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 120 (the two parts of the theorem, and register-machine computable, Turing computable and partial recursive identified) and slide 141 (λ-definable functions are register-machine computable, by coding λ-terms as numbers and interpreting normal-order β-reduction).
