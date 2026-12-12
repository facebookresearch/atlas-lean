# λ-definable functions are exactly the partial recursive functions

For every $n \in \mathbb{N}$, a partial function $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ is [partial recursive](../partial-recursive-functions.md) if and only if it is [λ-definable](lambda-definable-partial-functions.md): some closed λ-term $F$ satisfies, for all $(x_1, \dots, x_n) \in \mathbb{N}^n$, $F\, \underline{x_1} \cdots \underline{x_n} =_\beta \underline{f(x_1, \dots, x_n)}$ when $f(x_1, \dots, x_n)$ is defined and has no β-normal form when it is undefined, where $\underline{k}$ is the Church numeral of $k$.

## Depends on

- [Partial recursive functions](../partial-recursive-functions.md)
- [λ-definable partial functions](lambda-definable-partial-functions.md)

## Proof depends on

- [Partial recursive functions are λ-definable](partial-recursive-is-lambda-definable.md)
- [λ-definable partial functions are partial recursive](lambda-definable-is-partial-recursive.md)

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 120 (the theorem that a partial function is computable if and only if it is λ-definable, with register-machine computable, Turing computable and partial recursive identified, and its two parts) and slides 140–141.
- J.-L. Krivine, *Lambda-Calculus, Types and Models*, translated from the French by R. Cori, revised online edition, 2011, <https://www.irif.fr/~krivine/articles/Lambda.pdf>: Chapter 2, Theorem 2.16 (the Church–Kleene theorem), whose proof gives the direction from partial recursive to representable (Theorem 2.4) and no formal proof of the converse.
