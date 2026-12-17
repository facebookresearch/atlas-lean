# Composition of total λ-definable functions

Let $m, n \in \mathbb{N}$. Let $f : \mathbb{N}^n \to \mathbb{N}$ be a total function that a closed term $F$ [represents](lambda-definable-partial-functions.md), and let $g_1, \dots, g_n : \mathbb{N}^m \to \mathbb{N}$ be total functions that closed terms $G_1, \dots, G_n$ represent. Then the [composition](../primitive-recursive-functions.md) $f \circ [g_1, \dots, g_n] : \mathbb{N}^m \to \mathbb{N}$ is represented by

$$\lambda x_1 \dots x_m.\ F\, (G_1\, x_1 \cdots x_m) \cdots (G_n\, x_1 \cdots x_m).$$

## Depends on

- [λ-definable partial functions](lambda-definable-partial-functions.md)
- [Primitive recursive functions](../primitive-recursive-functions.md)

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 124.
