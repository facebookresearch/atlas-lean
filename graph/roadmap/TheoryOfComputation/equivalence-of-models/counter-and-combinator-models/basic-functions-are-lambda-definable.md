# The basic functions are λ-definable

Each of the basic functions of [primitive recursive functions](../primitive-recursive-functions.md) is [λ-definable](lambda-definable-partial-functions.md), with $\underline{n}$ the Church numeral of $n$:

- for $n \in \mathbb{N}$ and $1 \le i \le n$, the projection $\mathrm{proj}^n_i$ is represented by $\lambda x_1 \dots x_n.\, x_i$;
- for $n \in \mathbb{N}$, the constant function $\mathrm{zero}^n$ is represented by $\lambda x_1 \dots x_n.\, \underline{0}$;
- the successor $\mathrm{succ}$ is represented by $\mathrm{Succ} = \lambda x_1\, f\, x.\, f\, (x_1\, f\, x)$: for every $n \in \mathbb{N}$, $\mathrm{Succ}\, \underline{n} =_\beta \underline{n + 1}$.

## Depends on

- [Primitive recursive functions](../primitive-recursive-functions.md)
- [λ-definable partial functions](lambda-definable-partial-functions.md)

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slides 122–123.
