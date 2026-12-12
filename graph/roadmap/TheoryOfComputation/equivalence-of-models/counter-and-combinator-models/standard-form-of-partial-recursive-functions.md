# A standard form for partial recursive functions

For every $n \in \mathbb{N}$ and every [partial recursive function](../partial-recursive-functions.md) $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ there are [primitive recursive functions](../primitive-recursive-functions.md) $g : \mathbb{N} \to \mathbb{N}$ and $h : \mathbb{N}^{n+1} \to \mathbb{N}$ with $f = g \circ (\mu^n h)$, the composition of $g$ with the minimization of $h$.

## Depends on

- [Partial recursive functions](../partial-recursive-functions.md)
- [Primitive recursive functions](../primitive-recursive-functions.md)

## Proof depends on

None.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that every partial recursive function is register-machine computable (Pitts, slide 98);
- the coding of register-machine configurations as numbers, the primitive recursive functions $\mathrm{lab}$, $\mathrm{val}_0$ and $\mathrm{next}_M$ on codes, the code $\mathrm{config}_M(\vec x, t)$ of the configuration after $t$ steps, and the halting time $\mathrm{halt}_M$ as a minimization (slides 99–100, which omit the proof that $\mathrm{next}_M$ is primitive recursive);
- the coding that puts the result in the form $g \circ (\mu^n h)$ with $g$ of one argument.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 140 (the standard form, stated as a fact that follows from the proof that computable partial functions are partial recursive) and slides 98–100 (that proof, sketched).
