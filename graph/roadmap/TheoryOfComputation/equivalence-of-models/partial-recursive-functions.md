# Partial recursive functions

Use the basic functions, composition $f \circ [g_1, \dots, g_n]$, primitive recursion $\rho^n(f, g)$ and Kleene equivalence $\equiv$ of [primitive recursive functions](primitive-recursive-functions.md).

Given a partial function $f : \mathbb{N}^{n+1} \rightharpoonup \mathbb{N}$, its *minimization* $\mu^n f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ sends $\vec x \in \mathbb{N}^n$ to the least $x \in \mathbb{N}$ such that $f(\vec x, x) = 0$ and, for each $i = 0, \dots, x - 1$, $f(\vec x, i)$ is defined and $f(\vec x, i) > 0$; $\mu^n f(\vec x)$ is undefined if there is no such $x$.

The set $\mathrm{PR}$ of *partial recursive functions* is the smallest set of partial functions that contains the basic functions and is closed under composition, primitive recursion and minimization. The members of $\mathrm{PR}$ that are total are the *recursive functions*.

## Depends on

- [Primitive recursive functions](primitive-recursive-functions.md)

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 95 (minimization), slide 97 (the definition of $\mathrm{PR}$) and slide 101 (recursive functions).
