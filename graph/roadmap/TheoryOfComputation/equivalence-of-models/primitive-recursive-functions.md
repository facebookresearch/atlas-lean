# Primitive recursive functions

For $n \in \mathbb{N}$, a partial function $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ of $n$ arguments may be undefined at some arguments. For two possibly undefined expressions, $e \equiv e'$ (*Kleene equivalence*) means that either both are undefined or both are defined and equal.

- The *basic functions* are the projections $\mathrm{proj}^n_i : \mathbb{N}^n \to \mathbb{N}$, $\mathrm{proj}^n_i(x_1, \dots, x_n) = x_i$ for $1 \le i \le n$; the constant functions $\mathrm{zero}^n : \mathbb{N}^n \to \mathbb{N}$, $\mathrm{zero}^n(x_1, \dots, x_n) = 0$, for $n \in \mathbb{N}$ ($n = 0$ included); and the successor $\mathrm{succ} : \mathbb{N} \to \mathbb{N}$, $\mathrm{succ}(x) = x + 1$.
- The *composition* of $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ with $g_1, \dots, g_n : \mathbb{N}^m \rightharpoonup \mathbb{N}$ is the partial function $f \circ [g_1, \dots, g_n] : \mathbb{N}^m \rightharpoonup \mathbb{N}$ with $f \circ [g_1, \dots, g_n](\vec x) \equiv f(g_1(\vec x), \dots, g_n(\vec x))$ for all $\vec x \in \mathbb{N}^m$. So $f \circ [g_1, \dots, g_n](\vec x) = z$ exactly when there are $y_1, \dots, y_n$ with $g_i(\vec x) = y_i$ for $i = 1, \dots, n$ and $f(y_1, \dots, y_n) = z$. For $n = 1$ it is written $f \circ g_1$.
- Given $f : \mathbb{N}^n \rightharpoonup \mathbb{N}$ and $g : \mathbb{N}^{n+2} \rightharpoonup \mathbb{N}$, there is a unique $h : \mathbb{N}^{n+1} \rightharpoonup \mathbb{N}$ with $h(\vec x, 0) \equiv f(\vec x)$ and $h(\vec x, x + 1) \equiv g(\vec x, x, h(\vec x, x))$ for all $\vec x \in \mathbb{N}^n$ and $x \in \mathbb{N}$. It is written $\rho^n(f, g)$, the partial function defined by *primitive recursion* from $f$ and $g$.

The set $\mathrm{PRIM}$ of *primitive recursive functions* is the smallest set of partial functions that contains the basic functions and is closed under composition and primitive recursion. Every member of $\mathrm{PRIM}$ is a total function.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. M. Pitts, *Computation Theory*, lecture notes, University of Cambridge, 2019–20, <https://www.cl.cam.ac.uk/teaching/1920/CompTheory/comt-notes.pdf>: slide 80 (the basic functions), slide 82 (composition and Kleene equivalence), slides 87–88 (primitive recursion), slide 90 (the function $\mathrm{zero}^0$ of no arguments) and slide 92 (the definition of $\mathrm{PRIM}$, and the totality of its members).
