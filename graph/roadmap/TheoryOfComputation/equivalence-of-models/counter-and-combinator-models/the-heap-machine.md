# The heap machine

The *heap machine* evaluates a compiled term with a task stack $T$ and a value stack $V$ of
[closures, over a heap](closures-heaps-and-the-unfolding-of-a-closure.md) $H$ that holds the
environments. Its states are triples $(T, V, H)$, and it steps by

$$(\mathsf{var}\ n :: P, a) :: T,\ V,\ H \ \succ\ (P, a) :: T,\ g :: V,\ H \qquad
\text{if}\ H[a, n] = g,$$

$$(\mathsf{lam} :: P, a) :: T,\ V,\ H \ \succ\ (P', a) :: T,\ (Q, a) :: V,\ H \qquad
\text{if}\ \varphi P = (Q, P'),$$

$$(\mathsf{app} :: P, a) :: T,\ g :: (Q, b) :: V,\ H \ \succ\ (Q, b') :: (P, a) :: T,\ V,\ H'
\qquad \text{if}\ \mathrm{put}\ H\ (g, b) = (H', b'),$$

$$([], a) :: T,\ V,\ H \ \succ\ T,\ V,\ H.$$

The variable rule loads the value bound to an index; the abstraction rule copies the body to
the value stack as a closure over the current environment; the application rule extends the
environment of the called closure with the argument and makes it the new task; the last rule
drops a finished task. Closures replace the substitution of the other machine, so environments
are shared instead of copied. The initial state of a closed term $s$ is $\sigma_s := ([(\gamma
s, 0)], [], [])$.

The size of a closure is $\lVert (P, a) \rVert = \lVert P \rVert + a$, the size of a heap entry
is $\lVert (g, a) \rVert = \lVert g \rVert + a$, and the size of a state is the sum of the sizes
of the elements of $T$, $V$ and $H$.

## Depends on

- [Closures, heaps and the unfolding of a closure](closures-heaps-and-the-unfolding-of-a-closure.md)
- [Programs: the compiled form of weak call-by-value terms](programs-the-compiled-form-of-weak-call-by-value-terms.md)

## Proof depends on

Definitions only; no proof prerequisites.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 3.2 with Figure 2 (the heap machine, its reduction rules and the size of a
  state). In arXiv:1902.07515v1 this is Section 3.2 with Figure 2.
