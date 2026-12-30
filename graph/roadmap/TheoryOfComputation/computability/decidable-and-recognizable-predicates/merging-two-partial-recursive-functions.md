# Merging two partial recursive functions on the natural numbers

Let $f,g:\mathbb N\rightharpoonup\mathbb N$ be partial recursive functions.
There is a partial recursive function $h:\mathbb N\rightharpoonup\mathbb N$
with the following properties:

- At each input $a$ where $h$ returns a value $x$, at least one of $f$ and $g$ returns $x$ at $a$.
- The domain of $h$ is the union of the domains of $f$ and $g$.

The functions $f$ and $g$ need not agree where both are defined. If they
return different values at the same input, either value is allowed there.

## Sources

- Mathlib, [`Nat.Partrec.merge'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/RE.lean#L23-L29), for [partial recursive functions on the natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Partrec.lean#L157).
