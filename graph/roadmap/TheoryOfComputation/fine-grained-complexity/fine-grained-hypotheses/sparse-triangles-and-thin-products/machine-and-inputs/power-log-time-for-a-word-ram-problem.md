# Power and logarithm time bounds for a one-size word-RAM problem

Fix a size-indexed problem $Q$, a real exponent $a$, and a natural exponent $e$. For a fixed $\kappa\in\mathbb N$, the power-log bound means that there exist a program $P$, a natural slope $b$, and a real constant $C$ such that every size $n\in\mathbb N$, every instance with all input-list magnitudes at most $n^\kappa$ (excluding the separate header $n$), and every width admissible for $b$ at size $n$ have a correct run with some natural budget $t$ satisfying

$$
t\le C\bigl(n^a(\log n)^e+1\bigr).
$$

The notation $O(n^a(\log n)^e)$ for polynomially bounded inputs requires this for **every** $\kappa$, with $a,e$ fixed before $\kappa$. The logarithm is natural. At zero the real logarithm is zero; $0^0=1$ and $0^a=0$ for nonzero real $a$. In particular $(\log n)^0=1$ even at $n=0,1$.

## Depends on

- [Correctness of one run on a size-indexed problem](correct-one-size-word-ram-run.md)
- [Admissible word widths](admissible-word-width.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`SolvesWithin, SolvedInTimeAt, SolvedInTime`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3315-L3344).
- Mathlib, [logarithm at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L102-L104) and [real powers of zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L128-L133).
