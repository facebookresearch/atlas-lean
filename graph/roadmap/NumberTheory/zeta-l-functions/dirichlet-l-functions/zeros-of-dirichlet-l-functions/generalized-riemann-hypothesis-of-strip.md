# The Generalized Riemann Hypothesis from its critical-strip form

If, for every modulus `N`
with `NeZero N`, every primitive Dirichlet character `χ` modulo `N` and every `s : ℂ` with
`0 < s.re`, `s.re < 1` and `DirichletCharacter.LFunction χ s = 0`, one has `s.re = 1 / 2`, then
`generalized_riemann_hypothesis` holds.

The hypothesis `H` has exactly the type of the theorem `LFunction_eq_zero_re_of_isPrimitive`
that A. Sutherland's record "Verification files for the Lean proof of the Riemann Hypothesis" (page
last updated 27 November 2026, "What was verified", item 5) gives "exactly as they appear in the
challenge file, which imports only Mathlib":

```
theorem LFunction_eq_zero_re_of_isPrimitive :
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

The record's build used Lean v4.33.1 and Mathlib v4.33.1; here the same source text is
elaborated against the Lean and Mathlib that this library pins. The proof applies `H` to the
zeros that `MetaMathlibExt.re_pos_and_re_lt_one_of_LFunction_eq_zero` places in the strip
`0 < s.re < 1`: every zero of the `L`-function of a primitive Dirichlet character that is not the
cast of an integer in `trivialZeros χ`.

## Sources

- A. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis, https://math.mit.edu/~drew/grh/, page last updated 2026-11-27 17:27 UTC, read on 7 December 2026.
