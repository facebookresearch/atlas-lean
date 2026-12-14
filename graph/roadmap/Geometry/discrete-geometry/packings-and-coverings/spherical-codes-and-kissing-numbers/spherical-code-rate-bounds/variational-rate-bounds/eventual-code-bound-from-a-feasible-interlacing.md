# Eventual spherical code bound from a feasible interlacing, as a statement

This is the statement that the following holds. Fix $0<s<1$. For every level $r$, real exponent $B$, and interlacing arrays $(a,b)$ at level $r$ with $s<2\Gamma(a,b)$ and $\Phi(a,b)<B$, every spherical code $C$ with cutoff $s$ in every sufficiently large dimension $n$ satisfies $|C|<2^{Bn}$. The dimension cutoff may depend on the arrays and $B$, not on the code. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Theorem 1.2 (p. 31; version of 6 August 2026), in the form $A(n,s)\le2^{(\Phi_r(a,b)+o(1))n}$; the strict form stated here is the first conjunct of `main_general` in OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), where it carries a complete Lean proof. The preprint has no published version listed.

## Depends on

- [Admissible spherical codes](../is-spherical-code.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Expansion

Break the proof down: state the representation graphs of the source's §4 and the two-point certificates built on them, then its spectral calculation (Lemma 7.2) and its dimension estimate (Lemma A.1), before the passage from them to the bound.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Theorem 1.2, p. 31.
- OpenAI, [`main_general`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean), in `openai/ten-proofs` at revision `94bc0feb`, lines 114327 to 114334 of that file: a complete Lean proof of

  ```
  theorem main_general {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
      (∀ {r : ℕ} {R : ℝ} (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
        Interlacing a b → s < 2 * Gamma a b → Phi a b < R →
          ∀ᶠ n : ℕ in atTop, ∀ C : SpherePacking.SphericalCode n s,
            (C.points.card : ℝ) < (2 : ℝ) ^ (R * (n : ℝ))) ∧
        sphericalCodeRate s ≤ closedHierarchyVariationalRate s
  ```

  whose first conjunct is the statement above. That revision's `formalization.yaml` records `sorry_count: 0` and only the axioms `propext`, `Classical.choice` and `Quot.sound` for the whole development, and the Comparator check configured in [`ComparatorChallenges/B_SphericalCodes.json`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.json), which names `main_general` with those permitted axioms, is documented in that revision's `ComparatorChallenges/README.md`.
- OpenAI, [the challenge statement of `main_general`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean), in the same revision, lines 266 to 273: the same statement as a challenge, whose proof there is `sorry`.
