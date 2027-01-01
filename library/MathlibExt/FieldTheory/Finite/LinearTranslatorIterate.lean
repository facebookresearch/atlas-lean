/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring

/-!
# Iterates of a map moving along a linear translator

Let `K` be a field, `E` a field that is an algebra over `K`, `f : E → K`, `γ : E` and `b : K` with
`f (x + u • γ) - f x = u * b` for all `x : E` and `u : K`, that is, `γ` is a linear translator of
`f` with parameter `b` in Kyureghyan's sense (apart from `γ ≠ 0`, which is not needed here). The
`k`-th iterate of the map `x ↦ x + f x • γ` moves `x` by `(B_k * f x) • γ`, where `B_k` is the
geometric sum `1 + (1 + b) + ⋯ + (1 + b) ^ (k - 1)`, which is `k` when `b = 0` and
`((1 + b) ^ k - 1) / b` otherwise.

## Main results

* `MathlibExt.FieldTheory.linearTranslator_iterate_eq`: the formula for the iterates.

## References

* G. M. Kyureghyan, *Constructing permutations of finite fields via linear translators*,
  J. Combin. Theory Ser. A 118 (2011) 1052–1061 (not read; unverified); read in
  arXiv:0903.0743v2, whose numbering and pages are cited.
-/

public section

namespace MathlibExt.FieldTheory

open Finset

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- **Iterates of a map defined by a linear translator (Kyureghyan).** Let `K` be a field and `E`
a field that is an algebra over `K`, so that `u • x` is the product of `x : E` with the image of
`u : K` in `E`. Let `f : E → K`, `γ : E` and `b : K` satisfy `f (x + u • γ) - f x = u * b` for
all `x : E` and `u : K`, and let `T : E → E` be the map `T x = x + f x • γ`. Then for every
natural number `k` and every `x : E`, the `k`-fold composition of `T` satisfies
`T^[k] x = x + (B_k * f x) • γ`, where `B_k = ∑_{j < k} (1 + b) ^ j`; and `B_k` equals `k` (its
image in `K`) when `b = 0` and `((1 + b) ^ k - 1) / b` when `b ≠ 0`. Kyureghyan takes
`K = 𝔽_q`, the field with `q` elements for a prime power `q`, inside `E = 𝔽_{q^n}`, the field
with `q^n` elements for some `n ≥ 1`, and assumes `γ ≠ 0` and `k ≥ 1`; the formula holds
without these restrictions. The closed form for `b ≠ 0` is Mathlib's `geom_sum_eq` at `1 + b`.

Source: G. M. Kyureghyan, *Constructing permutations of finite fields via linear translators*,
J. Combin. Theory Ser. A 118 (2011) 1052–1061 (not read; unverified); read in
arXiv:0903.0743v2, §2, Lemma 4 and equation (6), p. 6. -/
theorem linearTranslator_iterate_eq (f : E → K) (γ : E) (b : K)
    (h : ∀ (x : E) (u : K), f (x + u • γ) - f x = u * b) (k : ℕ) (x : E) :
    (fun y => y + f y • γ)^[k] x = x + ((∑ j ∈ range k, (1 + b) ^ j) * f x) • γ ∧
      (b = 0 → ∑ j ∈ range k, (1 + b) ^ j = k) ∧
      (b ≠ 0 → ∑ j ∈ range k, (1 + b) ^ j = ((1 + b) ^ k - 1) / b) := by
  refine ⟨?_, fun hb => ?_, fun hb => ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hf : f (x + ((∑ j ∈ range k, (1 + b) ^ j) * f x) • γ) =
          f x + (∑ j ∈ range k, (1 + b) ^ j) * f x * b :=
        eq_add_of_sub_eq' (h x _)
      rw [hf, geom_sum_succ, add_assoc, ← add_smul]
      congr 2
      ring
  · simp [hb]
  · rw [geom_sum_eq (by simpa using hb), add_sub_cancel_left]

end MathlibExt.FieldTheory
