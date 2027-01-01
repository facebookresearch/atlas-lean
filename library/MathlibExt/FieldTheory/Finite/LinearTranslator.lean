/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs

/-!
# Linear translators

For a field `K`, a field `E` that is an algebra over `K`, and a function `f : E → K`, a nonzero
element `γ` of `E` is a linear translator of `f` with parameter `b : K` when moving the input of
`f` by `u • γ` changes the value of `f` by `u * b`, for every scalar `u : K`. Kyureghyan uses
linear translators of functions from `𝔽_{q^n}` to its subfield `𝔽_q` to construct permutations
of finite fields.

## Main definitions

* `MathlibExt.FieldTheory.IsLinearTranslator`: `γ` is a linear translator of `f` with parameter
  `b`.

## References

* G. M. Kyureghyan, *Constructing permutations of finite fields via linear translators*,
  J. Combin. Theory Ser. A 118 (2011) 1052–1061 (not read; unverified); read in
  arXiv:0903.0743v2, whose numbering and pages are cited.
-/

public section

namespace MathlibExt.FieldTheory

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- **Linear translator (Kyureghyan).** Let `K` be a field and `E` a field that is an algebra
over `K`, so that `u • x` is the product of `x : E` with the image of `u : K` in `E`. For a
function `f : E → K` and a scalar `b : K`, an element `γ : E` is a linear translator of `f` with
parameter `b` when `γ ≠ 0` and `f (x + u • γ) - f x = u * b` for all `x : E` and `u : K`.
Kyureghyan takes `K = 𝔽_q`, the field with `q` elements for a prime power `q`, and
`E = 𝔽_{q^n}`, the field with `q^n` elements for some `n ≥ 1`, which contains `𝔽_q` as a
subfield; the definition here allows any field `E` that is an algebra over a field `K`.

Source: G. M. Kyureghyan, *Constructing permutations of finite fields via linear translators*,
J. Combin. Theory Ser. A 118 (2011) 1052–1061 (not read; unverified); read in
arXiv:0903.0743v2, §2, equation (2), pp. 2–3. -/
def IsLinearTranslator (f : E → K) (b : K) (γ : E) : Prop :=
  γ ≠ 0 ∧ ∀ (x : E) (u : K), f (x + u • γ) - f x = u * b

/-- **Unfolding `IsLinearTranslator`.** Let `K` be a field and `E` a field that is an algebra
over `K`. For a function `f : E → K`, a scalar `b : K` and an element `γ : E`, `γ` is a linear
translator of `f` with parameter `b` exactly when `γ ≠ 0` and `f (x + u • γ) - f x = u * b` for
all `x : E` and `u : K`, where `u • γ` is the product of `γ` with the image of `u` in `E`.

Source: derived here. -/
theorem isLinearTranslator_iff (f : E → K) (b : K) (γ : E) :
    IsLinearTranslator f b γ ↔ γ ≠ 0 ∧ ∀ (x : E) (u : K), f (x + u • γ) - f x = u * b :=
  Iff.rfl

end MathlibExt.FieldTheory
