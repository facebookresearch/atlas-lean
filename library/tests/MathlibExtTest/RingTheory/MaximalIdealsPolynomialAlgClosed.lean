/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MaximalIdealsPolynomialAlgClosed

/-!
# Tests for the maximal ideals of a polynomial ring over an algebraically closed field

The ideal `(X₀ - a₀, X₁ - a₁)` is maximal in `k[X₀, X₁]`, and every maximal ideal has this form.
-/

namespace MathlibExtTest.RingTheory.MaximalIdealsPolynomialAlgClosed

open MetaMathlibExt MvPolynomial

example (k : Type*) [Field k] [IsAlgClosed k] (a : Fin 2 → k) :
    (Ideal.span (Set.range fun i => X i - C (a i)) : Ideal (MvPolynomial (Fin 2) k)).IsMaximal :=
  (isMaximal_iff_eq_span_X_sub_C 2 _).mpr ⟨a, rfl⟩

example (k : Type*) [Field k] [IsAlgClosed k] (I : Ideal (MvPolynomial (Fin 2) k))
    [I.IsMaximal] : ∃ a : Fin 2 → k, I = Ideal.span (Set.range fun i => X i - C (a i)) :=
  (isMaximal_iff_eq_span_X_sub_C 2 I).mp inferInstance

end MathlibExtTest.RingTheory.MaximalIdealsPolynomialAlgClosed
