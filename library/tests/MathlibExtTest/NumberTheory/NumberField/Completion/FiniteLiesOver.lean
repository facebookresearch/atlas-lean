/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Completion.FiniteLiesOver

/-!
# Tests for canonical finite-place completion maps

Generic checks exercising the algebra-map formula, continuity, and
injectivity of `adicCompletionMap`.
-/

@[expose] public section

namespace IsDedekindDomain.HeightOneSpectrum

open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

example (x : K) :
    adicCompletionMap v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap K (w.adicCompletion L) x :=
  adicCompletionMap_algebraMap v w x

example : Continuous (adicCompletionMap v w) :=
  continuous_adicCompletionMap v w

example {a b : v.adicCompletion K}
    (h : adicCompletionMap v w a = adicCompletionMap v w b) : a = b :=
  RingHom.injective (adicCompletionMap v w) h

end IsDedekindDomain.HeightOneSpectrum
