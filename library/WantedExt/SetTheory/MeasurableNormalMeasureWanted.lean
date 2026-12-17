/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable
public import MathlibExt.SetTheory.Ultrafilter.Normal
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

open Filter

namespace MathlibExt.SetTheory.MeasurableNormalMeasureWanted

universe u

/-- **Measurable cardinal if and only if normal measure.** An uncountable cardinal `κ` is
measurable (`MetaMathlibExt.IsMeasurable`, which includes `ℵ₀ < κ`) if and only if it carries
a normal measure: a normal (`Ultrafilter.IsNormal`), nonprincipal (`≤ Filter.cofinite`),
`κ`-complete (`CardinalInterFilter`) ultrafilter on `κ.ord.ToType`, the initial ordinal of
cardinality `κ` with its ordinal order. Principal ultrafilters are normal too, so the measure
must be nonprincipal.
Sources: P. Koepke, *Set Theory*, winter semester 2018/19, §21, Theorem 176 (with Lemmas 170,
172 and 174 and Definitions 171 and 175); K. J. Williams, *Math 655 lecture notes, Part 1.1:
Measurable cardinals* (2019), Definition 6, Exercises 42 and 43 and the paragraph after them. -/
theorem_wanted isMeasurable_iff_exists_normal_measure {κ : Cardinal.{u}} :
    MetaMathlibExt.IsMeasurable κ ↔
      ∃ U : Ultrafilter κ.ord.ToType,
        U.IsNormal ∧
          (U : Filter κ.ord.ToType) ≤ Filter.cofinite ∧
          CardinalInterFilter (U : Filter κ.ord.ToType) κ

end MathlibExt.SetTheory.MeasurableNormalMeasureWanted
