/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartSections

/-!
# Computation rules for local tests of coherence

A generating presentation of a scheme module can carry explicit formulas for its test sections,
including tensor products of tests. For a Deligne–Faltings chart these formulas detect normalized
comparisons between realizations with matching labels.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P}

/-- Local test sections with a specified computation rule. -/
structure Samples (M : X.Modules) where
  /-- Generating presentation. -/
  probes : Probes M
  /-- Section on each input. -/
  value {U : X.Opens} : probes.args U → Γ(M, U)
  /-- Agreement with the presentation map. -/
  correct {U : X.Opens} (a : probes.args U) : probes.readout a = value a

namespace Samples
variable {B C : X.Modules}
/-- Use every local section of a sheaf as its own test value. -/
def leaf (M : X.Modules) : Samples M := ⟨Probes.leaf M, id, Probes.leaf_readout M⟩
/-- Form tests on the tensor product by tensoring two local test values. -/
def pair (l : Samples B) (r : Samples C) : Samples (moduleTensor X B C) where
  probes := l.probes.pair r.probes
  value t := localTensor _ _ _ (l.value t.1) (r.value t.2)
  correct t := (l.probes.pair_readout r.probes t.1 t.2).trans (congrArg₂ (localTensor _ _ _)
    (l.correct _)
    (r.correct _))
/-- Test a product chart line on products of values of its factors. -/
def prod {a b : P} (l : Samples (D.module a)) (r : Samples (D.module b)) : Samples (D.module
    (a * b)) where
  probes := productProbe l.probes r.probes
  value t := mulElem D (l.value t.1) (r.value t.2)
  correct t := (productProbe_readout l.probes r.probes t.1 t.2).trans (congrArg₂ (mulElem D)
    (l.correct _) (r.correct _))
end Samples

/-- A computation of the clearing map on the specified test values recognizes a comparison. -/
lemma Tracks.by_samples {v w : Groupification P} {r : Rep v} {s : Rep w} (H : Realization D r)
    (K : Realization D s) (hn : r.num = s.num) (hd : r.den = s.den) (f : H.line ⟶ K.line)
    (l : Samples H.line) (d : Samples (D.module r.den))
    (h : ∀ (U : X.Opens) (x : l.probes.args U) (b : d.probes.args U),
      tag (K.act (f.app U (l.value x)) (transport D hd (d.value b))) = tag (H.act (l.value x)
        (d.value b))) : Tracks H K f := by
  apply Tracks.by_sections H K hn hd f l.probes d.probes
  intro U x b
  rw [l.correct, d.correct]; exact h U x b

end FractionDescent
end
