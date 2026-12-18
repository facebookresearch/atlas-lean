/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.ConnectorReadyCommonSquare

/-!
# Enlarging connector-ready common squares

Connector-ready common squares can be enlarged to any larger size, so a primal and a dual family
can be brought to the same square size.

## i. Overview

Given `E.ConnectorReadyCommonSquareData mu radius` with square sizes `M n` and any `M' n ≥ M n`,
each of the four sites is moved outward by `M' n - M n` along the axis normal to its side. The
buffered connectors still lie in the larger square `[-M' n, M' n]²`, and, by translation
invariance and monotonicity of side connections in the far sides of the rectangle, each box is
still connected to its own side with probability tending to `1`.

Applying this to a primal and a dual family with the common size `max (primal.M n) (dual.M n)`
gives two connector-ready families on one sequence of squares.

Headline fidelity. Both results are proved conditionally on translation invariance of the
measures (`hTI`, `hTIDual`) and on the given connector-ready data; nothing else is assumed.

## ii. Key results

- `PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData.exists_enlarge` : enlarging a
  connector-ready family to any larger square size.
- `exists_commonHalfWidth_connectorReadyData` : primal and dual connector-ready families with
  the same square size.

## iii. Table of contents

- A. Enlarging one family
- B. A common size for primal and dual families

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Enlarging one family -/

omit [Countable V] in
/-- If `P.shift b` maps `B` into the square `[-m, m]²` and every coordinate of `z` has absolute
value at most `m' - m`, then `P.shift (b + z)` maps `B` into the square `[-m', m']²`. -/
private lemma PeriodicPlaneEmbedding.shift_add_image_subset_rectVertices
    (E : PeriodicPlaneEmbedding P) {B : Set V} {b z : Site 2} {m m' : Real}
    (hB : P.shift b '' B ⊆ E.rectVertices (-m) m (-m) m)
    (hz : forall i, |(z i : Real)| <= m' - m) :
    P.shift (b + z) '' B ⊆ E.rectVertices (-m') m' (-m') m' := by
  rintro _ ⟨u, hu, rfl⟩
  rw [P.shift_add]
  have hshift := (E.shift_mem_rectVertices z (-m) m (-m) m (P.shift b u)).2 (hB ⟨u, hu, rfl⟩)
  have h0 := abs_le.1 (hz 0)
  have h1 := abs_le.1 (hz 1)
  exact E.rectVertices_mono (by linarith) (by linarith) (by linarith) (by linarith) hshift

/-- A connector-ready common-square family for a translation invariant probability measure can be
enlarged to any larger square size `M' ≥ M`, keeping the connector radius. -/
lemma PeriodicPlaneEmbedding.ConnectorReadyCommonSquareData.exists_enlarge
    (E : PeriodicPlaneEmbedding P)
    {mu : Measure (ConfigSpace (Sym2 V))} [IsProbabilityMeasure mu]
    (hTI : P.IsTranslationInvariant mu) {radius : Nat -> Nat}
    (data : E.ConnectorReadyCommonSquareData mu radius)
    (M' : Nat -> Nat) (hM : forall n, data.M n <= M' n) :
    exists enlarged : E.ConnectorReadyCommonSquareData mu radius,
      enlarged.M = M' := by
  let delta : Nat -> Nat := fun n => M' n - data.M n
  let zLeft : Nat -> Site 2 := fun n i =>
    if i = 0 then -(delta n : Int) else 0
  let zRight : Nat -> Site 2 := fun n i =>
    if i = 0 then (delta n : Int) else 0
  let zBottom : Nat -> Site 2 := fun n i =>
    if i = 1 then -(delta n : Int) else 0
  let zTop : Nat -> Site 2 := fun n i =>
    if i = 1 then (delta n : Int) else 0
  let baseLeft : Nat -> Site 2 := fun n => data.baseLeft n + zLeft n
  let baseRight : Nat -> Site 2 := fun n => data.baseRight n + zRight n
  let baseBottom : Nat -> Site 2 := fun n => data.baseBottom n + zBottom n
  let baseTop : Nat -> Site 2 := fun n => data.baseTop n + zTop n
  have hdelta (n : Nat) : (delta n : Real) = M' n - data.M n := Nat.cast_sub (hM n)
  have hcast (n : Nat) : (data.M n : Real) <= M' n := by
    exact_mod_cast hM n
  have hconnectorLeft (n : Nat) :
      P.shift (baseLeft n) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
        E.rectVertices (-(M' n : Real)) (M' n : Real)
          (-(M' n : Real)) (M' n : Real) :=
    E.shift_add_image_subset_rectVertices (data.connectorLeft n) fun i => by
      fin_cases i <;> simp [zLeft, hcast n]
      linarith [hdelta n]
  have hconnectorRight (n : Nat) :
      P.shift (baseRight n) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
        E.rectVertices (-(M' n : Real)) (M' n : Real)
          (-(M' n : Real)) (M' n : Real) :=
    E.shift_add_image_subset_rectVertices (data.connectorRight n) fun i => by
      fin_cases i <;> simp [zRight, hcast n]
      linarith [hdelta n]
  have hconnectorBottom (n : Nat) :
      P.shift (baseBottom n) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
        E.rectVertices (-(M' n : Real)) (M' n : Real)
          (-(M' n : Real)) (M' n : Real) :=
    E.shift_add_image_subset_rectVertices (data.connectorBottom n) fun i => by
      fin_cases i <;> simp [zBottom, hcast n]
      linarith [hdelta n]
  have hconnectorTop (n : Nat) :
      P.shift (baseTop n) ''
          (P.orbitBox (P.bufferedRadius (radius n)) : Set V) ⊆
        E.rectVertices (-(M' n : Real)) (M' n : Real)
          (-(M' n : Real)) (M' n : Real) :=
    E.shift_add_image_subset_rectVertices (data.connectorTop n) fun i => by
      fin_cases i <;> simp [zTop, hcast n]
      linarith [hdelta n]
  let left : Nat -> Real := fun n => mu.real
    (E.rectSideConnectionEvent (-(M' n : Real)) (M' n : Real)
      (-(M' n : Real)) (M' n : Real)
      (P.shift (baseLeft n) '' (P.orbitBox n : Set V))
      (E.rectLeftBoundaryVertices (-(M' n : Real)) (M' n : Real)
        (-(M' n : Real)) (M' n : Real)))
  have hleftLower (n : Nat) :
      mu.real (E.rectSideConnectionEvent
        (-(data.M n : Real)) (data.M n : Real)
        (-(data.M n : Real)) (data.M n : Real)
        (P.shift (data.baseLeft n) '' (P.orbitBox n : Set V))
        (E.rectLeftBoundaryVertices
          (-(data.M n : Real)) (data.M n : Real)
          (-(data.M n : Real)) (data.M n : Real))) <= left n := by
    have ht := E.rectLeftConnection_translate_measureReal_eq mu hTI
      (zLeft n) (-(data.M n : Real)) (data.M n : Real)
      (-(data.M n : Real)) (data.M n : Real)
      (P.shift (data.baseLeft n) '' (P.orbitBox n : Set V))
    have hactive : -(data.M n : Real) + (zLeft n 0 : Int) =
        -(M' n : Real) := by
      simp [zLeft]
      linarith [hdelta n]
    rw [P.shift_image_shift] at ht
    rw [← ht, hactive]
    exact measureReal_mono
      (E.rectLeftConnectionEvent_mono_otherBounds _
        (by simp [zLeft]; linarith [hcast n])
        (by simpa [zLeft] using hcast n)
        (by simpa [zLeft] using hcast n))
  have hleftLimit : Tendsto left atTop (nhds 1) :=
    data.leftLimit.squeeze tendsto_const_nhds hleftLower
      (fun n => measureReal_le_one)

  let right : Nat -> Real := fun n => mu.real
    (E.rectSideConnectionEvent (-(M' n : Real)) (M' n : Real)
      (-(M' n : Real)) (M' n : Real)
      (P.shift (baseRight n) '' (P.orbitBox n : Set V))
      (E.rectRightBoundaryVertices (-(M' n : Real)) (M' n : Real)
        (-(M' n : Real)) (M' n : Real)))
  let bottom : Nat -> Real := fun n => mu.real
    (E.rectSideConnectionEvent (-(M' n : Real)) (M' n : Real)
      (-(M' n : Real)) (M' n : Real)
      (P.shift (baseBottom n) '' (P.orbitBox n : Set V))
      (E.rectBottomBoundaryVertices (-(M' n : Real)) (M' n : Real)
        (-(M' n : Real)) (M' n : Real)))
  let top : Nat -> Real := fun n => mu.real
    (E.rectSideConnectionEvent (-(M' n : Real)) (M' n : Real)
      (-(M' n : Real)) (M' n : Real)
      (P.shift (baseTop n) '' (P.orbitBox n : Set V))
      (E.rectTopBoundaryVertices (-(M' n : Real)) (M' n : Real)
        (-(M' n : Real)) (M' n : Real)))
  have hrightLower (n : Nat) :
      mu.real (E.rectSideConnectionEvent
        (-(data.M n : Real)) (data.M n : Real)
        (-(data.M n : Real)) (data.M n : Real)
        (P.shift (data.baseRight n) '' (P.orbitBox n : Set V))
        (E.rectRightBoundaryVertices
          (-(data.M n : Real)) (data.M n : Real)
          (-(data.M n : Real)) (data.M n : Real))) <= right n := by
    have ht := E.rectRightConnection_translate_measureReal_eq mu hTI
      (zRight n) (-(data.M n : Real)) (data.M n : Real)
      (-(data.M n : Real)) (data.M n : Real)
      (P.shift (data.baseRight n) '' (P.orbitBox n : Set V))
    have hactive : (data.M n : Real) + (zRight n 0 : Int) =
        (M' n : Real) := by
      simp [zRight]
      linarith [hdelta n]
    rw [P.shift_image_shift] at ht
    rw [← ht, hactive]
    exact measureReal_mono
      (E.rectRightConnectionEvent_mono_otherBounds _
        (by simp [zRight]; linarith [hcast n])
        (by simpa [zRight] using hcast n)
        (by simpa [zRight] using hcast n))
  have hbottomLower (n : Nat) :
      mu.real (E.rectSideConnectionEvent
        (-(data.M n : Real)) (data.M n : Real)
        (-(data.M n : Real)) (data.M n : Real)
        (P.shift (data.baseBottom n) '' (P.orbitBox n : Set V))
        (E.rectBottomBoundaryVertices
          (-(data.M n : Real)) (data.M n : Real)
          (-(data.M n : Real)) (data.M n : Real))) <= bottom n := by
    have ht := E.rectBottomConnection_translate_measureReal_eq mu hTI
      (zBottom n) (-(data.M n : Real)) (data.M n : Real)
      (-(data.M n : Real)) (data.M n : Real)
      (P.shift (data.baseBottom n) '' (P.orbitBox n : Set V))
    have hactive : -(data.M n : Real) + (zBottom n 1 : Int) =
        -(M' n : Real) := by
      simp [zBottom]
      linarith [hdelta n]
    rw [P.shift_image_shift] at ht
    rw [← ht, hactive]
    exact measureReal_mono
      (E.rectBottomConnectionEvent_mono_otherBounds _
        (by simpa [zBottom] using hcast n)
        (by simpa [zBottom] using hcast n)
        (by simp [zBottom]; linarith [hcast n]))
  have htopLower (n : Nat) :
      mu.real (E.rectSideConnectionEvent
        (-(data.M n : Real)) (data.M n : Real)
        (-(data.M n : Real)) (data.M n : Real)
        (P.shift (data.baseTop n) '' (P.orbitBox n : Set V))
        (E.rectTopBoundaryVertices
          (-(data.M n : Real)) (data.M n : Real)
          (-(data.M n : Real)) (data.M n : Real))) <= top n := by
    have ht := E.rectTopConnection_translate_measureReal_eq mu hTI
      (zTop n) (-(data.M n : Real)) (data.M n : Real)
      (-(data.M n : Real)) (data.M n : Real)
      (P.shift (data.baseTop n) '' (P.orbitBox n : Set V))
    have hactive : (data.M n : Real) + (zTop n 1 : Int) =
        (M' n : Real) := by
      simp [zTop]
      linarith [hdelta n]
    rw [P.shift_image_shift] at ht
    rw [← ht, hactive]
    exact measureReal_mono
      (E.rectTopConnectionEvent_mono_otherBounds _
        (by simpa [zTop] using hcast n)
        (by simpa [zTop] using hcast n)
        (by simp [zTop]; linarith [hcast n]))
  have hrightLimit : Tendsto right atTop (nhds 1) :=
    data.rightLimit.squeeze tendsto_const_nhds hrightLower
      (fun n => measureReal_le_one)
  have hbottomLimit : Tendsto bottom atTop (nhds 1) :=
    data.bottomLimit.squeeze tendsto_const_nhds hbottomLower
      (fun n => measureReal_le_one)
  have htopLimit : Tendsto top atTop (nhds 1) :=
    data.topLimit.squeeze tendsto_const_nhds htopLower
      (fun n => measureReal_le_one)
  refine ⟨{
    M := M'
    baseLeft := baseLeft
    baseRight := baseRight
    baseBottom := baseBottom
    baseTop := baseTop
    connectorLeft := hconnectorLeft
    connectorRight := hconnectorRight
    connectorBottom := hconnectorBottom
    connectorTop := hconnectorTop
    leftLimit := hleftLimit
    rightLimit := hrightLimit
    bottomLimit := hbottomLimit
    topLimit := htopLimit }, rfl⟩

/-! ## B. A common size for primal and dual families -/

variable {W : Type*} [DecidableEq W] [Countable W]
  {Pdual : PeriodicGraph W}

/-- Primal and dual connector-ready families, for translation invariant probability measures, can be
enlarged to the common square size `max (primal.M n) (dual.M n)`. -/
lemma exists_commonHalfWidth_connectorReadyData
    (E : PeriodicPlaneEmbedding P)
    (Edual : PeriodicPlaneEmbedding Pdual)
    {mu : Measure (ConfigSpace (Sym2 V))} [IsProbabilityMeasure mu]
    {muDual : Measure (ConfigSpace (Sym2 W))} [IsProbabilityMeasure muDual]
    (hTI : P.IsTranslationInvariant mu)
    (hTIDual : Pdual.IsTranslationInvariant muDual)
    {radius radiusDual : Nat -> Nat}
    (primal : E.ConnectorReadyCommonSquareData mu radius)
    (dual : Edual.ConnectorReadyCommonSquareData muDual radiusDual) :
    let commonM : Nat -> Nat := fun n => max (primal.M n) (dual.M n)
    exists primal' : E.ConnectorReadyCommonSquareData mu radius,
      exists dual' : Edual.ConnectorReadyCommonSquareData muDual radiusDual,
        primal'.M = commonM ∧ dual'.M = commonM := by
  let commonM : Nat -> Nat := fun n => max (primal.M n) (dual.M n)
  obtain ⟨primal', hp⟩ := primal.exists_enlarge E hTI commonM
    (fun n => Nat.le_max_left _ _)
  obtain ⟨dual', hd⟩ := dual.exists_enlarge Edual hTIDual commonM
    (fun n => Nat.le_max_right _ _)
  exact ⟨primal', dual', hp, hd⟩

end StatMech.FK.PeriodicPlanar
