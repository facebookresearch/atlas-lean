/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.HomLifting

/-!
# The graded splitting of a twisted extension

An attachment has two pairs of degree-zero block maps. The inclusion of the first block
and the projection onto the second are closed; the other two differentials record the twist.
-/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.PerfectDGModuleModels
namespace MathlibExt.DGPerfectExtension
universe u v w
variable {k : Type u} [CommRing k] {E : Type v} [DGCategory k E] {E' : Type w} [DGCategory k E']

/-- A graded biproduct whose differential has one off-diagonal block. -/
structure Attachment (U V T : E) where
  /-- The closed degree-one attaching map from the second summand to the first. -/
  twist : DGHom k 1 V U
  /-- Inclusion of the first summand. -/
  i : DGHom k 0 U T
  /-- Graded inclusion of the second summand. -/
  j : DGHom k 0 V T
  /-- Graded projection to the first summand. -/
  p : DGHom k 0 T U
  /-- Projection to the second summand. -/
  q : DGHom k 0 T V
  /-- The attaching map is closed. -/
  dt : dgDifferential k 1 twist = 0
  /-- The first inclusion is closed. -/
  di : dgDifferential k 0 i = 0
  /-- The second projection is closed. -/
  dq : dgDifferential k 0 q = 0
  /-- The differential of the second inclusion records the twist. -/
  dj : dgDifferential k 0 j = post twist i
  /-- The differential of the first projection records the negative twist. -/
  dp : dgDifferential k 0 p = -pre q twist
  /-- The first diagonal composite is the identity. -/
  ip : pre i p = dgId k U
  /-- The first off-diagonal composite vanishes. -/
  iq : pre i q = 0
  /-- The other off-diagonal composite vanishes. -/
  jp : pre j p = 0
  /-- The second diagonal composite is the identity. -/
  jq : pre j q = dgId k V
  /-- The two block projections and inclusions sum to the identity. -/
  total : pre p i + pre q j = dgId k T

namespace Attachment
variable {U V T : E}
    (s : Attachment (k := k) U V T)

/-- Apply a DG functor to every block of an attachment. -/
def map (F : EnrichedFunctor (Cochains k) E E') : Attachment (k := k) (F.obj U) (F.obj V)
    (F.obj T) where
  twist := F.dgMap 1 s.twist
  i := F.dgMap 0 s.i
  j := F.dgMap 0 s.j
  p := F.dgMap 0 s.p
  q := F.dgMap 0 s.q
  dt := F.dgDifferential_dgMap_eq_zero s.dt
  di := F.dgDifferential_dgMap_eq_zero s.di
  dq := F.dgDifferential_dgMap_eq_zero s.dq
  dj := (F.dgMap_dgDifferential s.j).symm.trans ((congrArg _ s.dj).trans (F.dgMap_dgComp ..))
  dp := (F.dgMap_dgDifferential s.p).symm.trans <| (congrArg _ s.dp).trans <|
    (map_neg _ _).trans (congrArg Neg.neg (F.dgMap_dgComp ..))
  ip := (F.dgMap_dgComp ..).symm.trans ((congrArg _ s.ip).trans (F.dgMap_dgId _))
  iq := (F.dgMap_dgComp ..).symm.trans ((congrArg _ s.iq).trans (map_zero _))
  jp := (F.dgMap_dgComp ..).symm.trans ((congrArg _ s.jp).trans (map_zero _))
  jq := (F.dgMap_dgComp ..).symm.trans ((congrArg _ s.jq).trans (F.dgMap_dgId _))
  total := (congrArg₂ (· + ·) (F.dgMap_dgComp ..).symm (F.dgMap_dgComp ..).symm).trans
    ((map_add _ _ _).symm.trans ((congrArg _ s.total).trans (F.dgMap_dgId _)))

/-- The block maps of the native twisted extension. -/
def native {C : DGCat k} {U V : TwistedCells C} (g : DGHom k 1 V U) (hg :
    dgDifferential k 1 g = 0) :
    Attachment (k := k) U V (DGTwistedObject.extension U V g hg) :=
  open DGTwistedObject in
  ⟨g, extensionInl k hg, extensionInr k hg, extensionFst k hg, extensionSnd k hg, hg,
   dgDifferential_extensionInl k hg, dgDifferential_extensionSnd k hg,
   dgDifferential_extensionInr k hg, dgDifferential_extensionFst k hg,
   dgComp_extensionInl_extensionFst k hg, dgComp_extensionInl_extensionSnd k hg,
   dgComp_extensionInr_extensionFst k hg, dgComp_extensionInr_extensionSnd k hg,
       extension_total k hg⟩

variable {Z : E} {n : ℤ}

/-- Assemble a homogeneous map out of the extension from its two restrictions. -/
abbrev assemble (x : DGHom k n U Z) (y : DGHom k n V Z) : DGHom k n T Z := pre s.p x + pre s.q y

/-- Successive precompositions with degree-zero maps compose in the source. -/
theorem source_comp {X Y W Z : E} {n : ℤ} (a : DGHom k 0 X Y) (b : DGHom k 0 Y W) (c :
    DGHom k n W Z) :
    pre a (pre b c) = pre (pre a b) c := (dgComp_assoc k a b c rfl (zero_add n) (zero_add n)).symm

/-- Restricting an assembled map to the first summand recovers its first component. -/
theorem left (x : DGHom k n U Z) (y : DGHom k n V Z) : pre s.i (s.assemble x y) = x := by
  unfold assemble pre
  rw [dgComp_add, ← dgComp_assoc k s.i s.p x rfl (zero_add n) (zero_add n),
    ← dgComp_assoc k s.i s.q y rfl (zero_add n) (zero_add n), show dgComp k s.i s.p rfl = _ from
        s.ip,
    show dgComp k s.i s.q rfl = 0 from s.iq, zero_dgComp, dgId_dgComp, add_zero]

/-- Restricting an assembled map to the second summand recovers its second component. -/
theorem right (x : DGHom k n U Z) (y : DGHom k n V Z) : pre s.j (s.assemble x y) = y := by
  unfold assemble pre
  rw [dgComp_add, ← dgComp_assoc k s.j s.p x rfl (zero_add n) (zero_add n),
    ← dgComp_assoc k s.j s.q y rfl (zero_add n) (zero_add n), show dgComp k s.j s.p rfl = 0 from
        s.jp,
    show dgComp k s.j s.q rfl = _ from s.jq, zero_dgComp, dgId_dgComp, zero_add]

/-- A homogeneous map is the sum of its two block restrictions composed with the projections. -/
theorem split (x : DGHom k n T Z) : s.assemble (pre s.i x) (pre s.j x) = x := by
  unfold assemble
  rw [source_comp, source_comp]
  exact ((add_dgComp k _ _ x (zero_add n)).symm.trans (congrArg (pre · x) s.total)).trans
      (dgId_dgComp k x)

/-- Two homogeneous maps out of an attachment agree if their two restrictions agree. -/
theorem ext {a b : DGHom k n T Z} (h : pre s.i a = pre s.i b)
    (h' : pre s.j a = pre s.j b) : a = b :=
  (s.split a).symm.trans ((congrArg₂ s.assemble h h').trans (s.split b))

end Attachment

end MathlibExt.DGPerfectExtension
