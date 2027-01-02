/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFTestTensor
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartSections
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.GradedSections

/-!
# Coherence of tensor products of test sections of lines

Choose simultaneous frames on the base and express the three test sections in their
pullbacks. This reduces the identities to the native formulas on pure tensors.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open GeometricHiggsFamilies NativeTensorComparisons ModuleTensorPullbackSections
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules.TestSection

universe u

variable {X Y Z : Scheme.{u}} {L M N L' M' : X.Modules} {U : X.Opens}
  {p : Y ⟶ X} {q : Z ⟶ X}

private theorem on_three_frames (hL : IsLineBundle L) (hM : IsLineBundle M)
    (hN : IsLineBundle N) (s : TestSection L p) (t : TestSection M p) (u : TestSection N p)
    {R : X.Modules} {x y : TestSection R p}
    (h : ∀ {Z : Scheme.{u}} (a : Z ⟶ Y) (U : X.Opens) (k : ⊤ ≤ (a ≫ p) ⁻¹ᵁ U)
      (l : Γ(L, U)) (m : Γ(M, U)) (n : Γ(N, U)) (r v w : Γ(Z, ⊤)),
      res a rfl s = r • eval (a ≫ p) k l → res a rfl t = v • eval (a ≫ p) k m →
      res a rfl u = w • eval (a ≫ p) k n → res a rfl x = res a rfl y) : x = y := by
  choose U hu l hl using fun y : Y => exists_frame hL (p y)
  choose V hv m hm using fun y : Y => exists_frame hM (p y)
  choose W hw n hn using fun y : Y => exists_frame hN (p y)
  let D := fun y => U y ⊓ (V y ⊓ W y)
  apply eq_of_res (fun y => p ⁻¹ᵁ D y) (fun y => ⟨y, hu y, hv y, hw y⟩)
  intro y
  let a := (p ⁻¹ᵁ D y).ι
  have k : ⊤ ≤ (a ≫ p) ⁻¹ᵁ D y := fun z _ => z.2
  have i : D y ≤ U y := inf_le_left
  have j : D y ≤ V y := inf_le_right.trans inf_le_left
  have o : D y ≤ W y := inf_le_right.trans inf_le_right
  obtain ⟨r, hr⟩ := (frame_eval _ k (((hl y).map (homOfLE i)).mono i)).bijective_self.2
    (res a rfl s)
  obtain ⟨v, he⟩ := (frame_eval _ k (((hm y).map (homOfLE j)).mono j)).bijective_self.2
    (res a rfl t)
  obtain ⟨w, hf⟩ := (frame_eval _ k (((hn y).map (homOfLE o)).mono o)).bijective_self.2
    (res a rfl u)
  exact h a _ k _ _ _ r v w hr.symm he.symm hf.symm

/-- For three line bundles the tensor associator takes the left-associated pair of test sections
to the right-associated pair. -/
theorem pair_assoc (hL : IsLineBundle L) (hM : IsLineBundle M) (hN : IsLineBundle N)
    (s : TestSection L p) (t : TestSection M p) (u : TestSection N p) :
    map p (tensorAssociator X L M N).hom (pair (pair s t) u) = pair s (pair t u) := by
  apply on_three_frames hL hM hN s t u
  intro Z a U k l m n r v w hs ht hu
  simp only [← map_res, res_pair, hs, ht, hu, pair_smul_left, pair_smul_right, map_smul,
    pair_eval, map_eval, localTensor_assoc]

/-- For two line bundles the tensor symmetry swaps the two test sections in a tensor pair. -/
theorem pair_swap (hL : IsLineBundle L) (hM : IsLineBundle M)
    (s : TestSection L p) (t : TestSection M p) :
    map p (tensorSwap X L M).hom (pair s t) = pair t s := by
  apply on_three_frames hL hM hM s t t
  intro Z a U k l m n r v w hs ht _
  simp only [← map_res, res_pair, hs, ht, pair_smul_left, pair_smul_right, map_smul,
    pair_eval, map_eval, FractionDescent.swap_elem]
  exact smul_comm _ _ _

/-- Evaluation of the constant unit section. -/
def one (p : Y ⟶ X) : TestSection (structureModule X) p :=
  eval p le_rfl (1 : Γ(X, ⊤))

/-- The unit test section frames the pullback of the structure module on the whole test scheme. -/
theorem one_frame (p : Y ⟶ X) : IsFrameOn (one p) ⊤ :=
  frame_eval p le_rfl (frame_one X)

/-- Restriction along a map of tests takes the unit test section to the unit test section. -/
theorem res_one (a : Z ⟶ Y) (e : a ≫ p = q) : res a e (one p) = one q :=
  res_eval a e le_rfl (L := structureModule X) _

private theorem one_eval (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) :
    one p = eval p h (L := structureModule X) (1 : Γ(X, U)) := by
  have he := res_value (𝟙 (structureModule X)) U
  have k := eval_restrict (L := structureModule X) p h (show U ≤ ⊤ from le_top)
    (1 : Γ(X, ⊤))
  exact k.symm.trans (congrArg (eval p h (L := structureModule X)) he)

/-- For a line bundle the left unit isomorphism sends the pair of the unit and a test section to
that section. -/
theorem pair_left (hL : IsLineBundle L) (s : TestSection L p) :
    map p (tensorLeftUnit X L).hom (pair (one p) s) = s := by
  apply on_three_frames hL hL hL s s s
  intro Z a U k l m n r v w hs _ _
  rw [← map_res, res_pair, res_one, one_eval _ k, hs, pair_smul_right, pair_eval, map_smul,
    map_eval, FractionDescent.leftUnit_elem, one_smul]

/-- For a line bundle the right unit isomorphism sends the pair of a test section and the unit
to that section. -/
theorem pair_right (hL : IsLineBundle L) (s : TestSection L p) :
    map p (tensorRightUnit X L).hom (pair s (one p)) = s := by
  apply on_three_frames hL hL hL s s s
  intro Z a U k l m n r v w hs _ _
  rw [← map_res, res_pair, res_one, one_eval _ k, hs, pair_smul_left, pair_eval, map_smul,
    map_eval, FractionDescent.rightUnit_elem, one_smul]

/-- The map on test sections induced by a morphism from the structure module sends the unit to
the evaluation of the morphism's global value. -/
theorem map_section (p : Y ⟶ X) (φ : Section L) :
    map p φ (one p) = eval p le_rfl (value φ) :=
  map_eval p φ le_rfl (1 : Γ(X, ⊤))

end AlgebraicGeometry.Scheme.Modules.TestSection
