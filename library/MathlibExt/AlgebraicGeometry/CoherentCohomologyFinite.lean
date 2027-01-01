/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Coherent cohomology of a proper scheme over ℚ is finite-dimensional

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.AlgebraicGeometry.CoherentCohomologyFinite` — coherent_cohomology_finite_dimensional
(manifest `manifests/problems/coherent_cohomology_finite_dimensional.toml`, rev 1, submitter Brian
Nugent, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted`
namespace. Mathematical
statements are unchanged. Source: https://leanprover.zulipchat.com/#narrow/channel/583341-Model-comparisons-for-Lean/topic/LeanEval/near/603798763

The present module holds the statement `coherent_cohomology_finite_dimensional`, moved here from the
wanted library with its statement and documentation unchanged, together with the instance and the
definition it uses, and supplies its proof.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.RankOne
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic

/-!
# Finite-dimensionality of coherent cohomology

Author: Brian Nugent.


Brian Nugent's formalization of the statement that a coherent sheaf on a scheme
proper over `ℚ` has finite-dimensional cohomology in every degree (Grothendieck's
coherent finiteness theorem). Posted to the leanprover Zulip:
<https://leanprover.zulipchat.com/#narrow/channel/583341-Model-comparisons-for-Lean/topic/LeanEval/near/603798763>.

`M.sheaf.H n` is the degree-`n` sheaf cohomology of the underlying sheaf of
abelian groups of the `𝒪_X`-module `M`, which for a quasi-coherent sheaf computes
coherent cohomology. Since `X` is a scheme over `ℚ`, this cohomology is a
`ℚ`-vector space, but Mathlib only exposes its underlying abelian group; tensoring
with `ℚ` over `ℤ` recovers the `ℚ`-vector space (the natural map `V → ℚ ⊗[ℤ] V` is
an isomorphism for any `ℚ`-vector space `V`), so
`Module.Finite ℚ (ℚ ⊗[ℤ] (sheafOfModules (M := M)).H n)`
faithfully expresses "`Hⁿ(X, M)` is finite-dimensional over `ℚ`".
-/

namespace MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite

open CategoryTheory CategoryTheory.Limits TopologicalSpace _root_.AlgebraicGeometry
open TensorProduct FlasqueModules SectionExt CoherentClosure

section RationalRank

/-- The abelian groups `A` such that the rational vector space `ℚ ⊗ A` is finite-dimensional. -/
private def RatFinite (A : Type*) [AddCommGroup A] : Prop := Module.Finite ℚ (ℚ ⊗[ℤ] A)

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

private lemma flat_rat : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)

/-- If the kernel of `g` lies in the image of `f`, and the source of `f` and the target of `g` have
finite rational rank, then so has the group in the middle. -/
private theorem ratFinite_of_exact (f : A →+ B) (g : B →+ C) (h : ∀ b, g b = 0 → ∃ a, f a = b)
    (hA : RatFinite A) (hC : RatFinite C) : RatFinite B := by
  have hflat := flat_rat
  have hA' : Module.Finite ℚ (ℚ ⊗[ℤ] A) := hA
  have hC' : Module.Finite ℚ (ℚ ⊗[ℤ] C) := hC
  let f' : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B := f.toIntLinearMap.baseChange ℚ
  let g' : ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C := g.toIntLinearMap.baseChange ℚ
  have h1 : LinearMap.ker g' ≤ LinearMap.range f' := by
    intro x hx
    have h2 : Function.Exact (LinearMap.ker g.toIntLinearMap).subtype g.toIntLinearMap :=
      LinearMap.exact_subtype_ker_map _
    have h3 := Module.Flat.lTensor_exact ℚ h2
    obtain ⟨y, rfl⟩ := (h3 x).1 hx
    clear hx
    induction y using TensorProduct.inductionOn with
    | tmul q b =>
      obtain ⟨a, ha⟩ := h b.1 b.2
      refine ⟨q ⊗ₜ a, ?_⟩
      change q ⊗ₜ f a = q ⊗ₜ (b : B)
      rw [ha]
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  have h2 : Module.Finite ℚ (LinearMap.ker g') := Submodule.finiteDimensional_of_le h1
  have h3 : Module.Finite ℚ ((ℚ ⊗[ℤ] B) ⧸ LinearMap.ker g') :=
    Module.Finite.of_injective (Submodule.liftQ _ g' le_rfl)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g')

private lemma ratFinite_of_subsingleton [Subsingleton A] : RatFinite A := by
  have : Subsingleton (ℚ ⊗[ℤ] A) := inferInstance
  change Module.Finite ℚ (ℚ ⊗[ℤ] A)
  infer_instance

private lemma ratFinite_of_injective (f : A →+ B) (hf : Function.Injective f) (hB : RatFinite B) :
    RatFinite A :=
  ratFinite_of_exact (0 : PUnit.{1} →+ A) f (fun a ha => ⟨0, by
    rw [map_zero]
    exact (hf (ha.trans (map_zero f).symm)).symm⟩) ratFinite_of_subsingleton hB

/-- A finite-dimensional rational vector space has finite rational rank. -/
private lemma ratFinite_of_finite (V : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] :
    RatFinite V := by
  let φ : V →ₗ[ℚ] ℚ ⊗[ℤ] V :=
    AddMonoidHom.toRatLinearMap (TensorProduct.mk ℤ ℚ V 1).toAddMonoidHom
  refine Module.Finite.of_surjective φ fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul q v =>
    refine ⟨q • v, ?_⟩
    rw [map_smul]
    change q • ((1 : ℚ) ⊗ₜ[ℤ] v) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add φ x y⟩

end RationalRank

section Finiteness

variable {X : Scheme.{0}}

/-- The module sheaves whose cohomology groups all have finite rational rank. -/
private def FinCoho (F : X.Modules) : Prop := ∀ n, RatFinite (CohomologyGroup F n)

/-- Finiteness of the rational rank of the cohomology groups has the two out of three property. -/
private theorem twoOfThree_finCoho : TwoOfThree (X := X) FinCoho where
  zero F hF n := by
    have h1 : IsZero ((toAb X).obj F) := (toAb X).map_isZero hF
    have h2 : Subsingleton (CohomologyGroup F n) := Sheaf.subsingleton_H_of_isZero h1 n
    exact ratFinite_of_subsingleton
  left S hS h₂ h₃ n := by
    have hT := shortExact_toAb hS
    cases n with
    | zero =>
      refine ratFinite_of_injective (Sheaf.H.map (S.map (toAb X)).f 0) ?_ (h₂ 0)
      intro a b hab
      have hm := hS.mono_f
      refine (Sheaf.H.equiv₀ (S.map (toAb X)).X₁ isTerminalTop).injective ?_
      refine injective_app_of_mono S.f ⊤ ?_
      have h1 := Sheaf.H.equiv₀_naturality isTerminalTop (S.map (toAb X)).f
      exact (h1 a).trans ((congrArg _ hab).trans (h1 b).symm)
    | succ n =>
      exact ratFinite_of_exact (Sheaf.H.δ hT n (n + 1) rfl) (Sheaf.H.map (S.map (toAb X)).f (n + 1))
        (fun b hb => Sheaf.H.longSequence_exact₁ hT b hb rfl) (h₃ n) (h₂ (n + 1))
  mid S hS h₁ h₃ n := by
    have hT := shortExact_toAb hS
    exact ratFinite_of_exact (Sheaf.H.map (S.map (toAb X)).f n) (Sheaf.H.map (S.map (toAb X)).g n)
      (fun b hb => Sheaf.H.longSequence_exact₂ hT b hb) (h₁ n) (h₃ n)
  right S hS h₁ h₂ n := by
    have hT := shortExact_toAb hS
    exact ratFinite_of_exact (Sheaf.H.map (S.map (toAb X)).g n) (Sheaf.H.δ hT n (n + 1) rfl)
      (fun b hb => Sheaf.H.longSequence_exact₃ hT b rfl hb) (h₂ n) (h₁ (n + 1))

/-- **Finiteness of coherent cohomology.** Every cohomology group of a coherent module sheaf on a
scheme proper over the rational numbers has finite rational rank. -/
private theorem finCoho_of_coh (f : X ⟶ Spec (.of ℚ)) [IsProper f] (F : X.Modules) (hF : Coh F) :
    FinCoho F := by
  have h1 : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have h2 : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h3 : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have h4 : IsNoetherian X := {}
  refine devissage twoOfThree_finCoho (fun ξ => ?_) F hF
  obtain ⟨G, hG, hac, V, _, _, φ, hV, hφ⟩ := exists_isRankOne_acyclic f ξ
  refine ⟨G, hG, fun n => ?_⟩
  cases n with
  | zero =>
    let e := Sheaf.H.equiv₀ ((toAb X).obj G) isTerminalTop
    exact ratFinite_of_injective (φ.comp e.toAddMonoidHom) (hφ.comp e.injective)
      (ratFinite_of_finite V)
  | succ n =>
    have := hac n
    exact ratFinite_of_subsingleton

end Finiteness

end MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite

public section

namespace MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted

open CategoryTheory _root_.AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry

-- The full names of the declarations moved here from the wanted module repeat
-- `AlgebraicGeometry`; they keep the names that the graph's rows link.
set_option linter.dupNamespace false

variable {X : Scheme.{0}} {M : X.Modules}

/-- The category of abelian sheaves on `X` has enough injectives, hence
`Ext`-groups, hence the sheaf cohomology `Sheaf.H` used below is available. -/
instance instHasExtOpens :
    HasExt.{0}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

/-- The underlying sheaf of abelian groups of an `𝒪_X`-module `M`. -/
noncomputable abbrev sheafOfModules :
    TopCat.Sheaf AddCommGrpCat.{0} X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj M

/-- A coherent sheaf `M` (here: quasi-coherent and of finite type, which on the
locally Noetherian `X` is coherent) on a scheme `X` proper over `ℚ` has
finite-dimensional cohomology in every degree.

Source: https://leanprover.zulipchat.com/#narrow/channel/583341-Model-comparisons-for-Lean/topic/LeanEval/near/603798763
Via leanprover/lean-eval@38361be, problem `coherent_cohomology_finite_dimensional`. -/
theorem coherent_cohomology_finite_dimensional
    (f : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper f]
    [M.IsFiniteType] [M.IsQuasicoherent] (n : ℕ) :
    Module.Finite ℚ (ℚ ⊗[ℤ] (sheafOfModules (M := M)).H n) :=
  CoherentCohomologyFinite.finCoho_of_coh f M (CoherentCohomologyFinite.coh_of_isFiniteType M) n

end AlgebraicGeometry

end MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted
