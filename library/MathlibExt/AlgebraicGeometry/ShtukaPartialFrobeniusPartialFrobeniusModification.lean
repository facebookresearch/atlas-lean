/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.ShtukaPartialFrobenius

import MathlibExt.AlgebraicGeometry.LineBundlePullback

/-!
# Partial Frobenius modification

`partialFrobeniusModification` proves that the pushout at disjoint legs is locally
free of the original rank by identifying it on the two graph complements.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ShtukaPartialFrobenius

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ShtukaPartialFrobenius
open MathlibExt.AlgebraicGeometry.CurveVectorBundles

open CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry

section Helpers

variable {Y Z : Scheme.{0}}

private def pullbackTrivial (f : Y ⟶ Z) (r : ℕ) :
    (Scheme.Modules.pullback f).obj (trivialBundle Z r) ≅ trivialBundle Y r :=
  PreservesCoproduct.iso (Scheme.Modules.pullback f) (fun _ : Fin r ↦ structureModule Z) ≪≫
    Sigma.mapIso (fun _ ↦ pullbackStructureModuleIso f)

private lemma pullbackBundle (f : Y ⟶ Z) {E : Z.Modules} {r : ℕ} (h : IsVectorBundle E r) :
    IsVectorBundle ((Scheme.Modules.pullback f).obj E) r := by
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := h (f y)
  exact ⟨f ⁻¹ᵁ U, hy, ⟨(Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app E ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app E ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm.app E ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ pullbackTrivial (f ∣_ U) r⟩⟩

private lemma trivializeWithin {E : Y.Modules} {r : ℕ} (h : IsVectorBundle E r)
    {y : Y} {V : Y.Opens} (hy : y ∈ V) :
    ∃ U : Y.Opens, y ∈ U ∧ U ≤ V ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj E ≅ trivialBundle U r) := by
  obtain ⟨W, hw, ⟨e⟩⟩ := h y
  let i := Y.homOfLE (inf_le_left : W ⊓ V ≤ W)
  exact ⟨W ⊓ V, ⟨hw, hy⟩, inf_le_right,
    ⟨(Scheme.Modules.pullbackCongr (Scheme.homOfLE_ι Y inf_le_left).symm).app E ≪≫
      (Scheme.Modules.pullbackComp i W.ι).symm.app E ≪≫
      (Scheme.Modules.pullback i).mapIso e ≪≫ pullbackTrivial i r⟩⟩

private lemma restrictMono {E F : Y.Modules} (a : E ⟶ F) [Mono a] (U : Y.Opens) :
    Mono ((Scheme.Modules.restrictFunctor U.ι).map a) := by
  constructor
  intro B g h he
  apply Scheme.Modules.hom_ext
  intro W
  have hm : Mono (a.app (U.ι ''ᵁ W)) :=
    (NatTrans.mono_iff_mono_app ((Scheme.Modules.toPresheaf Y).map a)).mp
      ((Scheme.Modules.toPresheaf Y).map_mono a) (.op (U.ι ''ᵁ W))
  apply (cancel_mono (a.app (U.ι ''ᵁ W))).mp
  exact congrArg (fun k ↦ Scheme.Modules.Hom.app k W) he

private lemma vanishesOffRange (f : Z ⟶ Y) (L : Z.Modules) (U : Y.Opens)
    (hu : ∀ y ∈ U, y ∉ Set.range f) :
    IsZero ((Scheme.Modules.restrictFunctor U.ι).obj ((Scheme.Modules.pushforward f).obj L)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Scheme.Modules.hom_ext
  intro W
  have hempty : f ⁻¹ᵁ (U.ι ''ᵁ W) = ⊥ := by
    apply le_bot_iff.mp
    intro z hz
    have hle := U.ι.image_le_opensRange W
    rw [Scheme.Opens.opensRange_ι] at hle
    exact (hu (f z) (hle hz) ⟨z, rfl⟩).elim
  change 𝟙 Γ(L, f ⁻¹ᵁ (U.ι ''ᵁ W)) = 0
  rw [hempty]
  ext s
  exact TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ ⊥ _ _ fun _ hx ↦ hx.elim

variable {p : ℕ} {X S : PrimeFieldScheme p}

private lemma offGraph {E F : (product p X S).Modules} (a : E ⟶ F) [Mono a]
    {x : S ⟶ X} (ha : IsGraphLineBundle (cokernel a) x) (U : (product p X S).Opens)
    (hu : ∀ y ∈ U, y ∉ Set.range (graph x)) :
    IsIso ((Scheme.Modules.pullback U.ι).map a) := by
  obtain ⟨L, _, ⟨e⟩⟩ := ha
  let R := Scheme.Modules.restrictFunctor U.ι
  have hm : Mono (R.map a) := restrictMono a U
  have hz := vanishesOffRange (graph x) L U hu
  have he : Epi (R.map a) := Preadditive.epi_of_isZero_cokernel _
    (hz.of_iso ((PreservesCokernel.iso R a).symm ≪≫ R.mapIso e))
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) a).mp
    (isIso_of_mono_of_epi (R.map a))

private def away [IsProper X.hom] (x : S ⟶ X) : (product p X S).Opens := by
  have : IsClosedImmersion (graph x ≫ pullback.snd X.hom S.hom) := by
    rw [graph_snd]
    infer_instance
  have := IsClosedImmersion.of_comp (graph x) (pullback.snd X.hom S.hom)
  exact ⟨(Set.range (graph x))ᶜ, (graph x).isClosedEmbedding.isClosed_range.isOpen_compl⟩

variable [Fact p.Prime] {r : ℕ}

private lemma mem_shifted (A : Shtuka p X S r) (y : product p X S)
    (hy : twist p X S y ∈ Set.range (graph A.pole)) :
    y ∈ Set.range (graph A.rotationPole) := by
  let f := pullback.fst (twist p X S) (graph A.pole)
  let g := pullback.snd (twist p X S) (graph A.pole)
  have h : f ≫ twist p X S = g ≫ graph A.pole := pullback.condition
  have h₁ : f ≫ pullback.fst X.hom S.hom = g ≫ A.pole.left := by
    simpa using congrArg (· ≫ pullback.fst X.hom S.hom) h
  have h₂ : f ≫ pullback.snd X.hom S.hom ≫ (primeFieldFrobenius p S).left = g := by
    simpa using congrArg (· ≫ pullback.snd X.hom S.hom) h
  have eq : f ≫ pullback.snd X.hom S.hom ≫ graph A.rotationPole = f := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, graph_fst, h₁, Shtuka.rotationPole,
        ← primeFieldFrobenius_naturality, Over.comp_left, ← Category.assoc _ _ A.pole.left,
        ← Category.assoc, h₂]
    · simp
  have hf : y ∈ Set.range f := by
    rw [Scheme.Pullback.range_fst]
    exact hy
  obtain ⟨z, rfl⟩ := hf
  exact ⟨(f ≫ pullback.snd X.hom S.hom) z, by
    rw [← Scheme.Hom.comp_apply, Category.assoc, eq]⟩

end Helpers

/-- **Partial Frobenius modification over a proper scheme.** Let $p$ be a prime, $X$ and $S$
$\mathbb{F}_p$-schemes with $X$ proper, $r \in \mathbb{N}$, and $A$ a right shtuka of rank $r$ on
$X \times S$ whose shifted pole graph $\mathrm{Frob}_X \circ \mathrm{pole}$ is disjoint from the
zero graph. Then the pushout module `A.rotationModule` is a vector bundle of rank $r$ (neither
smoothness, geometric connectedness, nor $r > 0$ is required).

Source: derived here. -/
public theorem partialFrobeniusModification_of_isProper
    (p : ℕ) [Fact p.Prime] (X S : PrimeFieldScheme p) [IsProper X.hom]
    (r : ℕ) (A : Shtuka p X S r)
    (hlegs : Disjoint (Set.range (graph A.rotationPole))
      (Set.range (graph A.zero))) : IsVectorBundle A.rotationModule r := by
  intro y
  have sq : IsPushout A.t ((Scheme.Modules.pullback (twist p X S)).map A.j)
      A.rotationJ A.rotationT := IsPushout.of_hasPushout _ _
  by_cases hy : y ∈ Set.range (graph A.zero)
  · have hp : twist p X S y ∈ away A.pole :=
      fun h ↦ Set.disjoint_left.mp hlegs (mem_shifted A y h) hy
    let V := away A.pole
    obtain ⟨U, hu, hle, ⟨e⟩⟩ := trivializeWithin A.bundle_E'
      (show y ∈ twist p X S ⁻¹ᵁ V from hp)
    let i := (product p X S).homOfLE hle ≫ (twist p X S ∣_ V)
    have hi : U.ι ≫ twist p X S = i ≫ V.ι := by
      simp [i, morphismRestrict_ι]
    have hj := offGraph A.j A.cokernel_j V (fun _ h ↦ h)
    have hmap : IsIso ((Scheme.Modules.pullback U.ι).map
        ((Scheme.Modules.pullback (twist p X S)).map A.j)) :=
      (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp U.ι (twist p X S) ≪≫
        Scheme.Modules.pullbackCongr hi ≪≫ (Scheme.Modules.pullbackComp i V.ι).symm) A.j).mpr
        ((Scheme.Modules.pullback i).map_isIso ((Scheme.Modules.pullback V.ι).map A.j))
    have := (sq.map (Scheme.Modules.pullback U.ι)).isIso_inl_of_isIso hmap
    exact ⟨U, hu, ⟨(asIso ((Scheme.Modules.pullback U.ι).map A.rotationJ)).symm ≪≫ e⟩⟩
  · obtain ⟨U, hu, hle, ⟨e⟩⟩ := trivializeWithin (pullbackBundle (twist p X S) A.bundle_E')
      (show y ∈ away A.zero from hy)
    have ht := offGraph A.t A.cokernel_t U (fun _ h ↦ hle h)
    have := (sq.map (Scheme.Modules.pullback U.ι)).isIso_inr_of_isIso ht
    exact ⟨U, hu, ⟨(asIso ((Scheme.Modules.pullback U.ι).map A.rotationT)).symm ≪≫ e⟩⟩

set_option linter.unusedVariables false in
/-- Partial Frobenius at the pole: let $p$ be a prime, $X$ an $\mathbb{F}_p$-scheme that is proper,
smooth of relative dimension one and geometrically connected, $S$ a smooth $\mathbb{F}_p$-scheme,
$r > 0$, and $A$ a right shtuka of rank $r$ on $X \times S$ (rank-$r$ vector bundles $E$, $E'$ with
injections $j : E \to E'$ and $t : (\mathrm{id} \times \mathrm{Frob}_S)^* E \to E'$ whose cokernels
are pushforwards of line bundles on $S$ along the graphs of the pole and the zero), such that the
graphs of the shifted pole $\mathrm{Frob}_X \circ \mathrm{pole}$ and of the zero are disjoint. Then
the pushout of $t$ and of $(\mathrm{id} \times \mathrm{Frob}_S)^* j$, the second bundle of the
rotated shtuka, is a vector bundle of rank $r$. -/
-- Retain `[SmoothOfRelativeDimension 1 X.hom]`, `[GeometricallyConnected X.hom]`, `[Smooth S.hom]`,
-- and `hr : 0 < r` to preserve the exact retired `WantedExt` target signature; see
-- `partialFrobeniusModification_of_isProper` for the general statement without those hypotheses.
@[nolint unusedArguments]
public theorem partialFrobeniusModification
    (p : ℕ) [Fact p.Prime] (X S : PrimeFieldScheme p)
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [Smooth S.hom]
    (r : ℕ) (hr : 0 < r) (A : Shtuka p X S r)
    (hlegs : Disjoint (Set.range (graph A.rotationPole))
      (Set.range (graph A.zero))) : IsVectorBundle A.rotationModule r
    :=
  partialFrobeniusModification_of_isProper p X S r A hlegs

end WantedExt.AlgebraicGeometry.ShtukaPartialFrobenius
