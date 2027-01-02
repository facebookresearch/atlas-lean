/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResiduePointFieldSplitting

/-!
# Splitting the geometric lifts of a finite extension

Use the embeddings into one algebraically closed field to label the components.
After a finite separable extension each label determines a lift at every geometric
point, even if the original extension is inseparable.
-/

public section
namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality

variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Module.Finite k L]
  [Algebra k Ω] [IsAlgClosed Ω]

private theorem pureLift {K B : Type} [Field K] [Field B] [Algebra K B]
    [IsPurelyInseparable K B] (a : Spec (.of Ω) ⟶ Spec (.of K)) :
    ∃! b : Spec (.of Ω) ⟶ Spec (.of B), b ≫ Spec.algebraMap K B = a := by
  obtain ⟨r, rfl⟩ := Spec.map_surjective a
  let : Algebra K Ω := r.hom.toAlgebra
  let e := (Spec.homEquivAlgHom (R := K) (A := B) (B := Ω)).symm
  let b := e IsAlgClosed.lift
  exact ⟨b.val, b.property, fun c h =>
    congrArg Subtype.val (e.surjective.subsingleton.elim (⟨c, h⟩) b)⟩

/-- For a finite extension L/k and algebraically closed Ω over k, there is a
finite separable subfield F of Ω/k such that every intermediate field V
containing F carries the restrictions to the separable part of all k-embeddings
of L in Ω. The restrictions are morphisms of spectra over k. -/
theorem splittingSubfield (k L Ω : Type) [Field k] [Field L] [Field Ω]
    [Algebra k L] [Module.Finite k L] [Algebra k Ω] [IsAlgClosed Ω] :
    ∃ F : IntermediateField k Ω, Module.Finite k F ∧ Algebra.IsSeparable k F ∧
      ∀ V : IntermediateField k Ω, F ≤ V →
        ∀ s : Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω),
        ∃ b : Spec (.of V) ⟶ Spec (.of (separableClosure k L)),
          Spec.algebraMap V Ω ≫ b = s.val ≫ Spec.algebraMap (separableClosure k L) L ∧
          b ≫ Spec.algebraMap k (separableClosure k L) = Spec.algebraMap k V := by
  let K := separableClosure k L
  let E (σ : K →ₐ[k] Ω) := σ.fieldRange
  have hf (σ : K →ₐ[k] Ω) : Module.Finite k (E σ) :=
    Module.Finite.of_surjective σ.equivFieldRange.toLinearEquiv.toLinearMap
      σ.equivFieldRange.surjective
  have hs (σ : K →ₐ[k] Ω) : Algebra.IsSeparable k (E σ) := by
    apply (le_separableClosure_iff ..).mp
    rintro _ ⟨a, rfl⟩
    exact IsSeparable.map σ σ.injective (Algebra.IsSeparable.isSeparable k a)
  refine ⟨⨆ σ, E σ, inferInstance, inferInstance, ?_⟩
  intro V hV s
  have h : (s.val ≫ Spec.algebraMap K L) ≫ Spec.algebraMap k K = Spec.algebraMap k Ω := by
    rw [Category.assoc, show Spec.algebraMap K L ≫ Spec.algebraMap k K = Spec.algebraMap k L by
      simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq], s.property]
  let σ : K →ₐ[k] Ω := Spec.homEquivAlgHom ⟨_, h⟩
  let τ := σ.codRestrict V.toSubalgebra (fun a =>
    (le_trans (le_iSup E σ) hV) (show σ a ∈ E σ from ⟨a, rfl⟩))
  exact ⟨_, (Spec.map_comp _ _).symm.trans (Spec.map_preimage _),
    ((Spec.homEquivAlgHom (R := k) (A := K) (B := V)).symm τ).property⟩

variable {V : Type} [Field V] [Algebra k V]
local notation "Kₛ" => separableClosure k L
local notation "ιₗ" => Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω)

/-- Let L/k be finite and Ω algebraically closed over k. Suppose given
a map Spec Ω → Spec V for a field V over k and k-maps from Spec V to the
spectrum of the separable part of L/k realizing the restrictions of all
lifts through Spec L. At every lift to Spec V of a geometric point of Spec k
the same labels identify its lifts through Spec L bijectively. -/
theorem relabelFieldLifts (t : Spec (.of Ω) ⟶ Spec (.of V))
    (b : ιₗ → (Spec (.of V) ⟶ Spec (.of Kₛ)))
    (ht : ∀ s, t ≫ b s = s.val ≫ Spec.algebraMap Kₛ L)
    (hb : ∀ s, b s ≫ Spec.algebraMap k Kₛ = Spec.algebraMap k V)
    {Ω' : Type} [Field Ω'] [IsAlgClosed Ω']
    (p : Spec (.of Ω') ⟶ Spec (.of k)) (u : Spec (.of Ω') ⟶ Spec (.of V))
    (hu : u ≫ Spec.algebraMap k V = p) :
    ∃ e : ιₗ ≃ Lifts (Spec.algebraMap k L) p, ∀ s,
      (e s).val ≫ Spec.algebraMap Kₛ L = u ≫ b s := by
  have hK : Spec.algebraMap Kₛ L ≫ Spec.algebraMap k Kₛ = Spec.algebraMap k L := by
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  choose r hr using fun s => (pureLift (u ≫ b s) (B := L)).exists
  let g (s : ιₗ) : Lifts (Spec.algebraMap k L) p :=
    ⟨r s, by rw [← hK, ← Category.assoc, hr, Category.assoc, hb, hu]⟩
  have hg : Function.Injective g := by
    have := Flat.epi_of_flat_of_surjective u
    intro s s' h
    have h' : r s = r s' := congrArg Subtype.val h
    have hbs : b s = b s' := (cancel_epi u).mp (by rw [← hr, ← hr, h'])
    apply Subtype.ext
    exact (pureLift (t ≫ b s') (B := L)).unique (by rw [← ht, hbs]) (ht s').symm
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  let : Algebra k Ω' := φ.hom.toAlgebra
  change Function.Injective (g : ιₗ → Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω')) at hg
  let e := Spec.homEquivAlgHom (R := k) (A := L) (B := Ω')
  have : Finite (Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω')) := Finite.of_equiv _ e.symm
  have hc : Nat.card ιₗ = Nat.card (Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω')) := by
    exact (Nat.card_congr (Spec.homEquivAlgHom (R := k) (A := L) (B := Ω))).trans
      (((Field.finSepDegree_eq_of_isAlgClosed k L Ω).symm.trans
        (Field.finSepDegree_eq_of_isAlgClosed k L Ω')).trans (Nat.card_congr e).symm)
  exact ⟨Equiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr ⟨hg, hc⟩), hr⟩

/-- Let L/k be finite and Ω algebraically closed over k. Suppose a finite
separable intermediate field V of Ω/k is equipped with k-embeddings of the
separable part of L/k realizing the restriction of each k-embedding of L
in Ω. The base change of Spec L to Spec V has open field components with
those labels. For each geometric point of Spec V, the induced lifts factor
through exactly their corresponding components. -/
theorem fieldComponents (V : IntermediateField k Ω) [Module.Finite k V]
    [Algebra.IsSeparable k V]
    (b : ιₗ → (Spec (.of V) ⟶ Spec (.of Kₛ)))
    (ht : ∀ s, Spec.algebraMap V Ω ≫ b s = s.val ≫ Spec.algebraMap Kₛ L)
    (hb : ∀ s, b s ≫ Spec.algebraMap k Kₛ = Spec.algebraMap k V) :
    let f := Spec.algebraMap k L
    let U := @Scheme.Etale.mk _ _ (Spec.algebraMap k V) (etaleSpecOfSeparable k V)
    ∃ (C : ιₗ → (Spec (.of L)).Etale) (d : ∀ s, C s ⟶ (baseChange f).obj U),
      (∀ s, IsOpenImmersion (d s).left) ∧
      (∀ s, ∃ (H : Type) (_ : Field H), Nonempty (Spec (.of H) ≅ (C s).left)) ∧
      (∀ s, ∃ v : Spec (.of Ω) ⟶ (C s).left,
        v ≫ (d s).left ≫ pullback.fst U.hom f = Spec.algebraMap V Ω ∧
        v ≫ (d s).left ≫ pullback.snd U.hom f = s.val) ∧
      ∀ (B : Type) [Field B] [IsAlgClosed B] (p : Spec (.of B) ⟶ Spec (.of k))
        (t : GeometricLift p U), ∃ e : ιₗ ≃ Lifts f p, ∀ s r,
          (∃ v : Spec (.of B) ⟶ (C s).left,
            v ≫ (d s).left = (pulledLift f p r U t).left) ↔ r = e s := by
  intro f U
  let a := Spec.algebraMap Kₛ L
  let j := Spec.algebraMap k Kₛ
  have : Etale j := etaleSpecOfSeparable k Kₛ
  have ha : a ≫ j = f := by
    simp only [a, j, f, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have het (s : ιₗ) : Etale (b s) := by
    have : Etale (b s ≫ j) := by rw [hb]; exact etaleSpecOfSeparable k V
    exact Etale.of_comp (b s) j
  let C (s : ιₗ) := Scheme.Etale.mk (pullback.snd (b s) a)
  let D (s : ιₗ) := pullback.map (b s) a (Spec.algebraMap k V) f (𝟙 _) (𝟙 _) j
    (by simpa using hb s) (by simpa using ha)
  let d (s : ιₗ) : C s ⟶ (baseChange f).obj U :=
    MorphismProperty.Over.homMk (D s) (by
      change D s ≫ pullback.snd _ _ = pullback.snd _ _
      simp [D])
  refine ⟨C, d, fun s => openImmersionOfEtaleBase (b s) a j (hb s) ha,
    fun s => pureComponentSpec (b s), ?_, ?_⟩
  · intro s
    refine ⟨pullback.lift (Spec.algebraMap V Ω) s.val (ht s), ?_, ?_⟩
    · change _ ≫ D s ≫ pullback.fst _ _ = _
      simp [D]
    · change _ ≫ D s ≫ pullback.snd _ _ = _
      simp [D]
  · intro B _ _ p t
    obtain ⟨e, he⟩ := relabelFieldLifts (Spec.algebraMap V Ω) b ht hb p t.left t.w
    let w : Spec (.of B) ⟶ Spec (.of V) := t.left
    have hw (r : Lifts f p) : w ≫ Spec.algebraMap k V = r.val ≫ f :=
      t.w.trans r.property.symm
    refine ⟨e, fun s r => ?_⟩
    constructor
    · rintro ⟨v, hv⟩
      change Spec (.of B) ⟶ pullback (b s) a at v
      change v ≫ D s = pullback.lift w r.val (hw r) at hv
      have hv₁ : v ≫ pullback.fst (b s) a = t.left := by
        simpa [D] using congrArg (· ≫ pullback.fst (Spec.algebraMap k V) f) hv
      have hv₂ : v ≫ pullback.snd (b s) a = r.val := by
        simpa [D] using congrArg (· ≫ pullback.snd (Spec.algebraMap k V) f) hv
      apply Subtype.ext
      apply (pureLift (t.left ≫ b s) (B := L)).unique _ (he s)
      rw [← hv₂, ← hv₁]
      exact (Category.assoc ..).trans ((congrArg (v ≫ ·) pullback.condition.symm).trans
        (Category.assoc ..).symm)
    · rintro rfl
      have hl : w ≫ b s = (e s).val ≫ a := (he s).symm
      refine ⟨pullback.lift w (e s).val hl, ?_⟩
      change pullback.lift w (e s).val hl ≫ D s = pullback.lift w (e s).val (hw _)
      apply pullback.hom_ext <;> simp [D]

/-- For a finite extension L/k and a geometric lift over k into an étale
test, combine `fieldEtaleRefinement` and `splittingSubfield`. The resulting
pointed finite separable refinement can contain any prescribed finite
separable subfield R of the geometric field Ω over k. -/
theorem pointedSplittingField (L : Type) [Field L] [Algebra k L] [Module.Finite k L]
    {U : (Spec (.of k)).Etale} (t : GeometricLift (Spec.algebraMap k Ω) U)
    (R : IntermediateField k Ω) [Module.Finite k R] [Algebra.IsSeparable k R] :
    ∃ (V : IntermediateField k Ω) (_ : Module.Finite k V) (_ : Algebra.IsSeparable k V),
      R ≤ V ∧
      ∃ i : @Scheme.Etale.mk _ _ (Spec.algebraMap k V) (etaleSpecOfSeparable k V) ⟶ U,
        Spec.algebraMap V Ω ≫ i.left = t.left ∧
        ∀ s : Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω),
          ∃ b : Spec (.of V) ⟶ Spec (.of (separableClosure k L)),
            Spec.algebraMap V Ω ≫ b = s.val ≫ Spec.algebraMap (separableClosure k L) L ∧
            b ≫ Spec.algebraMap k (separableClosure k L) = Spec.algebraMap k V := by
  obtain ⟨E, he, he', u, hu⟩ := fieldEtaleRefinement U t.left t.w
  obtain ⟨D, hd, hd', hD⟩ := splittingSubfield k L Ω
  let V := E ⊔ D ⊔ R
  have hEV : E ≤ V := le_sup_left.trans le_sup_left
  have hDV : D ≤ V := le_sup_right.trans le_sup_left
  let r := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEV).toRingHom)
  have heq : Spec.algebraMap V Ω ≫ r = Spec.algebraMap E Ω := (Spec.map_comp _ _).symm
  have hv : Spec.algebraMap V Ω ≫ (r ≫ u) = t.left := by rw [← Category.assoc, heq, hu]
  have := Flat.epi_of_flat_of_surjective (Spec.algebraMap V Ω)
  refine ⟨V, inferInstance, inferInstance, le_sup_right,
    MorphismProperty.Over.homMk (r ≫ u) ?_, hv, hD V hDV⟩
  apply (cancel_epi (Spec.algebraMap V Ω)).mp
  change Spec.algebraMap V Ω ≫ (r ≫ u) ≫ U.hom =
    Spec.algebraMap V Ω ≫ Spec.algebraMap k V
  rw [← Category.assoc, hv]
  refine t.w.trans ?_
  change Spec.algebraMap k Ω = Spec.algebraMap V Ω ≫ Spec.algebraMap k V
  simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
