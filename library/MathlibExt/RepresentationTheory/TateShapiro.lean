/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindLowDegree
import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindNegative
import MathlibExt.RepresentationTheory.Homological.TateCohomology.FiniteIndexChangeOfGroup

/-!
# Shapiro's lemma for Tate cohomology

For a commutative ring `k`, a finite group `G`, and a subgroup `H`, coinduction induces natural
isomorphisms on Tate cohomology in every integer degree `n` commuting with connecting
homomorphisms and agreeing with ordinary group-cohomology Shapiro in positive degrees (established
by dimension shifting from positive degrees via projective presentations).

## References

* [J. S. Milne, *Class Field Theory* (Ch. II, §3, p. 79)][milne2020classfield]
  (not read; unverified).
-/

universe u

namespace MathlibExt.RepresentationTheory.TateShapiroWanted

open CategoryTheory

noncomputable section

open Limits Rep TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

-- Point masses generate the representation coinduced from the trivial subgroup.
open Classical in
private def singleOne (B : Rep.{u} k (⊥ : Subgroup G)) : B →ₗ[k] coind (⊥ : Subgroup G).subtype B :=
  (LinearMap.single k (fun _ : G => ↑B) (1 : G)).codRestrict (B.ρ.coindV (⊥ : Subgroup G).subtype)
    fun b (h : (⊥ : Subgroup G)) x => by simp [Subsingleton.elim h 1]

-- In the coinvariants every point mass may be translated back to the identity.
-- Its coefficient there is the sum of the values of the original function.
private lemma ker_norm_bot (B : Rep.{u} k (⊥ : Subgroup G))
    (f : coind (⊥ : Subgroup G).subtype B) (hf : (coind _ B).ρ.norm f = 0) :
    f ∈ Representation.Coinvariants.ker (coind (⊥ : Subgroup G).subtype B).ρ := by
  classical
  let A := coind (⊥ : Subgroup G).subtype B
  have expand : f = ∑ g : G, A.ρ g⁻¹ (singleOne B (f.1 g)) := by
    apply Subtype.ext
    funext x
    change f.1 x = (∑ g : G, A.ρ g⁻¹ (singleOne B (f.1 g)) : B.ρ.coindV _).1 x
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    change f.1 x = ∑ g : G, Pi.single (M := fun _ : G => ↑B) 1 (f.1 g) (x * g⁻¹)
    simp [Pi.single_apply, mul_inv_eq_one]
  have hs : ∑ g : G, f.1 g = 0 := by
    have e := congrArg (fun z : A => z.1 1) hf
    simp only [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply] at e
    change (∑ g : G, f.1 (1 * g)) = 0 at e
    simpa using e
  change f ∈ Representation.Coinvariants.ker A.ρ
  rw [← Representation.Coinvariants.mk_eq_zero, expand, map_sum]
  simp only [Representation.Coinvariants.mk_self_apply]
  rw [← map_sum, ← map_sum, hs, map_zero, map_zero]

private lemma negOne_vanish (B : Rep.{u} k (⊥ : Subgroup G)) :
    IsZero (tateCohomology (coind (⊥ : Subgroup G).subtype B) (-1)) := by
  let A := coind (⊥ : Subgroup G).subtype B
  let S := ShortComplex.mk (groupHomology.d₁₀ A) A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)
  have e : (tateComplex A).sc' (-2) (-1) 0 ≅ S :=
    ShortComplex.isoMk (groupHomology.chainsIso₁ A) (groupHomology.chainsIso₀ A)
      (groupCohomology.cochainsIso₀ A) (groupHomology.comp_d₁₀_eq A) (by
        change _ = A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
        simp only [Rep.tateNorm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl)
  have hS : S.Exact := by
    apply (ShortComplex.moduleCat_exact_iff S).2
    intro x hx
    change x ∈ LinearMap.range (groupHomology.d₁₀ A).hom
    rw [groupHomology.range_d₁₀_eq_coinvariantsKer]
    exact ker_norm_bot B x hx
  exact ((S.exact_iff_isZero_homology).1 hS).of_iso
    ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso e)

private lemma zero_vanish {T : Type u} [Group T] [Fintype T] [Subsingleton T] (B : Rep.{u} k T) :
    IsZero (tateCohomology B 0) := by
  refine IsZero.of_iso ?_ (zeroBridge B)
  apply ((zeroSC B).exact_iff_isZero_homology).1
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro b _
  refine ⟨b, ?_⟩
  change B.ρ.norm b = b
  simp [Representation.norm, Fintype.sum_subsingleton _ (1 : T)]

private lemma bot_vanish (B : Rep.{u} k (⊥ : Subgroup G)) (n : ℤ) :
    IsZero (tateCohomology (coind (⊥ : Subgroup G).subtype B) n) := by
  classical
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (zero_vanish B).of_iso (coindIsoZero _ B)
    | succ n =>
      exact (isZero_groupCohomology_succ_of_subsingleton B n).of_iso
        (TateCohomology.coindIso _ B (n + 1) ≪≫ (isoGroupCohomology (n + 1)).app B)
  | negSucc n =>
    cases n with
    | zero => exact negOne_vanish B
    | succ n =>
      exact (isZero_groupHomology_succ_of_subsingleton B n).of_iso
        (coindIsoNeg _ B (n + 1) ≪≫ (isoGroupHomology _ (n + 1) rfl).app B)

-- The counit from a coinduced representation splits over a projective object.
private lemma projective_vanish (P : Rep.{u} k G) [Projective P] (n : ℤ) :
    IsZero (tateCohomology P n) := by
  classical
  let adj := coindResAdjunction k (⊥ : Subgroup G)
  let p := adj.counit.app P
  have hpEpi : Epi p := adj.counit_epi_of_R_faithful P
  let s := Projective.factorThru (𝟙 P) p
  have h : s ≫ p = 𝟙 P := Projective.factorThru_comp _ _
  let F := tateCohomologyFunctor (R := k) (G := G) n
  have hp : F.map p = 0 := (bot_vanish (Rep.res _ P) n).eq_zero_of_src _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj P) = 0
  rw [← F.map_id, ← h, F.map_comp, hp, comp_zero]

-- Use a projective presentation, without assuming the choice of presentation is functorial.
private abbrev cover (A : Rep.{u} k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (kernel.ι (Projective.π A)) (Projective.π A) (kernel.condition _)

omit [Fintype G] in
private lemma cover_exact (A : Rep.{u} k G) : (cover A).ShortExact :=
  ShortComplex.ShortExact.mk' ((cover A).exact_of_f_is_kernel (kernelIsKernel _))
    (inferInstanceAs (Mono (kernel.ι _))) (inferInstanceAs (Epi (Projective.π A)))

private def coverLift (A : Rep.{u} k G) {S : ShortComplex (Rep k G)} (hs : S.ShortExact)
    (f : A ⟶ S.X₃) : cover A ⟶ S := by
  have hgEpi := hs.epi_g
  have hfMono := hs.mono_f
  let b := Projective.factorThru (Projective.π A ≫ f) S.g
  have hb : b ≫ S.g = Projective.π A ≫ f := Projective.factorThru_comp _ _
  have hzero : ((cover A).f ≫ b) ≫ S.g = 0 := by
    rw [Category.assoc, hb, ← Category.assoc, (cover A).zero, zero_comp]
  exact ⟨hs.exact.lift _ hzero, b, f, hs.exact.lift_f _ _, hb⟩

private lemma delta_isIso {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact)
    (hp : Projective S.X₂) (n : ℤ) : IsIso (δ hs n) := by
  have hδMono : Mono (δ hs n) :=
    (exact₃ hs n).mono_g ((projective_vanish S.X₂ n).eq_zero_of_src _)
  have hδEpi : Epi (δ hs n) :=
    (exact₁ hs n).epi_f ((projective_vanish S.X₂ (n + 1)).eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

variable (H : Subgroup G) [Fintype H]

private abbrev coindF := coindFunctor.{u} k H.subtype
private abbrev subTate (n : ℤ) := tateCohomologyFunctor (R := k) (G := H) n
private abbrev coindTate (n : ℤ) := coindF (k := k) H ⋙ tateCohomologyFunctor (R := k) (G := G) n
private abbrev Comparison (n : ℤ) := coindTate (k := k) H n ≅ subTate (k := k) H n

private abbrev mappedδ {S : ShortComplex (Rep.{u} k H)} (hs : S.ShortExact) (n : ℤ) :=
  δ (hs.map_of_exact (coindF H)) n

omit [Fintype G] in
private lemma cover_iso (A : Rep.{u} k H) (n : ℤ) : IsIso (δ (cover_exact A) n) :=
  delta_isIso _ (Projective.projective_over _) n

omit [Fintype H] in
private lemma mapped_cover_iso (A : Rep.{u} k H) (n : ℤ) : IsIso (mappedδ H (cover_exact A) n) := by
  classical
  apply delta_isIso
  exact (coindResAdjunction k H).map_projective _ (Projective.projective_over A)

-- Transport the comparison on the kernel back along the two connecting isomorphisms.
private def downApp (n : ℤ) (e : Comparison (k := k) H (n + 1)) (A : Rep.{u} k H) :
    (coindTate H n).obj A ≅ (subTate H n).obj A :=
  @asIso _ _ _ _ _ (mapped_cover_iso H A n) ≪≫ e.app (cover A).X₁ ≪≫
    (@asIso _ _ _ _ _ (cover_iso H A n)).symm

private lemma downApp_fac (n : ℤ) (e : Comparison (k := k) H (n + 1)) (A : Rep.{u} k H) :
    (downApp H n e A).hom ≫ δ (cover_exact A) n =
      mappedδ H (cover_exact A) n ≫ e.hom.app (cover A).X₁ := by
  simp [downApp]

-- Lift a map to the last term of any short exact sequence. Naturality upstairs then gives
-- both naturality of the comparison downstairs and compatibility with that sequence.
private lemma downApp_square (n : ℤ) (e : Comparison (k := k) H (n + 1)) {A : Rep.{u} k H}
    {S : ShortComplex (Rep k H)} (hs : S.ShortExact) (f : A ⟶ S.X₃) :
    (coindTate H n).map f ≫ mappedδ H hs n ≫ e.hom.app S.X₁ =
      (downApp H n e A).hom ≫ (subTate H n).map f ≫ δ hs n := by
  let l := coverLift A hs f
  have h₁ : mappedδ H (cover_exact A) n ≫ (coindTate H (n + 1)).map l.τ₁ =
      (coindTate H n).map f ≫ mappedδ H hs n :=
    δ_naturality _ _ ((coindF H).mapShortComplex.map l) n
  have h₂ : δ (cover_exact A) n ≫ (subTate H (n + 1)).map l.τ₁ = (subTate H n).map f ≫ δ hs n :=
    δ_naturality _ _ l n
  rw [← Category.assoc, ← h₁, Category.assoc, e.hom.naturality, ← h₂,
    ← reassoc_of% (downApp_fac H n e A)]

private def down (n : ℤ) (e : Comparison (k := k) H (n + 1)) : Comparison (k := k) H n :=
  NatIso.ofComponents (downApp H n e) fun {A B} f => by
    have hδIso := cover_iso H B n
    apply (cancel_mono (δ (cover_exact B) n)).1
    rw [Category.assoc, downApp_fac, Category.assoc]
    exact downApp_square H n e (cover_exact B) f

private abbrev Compatible (n : ℤ) (a : Comparison (k := k) H n)
    (b : Comparison (k := k) H (n + 1)) :=
  ∀ (S : ShortComplex (Rep.{u} k H)) (hs : S.ShortExact),
    mappedδ H hs n ≫ b.hom.app S.X₁ = a.hom.app S.X₃ ≫ δ hs n

private lemma down_compatible (n : ℤ) (e : Comparison (k := k) H (n + 1)) :
    Compatible H n (down H n e) e := by
  intro S hs
  have h := downApp_square H n e hs (𝟙 S.X₃)
  rw [(coindTate H n).map_id, (subTate H n).map_id, Category.id_comp, Category.id_comp] at h
  exact h

-- Replace the norm by zero. The resulting complex maps to either Tate complex by using
-- zero on chains and the appropriate comparison on cochains.
private def separated (A : Rep.{u} k G) : CochainComplex.ConnectData
    (groupHomology.inhomogeneousChains A) (groupCohomology.inhomogeneousCochains A) where
  d₀ := 0
  comp_d₀ := comp_zero
  d₀_comp := zero_comp

private def sepMap {A B : Rep.{u} k G} (f : A ⟶ B) :
    (separated A).cochainComplex ⟶ (separated B).cochainComplex :=
  (separated A).map (separated B) (groupHomology.chainsMap (.id G) f)
    (groupCohomology.cochainsMap (.id G) f) (by simp [separated])

private def sepSeq (S : ShortComplex (Rep.{u} k G)) :
    ShortComplex (CochainComplex (ModuleCat k) ℤ) :=
  ShortComplex.mk (sepMap S.f) (sepMap S.g) (by
    have h := (S.map (tateComplexFunctor k G)).zero
    ext i : 1
    cases i <;> exact HomologicalComplex.congr_hom h _)

private lemma sepSeq_exact {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact) :
    (sepSeq S).ShortExact := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (map_tateComplexFunctor_shortExact hs)
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  rintro (i | i)
  · exact h (.ofNat i)
  · exact h (.negSucc i)

private def toTate (A : Rep.{u} k G) : (separated A).cochainComplex ⟶ tateComplex A :=
  (separated A).map (tateComplexConnectData A) 0 (𝟙 _) (by simp [separated])

private def evaluation (A : Rep.{u} k H) :
    (separated (coind H.subtype A)).cochainComplex ⟶ tateComplex A :=
  (separated _).map (tateComplexConnectData A) 0 (groupCohomology.cochainsMap H.subtype
    ((resCoindAdjunction k H.subtype).counit.app A)) (by simp [separated])

private def incSeq (S : ShortComplex (Rep.{u} k G)) : sepSeq S ⟶ S.map (tateComplexFunctor k G) :=
  { τ₁ := toTate _, τ₂ := toTate _, τ₃ := toTate _
    comm₁₂ := by ext (i | i) : 1 <;> first | rfl | exact (zero_comp.trans comp_zero.symm)
    comm₂₃ := by ext (i | i) : 1 <;> first | rfl | exact (zero_comp.trans comp_zero.symm) }

private def evalSeq (S : ShortComplex (Rep.{u} k H)) :
    sepSeq (S.map (coindF H)) ⟶ S.map (tateComplexFunctor k H) :=
  { τ₁ := evaluation H _, τ₂ := evaluation H _, τ₃ := evaluation H _
    comm₁₂ := by ext (i | i) : 1 <;> first | rfl | exact (zero_comp.trans comp_zero.symm)
    comm₂₃ := by ext (i | i) : 1 <;> first | rfl | exact (zero_comp.trans comp_zero.symm) }

private def positive (n : ℕ) [NeZero n] : Comparison (k := k) H n :=
  NatIso.ofComponents (fun A => TateCohomology.coindIso H A n)
    (fun f => TateCohomology.coindIso_hom_naturality H f n)

open HomologicalComplex in
private lemma toTate_homology (A : Rep.{u} k G) (n : ℕ) [NeZero n] :
    homologyMap (toTate A) (n : ℤ) = ((separated A).homologyIsoPos n _ rfl).hom ≫
      ((isoGroupCohomology n).app A).inv := by
  rw [toTate, CochainComplex.ConnectData.homologyMap_map_of_eq_succ (n := n) (hmn := rfl),
    homologyMap_id, Category.id_comp]
  rfl

open HomologicalComplex in
private lemma evaluation_homology (A : Rep.{u} k H) (n : ℕ) [NeZero n] :
    homologyMap (toTate (coind H.subtype A)) (n : ℤ) ≫ (positive H n).hom.app A =
      homologyMap (evaluation H A) (n : ℤ) := by
  rw [toTate_homology, evaluation,
    CochainComplex.ConnectData.homologyMap_map_of_eq_succ (n := n) (hmn := rfl)]
  change (_ ≫ ((isoGroupCohomology n).app _).inv) ≫ (TateCohomology.coindIso H A n).hom =
    _ ≫ groupCohomology.map _ _ n ≫ ((isoGroupCohomology n).app A).inv
  simp only [TateCohomology.coindIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, groupCohomology.coindIso_hom_eq]

-- Both comparisons act on short exact sequences of complexes. In positive degrees the first
-- is invertible and the second is evaluation, so their ratio commutes with the boundary.
open HomologicalComplex in
private lemma positive_compatible (n : ℕ) [NeZero n] :
    Compatible H (n : ℤ) (positive (k := k) H n) (positive H (n + 1)) := by
  intro S hs
  let X := S.map (coindF H)
  have hX : X.ShortExact := hs.map_of_exact _
  let d := (sepSeq_exact hX).δ (n : ℤ) (n + 1) rfl
  have hi : d ≫ homologyMap (toTate X.X₁) ((n + 1 : ℕ) : ℤ) =
      homologyMap (toTate X.X₃) (n : ℤ) ≫ mappedδ H hs n :=
    HomologySequence.δ_naturality (incSeq X) _ _ _ _ rfl
  have he : d ≫ homologyMap (evaluation H S.X₁) ((n + 1 : ℕ) : ℤ) =
      homologyMap (evaluation H S.X₃) (n : ℤ) ≫ δ hs n :=
    HomologySequence.δ_naturality (evalSeq H S) _ _ _ _ rfl
  have hu : IsIso (homologyMap (toTate X.X₃) (n : ℤ)) := by
    rw [toTate_homology]
    exact Iso.isIso_hom (((separated X.X₃).homologyIsoPos n _ rfl) ≪≫
      ((isoGroupCohomology n).app X.X₃).symm)
  apply (cancel_epi (homologyMap (toTate X.X₃) (n : ℤ))).1
  erw [← Category.assoc, ← hi, Category.assoc, evaluation_homology H S.X₁ (n + 1), he,
    ← Category.assoc _ _ (δ hs n), evaluation_homology H S.X₃ n]
  rfl

-- Use the ordinary Shapiro comparison above zero and dimension shifting everywhere else.
private def family : (n : ℤ) → Comparison (k := k) H n
  | .ofNat (m + 1) => positive H (m + 1)
  | .ofNat 0 => down H 0 (family 1)
  | .negSucc m => down H (.negSucc m) (family (.negSucc m + 1))
termination_by n => (1 - n).toNat
decreasing_by
  · decide
  · simp
    omega

private lemma family_positive (n : ℕ) [NeZero n] :
    family (k := k) H (n : ℤ) = positive H n := by
  obtain _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  · change family H (.ofNat (n + 1)) = _
    rw [family]

private lemma family_compatible (n : ℤ) :
    Compatible H n (family (k := k) H n) (family H (n + 1)) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => rw [family]; exact down_compatible H 0 _
    | succ n =>
      change Compatible H _ (family H ((n + 1 : ℕ) : ℤ)) (family H ((n + 2 : ℕ) : ℤ))
      rw [family_positive, family_positive]
      exact positive_compatible H (n + 1)
  | negSucc n => rw [family]; exact down_compatible H _ _

end

open Classical in
/-- **Shapiro's lemma for Tate cohomology.** For a commutative ring `k`, a finite group `G`
and a subgroup `H`, coinduction gives isomorphisms
`sh : tateCohomology (Rep.coind H.subtype A) n ≅ tateCohomology A n`
for every `k`-linear representation `A` of `H` and every integer `n`. They are natural in `A`,
commute with the connecting homomorphisms of short exact sequences, and agree in positive
degrees with `groupCohomology.coindIso` through `TateCohomology.isoGroupCohomology`.
Since `H` has finite index, `Rep.indCoindIso` also identifies coinduction with induction.

Source: [J. S. Milne, *Class Field Theory*, version 4.03 (2020)
(Ch. II, §3, p. 79)][milne2020classfield] (not read; unverified). -/
public theorem shapiro (k G : Type u) [CommRing k] [Group G] [Fintype G]
    (H : Subgroup G) :
    ∃ sh : ∀ n : ℤ,
      Rep.coindFunctor.{u} k H.subtype ⋙ tateCohomologyFunctor (R := k) (G := G) n ≅
        tateCohomologyFunctor (R := k) (G := H) n,
      (∀ (S : ShortComplex (Rep.{u} k H)) (hS : S.ShortExact) (n : ℤ),
        TateCohomology.δ (hS.map_of_exact (Rep.coindFunctor k H.subtype)) n ≫
            ((sh (n + 1)).app S.X₁).hom =
          ((sh n).app S.X₃).hom ≫ TateCohomology.δ hS n) ∧
      (∀ (A : Rep.{u} k H) (n : ℕ) [NeZero n],
        ((sh n).app A).hom ≫
            ((TateCohomology.isoGroupCohomology (R := k) (G := H) n).app A).hom =
          ((TateCohomology.isoGroupCohomology (R := k) (G := G) n).app
            (Rep.coind H.subtype A)).hom ≫ (groupCohomology.coindIso A n).hom) := by
  classical
  refine ⟨family H, fun S hS n => family_compatible H n S hS, ?_⟩
  intro A n hn
  rw [family_positive]
  exact TateCohomology.coindIso_hom_comp_isoGroupCohomology_hom H A n

end MathlibExt.RepresentationTheory.TateShapiroWanted
