/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.PerfectDGModuleModels
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Upper cohomological bounds for one-sided twisted objects

For a DG functor from twisted sums of shifts to complexes of modules, suppose that
each original object has image with cohomology bounded above. Then every one-sided
object has image with cohomology bounded above. We separate a summand of maximal
level using the restriction maps of the twisted object. The projection onto this
summand is closed. A graded section suffices to lift a primitive of a projected cycle.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.PerfectDGModuleModels

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {k : Type u} [CommRing k] {Y : Type v} [DGCategory k Y]

/-- All sufficiently high closed morphisms from `U` to `X` are boundaries. -/
private def boundedHom (k : Type u) [CommRing k] {Y : Type v} [DGCategory k Y] (U X : Y) :=
  ∃ b : ℤ, ∀ n : ℤ, b < n → ∀ z : DGHom k (n + 1) U X, dgDifferential k (n + 1) z = 0 →
    ∃ y : DGHom k n U X, dgDifferential k n y = z

variable {U X P Q : Y}

private lemma d_post {p n m : ℤ} (z : DGHom k n U X) {f : DGHom k p X P}
    (hf : dgDifferential k p f = 0) (h : n + p = m) :
    dgDifferential k m (dgComp k z f h) =
      dgComp k (dgDifferential k n z) f (by omega) := by
  rw [dgDifferential_dgComp, hf, dgComp_zero, smul_zero, add_zero]

private lemma boundedHom.retract {C : Type w} [DGCategory k C]
    (F : EnrichedFunctor (Cochains k) C Y) {A B : C} {t : ℤ}
    {i : DGHom k t A B} {r : DGHom k (-t) B A}
    (hi : dgDifferential k t i = 0) (hr : dgDifferential k (-t) r = 0)
    (hir : dgComp k i r (add_neg_cancel t) = dgId k A)
    (hb : boundedHom k U (F.obj B)) : boundedHom k U (F.obj A) := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨b - t, fun n hn z hz ↦ ?_⟩
  have hi' := F.dgDifferential_dgMap_eq_zero hi
  have hr' := F.dgDifferential_dgMap_eq_zero hr
  obtain ⟨y, hy⟩ := hb (n + t) (by omega)
    (dgComp k z (F.dgMap t i) (by omega)) (by rw [d_post _ hi', hz, zero_dgComp])
  refine ⟨dgComp k y (F.dgMap (-t) r) (by omega), ?_⟩
  rw [d_post _ hr', hy, dgComp_assoc k _ _ _ _ (add_neg_cancel t) (by omega),
    ← F.dgMap_dgComp, hir, F.dgMap_dgId, dgComp_dgId]

private lemma boundedHom.extension {i : DGHom k 0 P X} {q : DGHom k 0 X Q}
    {p : DGHom k 0 X P} {j : DGHom k 0 Q X}
    (hi : dgDifferential k 0 i = 0) (hq : dgDifferential k 0 q = 0)
    (hip : dgComp k i p (add_zero 0) = dgId k P)
    (hjq : dgComp k j q (add_zero 0) = dgId k Q)
    (ht : dgComp k p i (add_zero 0) + dgComp k q j (add_zero 0) = dgId k X)
    (hP : boundedHom k U P) (hQ : boundedHom k U Q) : boundedHom k U X := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  refine ⟨max a b, fun n hn z hz ↦ ?_⟩
  obtain ⟨v, hv⟩ := hb n (by omega) (dgComp k z q (add_zero _))
    (by rw [d_post _ hq, hz, zero_dgComp])
  let w := dgComp k v j (add_zero n)
  let u := z - dgDifferential k n w
  have hu : dgDifferential k (n + 1) u = 0 := by
    unfold u
    rw [map_sub, hz, dgDifferential_dgDifferential, sub_zero]
  have huq : dgComp k u q (add_zero _) = 0 := by
    unfold u
    rw [sub_eq_add_neg, add_dgComp, neg_dgComp, ← d_post w hq (add_zero n)]
    unfold w
    rw [dgComp_assoc k _ _ _ _ (add_zero 0) (by omega), hjq, dgComp_dgId, hv, add_neg_cancel]
  have hui : dgComp k (dgComp k u p (add_zero _)) i (add_zero _) = u := by
    rw [dgComp_assoc k _ _ _ _ (add_zero 0) (by omega)]
    have e := congrArg (fun f ↦ dgComp k u f (add_zero _)) ht
    rw [dgComp_add, ← dgComp_assoc k _ q j (add_zero _) _ (by omega), huq,
      zero_dgComp, add_zero, dgComp_dgId] at e
    exact e
  have hup : dgDifferential k (n + 1) (dgComp k u p (add_zero _)) = 0 := by
    have e := congrArg (dgDifferential k (n + 1)) hui
    rw [d_post _ hi, hu] at e
    have e' := congrArg (fun x ↦ dgComp k x p (add_zero _)) e
    rw [dgComp_assoc k _ _ _ _ (add_zero 0) (by omega), hip, dgComp_dgId, zero_dgComp] at e'
    exact e'
  obtain ⟨v', hv'⟩ := ha n (by omega) _ hup
  refine ⟨dgComp k v' i (add_zero n) + w, ?_⟩
  rw [map_add, d_post _ hi, hv', hui]
  exact sub_add_cancel _ _

section Cells

open DGTwistedObject

variable {E : DGCat k} (F : EnrichedFunctor (Cochains k) (TwistedCells E) Y)

private lemma bounded_extension {A B : TwistedCells E} {g : DGHom k 1 B A}
    (hg : dgDifferential k 1 g = 0)
    (hA : boundedHom k U (F.obj A)) (hB : boundedHom k U (F.obj B)) :
    boundedHom k U (F.obj (extension A B g hg)) := by
  refine boundedHom.extension
    (F.dgDifferential_dgMap_eq_zero (dgDifferential_extensionInl k hg))
    (F.dgDifferential_dgMap_eq_zero (dgDifferential_extensionSnd k hg))
    (p := F.dgMap 0 (extensionFst k hg)) (j := F.dgMap 0 (extensionInr k hg))
    ?_ ?_ ?_ hA hB
  · rw [← F.dgMap_dgComp, dgComp_extensionInl_extensionFst, F.dgMap_dgId]
  · rw [← F.dgMap_dgComp, dgComp_extensionInr_extensionSnd, F.dgMap_dgId]
  · rw [← F.dgMap_dgComp, ← F.dgMap_dgComp, ← map_add, extension_total, F.dgMap_dgId]

private lemma bounded_single (base : ∀ x : E, boundedHom k U (F.obj ((rawCellEmbedding E).obj x)))
    (A : DGAdditiveClosure (DGShiftClosure E)) [Subsingleton A.ι] :
    boundedHom k U (F.obj (ofObj k A)) := by
  let G := (DGTwistedObject.embedding k).comp (Cochains k) F
  rcases isEmpty_or_nonempty A.ι with he | hi
  · have h : dgId k A = 0 := DGAdditiveClosure.dgHom_ext k fun i ↦ isEmptyElim i
    have h' := G.dgMap_dgId A
    rw [h, map_zero] at h'
    change boundedHom k U (G.obj A)
    refine ⟨0, fun n _ z _ ↦ ⟨0, ?_⟩⟩
    rw [map_zero, ← dgComp_dgId k z, ← h', dgComp_zero]
  · obtain ⟨i⟩ := hi
    apply boundedHom.retract G (DGAdditiveClosure.dgDifferential_proj k A i)
      (DGAdditiveClosure.dgDifferential_single k A i)
      (DGAdditiveClosure.dgComp_proj_single_of_subsingleton k A i)
    let H := (DGAdditiveClosure.embedding k).comp (Cochains k) G
    change boundedHom k U (H.obj (A.X i))
    generalize A.X i = S
    obtain ⟨x, t⟩ := S
    have e : (⟨x, t⟩ : DGShiftClosure E) =
        (DGShiftClosure.shiftFunctor k t).obj ⟨x, 0⟩ := by
      change _ = (⟨x, 0 + t⟩ : DGShiftClosure E)
      rw [zero_add]
    rw [e]
    exact boundedHom.retract H (DGShiftClosure.dgDifferential_fromShift k ⟨x, 0⟩ t)
      (DGShiftClosure.dgDifferential_toShift k ⟨x, 0⟩ t)
      (DGShiftClosure.dgComp_fromShift_toShift k ⟨x, 0⟩ t) (base x)

private lemma bounded_cell (base : ∀ x : E, boundedHom k U (F.obj ((rawCellEmbedding E).obj x)))
    (A : TwistedCells E) (ha : A.IsOneSided) : boundedHom k U (F.obj A) := by
  classical
  induction A using WellFounded.induction
      (measure (fun X : TwistedCells E ↦ Fintype.card X.obj.ι)).wf with
  | h A ih =>
    obtain ⟨l, hl⟩ := (isOneSided_iff A).mp ha
    rcases isEmpty_or_nonempty A.obj.ι with he | hn
    · have hz : A.twist = 0 := DGAdditiveClosure.dgHom_ext k fun i ↦ isEmptyElim i
      rw [eq_ofObj_of_twist_eq_zero k hz]
      exact bounded_single F base _
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
    let low (i : A.obj.ι) := i ≠ a
    have cut : ∀ i j, low i → ¬low j → DGAdditiveClosure.dgHomEquiv k _ _ 1 A.twist i j = 0 := by
      intro i j _ hj
      obtain rfl : j = a := not_not.mp hj
      exact hl i j (ha i (Finset.mem_univ _))
    let L := A.restrict low (dgComp_twist_eq_zero_left cut)
    let H := A.restrict (fun i ↦ ¬low i) (dgComp_twist_eq_zero_right cut)
    have hL : boundedHom k U (F.obj L) := by
      apply ih L (Fintype.card_subtype_lt (p := low) (x := a) (fun h ↦ h rfl))
      refine (isOneSided_iff L).mpr ⟨fun i ↦ l i, fun i j hij ↦ ?_⟩
      unfold L
      rw [dgHomEquiv_twist_restrict]
      exact hl i j hij
    have hH : boundedHom k U (F.obj H) := by
      have : Subsingleton H.obj.ι := ⟨fun i j ↦
        Subtype.ext ((not_not.mp i.property).trans (not_not.mp j.property).symm)⟩
      have hz : H.twist = 0 := by
        apply DGAdditiveClosure.dgHom_ext k
        intro i j
        rw [Subsingleton.elim i j, map_zero, Pi.zero_apply, Pi.zero_apply]
        unfold H
        rw [dgHomEquiv_twist_restrict]
        exact hl j j le_rfl
      rw [eq_ofObj_of_twist_eq_zero k hz]
      exact bounded_single F base _
    exact boundedHom.retract F (dgDifferential_toExtensionRestrict cut)
      (dgDifferential_ofExtensionRestrict cut) (dgComp_toExtensionRestrict_ofExtensionRestrict cut)
      (bounded_extension F (dgDifferential_restrictHom cut) hL hH)

end Cells

private abbrev source (k : Type u) [CommRing k] : Cochains k :=
  (CochainComplex.singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k)

private def evalSingle (K : Cochains k) (n : ℤ) :
    DGHom k n (source k) K ≃ₗ[k] K.X n :=
  (Cochain.fromSingleLinearEquiv (X := ModuleCat.of k k) (K := K) (zero_add n)).trans
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k (K.X n)))

private lemma evalSingle_d (K : Cochains k) (n : ℤ) (f : DGHom k n (source k) K) :
    evalSingle K (n + 1) (dgDifferential k n f) = (K.d n (n + 1)).hom (evalSingle K n f) := by
  obtain ⟨φ, rfl⟩ := Cochain.fromSingleMk_surjective
    (X := ModuleCat.of k k) (K := K) f n (zero_add n)
  rw [dgDifferential_linearHomComplex, Cochain.δ_fromSingleMk _ _ _ _ (zero_add (n + 1))]
  change (Cochain.fromSingleEquiv (zero_add (n + 1)) (Cochain.fromSingleMk
      (φ ≫ K.d n (n + 1)) (K := K) (zero_add (n + 1)))).hom 1 =
    (K.d n (n + 1)).hom ((Cochain.fromSingleEquiv (zero_add n)
      (Cochain.fromSingleMk (K := K) φ (zero_add n))).hom 1)
  rw [Cochain.fromSingleEquiv_fromSingleMk, Cochain.fromSingleEquiv_fromSingleMk]
  rfl

private lemma boundedHom_iff (K : Cochains k) :
    boundedHom k (source k) K ↔ ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero (K.homology n) := by
  have criterion (n : ℤ) : IsZero (K.homology (n + 1)) ↔
      ∀ z : DGHom k (n + 1) (source k) K, dgDifferential k (n + 1) z = 0 →
        ∃ y : DGHom k n (source k) K, dgDifferential k n y = z := by
    rw [← K.exactAt_iff_isZero_homology, K.exactAt_iff' n (n + 1) (n + 1 + 1)
      (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    change (∀ x : K.X (n + 1), (K.d _ (n + 1 + 1)).hom x = 0 →
      ∃ y : K.X n, (K.d _ (n + 1)).hom y = x) ↔ _
    rw [(evalSingle K (n + 1)).surjective.forall]
    simp only [← evalSingle_d, EmbeddingLike.map_eq_zero_iff]
    refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
    rw [(evalSingle K n).surjective.exists]
    simp only [← evalSingle_d, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    exact (criterion m).mpr (hb m (by omega))
  · rintro ⟨b, hb⟩
    exact ⟨b, fun n hn ↦ (criterion n).mp (hb _ (by omega))⟩

/-- A DG functor on twisted sums of shifts whose values on the original objects
have cohomology bounded above has this property on each one-sided twisted object.
The bound may depend on the object. -/
lemma bounded_twisted {E : DGCat k} (F : EnrichedFunctor (Cochains k) (TwistedCells E) (Cochains k))
    (base : ∀ x : E, ∃ b : ℤ, ∀ n : ℤ, b < n →
      IsZero ((F.obj ((rawCellEmbedding E).obj x)).homology n))
    (A : TwistedCells E) (ha : A.IsOneSided) :
    ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((F.obj A).homology n) :=
  (boundedHom_iff _).mp (bounded_cell F (fun x ↦ (boundedHom_iff _).mpr (base x)) A ha)

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
