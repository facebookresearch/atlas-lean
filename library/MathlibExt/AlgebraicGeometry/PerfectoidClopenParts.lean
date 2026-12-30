/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
public import MathlibExt.RingTheory.UniformTatePair
import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.AlgebraicGeometry.PerfectoidRationalLocalization

/-!
# Clopen parts and disjoint unions of affine perfectoids

Let `e` be a nonzero idempotent of the ring of an affine perfectoid of characteristic `p`. The
quotient of the ring by `1 - e`, with the image of the plus ring, is again an affine perfectoid: the
part on which `e` is one. A map from a disjoint union of two affine perfectoids is étale when it is
étale on both parts.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory Topology
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

private lemma isOpenEmbedding_and_range {P M : Affine p} (T : Finset P.ring) (s : P.ring)
    (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring))
    (m : RingMap P.toHuberPair M.toHuberPair) (hf : FractionCondition p T s M.toHuberPair m)
    (hu : ∀ (C : HuberPair) (f : RingMap P.toHuberPair C), FractionCondition p T s C f →
      ∃! g : RingMap M.toHuberPair C, g.hom.comp m.hom = f.hom) :
    IsOpenEmbedding m.spa ∧ Set.range m.spa = rationalSet p P T s := by
  obtain ⟨v⟩ := nonempty_space M
  obtain ⟨D, rfl, rfl⟩ := exists_rationalModel P T s hT ⟨_, hf.spa_mem v⟩
  obtain ⟨i, rfl⟩ := D.exists_iso hf hu
  let e : Space p M ≃ₜ Space p D.affine :=
    { toFun := spaceMap p i.hom
      invFun := spaceMap p i.inv
      left_inv v := congrArg (fun k : M ⟶ M ↦ spaceMap p k v) i.hom_inv_id
      right_inv v := congrArg (fun k : D.affine ⟶ D.affine ↦ spaceMap p k v) i.inv_hom_id
      continuous_toFun := continuous_spaceMap p i.hom
      continuous_invFun := continuous_spaceMap p i.inv }
  change IsOpenEmbedding (D.map.spa ∘ e) ∧ Set.range (D.map.spa ∘ e) = _
  exact ⟨D.embedding.comp e.isOpenEmbedding, by rw [e.surjective.range_comp, D.range]⟩

/-- A pair with the universal property of a rational subset, as a rational model. -/
private def RationalModel.ofUniversal {P M : Affine p} (T : Finset P.ring) (s : P.ring)
    (hT : IsOpen (Ideal.span (T : Set P.ring) : Set P.ring))
    (m : RingMap P.toHuberPair M.toHuberPair) (hf : FractionCondition p T s M.toHuberPair m)
    (hu : ∀ (C : HuberPair) (f : RingMap P.toHuberPair C), FractionCondition p T s C f →
      ∃! g : RingMap M.toHuberPair C, g.hom.comp m.hom = f.hom) : RationalModel p P where
  numerators := T
  denominator := s
  open_ideal := hT
  affine := M
  map := m
  fractions := hf
  universal := hu
  embedding := (isOpenEmbedding_and_range T s hT m hf hu).1
  range := (isOpenEmbedding_and_range T s hT m hf hu).2

/-- The whole space as a rational subset. -/
@[expose] def RationalModel.self (T : Affine p) : RationalModel p T where
  numerators := {1}
  denominator := 1
  open_ideal := by simp
  affine := T
  map := 𝟙 T
  fractions := ⟨1, by simp, fun t ht ↦ by
    rw [Finset.mem_singleton.mp ht]
    simp⟩
  universal C f _ := ⟨f, RingHom.comp_id _, fun k hk ↦ RingMap.ext _ _
    ((RingHom.comp_id _).symm.trans hk)⟩
  embedding := Topology.IsOpenEmbedding.id
  range := by
    change Set.range id = _
    rw [Set.range_id]
    refine (Set.eq_univ_of_forall fun v ↦ ?_).symm
    refine show _ ∧ _ from ⟨v.1.relation.not_vle_one_zero, fun t ht ↦ ?_⟩
    rw [Finset.mem_singleton.mp ht]
    exact (v.1.relation.vle_total 1 1).elim id id

/-- The map `i` is the inclusion of the part of `U` on which the idempotent `e` is one: the ring of
`A` is the quotient of the ring of `U` by `1 - e`, with the image of the plus ring. -/
structure IsClopenPart {A U : Affine p} (i : A ⟶ U) (e : U.ring) : Prop where
  idem : e * e = e
  map_idem : i.hom e = 1
  surjective : Function.Surjective i.hom
  mul_eq_zero : ∀ x, i.hom x = 0 → e * x = 0
  mul_mem : ∀ x, i.hom x ∈ A.plus → e * x ∈ U.plus

namespace IsClopenPart

variable {A U : Affine p} {i : A ⟶ U} {e : U.ring} (h : IsClopenPart i e)

/-- Extension by zero of functions from a clopen part. -/
def extend : A.ring →ₙ+* U.ring :=
  have key (x : U.ring) : e * Function.surjInv h.surjective (i.hom x) = e * x := by
    rw [← sub_eq_zero, ← mul_sub]
    exact h.mul_eq_zero _ (by
      rw [map_sub, sub_eq_zero]
      exact Function.surjInv_eq h.surjective _)
  { toFun a := e * Function.surjInv h.surjective a
    map_mul' a b := by
      obtain ⟨x, rfl⟩ := h.surjective a
      obtain ⟨y, rfl⟩ := h.surjective b
      rw [← map_mul, key, key, key, mul_mul_mul_comm, h.idem]
    map_zero' := by rw [← map_zero i.hom, key, mul_zero]
    map_add' a b := by
      obtain ⟨x, rfl⟩ := h.surjective a
      obtain ⟨y, rfl⟩ := h.surjective b
      rw [← map_add, key, key, key, mul_add] }

/-- Extending the restriction of `x` by zero gives `e * x`. -/
theorem extend_hom (x : U.ring) : h.extend (i.hom x) = e * x := by
  rw [← sub_eq_zero]
  change e * _ - e * x = 0
  rw [← mul_sub]
  exact h.mul_eq_zero _ (by
    rw [map_sub, sub_eq_zero]
    exact Function.surjInv_eq h.surjective _)

private theorem hom_extend (a : A.ring) : i.hom (h.extend a) = a := by
  obtain ⟨x, rfl⟩ := h.surjective a
  rw [extend_hom, map_mul, h.map_idem, one_mul]

/-- The extension by zero of the function `1` is the idempotent `e`. -/
theorem extend_one : h.extend 1 = e := by
  rw [← map_one i.hom, extend_hom, mul_one]

/-- Extension by zero maps the plus ring of the clopen part into the plus ring of `U`. -/
theorem extend_mem {a : A.ring} (ha : a ∈ A.plus) : h.extend a ∈ U.plus := by
  obtain ⟨x, rfl⟩ := h.surjective a
  rw [extend_hom]
  exact h.mul_mem x ha

/-- Extension by zero from a clopen part is continuous. -/
theorem continuous_extend : Continuous h.extend := by
  refine continuous_of_tendsto_nhds_zero h.extend
    ((U.hasBasis_nhds_zero U.parameter_nilpotent).tendsto_right_iff.2 fun n _ ↦ ?_)
  filter_upwards [(A.plus_open.preimage
    (continuous_const_mul (i.hom ↑(U.parameter ^ n)⁻¹))).mem_nhds (by simp)] with a ha
  obtain ⟨x, rfl⟩ := h.surjective a
  rw [extend_hom, mul_left_comm, ← h.extend_hom, map_mul]
  exact h.extend_mem ha

include h in
/-- A map of pairs that sends `e` to one factors uniquely through the clopen part. -/
private theorem existsUnique_ringMap (C : HuberPair) (f : RingMap U.toHuberPair C)
    (hf : f.hom e = 1) : ∃! g : RingMap A.toHuberPair C, g.hom.comp i.hom = f.hom := by
  let g : A.ring →+* C.ring :=
    { toFun a := f.hom (h.extend a)
      map_one' := by rw [extend_one, hf]
      map_mul' a b := by rw [map_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' a b := by rw [map_add, map_add] }
  have hg (x : U.ring) : g (i.hom x) = f.hom x := by
    change f.hom (h.extend (i.hom x)) = _
    rw [extend_hom, map_mul, hf, one_mul]
  have hp : ∀ a ∈ A.plus, g a ∈ C.plus := fun a ha ↦ f.plus _ (h.extend_mem ha)
  refine ⟨⟨g, HuberPair.continuous_of_map_plus g hp (Units.map i.hom.toMonoidHom U.parameter) ?_,
    hp⟩, RingHom.ext hg, fun k hk ↦ RingMap.ext _ _ (RingHom.ext fun a ↦ ?_)⟩
  · change IsTopologicallyNilpotent (g (i.hom U.parameter))
    rw [hg]
    exact U.parameter_nilpotent.map f.continuous
  · obtain ⟨x, rfl⟩ := h.surjective a
    exact (DFunLike.congr_fun hk x).trans (hg x).symm

/-- The inclusion of a rational subset of a clopen part. -/
private def compMap {M : Affine p} (m : RingMap A.toHuberPair M.toHuberPair) (i : A ⟶ U) :
    RingMap U.toHuberPair M.toHuberPair where
  hom := m.hom.comp i.hom
  continuous := m.continuous.comp i.continuous
  plus x hx := m.plus _ (i.plus x hx)

/-- The numerators in the whole space of a rational subset of a clopen part. -/
private def numerators (T : Finset A.ring) : Finset U.ring :=
  open Classical in insert (1 - e) (T.image h.extend)

private lemma mem_numerators {T : Finset A.ring} {x : U.ring} :
    x ∈ h.numerators T ↔ x = 1 - e ∨ ∃ t ∈ T, h.extend t = x := by
  classical
  simp [numerators]

private lemma span_numerators {T : Finset A.ring}
    (hT : IsOpen (Ideal.span (T : Set A.ring) : Set A.ring)) :
    Ideal.span (h.numerators T : Set U.ring) = ⊤ := by
  let I := Ideal.span (h.numerators T : Set U.ring)
  let J : Ideal A.ring :=
    { carrier := {a | h.extend a ∈ I}
      zero_mem' := by
        change h.extend 0 ∈ I
        rw [map_zero]
        exact I.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        change h.extend (a + b) ∈ I
        rw [map_add]
        exact I.add_mem ha hb
      smul_mem' := fun a b hb ↦ by
        change h.extend (a * b) ∈ I
        rw [map_mul]
        exact I.mul_mem_left _ hb }
  have hJ : Ideal.span (T : Set A.ring) ≤ J := Ideal.span_le.2 fun t ht ↦
    Ideal.subset_span (h.mem_numerators.2 (.inr ⟨t, ht, rfl⟩))
  have h₁ : (1 : A.ring) ∈ J := hJ ((Ideal.eq_top_iff_one _).1 (A.eq_top_of_isOpen hT))
  have h₂ : 1 - e + h.extend 1 ∈ I :=
    I.add_mem (Ideal.subset_span (h.mem_numerators.2 (.inl rfl))) h₁
  rw [extend_one, sub_add_cancel] at h₂
  exact (Ideal.eq_top_iff_one I).2 h₂

private lemma fractionCondition (D : RationalModel p A) :
    FractionCondition p (h.numerators D.numerators) (h.extend D.denominator)
      D.affine.toHuberPair (compMap D.map i) := by
  obtain ⟨u, hu, hf⟩ := D.fractions
  refine ⟨u, ?_, fun t ht ↦ ?_⟩
  · change _ = D.map.hom (i.hom _)
    rw [hom_extend, hu]
  · change D.map.hom (i.hom t) * _ ∈ _
    obtain rfl | ⟨t, ht', rfl⟩ := h.mem_numerators.1 ht
    · rw [map_sub, map_one, h.map_idem, sub_self, map_zero, zero_mul]
      exact D.affine.plus.zero_mem
    · rw [hom_extend]
      exact hf t ht'

private lemma universal (D : RationalModel p A) (C : HuberPair) (f : RingMap U.toHuberPair C)
    (hC : FractionCondition p (h.numerators D.numerators) (h.extend D.denominator) C f) :
    ∃! g : RingMap D.affine.toHuberPair C, g.hom.comp (compMap D.map i).hom = f.hom := by
  obtain ⟨u, hu, hC⟩ := hC
  have he : f.hom e = 1 := by
    have h₁ : e * h.extend D.denominator = h.extend D.denominator := by
      rw [← h.extend_hom, hom_extend]
    refine u.isUnit.mul_right_cancel ?_
    rw [one_mul, hu, ← map_mul, h₁]
  obtain ⟨g, hg, hg'⟩ := h.existsUnique_ringMap C f he
  have hg₁ (a : A.ring) : g.hom a = f.hom (h.extend a) := by
    rw [← DFunLike.congr_fun hg (h.extend a)]
    change _ = g.hom (i.hom _)
    rw [hom_extend]
  obtain ⟨k, hk, hk'⟩ := D.universal C g ⟨u, by rw [hu, hg₁], fun t ht ↦ by
    rw [hg₁]
    exact hC _ (h.mem_numerators.2 (.inr ⟨t, ht, rfl⟩))⟩
  refine ⟨k, ?_, fun k₁ hk₁ ↦ hk' k₁ (RingHom.ext fun a ↦ ?_)⟩
  · change k.hom.comp (D.map.hom.comp i.hom) = _
    rw [← RingHom.comp_assoc, hk, hg]
  · obtain ⟨x, rfl⟩ := h.surjective a
    exact (DFunLike.congr_fun hk₁ x).trans (DFunLike.congr_fun hg x).symm

/-- A rational subset of a clopen part, as a rational subset of the whole space. -/
private def rationalModel (D : RationalModel p A) : RationalModel p U :=
  .ofUniversal (h.numerators D.numerators) (h.extend D.denominator)
    (by rw [h.span_numerators D.open_ideal]; exact isOpen_univ) (compMap D.map i)
    (h.fractionCondition D) (h.universal D)

include h in
private lemma exists_chart {P : Affine p} {u : U ⟶ P} (hu : IsEtale p (i ≫ u)) (x : Space p U)
    (hx : ¬x.1.relation.vle e 0) : Nonempty (EtaleChart p u x) := by
  have h₀ : x.1.relation.vle (1 - e) 0 := by
    refine x.1.relation.vle_mul_cancel hx ?_
    rw [sub_mul, one_mul, h.idem, sub_self, zero_mul]
    exact (x.1.relation.vle_total 0 0).elim id id
  have hr : x ∈ Set.range (h.rationalModel (.self A)).map.spa := by
    rw [RationalModel.range]
    change ¬x.1.relation.vle (h.extend 1) 0 ∧ ∀ t ∈ h.numerators {1},
      x.1.relation.vle t (h.extend 1)
    rw [extend_one]
    refine ⟨hx, fun t ht ↦ ?_⟩
    obtain rfl | ⟨t, ht', rfl⟩ := h.mem_numerators.1 ht
    · let _ := x.1.relation
      exact x.1.relation.vle_trans h₀ (ValuativeRel.zero_vle e)
    · rw [Finset.mem_singleton.1 ht', extend_one]
      exact (x.1.relation.vle_total e e).elim id id
  obtain ⟨y, hy⟩ := hr
  obtain ⟨C⟩ := hu y
  obtain ⟨z, hz⟩ := C.point
  exact ⟨{
    source := h.rationalModel C.source
    point := ⟨z, (congrArg (spaceMap p i) hz).trans hy⟩
    target := C.target
    cover := C.cover
    coverMap := C.coverMap
    finite_etale := C.finite_etale
    opening := C.opening
    identification := C.identification
    square := (RingHom.comp_assoc _ _ _).trans C.square }⟩

end IsClopenPart

/-- A map is étale if its restrictions to the two parts given by an idempotent are étale. -/
private theorem IsEtale.of_isClopenPart {A B U P : Affine p} {i : A ⟶ U} {j : B ⟶ U} {e : U.ring}
    (hi : IsClopenPart i e) (hj : IsClopenPart j (1 - e)) {u : U ⟶ P} (ha : IsEtale p (i ≫ u))
    (hb : IsEtale p (j ≫ u)) : IsEtale p u := by
  intro x
  by_cases hx : x.1.relation.vle e 0
  · refine hj.exists_chart hb x fun hx' ↦ x.1.relation.not_vle_one_zero ?_
    simpa using x.1.relation.vle_add hx hx'
  · exact hi.exists_chart ha x hx

/-- Every nonzero idempotent has a clopen part. -/
theorem exists_isClopenPart (Q : Affine p) {e : Q.ring} (he : e * e = e) (hne : e ≠ 0) :
    ∃ (A : Affine p) (i : A ⟶ Q), IsClopenPart i e := by
  have hm : e ∈ Q.plus := Q.mem_plus_of_mul_self he
  let I : Ideal Q.ring := Ideal.span {1 - e}
  have hI (x : Q.ring) : x ∈ I ↔ e * x = 0 := by
    rw [Ideal.mem_span_singleton]
    refine ⟨?_, fun hx ↦ ⟨x, by rw [sub_mul, hx, one_mul, sub_zero]⟩⟩
    rintro ⟨y, rfl⟩
    linear_combination (-y) * he
  have hc : IsClosed (I : Set Q.ring) := by
    have : (I : Set Q.ring) = (e * ·) ⁻¹' {0} := Set.ext hI
    rw [this]
    exact isClosed_singleton.preimage (continuous_const_mul e)
  have hi : IsIntegrallyClosedIn (Q.plus.map (Ideal.Quotient.mk I)) (Q.ring ⧸ I) := by
    refine Subring.isIntegrallyClosedIn_iff.2 fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, hf, h₀⟩ := hy
    let ψ : Q.plus →+* Q.plus.map (Ideal.Quotient.mk I) :=
      ((Ideal.Quotient.mk I).comp Q.plus.subtype).codRestrict _ fun z ↦ ⟨z, z.2, rfl⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    obtain ⟨g, rfl, -, hg⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective ψ hψ f)) hf
    rw [Polynomial.eval₂_map] at h₀
    have h₁ : e * Polynomial.eval₂ (algebraMap Q.plus Q.ring) x g = 0 := by
      rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, ← h₀]
      exact Polynomial.hom_eval₂ g _ (Ideal.Quotient.mk I) x
    have h₂ : IsIntegral Q.plus (e * x) := by
      have : Nontrivial Q.ring := ⟨e, 0, hne⟩
      refine ⟨(.X * g).scaleRoots ⟨e, hm⟩,
        (Polynomial.monic_scaleRoots_iff _).2 (Polynomial.monic_X.mul hg),
        (Polynomial.scaleRoots_eval₂_mul (algebraMap Q.plus Q.ring) x ⟨e, hm⟩).trans ?_⟩
      rw [Polynomial.natDegree_X_mul hg.ne_zero, Polynomial.eval₂_mul, Polynomial.eval₂_X, pow_succ,
        mul_assoc]
      change _ * (e * (x * _)) = 0
      rw [mul_left_comm e x, h₁, mul_zero, mul_zero]
    refine ⟨e * x, Subring.isIntegrallyClosedIn_iff.1 Q.plus_integral h₂, ?_⟩
    rw [Ideal.Quotient.eq, hI, mul_sub, ← mul_assoc, he, sub_self]
  obtain ⟨A, i, hs, hk, hp, -⟩ := PerfectoidSiteComparison.exists_quotient Q I hc
    (fun h ↦ hne (by simpa using (hI 1).1 (h ▸ trivial))) hi
  refine ⟨A, i, he, ?_, hs, fun x hx ↦ (hI x).1 ((hk x).1 hx), fun x hx ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_one i.hom, ← map_sub, hk, hI, mul_sub, mul_one, he, sub_self]
  · obtain ⟨a, ha, h⟩ := (hp _).1 hx
    have := (hI _).1 ((hk (x - a)).1 (by rw [map_sub, h, sub_self]))
    rw [mul_sub, sub_eq_zero] at this
    rw [this]
    exact Q.plus.mul_mem hm ha

section DisjointUnion

variable (A B : Affine p)

private lemma isIntegrallyClosedIn_prod :
    IsIntegrallyClosedIn (A.plus.prod B.plus) (A.ring × B.ring) := by
  let S := A.plus.prod B.plus
  exact Subring.isIntegrallyClosedIn_iff.2 fun _ hx ↦
    ⟨map_mem_of_isIntegral (.fst _ _) (S := S) A.plus_integral (fun _ h ↦ h.1) hx,
      map_mem_of_isIntegral (.snd _ _) (S := S) B.plus_integral (fun _ h ↦ h.2) hx⟩

private lemma isBoundedSet_prod :
    IsBoundedSet (A.ring × B.ring) (A.plus.prod B.plus : Set (A.ring × B.ring)) := by
  intro U hU
  obtain ⟨U₁, h₁, U₂, h₂, hU⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨V₁, hV₁, h₁⟩ := A.uniform U₁ h₁
  obtain ⟨V₂, hV₂, h₂⟩ := B.uniform U₂ h₂
  exact ⟨V₁ ×ˢ V₂, prod_mem_nhds hV₁ hV₂, fun v hv x hx ↦
    hU ⟨h₁ _ hv.1 _ (A.plus_bound hx.1), h₂ _ hv.2 _ (B.plus_bound hx.2)⟩⟩

private lemma charP_prod : CharP (A.ring × B.ring) p := Prod.charP A.ring B.ring p

/-- The disjoint union of two affine perfectoids: the product of their rings with the product of
their plus rings. -/
@[expose] def disjointUnion : Affine p :=
  have : CharP (A.ring × B.ring) p := by exact charP_prod A B
  CharPPerfectoidPair.ofBounded (R := A.ring × B.ring) (A.plus.prod B.plus)
    (MulEquiv.prodUnits.symm (A.parameter, B.parameter)) (by exact A.plus_open.prod B.plus_open)
    (by exact isIntegrallyClosedIn_prod A B) (by exact isBoundedSet_prod A B)
    (by exact A.parameter_nilpotent.prodMk_nhds B.parameter_nilpotent) p (by
      intro x
      obtain ⟨a, ha⟩ := PerfectoidSiteComparison.exists_frobenius_root A x.1
      obtain ⟨b, hb⟩ := PerfectoidSiteComparison.exists_frobenius_root B x.2
      exact ⟨(a, b), Prod.ext ha hb⟩)

namespace disjointUnion

/-- The inclusion of the first part of a disjoint union. -/
@[expose] def inl : A ⟶ disjointUnion A B :=
  ⟨RingHom.fst A.ring B.ring, continuous_fst, fun _ h ↦ h.1⟩

/-- The inclusion of the second part of a disjoint union. -/
@[expose] def inr : B ⟶ disjointUnion A B :=
  ⟨RingHom.snd A.ring B.ring, continuous_snd, fun _ h ↦ h.2⟩

/-- The function that is one on the first part of a disjoint union and zero on the second. -/
@[expose] def idem : (disjointUnion A B).ring := ((1, 0) : A.ring × B.ring)

variable {A B}

/-- The map from a disjoint union given by maps on both parts. -/
@[expose] def desc {P : Affine p} (a : A ⟶ P) (b : B ⟶ P) : disjointUnion A B ⟶ P :=
  ⟨a.hom.prod b.hom, a.continuous.prodMk b.continuous, fun x h ↦ ⟨a.plus x h, b.plus x h⟩⟩

variable (A B)

/-- The first part of a disjoint union is the clopen part of the idempotent `(1, 0)`. -/
theorem isClopenPart_inl : IsClopenPart (inl A B) (idem A B) where
  idem := Prod.ext (mul_one (1 : A.ring)) (mul_zero (0 : B.ring))
  map_idem := rfl
  surjective a := ⟨((a, 0) : A.ring × B.ring), rfl⟩
  mul_eq_zero x hx := Prod.ext ((one_mul (Prod.fst x)).trans hx) (zero_mul (Prod.snd x))
  mul_mem x hx := ⟨show 1 * Prod.fst x ∈ A.plus by rw [one_mul]; exact hx,
    show 0 * Prod.snd x ∈ B.plus by rw [zero_mul]; exact B.plus.zero_mem⟩

private lemma one_sub_idem : 1 - idem A B = ((0, 1) : A.ring × B.ring) :=
  Prod.ext (sub_self (1 : A.ring)) (sub_zero (1 : B.ring))

private theorem isClopenPart_inr : IsClopenPart (inr A B) (1 - idem A B) := by
  rw [one_sub_idem]
  exact
    { idem := Prod.ext (mul_zero (0 : A.ring)) (mul_one (1 : B.ring))
      map_idem := rfl
      surjective a := ⟨((0, a) : A.ring × B.ring), rfl⟩
      mul_eq_zero x hx := Prod.ext (zero_mul (Prod.fst x)) ((one_mul (Prod.snd x)).trans hx)
      mul_mem x hx := ⟨show 0 * Prod.fst x ∈ A.plus by rw [zero_mul]; exact A.plus.zero_mem,
        show 1 * Prod.snd x ∈ B.plus by rw [one_mul]; exact hx⟩ }

end disjointUnion

variable {A B}

/-- A map from a disjoint union is étale if its restrictions to both parts are étale. -/
theorem IsEtale.desc {P : Affine p} {a : A ⟶ P} {b : B ⟶ P} (ha : IsEtale p a)
    (hb : IsEtale p b) : IsEtale p (disjointUnion.desc a b) :=
  .of_isClopenPart (disjointUnion.isClopenPart_inl A B) (disjointUnion.isClopenPart_inr A B) ha hb

-- A map to a disjoint union from a map on the part where the idempotent `e` is one, given by its
-- extension by zero `k`, and a map `g` to the second part.
/-- A map on the part where `e` is one and a map to `B` glue to a map to the disjoint union. -/
theorem disjointUnion.exists_hom {Q : Affine p} {e : Q.ring} (he : e * e = e)
    (k : A.ring →ₙ+* Q.ring) (hk : Continuous k) (h₁ : k 1 = e) (hp : ∀ a ∈ A.plus, k a ∈ Q.plus)
    (g : Q ⟶ B) : ∃ f : Q ⟶ disjointUnion A B, ∀ x : A.ring × B.ring,
      f.hom x = k x.1 + (1 - e) * g.hom x.2 := by
  have hk₁ (a : A.ring) : k a * e = k a := by rw [← h₁, ← map_mul, mul_one]
  let φ : A.ring × B.ring →+* Q.ring :=
    { toFun x := k x.1 + (1 - e) * g.hom x.2
      map_one' := by rw [Prod.fst_one, Prod.snd_one, h₁, map_one, mul_one, add_sub_cancel]
      map_mul' x y := by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
        linear_combination -(g.hom x.2 * g.hom y.2) * he + g.hom y.2 * hk₁ x.1 +
          g.hom x.2 * hk₁ y.1
      map_zero' := by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, mul_zero, add_zero]
      map_add' x y := by
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
        ring }
  have hφ : Continuous φ := (hk.comp continuous_fst).add
    (continuous_const.mul (g.continuous.comp continuous_snd))
  refine ⟨⟨φ, hφ, fun x hx ↦ Q.plus.add_mem (hp _ hx.1) (Q.plus.mul_mem
    (Q.plus.sub_mem Q.plus.one_mem ?_) (g.plus _ hx.2))⟩, fun _ ↦ rfl⟩
  exact h₁ ▸ hp 1 A.plus.one_mem

end DisjointUnion

/-- A finite étale map to a rational subset of `P` is étale over `P`. -/
theorem IsFiniteEtale.isEtale {P C : Affine p} (D : RationalModel p P) {c : C ⟶ D.affine}
    (hc : IsFiniteEtale c) : IsEtale p (show C ⟶ P from c ≫ (D.map : D.affine ⟶ P)) :=
  fun x ↦ ⟨{
    source := .self C
    point := ⟨x, rfl⟩
    target := D
    cover := C
    coverMap := c
    finite_etale := hc
    opening := .self C
    identification := Iso.refl C
    square := rfl }⟩

/-- The identity of an affine perfectoid is étale. -/
theorem isEtale_id (P : Affine p) : IsEtale p (𝟙 P) := by
  have h : (algebraMap P.ring P.ring).Etale := RingHom.etale_algebraMap.2 inferInstance
  refine IsFiniteEtale.isEtale (.self P) (c := 𝟙 P)
    ⟨RingHom.Finite.id P.ring, h, fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · exact RingHom.isIntegralElem_map _ (x := (⟨s, hs⟩ : P.plus))
  · exact Subring.isIntegrallyClosedIn_iff.1 P.plus_integral hs

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
