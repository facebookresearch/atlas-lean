/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPDCrystallineSheaves

/-!
# Descent for the crystalline structure ring

`crystalline_structure_descent` proves the sheaf condition by refining open covers
to principal opens and gluing in the corresponding localizations.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GeometricPDCrystallineSheaves

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricPDCrystallineTests
open MathlibExt.AlgebraicGeometry.GeometricPDCrystallineSheaves

section Helpers

open IsLocalization

section Fractions

variable {R : Type} [CommRing R] {I : Ideal R} (d : DividedPowers I)
  (M : Submonoid R) (B : Type) [CommRing B] [Algebra R B] [IsLocalization M B]

private lemma fraction {z : B} (hz : z ∈ I.map (algebraMap R B)) :
    ∃ x ∈ I, ∃ s : M, z = mk' B x s := by
  obtain ⟨⟨x, s⟩, h⟩ := (mem_map_algebraMap_iff M B).mp hz
  exact ⟨x, x.property, s, eq_mk'_iff_mul_eq.mpr h⟩

private def power (n : ℕ) (z : B) : B := by
  classical
  exact if hz : z ∈ I.map (algebraMap R B) then
    mk' B (d.dpow n (fraction M B hz).choose) ((fraction M B hz).choose_spec.2.choose ^ n)
  else 0

private lemma fraction_mem {x : R} (hx : x ∈ I) (s : M) :
    mk' B x s ∈ I.map (algebraMap R B) :=
  (mem_map_algebraMap_iff M B).mpr ⟨(⟨x, hx⟩, s), mk'_spec B x s⟩

-- Clearing denominators proves that the choice of fraction does not affect the result.
private lemma power_mk (n : ℕ) {x : R} (hx : x ∈ I) (s : M) :
    power d M B n (mk' B x s) = mk' B (d.dpow n x) (s ^ n) := by
  unfold power
  rw [dite_eq_left (fraction_mem M B hx s)]
  have e := fraction M B (fraction_mem M B hx s)
  have eq := e.choose_spec.2.choose_spec
  obtain ⟨u, hu⟩ := (eq_iff_exists M B).mp (mk'_eq_iff_eq.mp eq)
  have H := congrArg (d.dpow n) hu
  rw [d.dpow_mul (I.mul_mem_left _ hx), d.dpow_mul (I.mul_mem_left _ e.choose_spec.1),
    d.dpow_mul hx, d.dpow_mul e.choose_spec.1] at H
  apply mk'_eq_iff_eq.mpr
  simp only [SubmonoidClass.coe_pow]
  apply (map_units B (u ^ n)).mul_right_inj.mp
  simp only [SubmonoidClass.coe_pow, ← map_mul, ← H]

private def localizedPowers : DividedPowers (I.map (algebraMap R B)) where
  dpow := power d M B
  dpow_null h := by simp [power, h]
  dpow_zero h := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    rw [power_mk d M B _ hx, d.dpow_zero hx, pow_zero, mk'_one, map_one]
  dpow_one h := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    rw [power_mk d M B _ hx, d.dpow_one hx, pow_one]
  dpow_mem hn h := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    rw [power_mk d M B _ hx]
    exact fraction_mem M B (d.dpow_mem hn hx) _
  dpow_add {n _ _} h k := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    obtain ⟨y, hy, t, rfl⟩ := fraction M B k
    rw [← mk'_add, power_mk d M B _ (I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_right _ hy)),
      d.dpow_add (I.mul_mem_right _ hx) (I.mul_mem_right _ hy), mk'_eq_iff_eq_mul,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [power_mk d M B _ hx, power_mk d M B _ hy, mul_comm x, mul_comm y,
      d.dpow_mul hx, d.dpow_mul hy, ← mk'_mul, ← Finset.mem_antidiagonal.mp hij,
      pow_add, mul_pow, mul_pow, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul]
    simp only [SubmonoidClass.coe_pow]
    rw [show (s.val ^ ij.1 * t.val ^ ij.1) * (s.val ^ ij.2 * t.val ^ ij.2) =
      ↑(s ^ ij.1 * t ^ ij.2 : M) * (t.val ^ ij.1 * s.val ^ ij.2) by
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]; ac_rfl,
      map_mul (algebraMap R B) (↑(_ : M)), ← mul_assoc (mk' B _ _), mk'_spec, ← map_mul]
    congr 1
    ac_rfl
  dpow_mul {n a _} h := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    obtain ⟨y, t, rfl⟩ := exists_mk'_eq M a
    rw [← mk'_mul, power_mk d M B _ (I.mul_mem_left _ hx), d.dpow_mul hx,
      power_mk d M B _ hx, ← mk'_pow, ← mk'_mul, mul_pow]
  mul_dpow h := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    simp only [power_mk d M B _ hx, ← mk'_mul, ← pow_add, d.mul_dpow hx,
      ← mul_mk'_eq_mk'_of_mul, map_natCast]
  dpow_comp {m n _} hn h := by
    obtain ⟨x, hx, s, rfl⟩ := fraction M B h
    rw [power_mk d M B _ hx, power_mk d M B _ (d.dpow_mem hn hx), d.dpow_comp hn hx,
      power_mk d M B _ hx, ← pow_mul, Nat.mul_comm n m, ← mul_mk'_eq_mk'_of_mul, map_natCast]

private lemma localizes : DividedPowers.IsDPMorphism d (localizedPowers d M B)
    (algebraMap R B) := by
  refine ⟨le_rfl, fun {n} x hx ↦ ?_⟩
  simpa only [localizedPowers, mk'_one, one_pow] using power_mk d M B n hx 1

private lemma localizedNilpotent (hd : d.IsPDNilpotent) :
    (localizedPowers d M B).IsPDNilpotent := by
  obtain ⟨n, hn⟩ := hd
  refine ⟨n, le_bot_iff.mp (Ideal.span_le.mpr ?_)⟩
  rintro _ ⟨k, z, m, hz, hm, rfl⟩
  choose x hx s hs using fun i ↦ fraction M B (hz i)
  have h : ∏ i, d.dpow (m i) (x i) ∈ d.dpowIdeal n :=
    Ideal.subset_span ⟨k, x, m, hx, hm, rfl⟩
  rw [hn, Ideal.mem_bot] at h
  change ∏ i, power d M B (m i) (z i) = 0
  apply (map_units B (∏ i, s i ^ m i)).mul_left_inj.mp
  rw [zero_mul, Submonoid.coe_finsetProd, map_prod, ← Finset.prod_mul_distrib,
    ← map_zero (algebraMap R B), ← h, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hs i, power_mk d M B _ (hx i), mk'_spec]

end Fractions

variable {p : ℕ} {A : PDBase} {S : Over A.reduction} {P Q U : Obj p A S}

private abbrev locAlg (P : Obj p A S) (r : P.ring) :
    P.ring →ₐ[A.ring] Localization.Away r :=
  IsScalarTower.toAlgHom A.ring P.ring _

private def patch (P : Obj p A S) (r : P.ring) : Obj p A S where
  ring := CommAlgCat.of A.ring (Localization.Away r)
  ideal := P.ideal.map (locAlg P r).toRingHom
  dividedPowers := localizedPowers P.dividedPowers (.powers r) (Localization.Away r)
  baseCompatible := by
    have h := (localizes P.dividedPowers (.powers r) (Localization.Away r)).comp _
      P.baseCompatible
    rw [← IsScalarTower.algebraMap_eq A.ring P.ring (Localization.Away r)] at h
    exact h
  pdNilpotent := localizedNilpotent _ (.powers r) _ P.pdNilpotent
  pNilpotent := by
    simpa using P.pNilpotent.map (algebraMap P.ring (Localization.Away r))
  point := Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (locAlg P r).toRingHom
    (Ideal.map_le_iff_le_comap.mp le_rfl))) ≫ P.point
  pointBase := by
    rw [Category.assoc, P.pointBase, ← Spec.map_comp]
    congr 1
    ext x
    exact congrArg (Ideal.Quotient.mk _) ((locAlg P r).commutes x)

private def inclusion (P : Obj p A S) (r : P.ring) : patch P r ⟶ P where
  algebra := locAlg P r
  dividedPowers := localizes P.dividedPowers (.powers r) (Localization.Away r)
  pointCompatible := rfl

-- A ring factorization through a cover member respects its induced ideal and point.
private lemma factor (f : Q ⟶ P) (hf : Q.ideal = P.ideal.map f.algebra.toRingHom)
    (g : U ⟶ P) (l : Q.ring →+* U.ring)
    (hl : ∀ x, l (f.algebra x) = g.algebra x) :
    ∃ k : U ⟶ Q, k ≫ f = g ∧ k.algebra.toRingHom = l := by
  let a : Q.ring →ₐ[A.ring] U.ring :=
    { l with
      commutes' := fun x ↦ by
        change l _ = _
        rw [← f.algebra.commutes x, hl, g.algebra.commutes] }
  have ha : a.comp f.algebra = g.algebra := AlgHom.ext hl
  have hd := DividedPowers.IsDPMorphism.of_comp _ _ U.dividedPowers _ a.toRingHom hf
    f.dividedPowers (by
      change DividedPowers.IsDPMorphism _ _ (a.comp f.algebra).toRingHom
      rw [ha]; exact g.dividedPowers)
  have hp : Spec.map (CommRingCat.ofHom (reductionMap a hd.ideal_comp)) ≫ Q.point =
      U.point := by
    rw [← f.pointCompatible, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((reductionMap a hd.ideal_comp).comp
      (reductionMap f.algebra f.dividedPowers.ideal_comp))) ≫ _ = _
    rw [← reductionMap_comp a f.algebra hd f.dividedPowers]
    have he : reductionMap (a.comp f.algebra) (hd.comp _ f.dividedPowers).ideal_comp =
        reductionMap g.algebra g.dividedPowers.ideal_comp := by
      ext x
      simp [reductionMap, ha]
    rw [he, g.pointCompatible]
  exact ⟨⟨a, hd, hp⟩, Hom.ext ha, rfl⟩

private abbrev elements (p : ℕ) (A : PDBase) (S : Over A.reduction) :=
  structureRingPresheaf p A S ⋙ forget CommRingCat.{1}

private lemma glue (D : Sieve P) (s : Set P.ring) (hs : Ideal.span s = ⊤)
    (hd : ∀ a ∈ s, D (inclusion P a)) :
    Presieve.IsSheafFor (elements p A S) D.arrows := by
  intro x hx
  let v (a : s) : Localization.Away a.val := (x _ (hd a a.property)).down
  have overlap (a b : s) :
      Away.awayToAwayRight (P := Localization.Away (a.val * b.val)) a.val b.val (v a) =
        Away.awayToAwayLeft b.val a.val (v b) := by
    let g := inclusion P (a.val * b.val)
    obtain ⟨i, hi, ei⟩ := factor (inclusion P a) rfl g
      (Away.awayToAwayRight (S := Localization.Away a.val)
        (P := Localization.Away (a.val * b.val)) a.val b.val)
      (fun y ↦ Away.awayToAwayRight_eq (S := Localization.Away a.val)
        (P := Localization.Away (a.val * b.val)) a.val b.val y)
    obtain ⟨j, hj, ej⟩ := factor (inclusion P b) rfl g
      (Away.awayToAwayLeft (S := Localization.Away b.val)
        (P := Localization.Away (a.val * b.val)) b.val a.val)
      (fun y ↦ Away.awayToAwayLeft_eq (S := Localization.Away b.val)
        (P := Localization.Away (a.val * b.val)) b.val a.val y)
    rw [← ei, ← ej]
    exact congrArg ULift.down (hx i j (hd a a.property) (hd b b.property) (hi.trans hj.symm))
  obtain ⟨r, hr, hu⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs v overlap
  refine ⟨ULift.up r, ?_, fun z hz ↦ ULift.ext (hu z.down fun a ↦
    congrArg ULift.down (hz _ (hd a a.property)))⟩
  intro Q f hf
  apply ULift.ext
  -- Check the glued element on every arrow by pulling back the principal opens.
  have ht : Ideal.span (f.algebra.toRingHom '' s) = ⊤ := by
    rw [← Ideal.map_span, hs, Ideal.map_top]
  apply Localization.algebraMap_injective_of_span_eq_top _ ht
  funext b
  obtain ⟨_, a, ha, rfl⟩ := b
  let j := inclusion Q (f.algebra a)
  let g := j ≫ f
  have hunit : IsUnit (g.algebra.toRingHom a) :=
    Away.algebraMap_isUnit (S := Localization.Away (f.algebra a)) (f.algebra a)
  let l := Away.lift (S := Localization.Away a) a hunit
  have hl (y : P.ring) : l ((inclusion P a).algebra y) = g.algebra y :=
    Away.lift_eq a hunit y
  obtain ⟨i, hi, ei⟩ := factor (inclusion P a) rfl g l hl
  change g.algebra r = j.algebra (x f hf).down
  rw [← hl, ← ei]
  change i.algebra.toRingHom (algebraMap P.ring (Localization.Away a) r) = _
  rw [hr ⟨a, ha⟩]
  exact congrArg ULift.down (hx i j (hd a ha) hf hi)

private lemma refineCover {ι : Type} (V : ι → Obj p A S) (f : ∀ i, V i ⟶ P)
    (hf : IsCover p A S P V f) (g : Q ⟶ P) :
    Presieve.IsSheafFor (elements p A S) ((Sieve.ofArrows V f).pullback g).arrows := by
  let F := thickenings p A S
  let D := (Sieve.ofArrows V f).pullback g
  -- The principal opens in the pulled-back sieve cover the entire spectrum.
  let s : Set Q.ring := {a | D (inclusion Q a)}
  refine glue D s ?_ (fun _ h ↦ h)
  rw [← show Set.range (fun a : s ↦ a.val) = s from Subtype.range_coe]
  apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
  apply top_unique
  intro x _
  obtain ⟨i, y, hy⟩ := hf.2.2 (F.map g x)
  have : IsOpenImmersion (F.map (f i)) := hf.1 i
  have hopen : IsOpen (F.map g ⁻¹' Set.range (F.map (f i))) :=
    (F.map (f i)).isOpenEmbedding.isOpen_range.preimage (F.map g).continuous
  obtain ⟨_, ⟨a, rfl⟩, hx, ha⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Q.ring)).isOpen_iff.mp hopen x ⟨y, hy⟩
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, ?_⟩, hx⟩
  let u := inclusion Q a ≫ g
  have hsub : Set.range (F.map u) ⊆ Set.range (F.map (f i)) := by
    rintro _ ⟨z, rfl⟩
    rw [show u = inclusion Q a ≫ g from rfl, F.map_comp, Scheme.Hom.comp_apply]
    apply ha
    apply (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le
    exact ⟨z, rfl⟩
  let lift := IsOpenImmersion.lift (F.map (f i)) (F.map u) hsub
  obtain ⟨l, hl⟩ := Spec.map_surjective lift
  have he := IsOpenImmersion.lift_fac (F.map (f i)) (F.map u) hsub
  change lift ≫ F.map (f i) = F.map u at he
  erw [← hl] at he
  change Spec.map l ≫ Spec.map (CommRingCat.ofHom (f i).algebra.toRingHom) =
    Spec.map (CommRingCat.ofHom u.algebra.toRingHom) at he
  rw [← Spec.map_comp] at he
  obtain ⟨k, hk, _⟩ := factor (f i) (hf.2.1 i) u l.hom
    (fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) x)
  exact (Sieve.mem_ofArrows_iff V f u).mpr ⟨i, k, hk.symm⟩

end Helpers

/-- **Descent for the structure ring of the crystalline site.** Let $p$ be a prime, $(A, J, γ)$ a
divided-power ring and $S$ a scheme over $\operatorname{Spec}(A/J)$. On the site of nilpotent
divided-power thickenings of $S$ over $A$ (thickenings
$\operatorname{Spec}(B/I) ⊆ \operatorname{Spec} B$ over $S$ whose divided powers are compatible with
$γ$ and nilpotent, with $p$ nilpotent in $B$), the presheaf of rings $(B, I) ↦ B$ is a sheaf for the
topology generated by open covers of the thickenings. -/
public theorem crystalline_structure_descent
    (p : ℕ) [Fact p.Prime] (A : PDBase) (S : Over A.reduction) :
    Presheaf.IsSheaf (topology p A S) (structureRingPresheaf p A S)
    := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  have hle : topology p A S ≤ Sheaf.finestTopologySingle (elements p A S) :=
    sInf_le (show Sheaf.finestTopologySingle (elements p A S) ∈ _ from
      fun _ _ V f hf _ g ↦ refineCover V f hf g)
  intro P D hD
  have h := hle P hD P (𝟙 P)
  rwa [Sieve.pullback_id] at h

end WantedExt.AlgebraicGeometry.GeometricPDCrystallineSheaves
