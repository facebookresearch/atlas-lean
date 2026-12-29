/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.RingTheory.UniformTatePair
import MathlibExt.RingTheory.Valuation.AlgClosedSpecialization

/-!
# Two copies of a perfectoid field over an algebraically closed subfield

Let `L` be a valued perfectoid field pair over an affine perfectoid `T` such that the image of the
ring of `T` in the field of `L` is an algebraically closed subfield. The field has two embeddings,
not necessarily distinct, in one such pair that agree on this subfield. After an extension, any two
embeddings that agree on the subfield factor through the first of them, by maps that agree on the
second.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory Filter IsLocalRing AffinePerfectoidVSite
open MathlibExt.RingTheory.CompleteHuberPairModels
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {I : Type} {F : Ultrafilter I} {A B : Affine p}

private abbrev Ul (F : Ultrafilter I) (R : Type) := Germ (F : Filter I) R

private abbrev diag (F : Ultrafilter I) {R : Type} [CommRing R] : R →+* Ul F R :=
  algebraMap R (Ul F R)

private def gm (F : Ultrafilter I) {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : Ul F R →+* Ul F S where
  toFun := Germ.map f
  map_zero' := congrArg Germ.const (map_zero f)
  map_one' := congrArg Germ.const (map_one f)
  map_add' a b := Germ.inductionOn₂ a b fun a b ↦ Germ.coe_eq.mpr
    (Eventually.of_forall fun i ↦ map_add f (a i) (b i))
  map_mul' a b := Germ.inductionOn₂ a b fun a b ↦ Germ.coe_eq.mpr
    (Eventually.of_forall fun i ↦ map_mul f (a i) (b i))

private lemma closed_map {a : Space p A} {b : Space p B} (ha : IsClosedPoint A a)
    (hb : IsClosedPoint B b) (q : B ⟶ A) (h : ∀ x, q.hom x ∈ B.plus ↔ x ∈ A.plus) :
    spaceMap p q b = a := by
  let _ := ha.1.toField
  let _ := hb.1.toField
  let _ := a.1.relation
  let _ := b.1.relation
  apply Subtype.ext
  apply AffineAdicSpectra.Spectrum.ext
  apply ValuativeRel.ext
  funext x y
  apply propext
  change q.hom x ≤ᵥ q.hom y ↔ x ≤ᵥ y
  by_cases hy : y = 0
  · rw [hy, map_zero, ValuativeRel.vle_zero_iff, ValuativeRel.vle_zero_iff, map_eq_zero]
  · rw [← ValuativeRel.div_vle_one_iff ((map_ne_zero q.hom).mpr hy),
      ← ValuativeRel.div_vle_one_iff hy, ← map_div₀, hb.2.2, ha.2.2, h]

private structure Reduction (F : Ultrafilter I) (A : Affine p) (u : A.ringˣ) where
  obj : Affine p
  point : Space p obj
  closed : IsClosedPoint obj point
  R : Subring (Ul F A.ring)
  mem : ∀ z, z ∈ R ↔ ∃ n : ℕ, Germ.LiftPred (· ∈ A.plus) (diag F ((u : A.ring) ^ n) * z)
  f : R →+* obj.ring
  onto : Function.Surjective f
  plus : ∀ z : R, f z ∈ obj.plus ↔ Germ.LiftPred (· ∈ A.plus) z.val
  param : ∀ z : R, z.val = diag F (u : A.ring) → f z = obj.parameter

private lemma exists_reduction {d : I → ℕ} (hd : Tendsto d F atTop) {a : Space p A}
    (ha : IsClosedPoint A a) (u : A.ringˣ) (hu : IsTopologicallyNilpotent (u : A.ring)) :
    Nonempty (Reduction F A u) := by
  let _ := ha.1.toField
  let _ := a.1.relation
  let V : ValuationSubring A.ring := .ofSubring A.plus ha.mem_or_inv_mem
  have hsm := A.toHuberPair.not_one_vle hu a
  have huV : (u : A.ring) ∈ V := A.toHuberPair.mem_plus_of_isTopologicallyNilpotent hu
  obtain ⟨S, W, t, ht, ht0, hS, hW, hbd, hlim⟩ :=
    V.exists_complete_reduction hd _ huV u.ne_zero
  let K := ResidueField S
  let j : A.ring →+* S := (diag F).codRestrict S fun x ↦ by
    obtain ⟨n, hn⟩ := (A.toHuberPair.eventually_pow_mul_mem hu x).exists
    apply (hS _).mpr
    exact ⟨n, Germ.liftPred_const (p := (· ∈ V)) (x := (u : A.ring) ^ n * x) hn⟩
  let k := (residue S).comp j
  have hk (x : A.ring) : k x ∈ W ↔ x ∈ A.plus := (hW (j x)).trans Germ.liftPred_const_iff
  have hu' : k u = residue S t := congrArg (residue S) (show j u = t from Subtype.ext ht.symm)
  have hs : W.valuation (residue S t) < 1 := by
    rw [← hu', ← W.mem_nonunits_iff, W.mem_nonunits_iff_or, ← map_inv₀, hk, ← ha.2.2]
    exact Or.inr (fun e ↦ hsm ((ValuativeRel.inv_vle_one u.ne_zero).mp e))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast k, CharP.cast_eq_zero, map_zero])
  have hp : Function.Surjective (fun x : K ↦ x ^ p) := by
    intro x
    obtain ⟨z, rfl⟩ := residue_surjective x
    have hy : ∃ y : Ul F A.ring, y ^ p = z.val := by
      induction z.val using Germ.inductionOn with
      | _ f =>
        choose y hy using fun i ↦ exists_frobenius_root A (f i)
        exact ⟨y, Germ.coe_eq.mpr (Eventually.of_forall hy)⟩
    obtain ⟨y, hy⟩ := hy
    have hym : y ∈ S := by
      rw [← S.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero,
        ← map_pow, hy]
      exact S.valuation_le_one z
    exact ⟨residue S ⟨y, hym⟩, (map_pow _ _ _).symm.trans (congrArg _ (Subtype.ext hy))⟩
  have := PerfectRing.ofSurjective K p hp
  obtain ⟨M, e, m, hm, he, hpar⟩ := exists_field_pair (p := p) W _ ht0 hs hbd hlim
  exact ⟨M, m, hm, S.toSubring, hS, e.toRingHom.comp (residue S),
    e.surjective.comp (residue_surjective (R := S)), fun z ↦ (he _).trans (hW z), fun z hz ↦
      (congrArg (e ∘ residue S) (Subtype.ext (hz.trans ht.symm) : (z : S) = t)).trans hpar.symm⟩

namespace Reduction

variable {u : A.ringˣ} {v : B.ringˣ} (X : Reduction F A u) (Y : Reduction F B v)

private lemma mem_of_map (hu : IsTopologicallyNilpotent (u : A.ring)) (g : A.ring →+* Ul F A.ring)
    (hgu : g u = diag F (u : A.ring)) (hg : ∀ x ∈ A.plus, Germ.LiftPred (· ∈ A.plus) (g x))
    (x : A.ring) : g x ∈ X.R := by
  obtain ⟨n, hn⟩ := (A.toHuberPair.eventually_pow_mul_mem hu x).exists
  exact (X.mem _).mpr ⟨n, by rw [map_pow, ← hgu, ← map_pow, ← map_mul]; exact hg _ hn⟩

private lemma const_mem (hu : IsTopologicallyNilpotent (u : A.ring)) (x : A.ring) :
    diag F x ∈ X.R :=
  X.mem_of_map hu _ rfl (fun _ ↦ Germ.liftPred_const) x

private lemma lift {a : Space p A} (ha : IsClosedPoint A a)
    (hu : IsTopologicallyNilpotent (u : A.ring)) (g : A.ring →+* Ul F A.ring)
    (hgu : g u = diag F (u : A.ring))
    (hg : ∀ x, Germ.LiftPred (· ∈ A.plus) (g x) ↔ x ∈ A.plus) :
    ∃ q : X.obj ⟶ A, spaceMap p q X.point = a ∧ q.hom u = X.obj.parameter ∧
      ∀ x, ∃ z : X.R, z.val = g x ∧ q.hom x = X.f z := by
  let j := g.codRestrict X.R (X.mem_of_map hu g hgu fun x ↦ (hg x).mpr)
  let k := X.f.comp j
  have he : k u = X.obj.parameter := X.param _ hgu
  have hp (x : A.ring) : k x ∈ X.obj.plus ↔ x ∈ A.plus := (X.plus (j x)).trans (hg x)
  have hplus := fun x ↦ (hp x).mpr
  let q : X.obj ⟶ A := ⟨k,
    HuberPair.continuous_of_map_plus k hplus u (he.symm ▸ X.obj.parameter_nilpotent), hplus⟩
  exact ⟨q, closed_map ha X.closed q hp, he, fun x ↦ ⟨j x, rfl, rfl⟩⟩

private lemma map {a : Space p A} {b : Space p B} (q : B ⟶ A)
    (hu : IsTopologicallyNilpotent (u : A.ring)) (hq : q.hom u = v)
    (ha : IsClosedPoint A a) (hb : IsClosedPoint B b) :
    ∃ r : Y.obj ⟶ X.obj, (spaceMap p q b = a → spaceMap p r Y.point = X.point) ∧
      ∀ z : X.R, ∃ w : Y.R, w.val = gm F q.hom z.val ∧ r.hom (X.f z) = Y.f w := by
  have hp (z : Ul F A.ring) (hz : Germ.LiftPred (· ∈ A.plus) z) :
      Germ.LiftPred (· ∈ B.plus) (gm F q.hom z) := by
    induction z using Germ.inductionOn with
    | _ z => exact (Germ.liftPred_coe.mp hz).mono fun i hi ↦ q.plus _ hi
  have hc (x : A.ring) : gm F q.hom (diag F x) = diag F (q.hom x) := rfl
  have hmem (z : X.R) : gm F q.hom z.val ∈ Y.R := by
    obtain ⟨n, hn⟩ := (X.mem z.val).mp z.property
    have e := hp _ hn
    rw [map_mul, hc, map_pow, hq] at e
    exact (Y.mem _).mpr ⟨n, e⟩
  let g := ((gm F q.hom).comp X.R.subtype).codRestrict Y.R hmem
  let k := Y.f.comp g
  have hv (z : X.R) (hz : X.f z ∈ X.obj.plus) : k z ∈ Y.obj.plus :=
    (Y.plus (g z)).mpr (hp _ ((X.plus z).mp hz))
  let t : X.R := ⟨diag F (u : A.ring), X.const_mem hu _⟩
  have ht : X.f t = X.obj.parameter := X.param t rfl
  have ht' : k t = Y.obj.parameter := Y.param (g t) (congrArg (diag F) hq)
  have hker : RingHom.ker X.f ≤ RingHom.ker k := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    refine Y.obj.eq_zero_of_forall_pow Y.obj.parameter_nilpotent fun n ↦ ?_
    let s : X.R := ⟨diag F (↑(u ^ n)⁻¹ : A.ring), X.const_mem hu _⟩
    have he : t ^ n * s = 1 := by
      apply Subtype.ext
      change (diag F (u : A.ring)) ^ n * diag F (↑(u ^ n)⁻¹ : A.ring) = 1
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, Units.mul_inv, map_one]
    have hks : k s = (↑(Y.obj.parameter ^ n)⁻¹ : Y.obj.ring) := by
      have e := congrArg k he
      rw [map_mul, map_pow, ht', ← Units.val_pow_eq_pow_val, map_one] at e
      exact (Y.obj.parameter ^ n).mul_right_inj.mp (e.trans (Units.mul_inv _).symm)
    rw [← hks, ← map_mul]
    exact hv _ (by rw [map_mul, hz, mul_zero]; exact X.obj.plus.zero_mem)
  let l := X.f.liftOfSurjective X.onto ⟨k, hker⟩
  have hl (z : X.R) : l (X.f z) = k z := RingHom.liftOfSurjective_comp_apply _ _ _ z
  have hlp (x : X.obj.ring) (hx : x ∈ X.obj.plus) : l x ∈ Y.obj.plus := by
    obtain ⟨z, rfl⟩ := X.onto x
    rw [hl]
    exact hv z hx
  have hlt : l X.obj.parameter = Y.obj.parameter := by rw [← ht, hl, ht']
  let r : Y.obj ⟶ X.obj := ⟨l, HuberPair.continuous_of_map_plus l hlp X.obj.parameter
    (hlt.symm ▸ Y.obj.parameter_nilpotent), hlp⟩
  refine ⟨r, fun h ↦ closed_map X.closed Y.closed r ?_, fun z ↦ ⟨g z, rfl, hl z⟩⟩
  intro x
  refine ⟨?_, hlp x⟩
  obtain ⟨z, rfl⟩ := X.onto x
  change l (X.f z) ∈ Y.obj.plus → _
  rw [hl, RingHom.comp_apply, Y.plus, X.plus]
  have hr (z : Ul F A.ring) (hz : Germ.LiftPred (· ∈ B.plus) (gm F q.hom z)) :
      Germ.LiftPred (· ∈ A.plus) z := by
    induction z using Germ.inductionOn with
    | _ z =>
      change ∀ᶠ i in (F : Filter I), q.hom (z i) ∈ B.plus at hz
      filter_upwards [hz] with i hi
      rw [← ha.2.2, ← h]
      change b.1.relation.vle (q.hom (z i)) (q.hom 1)
      rw [map_one, hb.2.2]
      exact hi
  exact hr z.val

end Reduction

private lemma embed_germ {L T : Affine p} {l : Space p L} (hl : IsClosedPoint L l)
    (c : L ⟶ T) (hc : ∀ a : T.ring, c.hom a ≠ 0 → ∃ b, c.hom (a * b) = 1)
    (hr : ∀ q : Polynomial T.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, c.hom (q.eval a) = 0) :
    ∃ (I : Type) (F : Ultrafilter I) (n : I → ℕ) (g : L.ring →+* Ul F L.ring),
      Tendsto n F atTop ∧ (∀ x, Germ.LiftPred (· ∈ L.plus) (g x) ↔ x ∈ L.plus) ∧
      (∀ t, g (c.hom t) = diag F (c.hom t)) ∧
      ∀ (M : Affine p) (q r : M ⟶ L), q ≫ c = r ≫ c →
        ∀ x, gm F q.hom (g x) = gm F r.hom (g x) := by
  let _ := hl.1.toField
  let _ := l.1.relation
  let C := c.hom.range
  have hC : IsField C := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    rintro ⟨_, a, rfl⟩ ha
    obtain ⟨b, hb⟩ := hc a (fun h ↦ ha (Subtype.ext h))
    exact ⟨c.hom.rangeRestrict b, Subtype.ext ((map_mul _ a b).symm.trans hb)⟩
  let _ := hC.toField
  have : IsAlgClosed C := .of_exists_root _ fun q hq hirr ↦ by
    obtain ⟨q, rfl, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective _ c.hom.rangeRestrict_surjective q) hq
    obtain ⟨a, ha⟩ := hr q hm (hd ▸ hirr.natDegree_pos.ne')
    exact ⟨c.hom.rangeRestrict a, by rw [Polynomial.eval_map_apply]; exact Subtype.ext ha⟩
  let V : ValuationSubring L.ring := .ofSubring L.plus hl.mem_or_inv_mem
  have hn : ∃ z : C, algebraMap C L.ring z ∉ V :=
    ⟨c.hom.rangeRestrict (↑T.parameter⁻¹ : T.ring), fun h ↦
      image_parameter_mul_ne_one c h
        ((map_mul c.hom _ _).symm.trans (by rw [Units.mul_inv, map_one]))⟩
  obtain ⟨I, F, d, φ, hd, hφ⟩ := V.exists_germ_embedding hn
  let g := (gm F (algebraMap C L.ring)).comp φ.toRingHom
  refine ⟨I, F, d, g, hd, ?_, ?_, ?_⟩
  · intro x
    refine Iff.trans ?_ (hφ x).symm
    change Germ.LiftPred _ (gm F (algebraMap C L.ring) (φ x)) ↔ _
    induction φ x using Germ.inductionOn with | _ z => rfl
  · intro t
    change gm F (algebraMap C L.ring) (φ (algebraMap C L.ring (c.hom.rangeRestrict t))) = _
    rw [φ.commutes]
    rfl
  · intro M q r h x
    change gm F q.hom (gm F (algebraMap C L.ring) (φ x)) =
      gm F r.hom (gm F (algebraMap C L.ring) (φ x))
    induction φ x using Germ.inductionOn with
    | _ f =>
      apply Germ.coe_eq.mpr
      apply Eventually.of_forall
      intro i
      obtain ⟨t, ht⟩ := (f i).property
      change q.hom (f i).val = r.hom (f i).val
      rw [← ht]
      exact congrArg (fun k : M ⟶ T ↦ k.hom t) h

-- Suppose `L` is a valued perfectoid field pair and the image of `T` in `L` is a subfield
-- in which every monic polynomial of positive degree has a root. Then `L` has two embeddings
-- into a valued perfectoid field pair `P` preserving the closed point and agreeing on `T`.
-- For any two embeddings `q, r` into a valued perfectoid field pair `M` agreeing on `T`, there
-- are embeddings of `P` into a common valued perfectoid field extension of `M` that restrict
-- to `q, r` on the first copy and agree on the second copy. The first embedding of `P` respects
-- the closed point if `q` does, and the map from `M` always respects it.
/-- If the image of `T` is algebraically closed, `L` has two generic embeddings over `T`. -/
public theorem exists_two_copies {L T : Affine p} {l : Space p L} (hl : IsClosedPoint L l)
    (c : L ⟶ T) (hc : ∀ a : T.ring, c.hom a ≠ 0 → ∃ b, c.hom (a * b) = 1)
    (hr : ∀ q : Polynomial T.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, c.hom (q.eval a) = 0) :
    ∃ (P : Affine p) (z : Space p P) (d e : P ⟶ L), IsClosedPoint P z ∧
      spaceMap p d z = l ∧ spaceMap p e z = l ∧ d ≫ c = e ≫ c ∧
      ∀ (M : Affine p) (m : Space p M), IsClosedPoint M m → ∀ q r : M ⟶ L, q ≫ c = r ≫ c →
        ∃ (N : Affine p) (n : Space p N) (a : N ⟶ M) (s t : N ⟶ P), IsClosedPoint N n ∧
          spaceMap p a n = m ∧ (spaceMap p q m = l → spaceMap p s n = z) ∧
          s ≫ d = a ≫ q ∧ t ≫ d = a ≫ r ∧ s ≫ e = t ≫ e := by
  obtain ⟨I, F, k, g, hk, hg, hg', heq⟩ := embed_germ hl c hc hr
  let u := Units.map c.hom.toMonoidHom T.parameter
  have hu : IsTopologicallyNilpotent (u : L.ring) := T.parameter_nilpotent.map c.continuous
  obtain ⟨X⟩ := exists_reduction hk hl u hu
  obtain ⟨d, hd, _, hd'⟩ := X.lift hl hu (diag F) rfl (fun _ ↦ Germ.liftPred_const_iff)
  obtain ⟨e, he, _, he'⟩ := X.lift hl hu g (hg' _) hg
  refine ⟨X.obj, X.point, d, e, X.closed, hd, he, RingMap.ext _ _ ?_, ?_⟩
  · apply RingHom.ext
    intro x
    obtain ⟨s, hs, hs'⟩ := hd' (c.hom x)
    obtain ⟨t, ht, ht'⟩ := he' (c.hom x)
    exact hs'.trans ((congrArg X.f (Subtype.ext (hs.trans (ht.trans (hg' x)).symm))).trans ht'.symm)
  intro M m hm q r h
  let v := Units.map q.hom.toMonoidHom u
  have hv : IsTopologicallyNilpotent (v : M.ring) := hu.map q.continuous
  obtain ⟨Y⟩ := exists_reduction hk hm v hv
  obtain ⟨a, ha, _, ha'⟩ := Y.lift hm hv (diag F) rfl (fun _ ↦ Germ.liftPred_const_iff)
  obtain ⟨s, hs, hs'⟩ := X.map Y q hu rfl hl hm
  have hr' : r.hom u = v := congrArg (fun j : M ⟶ T ↦ j.hom T.parameter) h.symm
  obtain ⟨t, _, ht'⟩ := X.map Y r hu hr' hl hm
  refine ⟨Y.obj, Y.point, a, s, t, Y.closed, ha, hs, RingMap.ext _ _ ?_, RingMap.ext _ _ ?_,
    RingMap.ext _ _ ?_⟩
  · apply RingHom.ext
    intro x
    obtain ⟨z, hz, hz'⟩ := hd' x
    obtain ⟨w, hw, hw'⟩ := hs' z
    obtain ⟨b, hb, hb'⟩ := ha' (q.hom x)
    rw [hz] at hw
    change s.hom (d.hom x) = a.hom (q.hom x)
    rw [hz', hw', hb', show w = b from Subtype.ext (hw.trans hb.symm)]
  · apply RingHom.ext
    intro x
    obtain ⟨z, hz, hz'⟩ := hd' x
    obtain ⟨w, hw, hw'⟩ := ht' z
    obtain ⟨b, hb, hb'⟩ := ha' (r.hom x)
    rw [hz] at hw
    change t.hom (d.hom x) = a.hom (r.hom x)
    rw [hz', hw', hb', show w = b from Subtype.ext (hw.trans hb.symm)]
  · apply RingHom.ext
    intro x
    obtain ⟨z, hz, hz'⟩ := he' x
    obtain ⟨w, hw, hw'⟩ := hs' z
    obtain ⟨b, hb, hb'⟩ := ht' z
    rw [hz, heq M q r h] at hw
    rw [hz] at hb
    change s.hom (e.hom x) = t.hom (e.hom x)
    rw [hz', hw', hb', show w = b from Subtype.ext (hw.trans hb.symm)]

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
