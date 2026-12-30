/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.ValuationSubring
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.RingTheory.Valuation.CommonExtension
import MathlibExt.RingTheory.Valuation.CompleteExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Quotient

/-!
# Geometric points of affine perfectoids

Every point of an affine perfectoid is the image of the closed point of a complete algebraically
closed valued field. Points of two affine perfectoids with the same image in a third one lift to a
common point of an affine perfectoid over both.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

open MathlibExt.RingTheory.CompleteHuberPairModels CategoryTheory

variable {p : ℕ} [Fact p.Prime]

/-- `m` is the closed point of a pair whose ring is a field and whose plus ring is the valuation
ring of `m`. -/
@[expose] public def IsClosedPoint (M : Affine p) (m : Space p M) : Prop :=
  IsField M.ring ∧ (∀ a, m.1.relation.vle a 0 ↔ a = 0) ∧ ∀ a, m.1.relation.vle a 1 ↔ a ∈ M.plus

/-- The plus ring of a pair with a closed point is a valuation ring of its field. -/
public theorem IsClosedPoint.mem_or_inv_mem {M : Affine p} {m : Space p M} (h : IsClosedPoint M m)
    (a : M.ring) : letI := h.1.toField; a ∈ M.plus ∨ a⁻¹ ∈ M.plus := by
  let _ := h.1.toField
  let _ := m.1.relation
  refine (m.1.relation.vle_total a 1).imp (h.2.2 a).1 fun ha ↦ (h.2.2 _).1 ?_
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact m.1.relation.not_vle_one_zero ha
  exact (ValuativeRel.inv_vle_one ha0).2 ha

open Filter AffineAdicSpectra
open scoped Topology

variable {K : Type} [Field K] {A B : Affine p}

/-- A pair has a closed point if each element lies in the plus ring or has an inverse there. -/
public theorem exists_isClosedPoint (M : Affine p)
    (hv : ∀ a : M.ring, a ∈ M.plus ∨ ∃ b ∈ M.plus, a * b = 1) :
    ∃ m : Space p M, IsClosedPoint M m := by
  have hf : IsField M.ring := by
    have : Nontrivial M.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
    refine ⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩
    by_contra h
    refine hx (M.eq_zero_of_forall_pow M.parameter_nilpotent fun n ↦ (hv _).resolve_right ?_)
    rintro ⟨b, _, hb⟩
    exact h ⟨↑(M.parameter ^ n)⁻¹ * b, by rw [← mul_assoc, mul_comm x, hb]⟩
  let _ := hf.toField
  let V : ValuationSubring M.ring := .ofSubring M.plus fun a ↦ (hv a).imp_right fun ⟨b, hb, h⟩ ↦
    inv_eq_of_mul_eq_one_right h ▸ hb
  let v := ValuativeRel.ofValuation V.valuation
  have hle (a b : M.ring) : v.vle a b ↔ V.valuation a ≤ V.valuation b := Iff.rfl
  have h₁ (a : M.ring) : v.vle a 1 ↔ a ∈ M.plus := by
    rw [hle, map_one]
    exact V.valuation_le_one_iff a
  obtain ⟨m, hm⟩ := M.toHuberPair.exists_space_eq v (fun a ha ↦ (h₁ a).2 ha) (s := M.parameter)
    (fun h ↦ M.inv_notMem_plus M.parameter_nilpotent ((h₁ _).1 (by
      simpa using v.mul_vle_mul_left h (↑M.parameter⁻¹ : M.ring))))
    fun a ha ↦ ⟨Units.mk0 a fun h ↦ ha (by rw [h]),
      (v.vle_total a a).elim id id⟩
  refine ⟨m, hf, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hm]
    exact (hle a 0).trans (by rw [map_zero, le_zero_iff, V.valuation.zero_iff])
  · rw [hm]
    exact h₁ a

-- A perfect field of characteristic `p` with a valuation ring `V` and a nonzero element `t` of
-- value less than one is the ring of an affine perfectoid with plus ring `V`, parameter `t` and a
-- closed point, if the inverse powers of `t` bound the field and every nested sequence of balls
-- `a m + t ^ m V` has a common point.
/-- If nested `t`-adic balls of `V` meet, the perfect field `K` is the ring of a field pair. -/
public theorem exists_field_pair (V : ValuationSubring K) (t : K) (hne : t ≠ 0)
    (hs : V.valuation t < 1) (hbd : ∀ x : K, ∃ n : ℕ, t ^ n * x ∈ V)
    (hl : ∀ a : ℕ → K, (∀ m n : ℕ, m ≤ n → t⁻¹ ^ m * (a n - a m) ∈ V) →
      ∃ y : K, ∀ m : ℕ, t⁻¹ ^ m * (y - a m) ∈ V) [CharP K p] [PerfectRing K p] :
    ∃ (M : Affine p) (e : K ≃+* M.ring) (m : Space p M), IsClosedPoint M m ∧
      (∀ x, e x ∈ M.plus ↔ x ∈ V) ∧ (M.parameter : M.ring) = e t := by
  let L : TateSubring K := ⟨V.toSubring, Units.mk0 t hne, (V.valuation_le_one_iff t).1 hs.le, hbd,
    inferInstanceAs (IsIntegrallyClosedIn V K)⟩
  have hi : (↑L.unit⁻¹ : K) ∉ L.plus := fun h ↦ by
    have := (V.valuation_le_one_iff _).2 (show t⁻¹ ∈ V from h)
    rw [map_inv₀, inv_le_one₀ (V.valuation.pos_iff.2 hne)] at this
    exact hs.not_ge this
  let M : Affine p := L.perfectoid hi p
  have hu (m : ℕ) : (↑(L.unit ^ m)⁻¹ : K) = t⁻¹ ^ m := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  have : Nontrivial L.completion.ring :=
    CharP.nontrivial_of_char_ne_one (R := M.ring) (Fact.out : p.Prime).ne_one
  let e : K ≃+* M.ring := RingEquiv.ofBijective (L.toCompletion : K →+* M.ring)
    ⟨RingHom.injective (L.toCompletion : K →+* M.ring), L.surjective_toCompletion fun a ha ↦ by
      obtain ⟨y, hy⟩ := hl a fun m n h ↦ hu m ▸ ha m n h
      exact ⟨y, fun m ↦ (hu m).symm ▸ hy m⟩⟩
  have he (x : K) : e x ∈ M.plus ↔ x ∈ V := L.toCompletion_mem_plus
  obtain ⟨m, hm⟩ := exists_isClosedPoint M fun a ↦ by
    obtain ⟨x, rfl⟩ := e.surjective a
    by_cases hx : x ∈ V
    · exact .inl ((he x).2 hx)
    · refine .inr ⟨e x⁻¹, (he _).2 ((V.mem_or_inv_mem x).resolve_left hx), ?_⟩
      rw [← map_mul, mul_inv_cancel₀ (fun h ↦ hx (by rw [h]; exact V.zero_mem)), map_one]
  exact ⟨M, e, m, hm, he, L.parameter_completion⟩

private def Realizes (x : Space p A) (V : ValuationSubring K) (i : A.ring →+* K) : Prop :=
  ∀ a b : A.ring, x.1.relation.vle a b ↔ V.valuation (i a) ≤ V.valuation (i b)

private lemma Realizes.plus {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) (a : A.ring) (ha : a ∈ A.plus) : i a ∈ V := by
  have e := (h _ _).mp (x.2.2 a ha)
  rwa [map_one, map_one, V.valuation_le_one_iff] at e

private lemma field_pair [IsAlgClosed K] {V : ValuationSubring K} {t : K}
    (hs : V.valuation t < 1) (hbd : ∀ x : K, ∃ n : ℕ, t ^ n * x ∈ V)
    (hl : ∀ a : ℕ → K, (∀ m n : ℕ, m ≤ n → t⁻¹ ^ m * (a n - a m) ∈ V) →
      ∃ y : K, ∀ m : ℕ, t⁻¹ ^ m * (y - a m) ∈ V)
    (x : Space p A) (y : Space p B) (i : A.ring →+* K) (j : B.ring →+* K)
    (hi : Realizes x V i) (hj : Realizes y V j) (u : A.ringˣ) (v : B.ringˣ)
    (hu : i u = t) (hv : j v = t) :
    ∃ (M : Affine p) (a : M ⟶ A) (b : M ⟶ B) (m : Space p M), IsClosedPoint M m ∧
      spaceMap p a m = x ∧ spaceMap p b m = y ∧
      (∀ s t, i s = j t → a.hom s = b.hom t) ∧
      ∀ q : Polynomial M.ring, q.Monic → q.natDegree ≠ 0 → ∃ z, q.eval z = 0 := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast i, CharP.cast_eq_zero, map_zero])
  have hne : t ≠ 0 := hu ▸ (u.isUnit.map i).ne_zero
  obtain ⟨M, e, m, hm, he, ht⟩ := exists_field_pair (p := p) V t hne hs hbd hl
  let _ := hm.1.toField
  have hle (a b : K) : m.1.relation.vle (e a) (e b) ↔ V.valuation a ≤ V.valuation b := by
    let _ := m.1.relation
    by_cases hb : b = 0
    · rw [hb, map_zero, map_zero, hm.2.1, le_zero_iff, V.valuation.zero_iff]
      exact map_eq_zero_iff e e.injective
    · rw [← div_le_one₀ (V.valuation.pos_iff.2 hb), ← map_div₀, V.valuation_le_one_iff, ← he,
        ← hm.2.2, map_div₀]
      exact (ValuativeRel.div_vle_one_iff ((map_ne_zero_iff e e.injective).2 hb)).symm
  have key {C : Affine p} {z : Space p C} {k : C.ring →+* K} (hk : Realizes z V k) {w : C.ringˣ}
      (hw : k w = t) : ∃ c : M ⟶ C, spaceMap p c m = z ∧ ∀ s, c.hom s = e (k s) := by
    have hp (s : C.ring) (hs : s ∈ C.plus) : e.toRingHom.comp k s ∈ M.plus :=
      (he _).2 (hk.plus s hs)
    refine ⟨⟨e.toRingHom.comp k, HuberPair.continuous_of_map_plus (Q := M.toHuberPair) _ hp w ?_,
      hp⟩, Subtype.ext (Spectrum.ext (ValuativeRel.ext (funext fun s ↦ funext fun r ↦
        propext ((hle _ _).trans (hk s r).symm)))), fun _ ↦ rfl⟩
    change IsTopologicallyNilpotent (e (k w))
    rw [hw, ← ht]
    exact M.parameter_nilpotent
  obtain ⟨a, ha, ha'⟩ := key hi hu
  obtain ⟨b, hb, hb'⟩ := key hj hv
  have := IsAlgClosed.of_ringEquiv K M.ring e
  refine ⟨M, a, b, m, hm, ha, hb, fun s t h ↦ by rw [ha', hb', h], fun q _ hq ↦ ?_⟩
  exact IsAlgClosed.exists_root q
    (fun h ↦ hq (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le))

private lemma Realizes.small {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {u : A.ringˣ} (hu : IsTopologicallyNilpotent (u : A.ring)) :
    V.valuation (i u) < 1 := by
  have hv := A.toHuberPair.not_one_vle hu x
  rw [h, map_one, map_one] at hv
  exact lt_of_not_ge hv

variable {L : Type} [Field L]

private lemma Realizes.specialize {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {u : A.ringˣ} (hu : IsTopologicallyNilpotent (u : A.ring))
    {R : Subring K} {W : ValuationSubring L} {f : R →+* L}
    (hR : ∀ a : K, a ∈ R ↔ ∃ n : ℕ, i u ^ n * a ∈ V)
    (hf : ∀ a : R, f a ∈ W ↔ (a : K) ∈ V) :
    ∃ j : A.ring →+* R, (∀ a, (j a : K) = i a) ∧ Realizes x W (f.comp j) := by
  have hi (a : A.ring) : i a ∈ R := by
    obtain ⟨n, hn⟩ := (A.toHuberPair.eventually_pow_mul_mem hu a).exists
    exact (hR _).mpr ⟨n, by rw [← map_pow, ← map_mul]; exact h.plus _ hn⟩
  let j := i.codRestrict R hi
  have hind (b : A.ring) (hb : i b ≠ 0) : (i b)⁻¹ ∈ R := by
    have hp : ¬ x.1.relation.vle b 0 := by
      rw [h, map_zero, map_zero]
      exact (V.valuation.pos_iff.mpr hb).not_ge
    obtain ⟨n, hn⟩ := hu.exists_pow_mem_of_mem_nhds ((x.2.1 b).mem_nhds hp)
    have he := lt_of_not_ge (mt (h b ((u : A.ring) ^ n)).mpr hn)
    apply (hR _).mpr
    refine ⟨n, ?_⟩
    rw [← map_pow, ← div_eq_mul_inv, ← V.valuation_le_one_iff, map_div₀,
      div_le_one₀ (V.valuation.pos_iff.mpr hb)]
    exact he.le
  have hinv (b : A.ring) (hb : i b ≠ 0) : f (j b) * f ⟨_, hind b hb⟩ = 1 := by
    rw [← map_mul, show j b * ⟨_, hind b hb⟩ = 1 from Subtype.ext (mul_inv_cancel₀ hb), map_one]
  have hzero (b : A.ring) : f (j b) = 0 ↔ i b = 0 := by
    constructor
    · exact fun he ↦ by_contra fun hb ↦ left_ne_zero_of_mul_eq_one (hinv b hb) he
    · exact fun he ↦ by rw [show j b = 0 from Subtype.ext he, map_zero]
  refine ⟨j, fun _ ↦ rfl, fun a b ↦ ?_⟩
  rw [h, RingHom.comp_apply, RingHom.comp_apply]
  by_cases hb : i b = 0
  · rw [hb, (hzero b).mpr hb, map_zero, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero,
      V.valuation.zero_iff, W.valuation.zero_iff, hzero]
  · have hb' := left_ne_zero_of_mul_eq_one (hinv b hb)
    rw [← div_le_one₀ (V.valuation.pos_iff.mpr hb), ← div_le_one₀ (W.valuation.pos_iff.mpr hb'),
      ← map_div₀ V.valuation, ← map_div₀ W.valuation, V.valuation_le_one_iff,
      W.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv,
      inv_eq_of_mul_eq_one_right (hinv b hb), ← map_mul f, hf]
    rfl

private lemma common_field_pair [IsAlgClosed K] {V : ValuationSubring K}
    (x : Space p A) (y : Space p B) (i : A.ring →+* K) (j : B.ring →+* K)
    (hi : Realizes x V i) (hj : Realizes y V j) (u : A.ringˣ) (v : B.ringˣ)
    (hu : IsTopologicallyNilpotent (u : A.ring)) (hv : IsTopologicallyNilpotent (v : B.ring))
    (he : i u = j v) :
    ∃ (M : Affine p) (a : M ⟶ A) (b : M ⟶ B) (m : Space p M), IsClosedPoint M m ∧
      spaceMap p a m = x ∧ spaceMap p b m = y ∧
      (∀ s t, i s = j t → a.hom s = b.hom t) ∧
      ∀ q : Polynomial M.ring, q.Monic → q.natDegree ≠ 0 → ∃ z, q.eval z = 0 := by
  obtain ⟨R, L, hL, hL', W, f, t, ht, -, hR, hf, hbd, hlim⟩ :=
    V.exists_complete_specialization (i u) ((V.valuation_le_one_iff _).mp (hi.small hu).le)
      (u.isUnit.map i).ne_zero
  obtain ⟨a, ha, ha'⟩ := hi.specialize hu hR hf
  rw [he] at hR
  obtain ⟨b, hb, hb'⟩ := hj.specialize hv hR hf
  have hau : (f.comp a) u = f t := congrArg f (Subtype.ext ((ha u).trans ht.symm))
  have hbv : (f.comp b) v = f t := congrArg f (Subtype.ext ((hb v).trans (ht.trans he).symm))
  have hs := ha'.small hu
  rw [hau] at hs
  obtain ⟨M, a', b', m, hm, hx, hy, hab, hq⟩ :=
    field_pair hs hbd hlim x y _ _ ha' hb' u v hau hbv
  exact ⟨M, a', b', m, hm, hx, hy, fun s t e ↦ hab s t (congrArg f
    (Subtype.ext ((ha s).trans (e.trans (hb t).symm)))), hq⟩

private lemma exists_realization (x : Space p A) :
    ∃ (K : Type) (_ : Field K) (V : ValuationSubring K) (i : A.ring →+* K), Realizes x V i := by
  let _ := x.1.relation
  let v := ValuativeRel.valuation A.ring
  let R := A.ring ⧸ v.supp
  let K := FractionRing R
  let w := v.onQuot le_rfl
  have hs : nonZeroDivisors R ≤ w.supp.primeCompl := by
    intro a ha
    change a ∉ w.supp
    rw [show w.supp = ⊥ from v.supp_quot_supp]
    exact nonZeroDivisors.ne_zero ha
  let ω := w.extendToLocalization hs K
  let i : A.ring →+* K := (algebraMap R K).comp (Ideal.Quotient.mk v.supp)
  have hω (a : A.ring) : ω (i a) = v a :=
    w.extendToLocalization_apply_map_apply hs K (Ideal.Quotient.mk v.supp a)
  refine ⟨K, inferInstance, ω.valuationSubring, i, fun a b ↦ ?_⟩
  rw [← ω.isEquiv_valuation_valuationSubring, hω, hω]
  exact v.vle_iff_le

private lemma Realizes.extend {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {W : ValuationSubring L} {j : K →+* L} (hj : W.comap j = V) :
    Realizes x W (j.comp i) := by
  have he : V.valuation.IsEquiv (W.valuation.comap j) := by
    rw [Valuation.isEquiv_iff_valuationSubring, V.valuationSubring_valuation, ← hj]
    ext a
    exact (W.valuation_le_one_iff _).symm
  exact fun a b ↦ (h a b).trans (he _ _)

private lemma realize_together {V : ValuationSubring K}
    (x : Space p A) (y : Space p B) (i : A.ring →+* K) (j : B.ring →+* K)
    (hi : Realizes x V i) (hj : Realizes y V j) (u : A.ringˣ) (v : B.ringˣ)
    (hu : IsTopologicallyNilpotent (u : A.ring)) (hv : IsTopologicallyNilpotent (v : B.ring))
    (he : i u = j v) :
    ∃ (M : Affine p) (a : M ⟶ A) (b : M ⟶ B) (m : Space p M), IsClosedPoint M m ∧
      spaceMap p a m = x ∧ spaceMap p b m = y ∧
      (∀ s t, i s = j t → a.hom s = b.hom t) ∧
      ∀ q : Polynomial M.ring, q.Monic → q.natDegree ≠ 0 → ∃ z, q.eval z = 0 := by
  let e := algebraMap K (AlgebraicClosure K)
  obtain ⟨W, hW⟩ := V.exists_comap_eq e
  obtain ⟨M, a, b, m, hm, hx, hy, hab, hq⟩ :=
    common_field_pair x y _ _ (hi.extend hW) (hj.extend hW) u v hu hv (congrArg e he)
  exact ⟨M, a, b, m, hm, hx, hy, fun s t h ↦ hab s t (congrArg e h), hq⟩

/-- Every point is the image of the closed point of an algebraically closed field pair. -/
public theorem exists_geometricPoint (P : Affine p) (x : Space p P) :
    ∃ (M : Affine p) (f : M ⟶ P) (m : Space p M), IsClosedPoint M m ∧ spaceMap p f m = x ∧
      ∀ q : Polynomial M.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, q.eval a = 0 := by
  obtain ⟨K, _, V, i, hi⟩ := exists_realization x
  obtain ⟨M, f, _, m, hm, hx, _, _, hq⟩ := realize_together x x i i hi hi P.parameter P.parameter
    P.parameter_nilpotent P.parameter_nilpotent rfl
  exact ⟨M, f, m, hm, hx, hq⟩

private lemma Realizes.common_extension {P : Affine p} {x : Space p P}
    {V : ValuationSubring K} {W : ValuationSubring L} {i : P.ring →+* K} {j : P.ring →+* L}
    (hi : Realizes x V i) (hj : Realizes x W j) :
    ∃ (E : Type) (_ : Field E) (a : K →+* E) (b : L →+* E) (Ω : ValuationSubring E),
      a.comp i = b.comp j ∧ Ω.comap a = V ∧ Ω.comap b = W := by
  have he (s t : P.ring) := (hi s t).symm.trans (hj s t)
  have hk : RingHom.ker i = RingHom.ker j := by
    ext z
    simpa only [RingHom.mem_ker, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] using he z 0
  have : (RingHom.ker i).IsPrime := RingHom.ker_isPrime i
  let R := P.ring ⧸ RingHom.ker i
  let F := FractionRing R
  let q := Ideal.Quotient.mk (RingHom.ker i)
  let i' : R →+* K := RingHom.kerLift i
  let j' : R →+* L := Ideal.Quotient.lift _ j (fun _ h ↦ RingHom.mem_ker.mp (hk.le h))
  have hi' : Function.Injective i' := RingHom.kerLift_injective i
  have hj' : Function.Injective j' := RingHom.lift_injective_of_ker_le_ideal _ _ hk.ge
  let a : F →+* K := IsFractionRing.lift hi'
  let b : F →+* L := IsFractionRing.lift hj'
  have ha (z : P.ring) : a (algebraMap R F (q z)) = i z := IsFractionRing.lift_algebraMap hi' _
  have hb (z : P.ring) : b (algebraMap R F (q z)) = j z := IsFractionRing.lift_algebraMap hj' _
  have h : V.comap a = W.comap b := by
    ext z
    obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective R z
    have ht' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) ht
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_div₀, map_div₀,
      ← V.valuation_le_one_iff, ← W.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ (V.valuation.pos_iff.mpr ((map_ne_zero a).mpr ht')),
      div_le_one₀ (W.valuation.pos_iff.mpr ((map_ne_zero b).mpr ht'))]
    rw [ha, ha, hb, hb]
    exact he _ _
  let := a.toAlgebra
  let := b.toAlgebra
  obtain ⟨E, hE, l, r, Ω, hlr, hl, hr⟩ :=
    ValuationSubring.exists_common_extension (K := F) V W h
  refine ⟨E, hE, l, r, Ω, ?_, hl, hr⟩
  ext s
  change l (i s) = r (j s)
  rw [← ha, ← hb]
  exact DFunLike.congr_fun hlr _

/-- Two points with the same image in `P` come from one point of an affine perfectoid cone. -/
public theorem amalgamate_point {P A B : Affine p} (f : A ⟶ P) (g : B ⟶ P)
    (x : Space p A) (y : Space p B) (h : spaceMap p f x = spaceMap p g y) :
    ∃ (T : Affine p) (a : T ⟶ A) (b : T ⟶ B) (z : Space p T),
      a ≫ f = b ≫ g ∧ spaceMap p a z = x ∧ spaceMap p b z = y := by
  obtain ⟨K, _, V, i, hi⟩ := exists_realization x
  obtain ⟨L, _, W, j, hj⟩ := exists_realization y
  have hi' : Realizes (spaceMap p f x) V (i.comp f.hom) := fun _ _ ↦ hi _ _
  have hj' : Realizes (spaceMap p f x) W (j.comp g.hom) := by
    rw [h]
    exact fun _ _ ↦ hj _ _
  obtain ⟨E, _, a, b, Ω, he, ha, hb⟩ := hi'.common_extension hj'
  let u := Units.map f.hom.toMonoidHom P.parameter
  let v := Units.map g.hom.toMonoidHom P.parameter
  have hu : IsTopologicallyNilpotent (u : A.ring) := P.parameter_nilpotent.map f.continuous
  have hv : IsTopologicallyNilpotent (v : B.ring) := P.parameter_nilpotent.map g.continuous
  obtain ⟨T, l, r, z, _, hx, hy, hlr, _⟩ :=
    realize_together x y _ _ (hi.extend ha) (hj.extend hb) u v hu hv
      (DFunLike.congr_fun he (P.parameter : P.ring))
  refine ⟨T, l, r, z, RingMap.ext _ _ ?_, hx, hy⟩
  exact RingHom.ext fun s ↦ hlr _ _ (DFunLike.congr_fun he s)

end MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
