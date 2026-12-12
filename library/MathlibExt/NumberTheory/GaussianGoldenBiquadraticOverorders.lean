/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-!
# Gaussian overorders in the biquadratic field of discriminant four hundred

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 6.
-/

namespace NumberField
open QuadraticAlgebra Algebra Module IntermediateField Polynomial _root_.Ideal
open scoped NumberField IntermediateField
private abbrev Quad (A : Type*) [CommRing A] :=
  QuadraticAlgebra A 1 1

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private def ord (E : Quad A ≃ₐ[A] B) (J : Ideal A) : Subalgebra A B
    where
  carrier := {x | (E.symm x).im ∈ J}
  algebraMap_mem'
    a := by
    change (E.symm (algebraMap A B a)).im ∈ J; rw [E.symm.commutes]
    exact J.zero_mem
  zero_mem' := by change (E.symm 0).im ∈ J; rw [map_zero]; exact J.zero_mem
  one_mem' := by change (E.symm 1).im ∈ J; rw [map_one]; exact J.zero_mem
  add_mem' := by
    intro x y hx hy; change (E.symm (x + y)).im ∈ J; rw [map_add]
    exact J.add_mem hx hy
  mul_mem' := by
    intro x y hx hy; change (E.symm (x * y)).im ∈ J; rw [map_mul, im_mul]
    exact
      J.add_mem (J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx))
        (J.mul_mem_left _ hy)

private def coeff (E : Quad A ≃ₐ[A] B) (S : Subalgebra A B) : Ideal A
    where
  carrier := {a | E ⟨0, a⟩ ∈ S}
  zero_mem' := by change E 0 ∈ S; rw [map_zero]; exact S.zero_mem
  add_mem' := by
    intro a b ha hb; change E ⟨0, a + b⟩ ∈ S
    rw [show (⟨0, a + b⟩ : Quad A) = ⟨0, a⟩ + ⟨0, b⟩ by
    ext <;> simp, map_add]
    exact S.add_mem ha hb
  smul_mem' := by
    intro a b hb; change E ⟨0, a * b⟩ ∈ S
    rw [show (⟨0, a * b⟩ : Quad A) = a • ⟨0, b⟩ by
    ext <;> simp [smul_eq_mul], map_smul]
    exact S.smul_mem hb a

private lemma classify (E : Quad A ≃ₐ[A] B) :
    ∃ O : Ideal A ≃o Subalgebra A B,
      (∀ J, O J = ord E J) ∧
        (∀ J, (∀ x, (∀ y, x * y ∈ O J) ↔ (E.symm x).re ∈ J ∧ (E.symm x).im ∈ J)) ∧
          (∀ J, {x | ∀ y, x * y ∈ O J} = ((J.map (algebraMap A B)) : Set B)) ∧
            (∀ J, Nonempty ((B ⧸ (O J).toSubmodule) ≃ₗ[A] (A ⧸ J))) := by
  let O : Ideal A ≃o Subalgebra A B :=
    { toFun := ord E
      invFun := coeff E
      left_inv := by
        intro J; ext a; change (E.symm (E ⟨0, a⟩)).im ∈ J ↔ _
        rw [E.symm_apply_apply]
      right_inv := by
        intro S; ext x; change E ⟨0, (E.symm x).im⟩ ∈ S ↔ x ∈ S; let r := (E.symm x).re
        have eq : E ⟨0, (E.symm x).im⟩ + algebraMap A B r = x := by
          apply E.symm.injective; rw [map_add, E.symm_apply_apply, E.symm.commutes]
          ext <;> simp [r]
        constructor
        · intro h; rw [← eq]; exact S.add_mem h (S.algebraMap_mem _)
        · intro h; have sub := S.sub_mem h (S.algebraMap_mem r)
          rw [← eq, add_sub_cancel_right] at sub; exact sub
      map_rel_iff' := by
        intro J I; constructor
        · intro h a ha
          have mem : E ⟨0, a⟩ ∈ ord E J := by
            change (E.symm (E ⟨0, a⟩)).im ∈ J
            rw [E.symm_apply_apply]; exact ha
          have z := h mem; change (E.symm (E ⟨0, a⟩)).im ∈ I at z; simpa using z
        · intro h x hx; exact h hx }
  have cond (J : Ideal A) (x : B) :
    (∀ y, x * y ∈ O J) ↔ (E.symm x).re ∈ J ∧ (E.symm x).im ∈ J := by
    constructor
    · intro all; have im := all 1; rw [mul_one] at im; have v := all (E ⟨0, 1⟩)
      change (E.symm (x * E ⟨0, 1⟩)).im ∈ J at v
      rw [map_mul, E.symm_apply_apply, im_mul] at v
      simp only [mul_one, mul_zero, add_zero, one_mul] at v
      exact ⟨by simpa using J.sub_mem v im, im⟩
    · rintro ⟨r, i⟩ y; change (E.symm (x * y)).im ∈ J; rw [map_mul, im_mul]
      exact
        J.add_mem (J.add_mem (J.mul_mem_right _ r) (J.mul_mem_right _ i))
          (J.mul_mem_right _ (J.mul_mem_left _ i))
  refine ⟨O, fun _ => rfl, cond, ?_, ?_⟩
  · intro J; ext x; change (∀ y, x * y ∈ O J) ↔ x ∈ J.map _; rw [cond]; constructor
    · rintro ⟨hr, hi⟩
      have eq :
        x =
          algebraMap A B (E.symm x).re +
            algebraMap A B (E.symm x).im * E QuadraticAlgebra.omega := by
        apply E.symm.injective
        simp only [map_add, map_mul, E.symm.commutes, E.symm_apply_apply]
        ext <;> simp [re_mul, im_mul]
      rw [eq]
      exact
        add_mem (Ideal.mem_map_of_mem _ hr)
          ((J.map _).mul_mem_right _ (Ideal.mem_map_of_mem _ hi))
    · intro hx
      let C : Ideal B :=
        { carrier := {y | ∀ z, y * z ∈ O J}, zero_mem' := by intro z; simp,
          add_mem' := by
            intro a b ha hb z; rw [add_mul]
            exact (O J).add_mem (ha z) (hb z),
          smul_mem' := by
            intro a b hb z; change (a * b) * z ∈ _
            rw [mul_comm a b, mul_assoc]; exact hb _ }
      apply (cond J x).mp
      apply
        (show J.map (algebraMap A B) ≤ C from
            Ideal.map_le_iff_le_comap.mpr
              (by
                intro a ha; change ∀ z, algebraMap A B a * z ∈ O J
                apply (cond _ _).mpr; rw [E.symm.commutes]; exact ⟨ha, J.zero_mem⟩))
          hx
  · intro J
    let f : B →ₗ[A] A :=
      { toFun := fun x => (E.symm x).im, map_add' := fun a b => by rw [map_add]; rfl,
        map_smul' := fun a b => by rw [map_smul]; rfl }
    let v := J.mkQ.comp f
    have sur : Function.Surjective v := by
      intro y; obtain ⟨a, rfl⟩ := J.mkQ_surjective y
      exact
        ⟨E ⟨0, a⟩, by change J.mkQ (E.symm (E ⟨0, a⟩)).im = _; rw [E.symm_apply_apply]⟩
    have eq : (O J).toSubmodule = v.ker := by
      ext x
      change (E.symm x).im ∈ J ↔ J.mkQ ((E.symm x).im) = 0
      exact Submodule.Quotient.mk_eq_zero J |>.symm
    exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (v.quotKerEquivOfSurjective sur)⟩

private lemma sqrt_degree {L : Type*} [Field L] [NumberField L] {x : L} {m : ℤ}
    (hx : x ^ 2 = m) (hm : ¬IsSquare (m : ℚ)) : finrank ℚ ℚ⟮x⟯ = 2 := by
  let f : ℚ[X] := X ^ 2 - C (m : ℚ)
  have irr : Irreducible f :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
      (by intro b h; exact hm ⟨b, by simpa [pow_two] using h.symm⟩)
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have root : aeval x f = 0 := by simp [f, hx]
  rw [adjoin.finrank ⟨f, mon, root⟩, ← minpoly.eq_of_irreducible_of_monic irr root mon]
  exact natDegree_X_pow_sub_C _

private lemma intRoot {L : Type*} [Field L] [CharZero L] {t : L} {d : ℤ}
    (sq : t ^ 2 = d) : IsIntegral ℤ t :=
  ⟨X ^ 2 - C d, monic_X_pow_sub_C _ (by decide : 2 ≠ 0), by
    change (aeval t) ((X : ℤ[X]) ^ 2 - C d) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, sq, eq_intCast, sub_self]⟩

private lemma gaussAdj {R : Type*} [CommRing R] {g : R}
    (all : ∀ a : R, ∃ r t : ℤ, a = r + t * g) : Algebra.adjoin ℤ { g } = ⊤ := by
  apply top_unique; intro a _; obtain ⟨r, t, h⟩ := all a; rw [h]
  exact
    add_mem ((Algebra.adjoin ℤ { g }).intCast_mem r)
      (mul_mem ((Algebra.adjoin ℤ { g }).intCast_mem t) (Algebra.subset_adjoin rfl))

private lemma chart {L : Type*} [Field L] [NumberField L] (i s : L) (hi : i ^ 2 = -1)
    (hs : s ^ 2 = 5) (gen : ℚ⟮i⟯ ⊔ ℚ⟮s⟯ = ⊤) :
    let F := ℚ⟮i⟯
    ∃ (j : 𝓞 F) (E : Quad (𝓞 F) ≃ₐ[𝓞 F] (𝓞 L)),
      ((j : F) : L) = i ∧
        j ^ 2 = -1 ∧
          ((E QuadraticAlgebra.omega : 𝓞 L) : L) = (1 + s) / 2 ∧
            (∀ a : 𝓞 F, ∃ u v : ℤ, a = u + v * j) ∧
              finrank ℚ F = 2 ∧ (discr L).natAbs = 400 ∧ finrank ℚ L = 4 := by
  classical
  intro F; let G := ℚ⟮s⟯; let ii := AdjoinSimple.gen ℚ i; let ss := AdjoinSimple.gen ℚ s
  have ri : finrank ℚ F = 2 := sqrt_degree (m := -1) (by simpa using hi) (by norm_num)
  have rs : finrank ℚ G = 2 := sqrt_degree (m := 5) (by simpa using hs) (by norm_num)
  have u : ii ^ 2 = ((-1 : ℤ) : F) := Subtype.ext (by simpa [ii] using hi)
  have v : ss ^ 2 = ((5 : ℤ) : G) :=
    Subtype.ext (by change s ^ 2 = ((5 : ℤ) : L); exact_mod_cast hs)
  have dF : discr F = -4 := by
    simpa using
      discr_eq_of_sq_eq ri u (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
  have dG : discr G = 5 := by
    simpa using
      discr_eq_of_sq_eq rs v (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
  let _gaussianOverorderQuadratic : IsQuadraticExtension ℚ F := ⟨ri⟩
  have cop : IsCoprime (discr F) (discr G) := by rw [dF, dG]; exact ⟨1, 1, by decide⟩
  have dis := linearDisjoint_of_isGalois_isCoprime_discr L F G cop
  have dif := isCoprime_differentIdeal_of_isCoprime_discr L cop
  have dl := natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow L F G dis gen dif
  rw [dF, dG, ri, rs] at dl; norm_num at dl
  have dim := dis.finrank_sup; rw [gen, finrank_top', ri, rs] at dim; norm_num at dim
  let j : 𝓞 F := ⟨ii, intRoot u⟩; let w : G := (1 + ss) / 2
  have allF (a : 𝓞 F) : ∃ r t : ℤ, a = r + t * j := by
    obtain ⟨r, t, e⟩ :=
      (mem_integralClosure_iff_of_sq_eq ri u
            (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide) _).mp
        a.property
    refine ⟨r, t, RingOfIntegers.ext ?_⟩; change (a : F) = (algebraMap (𝓞 F) F) _
    simp only [map_add, map_mul, map_intCast]; norm_num at e; exact e
  have form (a : G) :=
    mem_integralClosure_iff_of_sq_eq rs v (Int.squarefree_natAbs.mp (by decide +kernel))
      (by decide) a
  simp only [show (5 : ℤ) % 4 = 1 by decide, ite_true] at form
  let z : 𝓞 G := ⟨w, (form w).mpr ⟨0, 1, by simp [w]⟩⟩
  have allG (a : 𝓞 G) : ∃ r t : ℤ, a = r + t * z := by
    obtain ⟨r, t, e⟩ := (form _).mp a.property; refine ⟨r, t, RingOfIntegers.ext ?_⟩
    change (a : G) = (algebraMap (𝓞 G) G) _; simp only [map_add, map_mul, map_intCast]
    exact e
  have big :=
    IsDedekindDomain.adjoin_union_eq_top_of_isCoprime_differentialIdeal ℤ (𝓞 L) (𝓞 F)
      (𝓞 G) dis (by rw [← sup_toSubalgebra_of_left, gen]; rfl) dif (gaussAdj allF)
      (gaussAdj allG)
  let W := algebraMap (𝓞 G) (𝓞 L) z
  have valW : (W : L) = (1 + s) / 2 := by
    change (algebraMap G L) ((1 + ss) / 2) = _
    exact rfl
  have wrel : W * W = (1 : 𝓞 F) • (1 : 𝓞 L) + (1 : 𝓞 F) • W := by
    simp only [one_smul]
    apply RingOfIntegers.ext; change (W : L) * (W : L) = 1 + (W : L); rw [valW]
    linear_combination hs / 4
  let h := QuadraticAlgebra.lift ⟨W, wrel⟩
  have ho : h QuadraticAlgebra.omega = W := by simp [h]
  have sur : Function.Surjective h := by
    intro x; change x ∈ h.range
    have top : x ∈ Algebra.adjoin ℤ _ :=
      big ▸ (show x ∈ (⊤ : Subalgebra ℤ (𝓞 L)) from trivial)
    apply Algebra.adjoin_induction (p := fun x _ => x ∈ h.range) _ _ _ _ top
    · rintro a (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact h.range.algebraMap_mem j
      · exact ⟨_, ho⟩
    · intro r; exact h.range.intCast_mem r
    · intro _ _ _ _ a b; exact h.range.add_mem a b
    · intro _ _ _ _ a b; exact h.range.mul_mem a b
  have nmem : ((W : L)) ∉ F := by
    intro a
    have sm : s ∈ F := by
      rw [valW] at a
      have b := F.sub_mem (F.mul_mem (F.natCast_mem 2) a) F.one_mem; convert b using 1
      ring
    have le : G ≤ F :=
      (IntermediateField.adjoin_le_iff ..).mpr (Set.singleton_subset_iff.mpr sm)
    have top : F = ⊤ := (sup_eq_left.mpr le).symm.trans gen; rw [top, finrank_top'] at ri
    omega
  have inj : Function.Injective h := by
    apply (injective_iff_map_eq_zero h).mpr; intro x hx
    let r := x.re; let t := x.im
    have eq : (algebraMap F L (r : F)) + (algebraMap F L (t : F)) * (W : L) = 0 := by
      have e := congrArg (algebraMap (𝓞 L) L) hx
      simp only [h, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def, mul_one,
        map_zero] at e
      change
        (algebraMap (𝓞 L) L)
            ((algebraMap (𝓞 F) (𝓞 L)) r + (algebraMap (𝓞 F) (𝓞 L)) t * W) =
          0 at e
      simpa only [map_add, map_mul, IsScalarTower.algebraMap_apply (𝓞 F) F L,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L] using e
    have tz : t = 0 := by
      by_contra nz
      have nt : (algebraMap F L (t : F)) ≠ 0 := by
        intro q; apply nz
        apply RingOfIntegers.ext; apply (algebraMap F L).injective; exact q
      apply nmem
      rw [show (W : L) = -algebraMap F L (r : F) / algebraMap F L (t : F) by
          field_simp
          linear_combination eq]
      exact F.div_mem (F.neg_mem (r : F).property) (t : F).property
    have rz : r = 0 := by rw [tz] at eq; simpa using eq
    exact QuadraticAlgebra.ext rz tz
  exact
    ⟨j, AlgEquiv.ofBijective h ⟨inj, sur⟩, rfl,
      RingOfIntegers.ext (show ii ^ 2 = -1 by simpa using u), by
      change ((h QuadraticAlgebra.omega : 𝓞 L) : L) = _; rw [ho, valW], allF, ri, dl, dim⟩

private lemma principalOrder (E : Quad A ≃ₐ[A] B) (f : A) :
    ord E (Ideal.span { f }) =
      Algebra.adjoin A {algebraMap A B f * E QuadraticAlgebra.omega} := by
  let W := E QuadraticAlgebra.omega
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ :=
      Ideal.mem_span_singleton.mp (show (E.symm x).im ∈ Ideal.span { f } from hx)
    have eq :
      x = algebraMap A B (E.symm x).re + algebraMap A B c * (algebraMap A B f * W) := by
      apply E.symm.injective
      simp only [W, map_add, map_mul, E.symm.commutes, E.symm_apply_apply]
      ext <;> simp [re_mul, im_mul, hc, mul_comm]
    rw [eq]
    exact
      add_mem ((Algebra.adjoin A _).algebraMap_mem _)
        (mul_mem ((Algebra.adjoin A _).algebraMap_mem _) (Algebra.subset_adjoin rfl))
  · apply Algebra.adjoin_le; apply Set.singleton_subset_iff.mpr
    change (E.symm (algebraMap A B f * E QuadraticAlgebra.omega)).im ∈ Ideal.span { f }
    rw [map_mul, E.symm.commutes, E.symm_apply_apply]; simp [im_mul]

private lemma discFor {L : Type*} [Field L] [NumberField L] (N : Submodule ℤ (𝓞 L))
    (r : finrank ℚ L = 4) (dm : (discr L).natAbs = 400) {a : ℕ}
    (ha : Nat.card ((𝓞 L) ⧸ N) = a) (ap : 0 < a) :
    ∃ b : Basis (Fin 4) ℤ N,
      (Algebra.discr ℤ (fun i => (b i : 𝓞 L))).natAbs = a ^ 2 * 400 := by
  classical
  let c := N.mkQ
  have kills (x : 𝓞 L) : (a : ℤ) • x ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change c ((a : ℤ) • x) = 0; rw [map_smul, ← ha]
    exact_mod_cast (show Nat.card ((𝓞 L) ⧸ N) • c x = 0 from card_nsmul_eq_zero')
  let v : 𝓞 L →ₗ[ℤ] N := ((a : ℤ) • LinearMap.id (R := ℤ) (M := 𝓞 L)).codRestrict N kills
  have inj : Function.Injective v := by
    intro x y eq; have h := congrArg Subtype.val eq
    change (a : ℤ) • x = (a : ℤ) • y at h
    simp only [zsmul_eq_mul, Int.cast_natCast] at h
    exact mul_left_cancel₀ (by exact_mod_cast ap.ne') h
  have eqr : finrank ℤ N = 4 :=
    le_antisymm (by simpa [RingOfIntegers.rank, r] using N.finrank_le)
      (by
        simpa [RingOfIntegers.rank, r] using
          LinearMap.finrank_le_finrank_of_injective inj)
  let b := (finBasis ℤ N).reindex (finCongr eqr)
  let B := (finBasis ℤ (𝓞 L)).reindex (finCongr ((RingOfIntegers.rank L).trans r))
  let w (i : Fin 4) := (b i : 𝓞 L)
  have det := N.natAbs_det_basis_change B b; change (B.det w).natAbs = _ at det
  rw [Basis.det_apply, ha] at det
  refine ⟨b, ?_⟩; change (Algebra.discr ℤ w).natAbs = _
  conv_lhs =>
    rw [← B.toMatrix_map_vecMul w, Algebra.discr_of_matrix_vecMul,
      NumberField.discr_eq_discr L B, Int.natAbs_mul, Int.natAbs_pow, det, dm]

open Classical in
private lemma overorders {L : Type*} [Field L] [NumberField L] (i s : L) (hi : i ^ 2 = -1)
    (hs : s ^ 2 = 5) (gen : ℚ⟮i⟯ ⊔ ℚ⟮s⟯ = ⊤) :
    let F := ℚ⟮i⟯
    let A := 𝓞 F
    let B := 𝓞 L
    ∃ (j : A) (w : B) (O : Ideal A ≃o Subalgebra A B),
      ((j : F) : L) = i ∧
        (w : L) = (1 + s) / 2 ∧
          (∀ f : A, O (Ideal.span { f }) = Algebra.adjoin A {algebraMap A B f * w}) ∧
            (∀ J : Ideal A,
                {x : B | ∀ y : B, x * y ∈ O J} = (J.map (algebraMap A B) : Set B)) ∧
              (∀ J : Ideal A, Nonempty ((B ⧸ (O J).toSubmodule) ≃ₗ[A] (A ⧸ J))) ∧
                let low := O (Ideal.span {(2 : A)})
                let mid := O (Ideal.span {1 + j})
                let high := O ⊤
                low = Algebra.adjoin A {algebraMap A B j * (2 * w - 1)} ∧
                  high = ⊤ ∧
                    low < mid ∧
                      mid < high ∧
                        (∀ S : Subalgebra A B, low ≤ S ↔ S = low ∨ S = mid ∨ S = high) ∧
                          ∀ S : Subalgebra A B,
                            low ≤ S →
                              ∃ b : Basis (Fin 4) ℤ (S.toSubmodule.restrictScalars ℤ),
                                (Algebra.discr ℤ (fun k => (b k : B))).natAbs =
                                  if S = low then 6400
                                  else if S = mid then 1600 else 400 := by
  classical
  intro F A B; obtain ⟨j, E, hj, sq, hw, _, r, dm, dim⟩ := chart i s hi hs gen
  obtain ⟨O, ord, _, cond, quot⟩ := classify E; let w := E QuadraticAlgebra.omega
  have principal (f : A) :
    O (Ideal.span { f }) = Algebra.adjoin A {algebraMap A B f * w} :=
    (ord _).trans (principalOrder E _)
  refine ⟨j, w, O, hj, hw, principal, cond, quot, ?_⟩; intro low mid high
  let M := Ideal.span {1 + j}; let D := Ideal.span {(2 : A)}
  have fj : (1 + j) ^ 2 = 2 * j := by linear_combination sq
  have jUnit : IsUnit j := isUnit_iff_exists_inv.mpr ⟨-j, by linear_combination -sq⟩
  have pow2 : M ^ 2 = D := by
    rw [Ideal.span_singleton_pow, fj, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr jUnit, Ideal.mul_top]
  have dN : D.absNorm = 4 := by
    rw [show D = Ideal.span {((2 : ℕ) : A)} from rfl, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, r]
    decide
  have mN : M.absNorm = 2 := by
    have h := congrArg Ideal.absNorm pow2
    rw [map_pow, dN] at h; exact Nat.pow_left_injective (by decide : 2 ≠ 0) h
  have n0 : M ≠ 0 := by intro eq; rw [eq, map_zero] at mN; contradiction
  have prime :=
    Ideal.prime_of_isPrime n0
      (Ideal.isPrime_of_irreducible_absNorm (by rw [mN]; exact Nat.prime_two))
  have mH : M < ⊤ :=
    lt_top_iff_ne_top.mpr (fun e => by rw [e, Ideal.absNorm_top] at mN; contradiction)
  have dM : D < M :=
    lt_of_le_of_ne (Ideal.dvd_iff_le.mp (pow2 ▸ dvd_pow_self M (by decide : 2 ≠ 0)))
      (fun e => by rw [e, mN] at dN; contradiction)
  have hiTop : high = ⊤ := O.map_top
  have order (S : Subalgebra A B) : low ≤ S ↔ S = low ∨ S = mid ∨ S = high := by
    constructor
    · intro le; obtain ⟨I, rfl⟩ := O.surjective S
      have d : I ∣ M ^ 2 := by rw [pow2]; exact Ideal.dvd_iff_le.mpr (O.le_iff_le.mp le)
      obtain ⟨k, hk, he⟩ := (dvd_prime_pow prime 2).mp d
      have e := associated_iff_eq.mp he
      interval_cases k <;> simp only [pow_zero, pow_one, Ideal.one_eq_top, pow2] at e
      · exact Or.inr (Or.inr (congrArg O e))
      · exact Or.inr (Or.inl (congrArg O e))
      · exact Or.inl (congrArg O e)
    · rintro (rfl | rfl | rfl)
      · exact le_rfl
      · exact O.monotone dM.le
      · exact O.monotone (le_top : D ≤ ⊤)
  let jB := algebraMap A B j
  have jBsq : jB ^ 2 = -1 := by
    change (algebraMap A B j) ^ 2 = _
    rw [← map_pow, sq, map_neg, map_one]
  have adj : low = Algebra.adjoin A {jB * (2 * w - 1)} := by
    rw [show low = Algebra.adjoin A {algebraMap A B 2 * w} from principal _]
    rw [map_ofNat]
    apply le_antisymm <;> apply Algebra.adjoin_le <;> apply Set.singleton_subset_iff.mpr
    · let S := Algebra.adjoin A {jB * (2 * w - 1)}
      have eq : 2 * w = -jB * (jB * (2 * w - 1)) + 1 := by
        linear_combination (2 * w - 1) * jBsq
      change 2 * w ∈ S; rw [eq]
      exact
        S.add_mem (S.mul_mem (S.neg_mem (S.algebraMap_mem j)) (Algebra.subset_adjoin rfl))
          S.one_mem
    · let S := Algebra.adjoin A {2 * w}
      exact
        S.mul_mem (S.algebraMap_mem j) (S.sub_mem (Algebra.subset_adjoin rfl) S.one_mem)
  refine ⟨adj, hiTop, O.strictMono dM, O.strictMono mH, order, ?_⟩; intro S hS
  have card (J : Ideal A) :
    Nat.card (B ⧸ ((O J).toSubmodule.restrictScalars ℤ)) = J.absNorm :=
    (Nat.card_congr (quot J).some.toEquiv).trans J.absNorm_eq_natCard.symm
  have neq : mid ≠ low := (O.strictMono dM).ne'
  have nm : high ≠ mid := (O.strictMono mH).ne'
  have nl : high ≠ low := ((O.strictMono dM).trans (O.strictMono mH)).ne'
  rcases (order _).mp hS with rfl | rfl | rfl
  · simp only [ite_true, eq_self]; exact discFor _ dim dm ((card D).trans dN) (by decide)
  · simp only [ite_eq_right neq, ite_true, eq_self]
    exact discFor _ dim dm ((card M).trans mN) (by decide)
  · simp only [ite_eq_right nl, ite_eq_right nm]
    exact discFor _ dim dm ((card ⊤).trans Ideal.absNorm_top) (by decide)

open Classical in
/-- **The three Gaussian orders in a biquadratic discriminant example.**
In the compositum of the Gaussian field and the field of the square root of five, put
omega equal to half of one plus that square root. The subalgebras over the Gaussian integers
(orders in the compositum exactly for nonzero coefficient ideals) are classified without
repetition by their coefficient ideals at omega. In particular, the subalgebra generated by
a Gaussian multiple of omega corresponds to the principal ideal of its coefficient.
The conductor into the full integer ring is the extended coefficient
ideal, and the additive quotient is the Gaussian integers modulo that ideal.

Above the product order generated by the Gaussian integers and a square root of minus
five there is exactly one proper intermediate order. Its coefficient ideal is generated
by one plus the imaginary unit. The absolute discriminants of the product order, the
middle order, and the maximal order are respectively 6400, 1600, and 400.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 6.6(c), the biquadratic example on p. 101, with Lemma 6.5, p. 100. The
example contrasts the product and field discriminants. The overorders, conductors,
quotients and the middle discriminant are computed here. -/
public theorem gaussian_golden_biquadratic_conductor_and_overorders {L : Type*} [Field L]
    [NumberField L] (i s : L) (hi : i ^ 2 = -1) (hs : s ^ 2 = 5) (gen : ℚ⟮i⟯ ⊔ ℚ⟮s⟯ = ⊤) :
    let F := ℚ⟮i⟯
    let A := 𝓞 F
    let B := 𝓞 L
    ∃ (j : A) (w : B) (O : Ideal A ≃o Subalgebra A B),
      ((j : F) : L) = i ∧
        (w : L) = (1 + s) / 2 ∧
          (∀ f : A, O (Ideal.span { f }) = Algebra.adjoin A {algebraMap A B f * w}) ∧
            (∀ J : Ideal A,
                {x : B | ∀ y : B, x * y ∈ O J} = (J.map (algebraMap A B) : Set B)) ∧
              (∀ J : Ideal A, Nonempty ((B ⧸ (O J).toSubmodule) ≃ₗ[A] (A ⧸ J))) ∧
                let low := O (Ideal.span {(2 : A)})
                let mid := O (Ideal.span {1 + j})
                let high := O ⊤
                low = Algebra.adjoin A {algebraMap A B j * (2 * w - 1)} ∧
                  high = ⊤ ∧
                    low < mid ∧
                      mid < high ∧
                        (∀ S : Subalgebra A B, low ≤ S ↔ S = low ∨ S = mid ∨ S = high) ∧
                          ∀ S : Subalgebra A B,
                            low ≤ S →
                              ∃ b : Basis (Fin 4) ℤ (S.toSubmodule.restrictScalars ℤ),
                                (Algebra.discr ℤ (fun k => (b k : B))).natAbs =
                                  if S = low then 6400
                                  else if S = mid then 1600 else 400 :=
  overorders i s hi hs gen


end NumberField
