/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FiniteIndexCorestriction
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# Corestriction from the rotation subgroup
-/

namespace groupCohomology
open CategoryTheory Rep Additive
private abbrev T (G M : Type) [Group G] [AddCommGroup M] :=
  Rep.trivial ℤ G M

private local instance corestrictionTrivialRestriction {G M : Type} [Group G]
    [AddCommGroup M] (H : Subgroup G) : (Rep.res H.subtype (T G M)).IsTrivial :=
  ⟨fun _ => rfl⟩

private noncomputable abbrev char {G : Type} [Group G] (A : Rep ℤ G) [A.IsTrivial]
    (z : H1 A) (g : G) :=
  (H1IsoOfIsTrivial A).hom z (ofMul g)

private lemma char_mul {G : Type} [Group G] (A : Rep ℤ G) [A.IsTrivial] (z : H1 A)
    (g h : G) : char A z (g * h) = char A z g + char A z h :=
  ((H1IsoOfIsTrivial A).hom z).map_add ..

private lemma char_pow {G : Type} [Group G] (A : Rep ℤ G) [A.IsTrivial] (z : H1 A) (g : G)
    (n : ℕ) : char A z (g ^ n) = n • char A z g :=
  ((H1IsoOfIsTrivial A).hom z).map_nsmul ..

private lemma twoCosets {G : Type} [Group G] (H : Subgroup G) (s : G) (out : s ∉ H)
    (cover : ∀ g : G, g ∈ H ∨ ∃ h : H, g = s * h.val) :
    ∃ e : Fin 2 ≃ (G ⧸ H), e 0 = ((1 : G) : G ⧸ H) ∧ e 1 = (s : G ⧸ H) := by
  classical
  let f : Fin 2 → G ⧸ H := ![((1 : G) : G ⧸ H), (s : G ⧸ H)]
  have ne : f 0 ≠ f 1 := by
    intro h
    exact
      out
        (by
          simpa only [inv_one, one_mul] using
            (QuotientGroup.eq.mp (show ((1 : G) : G ⧸ H) = (s : G ⧸ H) from h)))
  have bi : Function.Bijective f := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        first
        | exact fun _ => rfl
        | exact fun h => (ne h).elim
        | exact fun h => (ne h.symm).elim
    · intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rcases cover g with h | ⟨h, rfl⟩
      · exact ⟨0, QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using h)⟩
      · exact
          ⟨1, QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using h.property)⟩
  exact ⟨Equiv.ofBijective f bi, rfl, rfl⟩

private lemma core {G M : Type} [Group G] [AddCommGroup M] (H : Subgroup G)
    [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)] (r : H) (s : G)
    (out : s ∉ H) (cover : ∀ g : G, g ∈ H ∨ ∃ h : H, g = s * h.val)
    (inv : s⁻¹ * r.val = (r⁻¹ : H).val * s⁻¹) (k : ℕ) (sq : s * s = (r ^ k : H).val)
    (z : H1 (Rep.res H.subtype (T G M))) :
    let A := T G M
    let B := Rep.res H.subtype A
    let c := cor H A 1 z
    char A c r.val = 0 ∧ char A c s = k • char B z r := by
  classical
  intro A B c; let U := Rep.coind H.subtype B; let S := coindIso B 1
  obtain ⟨v, hv⟩ : ∃ v : cocycles₁ U, H1π U v = S.inv z :=
    H1_induction_on (S.inv z) (fun v => ⟨v, rfl⟩)
  let b (g a : G) : M := (v g).val a
  have law (g h a : G) : b (g * h) a = b h (a * g) + b g a :=
    congrArg (fun w : U => w.val a) ((mem_cocycles₁_iff v).mp v.property g h)
  have stable (g x : G) (h : H) : b g (h.val * x) = b g x := (v g).property h x
  have sh : S.hom (H1π U v) = z := by rw [hv]; exact S.inv_hom_id_apply _
  have val (h : H) : char B z h = b h.val 1 := by
    rw [← sh]; dsimp only [S]
    rw [coindIso_hom_eq]
    rw [H1π_comp_map_apply (A := U) H.subtype
        ((resCoindAdjunction ℤ H.subtype).counit.app B) v]
    unfold char
    exact
      (H1IsoOfIsTrivial_H1π_apply_apply (A := B)
            (mapCocycles₁ H.subtype ((resCoindAdjunction ℤ H.subtype).counit.app B) v)
            (ofMul h)).trans
        rfl
  obtain ⟨e, e0, e1⟩ := twoCosets H s out cover; let rep (i : Fin 2) : G := ![1, s] i
  let t (q : G ⧸ H) := rep (e.symm q)
  have sec (q : G ⧸ H) : (t q : G ⧸ H) = q := by
    obtain ⟨i, rfl⟩ := e.surjective q
    simp only [t, e.symm_apply_apply]
    fin_cases i <;>
      first
      | exact e0.symm
      | exact e1.symm
  let _transferCosetFintype := Fintype.ofFinite (G ⧸ H)
  have res (g : G) : char A c g = b g 1 + b g s⁻¹ := by
    change
      char A
          (map (MonoidHom.id G) ((Rep.coindResAdjunction ℤ H).counit.app A) 1 (S.inv z))
          g =
        _
    rw [← hv, H1π_comp_map_apply]; unfold char; rw [H1IsoOfIsTrivial_H1π_apply_apply]
    change ((Rep.coindResAdjunction ℤ H).counit.app A).hom (v g) = _
    rw [(cor_spec H A).1 t sec]; change (∑ q : G ⧸ H, b g (t q)⁻¹) = _
    rw [←
      Fintype.sum_equiv e (fun i => b g (rep i)⁻¹) _
        (fun i => by simp only [t, e.symm_apply_apply]),
      Fin.sum_univ_two]
    simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one]
  have m := law s⁻¹ r.val 1; rw [inv, law, one_mul, one_mul] at m
  have h := stable s⁻¹ 1 r⁻¹; rw [mul_one] at h; rw [h] at m
  have a := law s s 1; rw [sq, one_mul] at a
  have si : s⁻¹ = (r ^ k : H).val⁻¹ * s := by rw [← sq]; group
  have eq : b s s⁻¹ = b s s := by rw [si]; exact stable s s ((r ^ k)⁻¹)
  have diff : b r.val s⁻¹ = b (r⁻¹ : H).val 1 :=
    add_right_cancel (m.symm.trans (add_comm _ _))
  constructor
  · rw [res, diff, ← val, ← val,
      show char B z r⁻¹ = -char B z r from ((H1IsoOfIsTrivial B).hom z).map_neg (ofMul r),
      add_neg_cancel]
  · rw [res, eq, add_comm, ← a, ← val, char_pow]

private noncomputable def evalCyclic (n : ℕ) (M : Type) [AddCommGroup M] :
    (ZMod n →+ M) ≃ { a : M // n • a = 0 }
    where
  toFun
    f := ⟨f 1, by rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
  invFun
    a :=
    ZMod.lift n
      ⟨zmultiplesHom _ a.val, by
        simpa only [zmultiplesHom_apply, natCast_zsmul] using a.property⟩
  left_inv
    f := by
    ext k; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
    rw [show (i : ZMod n) = Int.castAddHom _ i from rfl, ZMod.lift_castAddHom,
      zmultiplesHom_apply, ← map_zsmul, zsmul_eq_mul, mul_one]
    rfl
  right_inv
    a := by
    apply Subtype.ext; change (ZMod.lift n _) 1 = a.val
    rw [show (1 : ZMod n) = Int.castAddHom _ (1 : ℤ) by simp, ZMod.lift_castAddHom,
      zmultiplesHom_apply, one_zsmul]

private noncomputable def evalRot {G M : Type} [Group G] [AddCommGroup M] (H : Subgroup G)
    {n : ℕ} (E : ZMod n ≃+ Additive H) :
    H1 (Rep.res H.subtype (T G M)) ≃ { a : M // n • a = 0 } :=
  (H1IsoOfIsTrivial (Rep.res H.subtype (T G M))).toLinearEquiv.toEquiv.trans
    ((show (Additive H →+ M) ≃ (ZMod n →+ M) from
          { toFun := fun f => f.comp E.toAddMonoidHom,
            invFun := fun f => f.comp E.symm.toAddMonoidHom,
            left_inv := fun f => by ext x; simp,
            right_inv := fun f => by ext x; simp }).trans
      (evalCyclic n M))

private def dH (n : ℕ) : Subgroup (DihedralGroup (2 * n))
    where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

private def qH (n : ℕ) : Subgroup (QuaternionGroup n)
    where
  carrier := Set.range QuaternionGroup.a
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

private noncomputable def dmark (n : ℕ) : ZMod (2 * n) ≃+ Additive (dH n) :=
  AddEquiv.ofBijective
    (show ZMod (2 * n) →+ Additive (dH n) from
      { toFun := fun i => ofMul ⟨DihedralGroup.r i, i, rfl⟩, map_zero' := rfl,
        map_add' := fun _ _ => rfl })
    ⟨fun _ _ h =>
      DihedralGroup.r.inj (congrArg (fun z : Additive (dH n) => z.toMul.val) h), fun x =>
      by obtain ⟨i, hi⟩ := x.toMul.property; exact ⟨i, congrArg ofMul (Subtype.ext hi)⟩⟩

private noncomputable def qmark (n : ℕ) : ZMod (2 * n) ≃+ Additive (qH n) :=
  AddEquiv.ofBijective
    (show ZMod (2 * n) →+ Additive (qH n) from
      { toFun := fun i => ofMul ⟨QuaternionGroup.a i, i, rfl⟩, map_zero' := rfl,
        map_add' := fun _ _ => rfl })
    ⟨fun _ _ h =>
      QuaternionGroup.a.inj (congrArg (fun z : Additive (qH n) => z.toMul.val) h),
      fun x => by
      obtain ⟨i, hi⟩ := x.toMul.property
      exact ⟨i, congrArg ofMul (Subtype.ext hi)⟩⟩

private lemma pictures (n : ℕ) [NeZero n] (M : Type) [AddCommGroup M] :
    let D := DihedralGroup (2 * n)
    let Q := QuaternionGroup n
    let H := dH n
    let J := qH n
    (∀ [DecidableRel (QuotientGroup.rightRel H)] (z : H1 (Rep.res H.subtype (T D M))),
        cor H (T D M) 1 z = 0) ∧
      (∀ [DecidableRel (QuotientGroup.rightRel J)] (z : H1 (Rep.res J.subtype (T Q M))),
        let c := cor J (T Q M) 1 z
        let a := (evalRot J (qmark n) z).val
        ∀ i : ZMod (2 * n), char (T Q M) c (.a i) = 0 ∧ char (T Q M) c (.xa i) = n • a) := by
  classical
  intro D Q H J; constructor
  · intro dec z; let r : H := ((dmark n) 1).toMul; let s : D := .sr 0
    have out : s ∉ H := by
      rintro ⟨i, h⟩
      change DihedralGroup.r i = DihedralGroup.sr 0 at h; cases h
    have cover (g : D) : g ∈ H ∨ ∃ h : H, g = s * h.val := by
      cases g with
      | r i => exact Or.inl ⟨i, rfl⟩
      | sr i =>
        exact
          Or.inr
            ⟨⟨.r i, i, rfl⟩, by change DihedralGroup.sr i = .sr (0 + i); rw [zero_add]⟩
    obtain ⟨hr, hs⟩ :=
      core H r s out cover (by change DihedralGroup.sr (0 + 1) = .sr (0 - (-1)); simp) 0
        (by change DihedralGroup.r (0 - 0) = 1; simp) z
    let c := cor H (T D M) 1 z
    have zero (i : ZMod (2 * n)) : char (T D M) c (.r i) = 0 := by
      rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow, char_pow]
      change char (T D M) c (DihedralGroup.r 1) = 0 at hr; rw [hr, nsmul_zero]
    apply (H1IsoOfIsTrivial (T D M)).toLinearEquiv.injective; rw [map_zero]
    apply AddMonoidHom.ext; intro g; change char (T D M) c g.toMul = 0
    cases g.toMul with
    | r i => exact zero i
    | sr i =>
      rw [show (DihedralGroup.sr i : D) = s * (.r i) by
          change .sr i = DihedralGroup.sr (0 + i); rw [zero_add],
        char_mul, zero, add_zero]
      exact hs.trans (zero_nsmul _)
  · intro dec z; let r : J := ((qmark n) 1).toMul; let s : Q := .xa 0
    have out : s ∉ J := by
      rintro ⟨i, h⟩
      change QuaternionGroup.a i = QuaternionGroup.xa 0 at h; cases h
    have cover (g : Q) : g ∈ J ∨ ∃ h : J, g = s * h.val := by
      cases g with
      | a i => exact Or.inl ⟨i, rfl⟩
      | xa i =>
        exact
          Or.inr
            ⟨⟨.a i, i, rfl⟩, by change QuaternionGroup.xa i = .xa (0 + i); rw [zero_add]⟩
    have inv : s⁻¹ * r.val = (r⁻¹ : J).val * s⁻¹ := by
      change QuaternionGroup.xa _ = .xa _; congr 1; abel
    have sq : s * s = (r ^ n : J).val := by
      change QuaternionGroup.xa 0 * .xa 0 = (QuaternionGroup.a 1) ^ n
      rw [← pow_two, QuaternionGroup.xa_sq, QuaternionGroup.a_one_pow]
    obtain ⟨hr, hs⟩ := core J r s out cover inv n sq z; intro c a i
    have zero : char (T Q M) c (.a i) = 0 := by
      rw [← ZMod.natCast_zmod_val i, ← QuaternionGroup.a_one_pow, char_pow]
      change char (T Q M) c (QuaternionGroup.a 1) = 0 at hr; rw [hr, nsmul_zero]
    refine ⟨zero, ?_⟩
    rw [show (QuaternionGroup.xa i : Q) = s * (.a i) by
        change .xa i = QuaternionGroup.xa (0 + i); rw [zero_add],
      char_mul, zero, add_zero]
    exact hs

private abbrev RatT :=
  AddCircle (1 : ℚ)

private lemma torsCard (n : ℕ) (pos : 0 < n) : Nat.card { x : RatT // n • x = 0 } = n := by
  classical
  let S : Set RatT := {x | n • x = 0}
  let _coreTorsionFinite : Finite S := (AddCircle.finite_torsion (1 : ℚ) pos).to_subtype
  let u : RatT := ((1 / (n : ℚ) : ℚ) : RatT)
  let _corePositivePeriod : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  have o : addOrderOf u = n := AddCircle.addOrderOf_period_div (p := 1) pos
  have z : n • u = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (o ▸ dvd_refl n)
  have h : (AddSubgroup.zmultiples u : Set RatT) ⊆ S := by
    rintro _ ⟨j, rfl⟩
    change n • (j • u) = 0; rw [smul_comm n j, z, smul_zero]
  apply Nat.le_antisymm
  · have le :=
      AddCircle.card_torsion_le_of_isSMulRegular (1 : ℚ) n pos.ne'
        (show IsSMulRegular ℚ n by
          intro x y e; simp only [nsmul_eq_mul] at e
          exact mul_left_cancel₀ (by exact_mod_cast pos.ne') e)
    change Nat.card S ≤ _; rw [Nat.card_coe_set_eq]
    exact ENat.toNat_le_toNat le (by simp)
  · change _ ≤ Nat.card S; rw [← o, ← Nat.card_zmultiples]
    exact Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)

private lemma size (n : ℕ) [NeZero n] [DecidableRel (QuotientGroup.rightRel (qH n))] :
    let H := qH n
    let A := T (QuaternionGroup n) RatT
    let c := (cor H A 1).hom
    Nat.card c.ker = n ∧ Nat.card c.range = 2 := by
  classical
  intro H A c; let S := H1 (Rep.res H.subtype A)
  let E := evalRot (M := RatT) H (qmark n); let npos := NeZero.pos n
  have full : Nat.card S = 2 * n := (Nat.card_congr E).trans (torsCard (2 * n) (by omega))
  have crit (z : S) : c z = 0 ↔ n • (E z).val = 0 := by
    have v := (pictures n RatT).2 z; constructor
    · intro h; have hh := (v (0 : ZMod (2 * n))).2; change char A (c z) _ = _ at hh
      rw [h] at hh; simpa only [char, map_zero, AddMonoidHom.zero_apply] using hh.symm
    · intro h; apply (H1IsoOfIsTrivial A).toLinearEquiv.injective; rw [map_zero]
      apply AddMonoidHom.ext; intro g; change char A (c z) g.toMul = 0
      cases g.toMul with
      | a i => exact (v i).1
      | xa i => exact (v i).2.trans h
  let e : c.ker ≃ { x : RatT // n • x = 0 } :=
    { toFun := fun z => ⟨(E z.val).val, (crit _).mp z.property⟩,
      invFun := fun a =>
        ⟨E.symm ⟨a.val, by rw [mul_smul, a.property, smul_zero]⟩,
          (crit _).mpr (by rw [E.apply_symm_apply]; exact a.property)⟩,
      left_inv := fun z => Subtype.ext (E.symm_apply_apply _),
      right_inv := fun a => by
        apply Subtype.ext; change (E (E.symm _)).val = a.val
        rw [E.apply_symm_apply] }
  have k := (Nat.card_congr e).trans (torsCard n npos); refine ⟨k, ?_⟩
  have mul := AddSubgroup.card_ker_mul_card_range c.toAddMonoidHom
  change Nat.card c.ker * Nat.card c.range = Nat.card S at mul
  rw [k, full, mul_comm 2] at mul; exact Nat.eq_of_mul_eq_mul_left npos mul

/-- **Degree-one corestriction for dihedral and dicyclic groups.**
Take the rotation subgroup of order 2n in the dihedral and dicyclic groups of order 4n.
With trivial abelian coefficients, evaluate a degree-one class on a fixed rotation generator to get
an element a killed by 2n; every such a occurs exactly once. Dihedral corestriction is zero.
Dicyclic corestriction vanishes on the rotations and takes the value n times a on every element of
the other coset. With coefficients in the rationals modulo the integers the latter map has kernel of
order n and image of order two.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter II, Example 1.29, p. 70; the transfer interpretation is discussed in
Proposition 3.2, p. 79. The two groups and their character calculations are specializations.
-/
public theorem dihedral_dicyclic_degree_one_corestriction (n : ℕ) (hn : 2 ≤ n) :
    let _corestrictionPositiveN : NeZero n := ⟨by omega⟩
    ∃ (H : Subgroup (DihedralGroup (2 * n))) (J : Subgroup (QuaternionGroup n)),
      H.carrier = Set.range DihedralGroup.r ∧
        J.carrier = Set.range QuaternionGroup.a ∧
          ∃ (hr : DihedralGroup.r 1 ∈ H) (ha : QuaternionGroup.a 1 ∈ J),
            (∀ (M : Type) [AddCommGroup M]
                [_coreDihedralRel : DecidableRel (QuotientGroup.rightRel H)]
                [_coreDicyclicRel : DecidableRel (QuotientGroup.rightRel J)],
                let A := Rep.trivial ℤ (DihedralGroup (2 * n)) M
                let B := Rep.trivial ℤ (QuaternionGroup n) M
                ∃ (E : H1 (Rep.res H.subtype A) ≃ { a : M // (2 * n) • a = 0 }) (F :
                  H1 (Rep.res J.subtype B) ≃ { a : M // (2 * n) • a = 0 }),
                  (∀ x,
                      (E x).val =
                        (H1IsoOfIsTrivial (Rep.trivial ℤ H M)).hom x
                          (ofMul (⟨.r 1, hr⟩ : H))) ∧
                    (∀ x,
                        (F x).val =
                          (H1IsoOfIsTrivial (Rep.trivial ℤ J M)).hom x
                            (ofMul (⟨.a 1, ha⟩ : J))) ∧
                      (∀ x, cor H A 1 x = 0) ∧
                        ∀ x i,
                          let f := (H1IsoOfIsTrivial B).hom (cor J B 1 x)
                          f (ofMul (.a i)) = 0 ∧ f (ofMul (.xa i)) = n • (F x).val) ∧
              (∀ [_coreRationalDicyclicRel : DecidableRel (QuotientGroup.rightRel J)],
                let c :=
                  (cor J (Rep.trivial ℤ (QuaternionGroup n) (AddCircle (1 : ℚ))) 1).hom
                Nat.card c.ker = n ∧ Nat.card c.range = 2) := by
  intro _corestrictionPositiveN; refine ⟨dH n, qH n, rfl, rfl, ⟨1, rfl⟩, ⟨1, rfl⟩, ?_, ?_⟩
  · intro M _ _ _ A B
    exact
      ⟨evalRot _ (dmark n), evalRot _ (qmark n), fun _ => rfl, fun _ => rfl,
        (pictures n M).1, (pictures n M).2⟩
  · intro rel; exact size n


end groupCohomology
