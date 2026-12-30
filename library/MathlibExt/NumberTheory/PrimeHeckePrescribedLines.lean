/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.SLTwoZModSurjective
import Mathlib.Tactic

/-!
# Simultaneous Hecke representatives with a prescribed matching of projective lines

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Lemma 5.24.
-/

namespace Matrix
open Module LinearMap Submodule
open scoped MatrixGroups
private abbrev M (k : Type*) := Matrix (Fin 2) (Fin 2) k
private abbrev G := SL(2, ℤ)
private abbrev red (p : ℕ) : M ℤ →+* M (ZMod p) := (Int.castRingHom (ZMod p)).mapMatrix
private abbrev F (p : ℕ) [Fact p.Prime] (A : M ℤ) := (red p A).mulVecLin
private abbrev Line (p : ℕ) [Fact p.Prime] :=
  {L : Submodule (ZMod p) (Fin 2 → ZMod p) // finrank (ZMod p) L=1}

private lemma divide (p : ℕ) {A : M ℤ} (h : red p A = 0) : ∃ Q : M ℤ, A=(p:ℤ) • Q := by
  have d i j := (ZMod.intCast_zmod_eq_zero_iff_dvd (A i j) p).mp (congrFun (congrFun h i) j)
  choose q hq using d; exact ⟨q,Matrix.ext fun i j => hq i j⟩
private lemma dims (p : ℕ) [hp : Fact p.Prime] (A : M ℤ) (h : A.det = p) :
    finrank (ZMod p) (F p A).range=1 ∧ finrank (ZMod p) (F p A).ker=1 := by
  have nz : red p A≠0 := by
    intro hz; obtain ⟨Q,e⟩ := divide p hz
    rw [e,det_smul,Fintype.card_fin] at h
    have bad : (p:ℤ)∣1 := ⟨Q.det,by
      apply mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p:ℤ)≠0)
      linear_combination -h⟩
    exact hp.out.not_dvd_one (by exact_mod_cast bad)
  have d : (red p A).det=0 := by rw [←RingHom.map_det,h]; simp
  have nr : finrank (ZMod p) (F p A).range≠0 := by
    intro z; apply nz; apply Matrix.toLin'.injective; change F p A=_
    simpa using LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
  have nk : finrank (ZMod p) (F p A).ker≠0 := by
    intro z; have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
    exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)).ne_zero d
  have n := (F p A).finrank_range_add_finrank_ker; simp only [finrank_pi,Fintype.card_fin] at n
  omega

private lemma leftDiv (p : ℕ) [hp : Fact p.Prime] {A B : M ℤ} (ha : A.det = p) (hb : B.det = p)
    (h : (F p A).ker ≤ (F p B).ker) : ∃ U : G, U.val*A=B := by
  have z : red p (A*A.adjugate)=0 := by
    rw [mul_adjugate,ha]; change (red p) ((p:ℤ) • (1:M ℤ))=0
    ext i j; change ((↑p*((1:M ℤ) i j):ℤ):ZMod p)=0; simp
  have out : red p (B*A.adjugate)=0 := by
    rw [map_mul] at z ⊢; ext i j
    let col := (red p A.adjugate).col j
    have m : col ∈ (F p A).ker := funext fun i => congrFun (congrFun z i) j
    exact congrFun (h m) i
  obtain ⟨Q,eq⟩ := divide p out
  have qa : Q*A=B := by
    have e := congrArg (· * A) eq
    rw [mul_assoc,adjugate_mul,ha,Matrix.mul_smul,mul_one,Matrix.smul_mul] at e
    ext i j
    exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p:ℤ)≠0)
      (congrFun (congrFun e.symm i) j)
  refine ⟨⟨Q,mul_right_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p:ℤ)≠0) ?_⟩,qa⟩
  rw [one_mul,←ha,←det_mul,qa,hb,ha]
private lemma rightDiv (p : ℕ) [hp : Fact p.Prime] {A B : M ℤ} (ha : A.det = p) (hb : B.det = p)
    (h : (F p B).range ≤ (F p A).range) : ∃ U : G, A*U.val=B := by
  have z : red p (A.adjugate*A)=0 := by
    rw [adjugate_mul,ha]; ext i j
    change ((↑p*((1:M ℤ) i j):ℤ):ZMod p)=0; simp
  have out : red p (A.adjugate*B)=0 := by
    rw [map_mul] at z ⊢; ext i j
    obtain ⟨v,hv⟩ := h (show (red p B).col j ∈ (F p B).range from
      ⟨Pi.single j 1,mulVec_single_one (red p B) j⟩)
    have e : (red p A.adjugate) *ᵥ ((red p B).col j)=0 := by
      rw [←hv]; change _ *ᵥ ((red p A) *ᵥ v)=_; rw [mulVec_mulVec,z,zero_mulVec]
    exact congrFun e i
  obtain ⟨Q,eq⟩ := divide p out
  have qa : A*Q=B := by
    have e := congrArg (A * ·) eq
    rw [←mul_assoc,mul_adjugate,ha,Matrix.smul_mul,one_mul,Matrix.mul_smul] at e
    ext i j
    exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p:ℤ)≠0)
      (congrFun (congrFun e.symm i) j)
  refine ⟨⟨Q,mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p:ℤ)≠0) ?_⟩,qa⟩
  rw [mul_one,←ha,←det_mul,qa,hb,ha]

private lemma classify (p : ℕ) [hp : Fact p.Prime] (A B : M ℤ) (ha : A.det = p) (hb : B.det = p) :
    ((∃ U : G, U.val*A=B) ↔ (F p A).ker=(F p B).ker) ∧
    ((∃ U : G, A*U.val=B) ↔ (F p A).range=(F p B).range) := by
  have unit (U : G) : IsUnit (red p U.val) := (isUnit_iff_isUnit_det _).mpr (by
    rw [←RingHom.map_det,U.property,map_one]; exact isUnit_one)
  refine ⟨⟨?_,fun eq => leftDiv p ha hb eq.le⟩,⟨?_,fun eq => rightDiv p ha hb eq.ge⟩⟩
  · rintro ⟨U,rfl⟩
    rw [show F p (U.val*A)=(F p U.val).comp (F p A) by rw [F,map_mul,mulVecLin_mul],
      LinearMap.ker_comp_of_ker_eq_bot _
        (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff_isUnit.mpr (unit U)))]
  · rintro ⟨U,rfl⟩
    rw [show F p (A*U.val)=(F p A).comp (F p U.val) by rw [F,map_mul,mulVecLin_mul],
      LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr (unit U)))]

private lemma unitsFor (p : ℕ) [hp : Fact p.Prime] (L : Line p) :
    ∃ g : G, Submodule.span (ZMod p) {((red p g.val).col 0)}=L.1 := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show L.val≠⊥ by
    intro e; have h := L.2; rw [e] at h; simp at h)
  have cop : IsCoprime (x 0) (x 1) := by
    by_cases h : x 0=0
    · have j : x 1≠0 := fun j => nz (funext fun i => by fin_cases i <;> assumption)
      exact ⟨0,(x 1)⁻¹,by simp [j]⟩
    · exact ⟨(x 0)⁻¹,0,by simp [h]⟩
  obtain ⟨b,e0,e1⟩ := cop.exists_SL2_col 0
  obtain ⟨g,eg⟩ := SpecialLinearGroup.map_intCastRingHom_zmod_surjective p b
  refine ⟨g,?_⟩; have col : (red p g.val).col 0=x := by
    funext i; have e := congrArg (fun v : SL(2,ZMod p) => v i 0) eg
    fin_cases i <;> first | exact e.trans e0 | exact e.trans e1
  rw [col]; exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    ((finrank_span_singleton nz).trans L.2.symm)
private lemma build (p : ℕ) [hp : Fact p.Prime] (I J : Line p) :
    ∃ A : M ℤ, A.det=p ∧ (F p A).ker=I.val ∧ (F p A).range=J.val := by
  obtain ⟨u,hu⟩ := unitsFor p I; obtain ⟨v,hv⟩ := unitsFor p J
  let D : M ℤ := !![0,1;-(p:ℤ),0]; let A : M ℤ := v.val*D*u⁻¹.val
  have d : D.det=p := by simp [D,det_fin_two]
  have da : A.det=p := by simp only [A,det_mul,SpecialLinearGroup.det_coe,d,one_mul,mul_one]
  have comp : red p A*red p u.val = red p v.val*red p D := by
    rw [←map_mul,←map_mul]; congr 1; change v.val*D*u⁻¹.val*u.val=v.val*D
    rw [mul_assoc,←SpecialLinearGroup.coe_mul,inv_mul_cancel]; exact mul_one _
  have col (j) : (F p A) ((red p u.val).col j)=(red p (v.val*D)).col j := by
    funext i; exact (congrFun (congrFun (comp.trans (map_mul ..).symm) i) j)
  have k0 : (F p A) ((red p u.val).col 0)=0 := by
    rw [col]; ext i; simp [red,D,Matrix.mul_apply,Fin.sum_univ_two]
  have im : (red p v.val).col 0 ∈ (F p A).range := by
    use (red p u.val).col 1; rw [col]; ext i; simp [red,D,Matrix.mul_apply,Fin.sum_univ_two]
  have dim := dims p A da
  refine ⟨A,da,Eq.symm <| Submodule.eq_of_le_of_finrank_eq ?_ (I.2.trans dim.2.symm),
    Eq.symm <| Submodule.eq_of_le_of_finrank_eq ?_ (J.2.trans dim.1.symm)⟩
  · rw [←hu]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr k0)
  · rw [←hv]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr im)

/-- **A matching of projective lines prescribes a simultaneous left and right Hecke transversal.**
For integral matrices of prime determinant, left classes remember the kernel modulo the
prime and right classes remember the image. Every prescribed bijection pairs these classes.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), §5, Lemma 5.24, p. 77. The common representatives are stated; kernel–image labels and prescribed matching are derived here. -/
public theorem hecke_prime_common_transversal_with_prescribed_lines (p : ℕ) [Fact p.Prime] :
    let k := ZMod p; let A := Matrix (Fin 2) (Fin 2) ℤ
    let f := fun B : A => ((Int.castRingHom k).mapMatrix B).mulVecLin
    let L := {s : Submodule k (Fin 2 → k) // finrank k s=1}
    (∀ a b : A, a.det=p → b.det=p →
      ((∃ u : SL(2, ℤ), u.val*a=b) ↔ (f a).ker=(f b).ker) ∧
      ((∃ u : SL(2, ℤ), a*u.val=b) ↔ (f a).range=(f b).range)) ∧
    ∀ e : L ≃ L, ∃ r : L → A, (∀ i, (r i).det=p ∧ (f (r i)).ker=i.1 ∧ (f (r i)).range=(e i).1) ∧
      ∀ a : A, a.det=p → (∃! i, ∃ u : SL(2, ℤ), u.val*r i=a) ∧
        (∃! i, ∃ u : SL(2, ℤ), r i*u.val=a) := by
  classical
  intro k A f L; refine ⟨classify p,?_⟩; intro e
  choose r dr kr ir using fun i => build p i (e i)
  refine ⟨r,fun i => ⟨dr i,kr i,ir i⟩,?_⟩; intro a da; have dim := dims p a da
  let i : L := ⟨(f a).ker,dim.2⟩; let j : L := ⟨(f a).range,dim.1⟩
  refine ⟨⟨i,((classify p _ _ (dr _) da).1.mpr (kr i)),?_⟩,
    ⟨e.symm j,((classify p _ _ (dr _) da).2.mpr ?_),?_⟩⟩
  · intro n h; exact Subtype.ext ((kr n).symm.trans ((classify p _ _ (dr _) da).1.mp h))
  · rw [ir,e.apply_symm_apply]
  · intro n h; apply e.injective; rw [e.apply_symm_apply]
    exact Subtype.ext ((ir n).symm.trans ((classify p _ _ (dr _) da).2.mp h))

end Matrix
