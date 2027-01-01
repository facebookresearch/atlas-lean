/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two-source completion from mixed agreement triples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan discusses
repeated independent trials and pair collision probabilities. The two labelled mixed-unanimity
probes and the classification of their silent labels are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MixedUnanimityOverlapCompletion
open Finset
variable {I : Type*} [Fintype I]

/-- **Unconditional labelled mixed-unanimity mass.** For a fixed label, take three mutually
independent observations, two from the first source and one from the second. The two sources
assign probabilities $p$ and $q$, respectively, to this label. The probability that all three
observations equal it is $p^2q$, without normalization by total agreement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan discusses
independent repetitions and pair collisions. This readout counts agreement triples distinguished
by their common label. -/
noncomputable def triple (p q : ℝ) := p^2*q

/-- **Visible overlap and disjoint completion of silent labels.** Assume the two
observed mixed-unanimity tables are nonnegative and have the same zero set. On a visible
label, the respective source masses are the cube roots of $u^2/v$ and $v^2/u$. On a
silent label at least one source assigns zero mass. A normalized completion exists
exactly when both visible totals are at most one and the silent set can host each
positive leftover mass on a distinct label. The result includes empty visible support;
the measurements must be unconditional, not just relative agreement frequencies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan defines pair
collision probability and uses independent trials. The two mixed triple readouts and the
inventory of their possible completions are proved here. -/
theorem complete (u v : I → ℝ) (nu : ∀ i, 0 ≤ u i) (nv : ∀ i, 0 ≤ v i)
    (zero : ∀ i, u i = 0 ↔ v i = 0) :
    let A := fun i ↦ (u i^2/v i)^((3:ℝ)⁻¹); let B := fun i ↦ (v i^2/u i)^((3:ℝ)⁻¹)
    let Z := fun i ↦ u i=0
    let L := 1-∑ i,A i; let R := 1-∑ i,B i
    let obs := fun p q : I → ℝ ↦ ∀ i,triple (p i) (q i)=u i ∧ triple (q i) (p i)=v i
    (∀ p q : I → ℝ,(∀ i,0≤p i) → (∀ i,0≤q i) → (obs p q ↔ ∀ i,
      if Z i then p i=0 ∨ q i=0 else p i=A i ∧ q i=B i)) ∧
      ((∃ p q : I → ℝ,(∀ i,0≤p i) ∧ (∀ i,0≤q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ obs p q) ↔
        0≤L ∧ 0≤R ∧ ((L=0 ∧ R=0) ∨ ((∃ i,Z i) ∧ (L=0 ∨ R=0)) ∨ ∃ i j,Z i ∧ Z j ∧ i≠j)) := by
  classical
  intro A B Z L R obs
  have root (x : ℝ) (h : 0≤x) : (x^((3:ℝ)⁻¹))^3=x :=
    Real.rpow_inv_natCast_pow (n := 3) h (by decide)
  have an i : 0≤A i := Real.rpow_nonneg (div_nonneg (sq_nonneg _) (nv i)) _
  have bn i : 0≤B i := Real.rpow_nonneg (div_nonneg (sq_nonneg _) (nu i)) _
  have az i (h : Z i) : A i=0 ∧ B i=0 := by
    have z := (zero i).mp h; dsimp [A,B]; change u i=0 at h; simp [h,z]
  have dec (p q : I → ℝ) (np : ∀ i,0≤p i) (nq : ∀ i,0≤q i) : obs p q ↔ ∀ i,
      if Z i then p i=0 ∨ q i=0 else p i=A i ∧ q i=B i := by
    have cub : Function.Injective (fun t : ℝ ↦ t^3) := (show Odd 3 by decide).pow_injective
    have localEq i (vis : ¬Z i) :
        (triple (p i) (q i)=u i ∧ triple (q i) (p i)=v i) ↔ p i=A i ∧ q i=B i := by
      have un : u i≠0 := vis; have vn : v i≠0 := fun e ↦ vis ((zero i).mpr e)
      have aa : (A i)^3=u i^2/v i := root _ (div_nonneg (sq_nonneg _) (nv i))
      have bb : (B i)^3=v i^2/u i := root _ (div_nonneg (sq_nonneg _) (nu i))
      constructor
      · rintro ⟨e,d⟩; dsimp only [triple] at e d; constructor <;> apply cub
        · change (p i)^3=(A i)^3; rw [aa]; apply (eq_div_iff vn).mpr; rw [← e,← d]; ring
        · change (q i)^3=(B i)^3; rw [bb]; apply (eq_div_iff un).mpr; rw [← e,← d]; ring
      · rintro ⟨e,d⟩; rw [e,d]; constructor <;> apply cub <;> dsimp only [triple]
        · rw [mul_pow,← pow_mul,(Nat.mul_comm 2 3),pow_mul,aa,bb]; field_simp [un,vn]
        · rw [mul_pow,← pow_mul,(Nat.mul_comm 2 3),pow_mul,aa,bb]; field_simp [un,vn]
    constructor <;> intro h i <;> by_cases z : Z i
    · rw [ite_eq_left z]; have e := (h i).1; change u i=0 at z; rw [z] at e
      simpa [triple,mul_eq_zero] using e
    · rw [ite_eq_right z]; exact (localEq i z).mp (h i)
    · have e := h i; rw [ite_eq_left z] at e; have zz := (zero i).mp z; change u i=0 at z
      rcases e with e|e <;> simp [triple,e,z,zz]
    · exact (localEq i z).mpr (by simpa [z] using h i)
  refine ⟨dec,?_⟩; constructor
  · rintro ⟨p,q,np,nq,sp,sq,h⟩; have eq := (dec p q np nq).mp h
    have pa i : A i≤p i := by
      by_cases z : Z i; · rw [(az i z).1]; exact np i
      exact (show p i=A i ∧ q i=B i by simpa [z] using eq i).1.symm.le
    have qb i : B i≤q i := by
      by_cases z : Z i; · rw [(az i z).2]; exact nq i
      exact (show p i=A i ∧ q i=B i by simpa [z] using eq i).2.symm.le
    have pl : 0≤L := sub_nonneg.mpr ((sum_le_sum fun i _ ↦ pa i).trans_eq sp)
    have qr : 0≤R := sub_nonneg.mpr ((sum_le_sum fun i _ ↦ qb i).trans_eq sq)
    have lp (ne : L≠0) : ∃ i,Z i ∧ p i≠0 := by
      by_contra! missing; apply ne; dsimp [L]; rw [← sp]; apply sub_eq_zero.mpr
      apply sum_congr rfl; intro i _
      by_cases z : Z i; · rw [missing i z,(az i z).1]
      exact (show p i=A i ∧ q i=B i by simpa [z] using eq i).1
    have rp (ne : R≠0) : ∃ i,Z i ∧ q i≠0 := by
      by_contra! missing; apply ne; dsimp [R]; rw [← sq]; apply sub_eq_zero.mpr
      apply sum_congr rfl; intro i _
      by_cases z : Z i; · rw [missing i z,(az i z).2]
      exact (show p i=A i ∧ q i=B i by simpa [z] using eq i).2
    refine ⟨pl,qr,?_⟩; by_cases l : L=0 <;> by_cases r : R=0
    · exact Or.inl ⟨l,r⟩
    · obtain ⟨i,z,_⟩ := rp r; exact Or.inr (Or.inl ⟨⟨i,z⟩,Or.inl l⟩)
    · obtain ⟨i,z,_⟩ := lp l; exact Or.inr (Or.inl ⟨⟨i,z⟩,Or.inr r⟩)
    · obtain ⟨i,z,pz⟩ := lp l; obtain ⟨j,w,qz⟩ := rp r; refine Or.inr (Or.inr ⟨i,j,z,w,?_⟩)
      rintro rfl; exact (show p i=0 ∨ q i=0 by simpa [z] using eq i).elim pz qz
  · rintro ⟨pl,qr,space⟩
    have extend (x y : I → ℝ) (nx : ∀ i,0≤x i) (ny : ∀ i,0≤y i)
        (sx : (∑ i,x i)=L) (sy : (∑ i,y i)=R)
        (ok : ∀ i,if Z i then x i=0 ∨ y i=0 else x i=0 ∧ y i=0) :
        ∃ p q : I → ℝ,(∀ i,0≤p i) ∧ (∀ i,0≤q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ obs p q := by
      let p := fun i ↦ A i+x i; let q := fun i ↦ B i+y i
      have np i := add_nonneg (an i) (nx i); have nq i := add_nonneg (bn i) (ny i)
      refine ⟨p,q,np,nq,?_,?_,(dec p q np nq).mpr ?_⟩
      · dsimp [p]; rw [sum_add_distrib,sx]; dsimp [L]; ring
      · dsimp [q]; rw [sum_add_distrib,sy]; dsimp [R]; ring
      · intro i; by_cases z : Z i <;> have e := ok i <;> simp_all [p,q]
    let point := fun j (v : ℝ) (i : I) ↦ if i=j then v else 0
    have positive j (c : ℝ) (hc : 0≤c) i : 0≤point j c i := ite_nonneg hc le_rfl
    have total j (c : ℝ) : (∑ i,point j c i)=c := by simp [point]
    rcases space with ⟨l,r⟩|⟨⟨j,z⟩,lr⟩|⟨i,j,zi,zj,ne⟩
    · apply extend (fun _ ↦ 0) (fun _ ↦ 0) <;> simp [l,r]
    · apply extend (point j L) (point j R) (positive j L pl) (positive j R qr)
        (total j L) (total j R)
      intro i; by_cases ij : i=j <;> rcases lr with l|r <;> subst_vars <;> simp_all [point]
    · apply extend (point i L) (point j R) (positive i L pl) (positive j R qr)
        (total i L) (total j R)
      intro k; by_cases ki : k=i <;> by_cases kj : k=j <;> subst_vars <;> simp_all [point]

end MathlibExt.Probability.MixedUnanimityOverlapCompletion
