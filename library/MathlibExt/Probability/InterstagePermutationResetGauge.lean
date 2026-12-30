/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Relabel and reset interventions between two unobserved stages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan represents walk transitions by matrices. Controlled
relabeling between two unknown stages and the added reset are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.InterstagePermutationResetGauge
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Endpoint table after a deterministic change of the unobserved middle label.**
On a finite square state set take a step by $A$, send its output $i$ to $f(i)$,
and then take a step by $B$. Neither the middle input nor the middle output is
reported. The algebra also permits arbitrary real entries instead of transition
probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan represents walk steps by transition operators. Relabeling
or resetting the middle state between two unknown stages is defined here. -/
noncomputable def through (A B : Matrix I I ℝ) (f : I → I) :=
  let route : Matrix I I ℝ := fun i j ↦ if f i=j then 1 else 0
  A*route*B

omit [Fintype I] [DecidableEq I] in
private theorem send (o e i j : I) (oe : o ≠ e) (ij : i ≠ j) :
    ∃ σ : I ≃ I,σ o=i ∧ σ e=j := by
  classical
  let τ := Equiv.swap o i
  have init : τ o=i := Equiv.swap_apply_left _ _
  have away : i≠τ e := fun h ↦ oe (τ.injective (init.trans h))
  refine ⟨τ.trans (Equiv.swap (τ e) j),?_,?_⟩
  · change Equiv.swap (τ e) j (τ o)=i; rw [init,Equiv.swap_apply_of_ne_of_ne away ij]
  · exact Equiv.swap_apply_left _ _

/-- **All hidden relabelings leave a two-entry gauge; one reset removes it.**
There are finitely many states and two named, distinct states $o,e$. The two
reference matrices are invertible, and both first-stage candidates have row
sums one. Matching endpoint tables for every intermediate permutation is
equivalent to inserting between the stages a matrix with a constant diagonal
and a single common off-diagonal value, relating the factors as displayed.
If also the reset to $o$ matches, the two stages themselves must coincide.
No positivity, symmetry, or invertibility assumption on a rival is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan studies products of walk transitions. The hidden-factor
classification by controlled middle-state interventions is proved here. -/
theorem identify (A B P Q : Matrix I I ℝ) (o e : I) (oe : o ≠ e)
    (ia : IsUnit A.det) (ib : IsUnit B.det) (rows : A *ᵥ 1 = 1) (rows' : P *ᵥ 1 = 1) :
    let obs := ∀ σ : I ≃ I,through A B σ=through P Q σ
    (obs ↔ ∃ h g : ℝ,let U : Matrix I I ℝ := fun i j ↦ if i=j then h else g
      A*U=P ∧ U*Q=B) ∧ ((obs ∧ through A B (fun _ ↦ o)=through P Q (fun _ ↦ o)) ↔ A=P ∧ B=Q) := by
  classical
  intro obs; let T (f : I → I) : Matrix I I ℝ := fun i j ↦ if f i=j then 1 else 0
  have l (f : I → I) (U : Matrix I I ℝ) i j : (T f*U) i j=U (f i) j := by
    rw [Matrix.mul_apply]; simp [T,ite_mul]
  have r (σ : I ≃ I) (U : Matrix I I ℝ) i j : (U*T σ) i (σ j)=U i j := by
    rw [Matrix.mul_apply]; simp [T,mul_ite]
  have idT : T (Equiv.refl I)=1 := by ext i j; simp [T,Matrix.one_apply]
  let U := A⁻¹*P; let V := Q*B⁻¹
  have li := nonsing_inv_mul A ia; have ri := mul_nonsing_inv A ia
  have lb := nonsing_inv_mul B ib; have rb := mul_nonsing_inv B ib
  have fac : A*U=P := by dsimp [U]; rw [←mul_assoc,ri,one_mul]
  have vec : U *ᵥ 1=1 := by
    have h : A *ᵥ (U *ᵥ 1)=A *ᵥ 1 := by rw [mulVec_mulVec,fac,rows,rows']
    apply_fun (fun v ↦ A⁻¹ *ᵥ v) at h
    simpa only [mulVec_mulVec,←mul_assoc,li,one_mul,one_mulVec] using h
  have reduce (f : I → I) (h : through A B f=through P Q f) : T f=U*T f*V := by
    change A*T f*B=P*T f*Q at h; have z := congrArg (fun x : Matrix I I ℝ ↦ A⁻¹*x*B⁻¹) h
    change _=A⁻¹*(P*T f*Q)*B⁻¹ at z; simp only [←mul_assoc,li,one_mul] at z
    simpa only [U,V,mul_assoc,rb,mul_one] using z
  have info (ok : obs) : U*Q=B ∧ ∀ f,through A B f=through P Q f → U*T f=T f*U := by
    have h := reduce _ (ok (Equiv.refl I))
    rw [idT,Matrix.mul_one] at h; have rev := mul_eq_one_comm.mp h.symm
    constructor
    · have v := congrArg (fun X : Matrix I I ℝ ↦ X*B) h.symm
      simpa only [V,mul_assoc,lb,mul_one,one_mul] using v
    · intro f equal; have v := congrArg (fun X : Matrix I I ℝ ↦ X*U) (reduce f equal).symm
      simpa only [mul_assoc,rev,mul_one] using v
  have shape (ok : obs) : ∀ i j,U i j=if i=j then U o o else U o e := by
    have perm (σ : I ≃ I) i j : U (σ i) (σ j)=U i j := by
      have z := congrArg (fun X : Matrix I I ℝ ↦ X i (σ j)) ((info ok).2 σ (ok σ))
      simpa only [l,r] using z.symm
    intro i j; by_cases eq : i=j
    · subst j; simpa using perm (Equiv.swap o i) o o
    · obtain ⟨σ,a,b⟩ := send o e i j oe eq; simpa only [a,b,ite_eq_right eq] using perm σ o e
  constructor
  · constructor
    · intro ok; refine ⟨U o o,U o e,?_⟩
      let W : Matrix I I ℝ := fun i j ↦ if i=j then U o o else U o e
      have eq : W=U := by
        apply Matrix.ext; intro i j; exact (shape ok i j).symm
      change A*W=P ∧ W*Q=B
      rw [eq]; exact ⟨fac,(info ok).1⟩
    · rintro ⟨h,g,fac,back⟩ σ; let W : Matrix I I ℝ := fun i j ↦ if i=j then h else g
      have comm : W*T σ=T σ*W := by
        ext i j; obtain ⟨k,rfl⟩ := σ.surjective j; rw [r,l]; simp [W]
      change A*T σ*B=P*T σ*Q; change A*W=P at fac; change W*Q=B at back
      rw [←fac,←back,mul_assoc A W,comm]; simp only [mul_assoc]
  · refine ⟨?_,by rintro ⟨rfl,rfl⟩; simp [obs]⟩; rintro ⟨ok,cut⟩
    have z := congrArg (fun X : Matrix I I ℝ ↦ X o e) ((info ok).2 _ cut)
    have empty : (U*T (fun _ ↦ o)) o e=0 := by rw [Matrix.mul_apply]; simp [T,oe]
    have off : U o e=0 := by
      change (U*T (fun _ ↦ o)) o e=(T (fun _ ↦ o)*U) o e at z
      rw [empty,l] at z; exact z.symm
    have diag : U o o=1 := by
      have h := congrFun vec o; change (∑ j,U o j*1)=1 at h
      simp only [mul_one] at h
      rw [sum_eq_single_of_mem o (mem_univ _) (fun j _ ne ↦ by
        rw [shape ok o j,ite_eq_right (Ne.symm ne),off])] at h
      exact h
    have same : U=1 := by ext i j; rw [shape ok,diag,off,Matrix.one_apply]
    have back := (info ok).1; rw [same,one_mul] at back; simpa [same] using And.intro fac back.symm

end MathlibExt.Probability.InterstagePermutationResetGauge
