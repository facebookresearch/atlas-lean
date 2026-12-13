/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Filter Topology Set

private noncomputable def countMass (p : List ℝ) : ℕ → ℝ :=
  p.foldr (fun u f (k : ℕ) => Nat.casesOn k ((1-u)*f 0)
    (fun j => (1-u)*f (j+1)+u*f j)) (fun k : ℕ => if k=0 then 1 else 0)

private theorem freshZero (a : ℝ) (p : List ℝ) : countMass (a::p) 0=(1-a)*countMass p 0 := rfl

private theorem freshSucc (a : ℝ) (p : List ℝ) (k : ℕ) :
    countMass (a::p) (k+1)=(1-a)*countMass p (k+1)+a*countMass p k := rfl

private noncomputable def boost (p : List ℝ) (i k : ℕ) :=
  let a := p.getD i 0
  (1-a)*a*countMass (p.eraseIdx i) k

private theorem firstBoost (p : List ℝ) (i : ℕ) : boost p i 0 = p.getD i 0 * countMass p 0 := by
  induction p generalizing i with
  | nil => simp [boost,countMass]
  | cons a p ih =>
    cases i with
    | zero => simp [boost,countMass]; ring
    | succ i =>
      have h := ih i; dsimp only [boost] at h ⊢
      simp only [List.getD_cons_succ,List.eraseIdx_cons_succ,freshZero]; linear_combination (1-a)*h

private theorem fullMenu (c : ℝ) (pc : 0 ≤ c) (cap : c < 1) (n : ℕ) : ∃ p : List ℝ,
    p.length=n ∧ 0<countMass p 0 ∧ (∀ i<n,p.getD i 0 ∈ Ioo c 1) ∧
    (∀ i<n,∀ j < i,p.getD i 0<p.getD j 0) ∧ ∀ k<n,0<boost p k k ∧
      ∀ i<n,i≠k → boost p i k<boost p k k := by
  induction n with
  | zero => exact ⟨[],rfl,by norm_num [countMass],by omega,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨p,len,empty,box,ord,best⟩ := ih
    let G := fun u i k => (1-u)*boost p i (k+1)+u*boost p i k
    let T := fun (u : ℝ) k => (1-u)*u*countMass p (k+1)
    have g (u : ℝ) i k : boost (u::p) (i+1) (k+1)=G u i k := by
      simp only [boost,List.getD_cons_succ,List.eraseIdx_cons_succ,freshSucc,G]; ring
    have t (u : ℝ) k : boost (u::p) 0 (k+1)=T u k := by
      simp only [boost,List.getD_cons_zero,List.eraseIdx_cons_zero,T]
    have gt1 (i : Fin n) : ∀ᶠ u : ℝ in 𝓝 1,p.getD i 0<u := eventually_gt_nhds (box i i.isLt).2
    have positive (k : Fin n) : ∀ᶠ u : ℝ in 𝓝 1,0<G u k k ∧ T u k<G u k k := by
      have cg : ContinuousAt (fun u => G u k k) 1 := by dsimp only [G]; fun_prop
      have ct : ContinuousAt (fun u => T u k) 1 := by dsimp only [T]; fun_prop
      exact (continuousAt_const.eventually_lt cg (by simpa [G] using (best k k.isLt).1)).and
        (ct.eventually_lt cg (by simpa [G,T] using (best k k.isLt).1))
    have wins (v : Fin n × Fin n) : ∀ᶠ u : ℝ in 𝓝 1,v.1≠v.2 → G u v.1 v.2<G u v.2 v.2 := by
      by_cases eq : v.1=v.2
      · exact Eventually.of_forall (fun _ ne => False.elim (ne eq))
      have cg (i : Fin n) : ContinuousAt (fun u => G u i v.2) 1 := by dsimp only [G]; fun_prop
      have h := (best v.2 v.2.isLt).2 v.1 v.1.isLt (fun e => eq (Fin.ext e))
      filter_upwards [(cg v.1).eventually_lt (cg v.2) (by simpa [G] using h)] with u hu _
      exact hu
    have all := ((eventually_all.mpr gt1).and ((eventually_all.mpr positive).and
      ((eventually_all.mpr wins).and (eventually_gt_nhds cap)))).filter_mono
      (nhdsWithin_le_nhds (s:=Iio 1))
    have left : ∀ᶠ u : ℝ in 𝓝[<] 1,u<1 := self_mem_nhdsWithin
    obtain ⟨u,⟨big,good,win,cu⟩,ut⟩ := (all.and left).exists
    have pu := pc.trans_lt cu
    have zero : 0<countMass (u::p) 0 := mul_pos (sub_pos.mpr ut) empty
    refine ⟨u::p,by simp [len],zero,?_,?_,?_⟩
    · intro i hi; cases i with
      | zero => simpa using And.intro cu ut
      | succ i => simpa using box i (by omega)
    · intro i hi j ji; cases i with
      | zero => omega
      | succ i => cases j with
        | zero => simpa using big ⟨i,by omega⟩
        | succ j => simpa using ord i (by omega) j (by omega)
    · intro k hk; cases k with
      | zero =>
        refine ⟨?_,?_⟩
        · rw [firstBoost,List.getD_cons_zero]; exact mul_pos pu zero
        · intro i hi ne; cases i with
          | zero => contradiction
          | succ i => rw [firstBoost,firstBoost,List.getD_cons_zero,List.getD_cons_succ]
                      exact mul_lt_mul_of_pos_right (big ⟨i,by omega⟩) zero
      | succ k =>
        obtain ⟨live,ahead⟩ := good ⟨k,by omega⟩; rw [g]; refine ⟨live,?_⟩
        intro i hi ne; cases i with
        | zero => rw [t]; exact ahead
        | succ i =>
          rw [g]; exact win (⟨i,by omega⟩,⟨k,by omega⟩)
            (fun h => ne (by simpa using congrArg Fin.val h))

/-- **Every voter can be the unique best recipient of a second chance in the same panel.**
An independent binary panel must meet a quorum. Before the votes, designate one voter
who may retry a failed vote once, independently at the same success probability. Only
a failed first vote, a successful retry and precisely one fewer than the required votes
among the others change passage. For any panel size of at least three and any lower
bound below one on the success rates, one strictly ordered panel above that bound works
for all quorums: requiring $k+1$ votes makes the voter of rank $k$ the unique best retry
recipient, counting ranks from zero in decreasing order. Thus no voter's retry can be
removed from the menu even when all individual success probabilities are near one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent votes and retry.
Realization of every optimal recipient within one high-success panel is proved here. -/
theorem quorum_retry_full_menu (n : ℕ) (c : ℝ) (pc : 0 ≤ c) (cap : c < 1) :
    let M := fun (p : List ℝ) => p.foldr (fun u f (k : ℕ) => Nat.casesOn k ((1-u)*f 0)
      (fun j => (1-u)*f (j+1)+u*f j)) (fun k : ℕ => if k=0 then 1 else 0)
    let B := fun (p : List ℝ) (i k : ℕ) => (1-p.getD i 0)*p.getD i 0*M (p.eraseIdx i) k
    ∃ p : List ℝ,p.length=n+3 ∧ (∀ i<n+3,p.getD i 0 ∈ Ioo c 1) ∧
      (∀ i<n+3,∀ j < i,p.getD i 0<p.getD j 0) ∧
      ∀ k<n+3,0<B p k k ∧ ∀ i<n+3,i≠k → B p i k<B p k k := by
  intro M B; obtain ⟨p,len,_,box,ord,best⟩ := fullMenu c pc cap (n+3); exact ⟨p,len,box,ord,best⟩

end MathlibExt.Probability
