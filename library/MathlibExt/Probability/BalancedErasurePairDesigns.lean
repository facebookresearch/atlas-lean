/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Robust pair exposure under selective erasure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines sampling guarantees for arbitrary bounded tests.
Our detector keeps a preferred endpoint of a pair and its selective gain depends on cut exposure.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedErasurePairDesigns
open Finset

/-- **Pair exposure across a named test.** On a finite roster sum the exposure
from each tested label to each untested one. For a symmetric array of weights
on unordered distinct pairs this counts each separated pair once. Only on a
separated pair can choosing which label survives change the observed bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan tests averaging samplers against bounded functions. Here
one endpoint of a sampled pair can be erased after both bits have been seen. -/
noncomputable abbrev cross {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → I → ℝ) (S : Finset I) :=
  MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity W S

private theorem cross_eq {I : Type*} [Fintype I] [DecidableEq I] (W : I → I → ℝ) (S : Finset I) :
    cross W S=∑ i∈S,∑ j∈Sᶜ,W i j := rfl

private theorem changeOne {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i) (S : Finset I) (a : I) (h : a ∉ S) :
    cross W (insert a S)=cross W S+(∑ j,W a j)-W a a-2*(∑ j∈S,W a j) := by
  have inside T : cross W T=(∑ i∈T,∑ j,W i j)-(∑ i∈T,∑ j∈T,W i j) := by
    rw [cross_eq,←sum_sub_distrib]; apply sum_congr rfl; intro i _
    linear_combination T.sum_add_sum_compl (W i)
  rw [inside,inside]; simp only [sum_insert h,sum_add_distrib]
  have swap := sum_congr (s₁:=S) rfl (fun i _ ↦ sym i a); linear_combination -swap

private theorem additive_of_flat {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ) (hm : 2 ≤ m) (sz : Fintype.card I = 2 * m) (W : I → I → ℝ)
    (sym : ∀ i j, W i j = W j i) (v : ℝ) (flat : ∀ S : Finset I,S.card=m → cross W S=v) :
    ∃ u : I → ℝ,∀ i j,i≠j → W i j=u i+u j := by
  classical
  have rect (a b c d : I) (ab : a≠b) (ac : a≠c) (ad : a≠d)
      (bc : b≠c) (bd : b≠d) (cd : c≠d) : W a c+W b d=W a d+W b c := by
    let L := ({a,b,c,d}:Finset I)
    have count : L.card≤4 := by
      have l := card_insert_le a ({b,c,d}:Finset I); have r := card_insert_le b ({c,d}:Finset I)
      have t := card_insert_le c ({d}:Finset I); simp only [card_singleton] at t; dsimp [L]; omega
    obtain ⟨T,sub,size⟩ := exists_subset_card_eq (s:=Lᶜ) (n:=m-2) (by rw [card_compl,sz]; omega)
    have out (i : I) (h : i∈L) : i∉T := fun hin ↦ (mem_compl.mp (sub hin)) h
    have na := out a (by simp [L]); have nb := out b (by simp [L])
    have nc := out c (by simp [L]); have nd := out d (by simp [L])
    let p := fun i ↦ (∑ j,W i j)-W i i-2*(∑ j∈T,W i j)
    have corner i j (ij : i≠j) (hi : i∉T) (hj : j∉T) : cross W T+p i+p j-2*W i j=v := by
      have ni : i∉insert j T := by simp [ij,hi]
      have e := flat (insert i (insert j T)) (by
        rw [card_insert_of_notMem ni, card_insert_of_notMem hj, size]; omega)
      rw [changeOne W sym _ _ ni,changeOne W sym _ _ hj,sum_insert hj] at e
      dsimp only [p]; linear_combination e
    linear_combination -(corner a c ac na nc + corner b d bd nb nd -
      corner a d ad na nd - corner b c bc nb nc) / 2
  let o := (Fin.castLEEmb (show 3 ≤ Fintype.card I by omega)).trans
    (Fintype.equivFin I).symm.toEmbedding
  let a := o 0; let b := o 1; let c := o 2
  have ab : a≠b := o.injective.ne (by decide); have ac : a≠c := o.injective.ne (by decide)
  have bc : b≠c := o.injective.ne (by decide)
  let d := fun i j ↦ W a i+W a j-W i j
  have swap i j : d i j=d j i := by dsimp [d]; rw [sym i j]; ring
  have row i j k (ai : a≠i) (aj : a≠j) (ak : a≠k) (ij : i≠j) (ik : i≠k) : d i j=d i k := by
    by_cases eq : j=k
    · rw [eq]
    · dsimp only [d]; linear_combination rect a i j k ai aj ak ij ik eq
  have const i j (ai : a≠i) (aj : a≠j) (ij : i≠j) : d i j=d b c := by
    by_cases eq : i=b
    · subst i; exact row b j c ab aj ac ij bc
    have r := row i j b ai aj ab ij eq
    exact r.trans ((swap i b).trans (row b i c ab ai ac (Ne.symm eq) bc))
  refine ⟨fun i ↦ if i=a then d b c/2 else W a i-d b c/2,?_⟩
  intro i j ne; by_cases li : i=a
  · subst i; simp [Ne.symm ne]
  by_cases rj : j=a
  · subst j; rw [sym i a]; simp [li]
  simp only [ite_eq_right li,ite_eq_right rj]; have h := const i j (Ne.symm li) (Ne.symm rj) ne
  dsimp only [d] at h ⊢; linear_combination -h

/-- **Even-roster designs at the balanced-cut benchmark have additive pair weights.**
On a finite roster of size $2m$ with $m$ at least two, take symmetric real
exposures, ignoring diagonal entries. No test crosses more weight than the
average over all bisections exactly when each distinct-pair weight is a sum of
two vertex weights and every set of fewer than $m$ vertices carries at most
half their total. The vertex weights need not be nonnegative. For normalized
nonnegative pair exposures the crossing scores are probabilities. The smaller
set condition cannot in general be dropped merely because bisections tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan asks for guarantees over all tests of a sampler. The
bisection benchmark and the effect of adversarial endpoint selection are studied here. -/
theorem designs {I : Type*} [Fintype I] [DecidableEq I] (m : ℕ) (hm : 2 ≤ m)
    (sz : Fintype.card I = 2 * m) (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i) :
    let B := (univ : Finset I).powersetCard m
    let avg := (∑ S ∈ B,cross W S)/(B.card:ℝ)
    (∀ S : Finset I,cross W S≤avg) ↔ ∃ u : I → ℝ,(∀ i j,i≠j → W i j=u i+u j) ∧
        ∀ S : Finset I,S.card<m → 2*(∑ i∈S,u i)≤∑ i,u i := by
  classical
  intro B avg
  have non : B.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ,sz]; omega)
  have pos : 0<(B.card:ℝ) := by exact_mod_cast card_pos.mpr non
  have test S : S∈B ↔ S.card=m := by simp [B]
  have mean : (∑ S∈B,cross W S)=B.card*avg := by dsimp only [avg]; field_simp
  have calcCut (u : I → ℝ) (eq : ∀ i j,i≠j → W i j=u i+u j) (S : Finset I) :
      cross W S=m*(∑ i,u i)+(m-(S.card:ℝ))*(2*(∑ i∈S,u i)-(∑ i,u i)) := by
    have row i (hi : i∈S) : (∑ j∈Sᶜ,W i j)=Sᶜ.card*u i+∑ j∈Sᶜ,u j := by
      rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib]; apply sum_congr rfl; intro j hj
      apply eq; exact fun h ↦ mem_compl.mp hj (h ▸ hi)
    rw [cross_eq,sum_congr rfl row,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    have card : (Sᶜ.card:ℝ)+S.card=2*m := by exact_mod_cast S.card_compl_add_card.trans sz
    linear_combination (∑ i∈S,u i)*card+S.card*(S.sum_add_sum_compl u)
  have avgEq (u : I → ℝ) (eq : ∀ i j,i≠j → W i j=u i+u j) : avg=m*(∑ i,u i) := by
    have same := sum_congr (s₁ := B) rfl (fun S h ↦ show cross W S = m * (∑ i, u i) by
      rw [calcCut u eq S, (test S).mp h]; ring)
    rw [sum_const,nsmul_eq_mul,mean] at same; exact mul_left_cancel₀ pos.ne' same
  constructor
  · intro bound
    have tot : (∑ S∈B,cross W S)=∑ _∈B,avg := by rw [sum_const,nsmul_eq_mul,mean]
    have flat := (sum_eq_sum_iff_of_le (s:=B) (fun S _ ↦ bound S)).mp tot
    obtain ⟨u,h⟩ := additive_of_flat m hm sz W sym avg (fun S hs ↦ flat S ((test S).mpr hs))
    refine ⟨u,h,?_⟩; intro S lt; have e := bound S; rw [calcCut u h,avgEq u h] at e
    have p : 0<(m:ℝ)-S.card := sub_pos.mpr (by exact_mod_cast lt)
    by_contra! large; nlinarith only [e,mul_pos p (sub_pos.mpr large)]
  · rintro ⟨u,h,small⟩ S
    have half (T : Finset I) (ht : T.card≤m) : cross W T≤avg := by
      rw [calcCut u h,avgEq u h]; rcases ht.eq_or_lt with eq|lt
      · rw [eq]; simp
      · have k : (T.card:ℝ)≤m := by exact_mod_cast ht
        have neg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k)
          (sub_nonpos.mpr (small T lt))
        linarith only [neg]
    by_cases k : S.card≤m
    · exact half S k
    · have opp := half Sᶜ (by rw [card_compl,sz]; omega)
      have e : cross W S=cross W Sᶜ := by
        rw [cross_eq,cross_eq,compl_compl,sum_comm]
        exact sum_congr rfl (fun j _ ↦ sum_congr rfl (fun i _ ↦ sym i j))
      exact e ▸ opp

end MathlibExt.Probability.BalancedErasurePairDesigns
