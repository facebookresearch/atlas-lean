/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset

/-- **Radiality at two distinct nonantipodal cube centers forces parity.**
Identify binary words with subsets of a finite label set. Suppose a real table reads
only the subset size. At a second center that is neither empty nor full, it is constant
on each Hamming sphere if and only if its profile is constant on each parity class.
More generally if each such sphere has oscillation at most $e$, profiles at weights
$k$ and $k+2j$ differ by at most $je$, whenever both weights occur.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about sampling from Hamming layers. The
characterization of radiality about two centers and its uniform stability bound are proved here. -/
theorem two_center_radial_parity {I : Type*} [Fintype I] [DecidableEq I] (C : Finset I)
    (inside : C.Nonempty) (outside : (univ \ C).Nonempty) (h : ℕ → ℝ) :
    let n := Fintype.card I
    let d := fun S : Finset I => (S.card : ℤ) + C.card - 2 * (S ∩ C).card
    (∀ e : ℝ,(∀ S T,d S=d T → |h S.card-h T.card|≤e) →
      ∀ k j,k+2*j≤n → |h k-h (k+2*j)|≤j*e) ∧
    ((∀ S T,d S=d T → h S.card=h T.card) ↔
      ∀ a b,a≤n → b≤n → a%2=b%2 → h a=h b) := by
  classical
  intro n d
  obtain ⟨i,hi⟩ := inside; obtain ⟨j,hj'⟩ := outside
  have hj := (mem_sdiff.mp hj').2; have ne : i≠j := fun eq => hj (eq ▸ hi)
  have span e (osc : ∀ S T,d S=d T → |h S.card-h T.card|≤e) k (lim : k+2≤n) :
      |h k-h (k+2)|≤e := by
    let A := (univ : Finset I).erase i; let B := A.erase j
    have mi : i∈(univ : Finset I) := mem_univ _
    have mj : j∈A := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    have ca := card_erase_add_one mi; have cb := card_erase_add_one mj
    change B.card+1=A.card at cb; change A.card+1=(univ : Finset I).card at ca
    rw [card_univ] at ca
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s := B) (show k≤B.card by omega)
    have ni : i∉T := fun m => notMem_erase i _ (mem_of_mem_erase (sub m))
    have nj : j∉T := fun m => notMem_erase j _ (sub m)
    let U := insert j (insert i T); have jj : j∉insert i T := by simp [ne.symm,nj]
    have su : U.card=k+2 := by simp [U,card_insert_of_notMem jj,card_insert_of_notMem ni,sz]
    have ic : U∩C=insert i (T∩C) := by ext x; by_cases e : x=j <;> by_cases f : x=i <;> simp_all [U]
    have ni' : i∉T∩C := fun m => ni (mem_inter.mp m).1
    have eq : d T=d U := by dsimp only [d]; rw [ic,card_insert_of_notMem ni',su,sz]; push_cast; ring
    simpa only [sz,su] using osc T U eq
  have walk e (osc : ∀ S T,d S=d T → |h S.card-h T.card|≤e) k m (lim : k+2*m≤n) :
      |h k-h (k+2*m)|≤m*e := by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := ih (by omega); have b := span e osc (k+2*m) (by omega)
      rw [show k+2*(m+1)=k+2*m+2 by omega,Nat.cast_succ];
      linarith only [abs_sub_le (h k) (h (k+2*m)) (h (k+2*m+2)),a,b]
  refine ⟨walk,⟨?_,?_⟩⟩
  · intro const a b ha hb parity
    have up u v (huv : u≤v) (hv : v≤n) (ev : u%2=v%2) : h u=h v := by
      have eq : u+2*((v-u)/2)=v := by omega
      have t := walk 0 (fun S T e => by rw [const S T e]; simp) u ((v-u)/2) (by omega)
      rw [eq,mul_zero,abs_nonpos_iff,sub_eq_zero] at t; exact t
    rcases le_total a b with ab|ba; · exact up _ _ ab hb parity
    exact (up _ _ ba ha parity.symm).symm
  · intro parity S T eq; apply parity _ _ S.card_le_univ T.card_le_univ
    dsimp only [d] at eq; omega

end BooleanCube
