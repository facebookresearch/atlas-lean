/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem countOdd {I : Type*} (c : I → ℕ) (s : Finset I) :
    (s.filter (fun i => c i % 2 = 1)).card ≤ ∑ i ∈ s,c i ∧
      (s.filter (fun i => c i % 2 = 1)).card % 2=(∑ i ∈ s,c i)%2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have out : i∉s.filter (fun j => c j%2=1) := fun h => hi (mem_filter.mp h).1
    by_cases odd : c i%2=1
    · simp only [filter_insert,odd,ite_true,card_insert_of_notMem out,sum_insert hi]; omega
    · simp only [filter_insert,odd,ite_false,sum_insert hi]; omega

/-- **A pilot parity can expose or permanently hide an all-site mask orientation.**
Replicas read a common uniform sign word through iid masks independent of the word. Take at
most one probe per replica: the full parity, the parity missing any single site, or the parity
on a specified pilot set $H$. Keep all nonfull responses positive and fixed across the two
orientations of the full response, $g$ and $-g$ for $g>0$. Distinguish orientations by unequal
product means. A product of probes has a nonzero mean only when every latent site occurs
an even number of times. With $n$ sites, $h=|H|$ and at most $B$ replicas, the two full
orientations can be distinguished exactly under at least one of these conditions: $n$ is
even and $B\ge n+1$; $n-h$ is even and $B\ge n-h+2$; or $h$ is odd and $B\ge h+2$.
In particular an even pilot on an odd number of sites cannot help at any budget. In the
mask interpretation assume a nonempty pilot distinct from the full and missing-one probes,
hence $0<h<n-1$; the weighted probe identity also holds on arbitrary finite index sets when
probes are labeled by kind.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, describes the response of a parity to noise. The
pilot and omitted-site replica budget is derived here. -/
theorem pilot_mask_orientation_budget {I : Type*} [Fintype I] [DecidableEq I] (H : Finset I)
    (a : I → ℝ) (p g : ℝ) (pos : ∀ i, 0 < a i) (pp : 0 < p) (pg : 0 < g) (B : ℕ) :
    let n := Fintype.card I
    let good := fun (c : I → ℕ) (e f : ℕ) => ∀ i,((∑ j,c j)-c i+(if i∈H then e else 0)+f)%2=0
    let meter := fun (v : ℝ) (c : I → ℕ) (e f : ℕ) => if good c e f then
      (∏ i,(a i)^(c i))*p^e*v^f else 0
    (∃ c e f,(∑ i,c i)+e+f≤B ∧ meter g c e f≠meter (-g) c e f) ↔
      (n%2=0 ∧ n+1≤B) ∨ ((n-H.card)%2=0 ∧ n-H.card+2≤B) ∨ (H.card%2=1 ∧ H.card+2≤B) := by
  classical
  intro n good meter
  have ssum (S : Finset I) : (∑ i : I,if i∈S then 1 else (0:ℕ))=S.card := by simp
  have norm c e f : meter g c e f≠meter (-g) c e f ↔ good c e f ∧ f%2=1 := by
    by_cases h : good c e f
    · dsimp only [meter]; simp only [h,ite_true,true_and]
      have gain : 0<(∏ i,(a i)^(c i))*p^e :=
        mul_pos (prod_pos fun i _ => pow_pos (pos i) (c i)) (pow_pos pp e)
      constructor
      · intro ne; by_contra! bad
        have even : Even f := Nat.even_iff.mpr (by omega)
        rw [even.neg_pow] at ne; exact ne rfl
      · intro z e; have odd := Nat.odd_iff.mpr z
        have eq := mul_left_cancel₀ gain.ne' e; rw [odd.neg_pow] at eq
        linarith only [eq,pow_pos pg f]
    · simp [meter,h]
  constructor
  · rintro ⟨c,e,f,budget,seen⟩; obtain ⟨hit,odd⟩ := (norm ..).mp seen
    let S := univ.filter (fun i => c i%2=1)
    have cnt := countOdd c (univ : Finset I); change S.card≤∑ i,c i ∧ S.card%2=(∑ i,c i)%2 at cnt
    have one i : i∈S ↔ c i%2=1 := by simp [S]
    have le i : c i≤∑ j,c j := single_le_sum (s:=univ) (fun j _ => Nat.zero_le (c j)) (mem_univ i)
    by_cases w : e%2=0
    · by_cases z : (∑ j,c j)%2=0
      · have full : S=univ := by
          ext i; simp only [one,mem_univ,iff_true]; have h := hit i; have l := le i
          split_ifs at h <;> omega
        rw [full,card_univ] at cnt; exact Or.inl ⟨by dsimp only [n]; omega,by dsimp only [n]; omega⟩
      · have empty : S=∅ := by
          ext i; simp only [one,notMem_empty,iff_false]; have h := hit i; have l := le i
          split_ifs at h <;> omega
        rw [empty,card_empty] at cnt; omega
    · by_cases z : (∑ j,c j)%2=0
      · have compl : S=univ\H := by
          ext i; simp only [one,mem_sdiff,mem_univ,true_and]; have h := hit i; have l := le i
          by_cases v : i∈H
          · rw [ite_eq_left v] at h; simp [v]; omega
          · rw [ite_eq_right v] at h; simp [v]; omega
        rw [compl,card_sdiff_of_subset (subset_univ _),card_univ] at cnt
        exact Or.inr (Or.inl ⟨by dsimp only [n]; omega,by dsimp only [n]; omega⟩)
      · have same : S=H := by
          ext i; rw [one]; have h := hit i; have l := le i
          by_cases v : i∈H
          · rw [ite_eq_left v] at h; simp [v]; omega
          · rw [ite_eq_right v] at h; simp [v]; omega
        rw [same] at cnt; exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · rintro (⟨ev,room⟩|⟨ev,room⟩|⟨od,room⟩)
    · refine ⟨fun _ => 1,0,1,?_,(norm ..).mpr ⟨?_,by decide⟩⟩
      · simpa [n] using room
      · intro i; simp only [sum_const,card_univ,nsmul_one,ite_self,add_zero]; dsimp only [n] at ev
        have p : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
        change (Fintype.card I-1+1)%2=0; rw [Nat.sub_add_cancel p]; exact ev
    · let S := (univ : Finset I)\H
      have size : S.card=n-H.card :=
        card_sdiff_of_subset (subset_univ _) |>.trans (by rw [card_univ])
      refine ⟨fun i => if i∈S then 1 else 0,1,1,?_,(norm ..).mpr ⟨?_,by decide⟩⟩
      · rw [ssum,size]; omega
      · intro i; rw [ssum,size]; by_cases h : i∈H
        · simp [S,h]; omega
        · have mem : i∈S := mem_sdiff.mpr ⟨mem_univ _,h⟩; have live := card_pos.mpr ⟨i,mem⟩
          rw [size] at live; simp only [h,mem,ite_true,ite_false]; omega
    · refine ⟨fun i => if i∈H then 1 else 0,1,1,?_,(norm ..).mpr ⟨?_,by decide⟩⟩
      · rw [ssum]; omega
      · intro i; rw [ssum]; by_cases h : i∈H <;> simp only [h,ite_true,ite_false] <;> omega

end MathlibExt.Probability
