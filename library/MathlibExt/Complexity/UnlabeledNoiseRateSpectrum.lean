/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Multiset

/-- **The unlabeled subset-product spectrum recovers every strict interior coordinate attenuation.**
Take the multiset of products over all subsets of the coordinate list, counting repeated
values with their multiplicities. If each attenuation lies strictly between zero and one,
the resulting multiset determines the original multiset, without a distinctness condition
on coordinates or on subset products.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, states the scalar-noise Walsh multipliers. For
independent coordinates with arbitrary strict interior positive attenuations, the multiset of
all subset products determines the entire unordered list of attenuations, including repetitions.
This unlabeled inverse theorem is proved here. -/
theorem unlabeled_noise_rate_spectrum (R T : Multiset ℝ)
    (hr : ∀ r ∈ R, r ∈ Set.Ioo (0 : ℝ) 1) (ht : ∀ t ∈ T, t ∈ Set.Ioo (0 : ℝ) 1) :
    (R.powerset.map Multiset.prod=T.powerset.map Multiset.prod) ↔ R=T := by
  classical
  let K := fun s : Multiset ℝ => s.powerset.map Multiset.prod
  have step x s : K (x ::ₘ s)=K s+(K s).map (x*·) := by simp [K,powerset_cons,map_map]
  have base s : (1:ℝ)∈K s := mem_map.mpr ⟨0,zero_mem_powerset _,by simp⟩
  have mem x s (hx : x∈s) : x∈K s :=
    mem_map.mpr ⟨{x},mem_powerset.mpr (singleton_le.mpr hx),by simp⟩
  have bound (s : Multiset ℝ) (h : ∀ x∈s,x ∈ Set.Ioo (0 : ℝ) 1) :
      ∀ y∈K s,0<y ∧ y≤1 ∧ (y<1 → ∃ x∈s,y≤x) := by
    induction s using Multiset.induction_on with
    | empty => simp [K]
    | cons x s ih =>
      have hx := h x (mem_cons_self ..); have tail := ih (fun z hz => h z (mem_cons_of_mem hz))
      intro y hy; rw [step,mem_add] at hy; rcases hy with l|l
      · obtain ⟨p,q,k⟩ := tail y l
        exact ⟨p,q,fun v => by obtain ⟨z,hz,e⟩ := k v; exact ⟨z,mem_cons_of_mem hz,e⟩⟩
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp l; have b := tail z hz
        have le := mul_le_of_le_one_right hx.1.le b.2.1
        exact ⟨mul_pos hx.1 b.1,le.trans hx.2.le,fun _ => ⟨x,mem_cons_self ..,le⟩⟩
  have cancel (a : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (s t : Multiset ℝ)
      (sp : ∀ x∈s,0<x) (tp : ∀ x∈t,0<x) (eq : s+s.map (a*·)=t+t.map (a*·)) : s=t := by
    by_contra notEq
    let bad := (s.toFinset∪t.toFinset).filter (fun x => s.count x≠t.count x)
    have inBad x (h : s.count x≠t.count x) : x∈bad := by
      apply Finset.mem_filter.mpr; refine ⟨?_,h⟩; by_contra miss
      simp only [Finset.mem_union,mem_toFinset,not_or] at miss
      exact h ((count_eq_zero_of_notMem miss.1).trans (count_eq_zero_of_notMem miss.2).symm)
    obtain ⟨x,ne⟩ : ∃ x,s.count x≠t.count x := by by_contra! all; exact notEq (Multiset.ext.mpr all)
    obtain ⟨z,hz,maxi⟩ := Finset.exists_max_image bad id ⟨x,inBad x ne⟩
    have zp : 0<z := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hz).1 with l|l
      · exact sp z (mem_toFinset.mp l)
      · exact tp z (mem_toFinset.mp l)
    have larger : z<z/a := (lt_div_iff₀ ha.1).mpr (mul_lt_of_lt_one_right zp ha.2)
    have same : s.count (z/a)=t.count (z/a) := by
      by_contra h; exact larger.not_ge (maxi _ (inBad _ h))
    have counts (u : Multiset ℝ) : (u.map (a*·)).count z=u.count (z/a) := by
      have key := count_map_eq_count' (fun v : ℝ => a*v) u (mul_right_injective₀ ha.1.ne') (z/a)
      have zEq : a*(z/a)=z := by rw [mul_comm,div_mul_cancel₀ _ ha.1.ne']
      simpa only [zEq] using key
    have key := congrArg (Multiset.count z) eq; simp only [count_add,counts,same] at key
    exact (Finset.mem_filter.mp hz).2 (Nat.add_right_cancel key)
  have recover (k : ℕ) : ∀ (s t : Multiset ℝ),s.card=k → (∀ x∈s,x∈Set.Ioo (0:ℝ) 1) →
      (∀ x∈t,x∈Set.Ioo (0:ℝ) 1) → K s=K t → s=t := by
    induction k with
    | zero =>
      intro s t card hs ht eq; have z := card_eq_zero.mp card; subst s
      by_contra ne; obtain ⟨a,ha⟩ := exists_mem_of_ne_zero (Ne.symm ne)
      have m := mem a t ha; rw [←eq] at m
      exact (ht a ha).2.ne (by simpa [K] using m)
    | succ k ih =>
      intro s t card hs ht eq
      obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (show s≠0 by intro z; simp [z] at card)
      obtain ⟨a,hm,maxi⟩ := Finset.exists_max_image (s.toFinset∪t.toFinset) id ⟨x,by simp [hx]⟩
      have either := Finset.mem_union.mp hm; simp only [mem_toFinset] at either
      have share (u : Multiset ℝ) (good : ∀ x∈u,x∈Set.Ioo (0:ℝ) 1) (spec : a∈K u)
          (less : a<1) (top : ∀ x∈u,x≤a) : a∈u := by
        obtain ⟨y,hy,le⟩ := (bound u good a spec).2.2 less; exact (le_antisymm le (top y hy)) ▸ hy
      have both : a∈s ∧ a∈t := by
        rcases either with l|l
        · exact ⟨l,share t ht (eq ▸ mem a s l) (hs a l).2 (fun y hy => maxi y (by simp [hy]))⟩
        · exact ⟨share s hs (eq.symm ▸ mem a t l) (ht a l).2 (fun y hy => maxi y (by simp [hy])),l⟩
      let u := s.erase a; let v := t.erase a
      have su : a ::ₘ u=s := cons_erase both.1; have tv : a ::ₘ v=t := cons_erase both.2
      have pu : ∀ x∈u,x∈Set.Ioo (0:ℝ) 1 := fun x hx => hs x (mem_of_le (erase_le ..) hx)
      have pv : ∀ x∈v,x∈Set.Ioo (0:ℝ) 1 := fun x hx => ht x (mem_of_le (erase_le ..) hx)
      rw [←su,←tv,step,step] at eq; have ke := cancel a (hs a both.1) _ _
        (fun x hx => (bound u pu x hx).1) (fun x hx => (bound v pv x hx).1) eq
      have size : u.card=k := by rw [←su,card_cons] at card; omega
      exact su.symm.trans ((congrArg (Multiset.cons a) (ih u v size pu pv ke)).trans tv)
  exact ⟨recover R.card R T rfl hr ht,fun h => h ▸ rfl⟩

end BooleanCube
