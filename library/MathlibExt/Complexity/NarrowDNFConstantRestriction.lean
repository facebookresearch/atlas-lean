/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Bool

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **A narrow DNF usually becomes constant under an independent restriction.**
Consider a disjunction of finitely many conjunctions on $n$ Boolean variables. Each term
specifies values on at most $w$ distinct positions, with $w\ge1$. Independently at each
position leave a variable free with probability $p\in[0,1]$, otherwise fix it to a fair
bit. The probability that some completions accept and others reject is at most $3pw$,
regardless of the number of terms or of overlaps among them.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The Baby Switching Lemma, p. 100, states the nonconstant-restriction bound
with factor five. Exercise 4.19, p. 110, asks for the factor-three DNF improvement. The $3pw$
bound for the stated terms and closed retention interval is proved here. -/
theorem narrow_dnf_constant_restriction {n m w : ℕ} (hw : 0 < w) (S : Fin m → Finset (Fin n))
    (z : Fin m → Fin n → Bool) (width : ∀ i, (S i).card ≤ w) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let bit := fun b : Option Bool => if b.isNone then p else (1-p)/2
    let μ := fun r : Fin n → Option Bool => ∏ j,bit (r j)
    let extend := fun (r : Fin n → Option Bool) (x : Fin n → Bool) => ∀ j,r j=none ∨ r j=some (x j)
    let accepts := fun x : Fin n → Bool => ∃ i,∀ j ∈ S i,x j=z i j
    (∑ r with (∃ x,extend r x ∧ accepts x) ∧ (∃ x,extend r x ∧ ¬accepts x),μ r) ≤ 3*p*w := by
  classical
  intro bit μ ext A
  let B := univ.filter fun r => (∃ x,ext r x ∧ A x) ∧ (∃ x,ext r x ∧ ¬ A x)
  have non r : 0≤μ r := prod_nonneg fun i _ => by dsimp [bit]; split <;> linarith [hp.1,hp.2]
  have mass : ∑ r,μ r=1 := by
    dsimp [μ]; rw [← Fintype.prod_sum]; simp [bit,Fintype.sum_option]; ring
  by_cases large : 1/3 ≤ p
  · apply (sum_le_univ_sum_of_nonneg fun r => non r).trans; rw [mass]
    have w1 : (1:ℝ)≤w := by exact_mod_cast hw
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr w1)]
  let ok (r : Fin n → Option Bool) := univ.filter fun i => ∀ j ∈ S i,r j=none ∨ r j=some (z i j)
  have ex (r : B) : (ok r).Nonempty := by
    obtain ⟨x,extx,i,sat⟩ := (mem_filter.mp r.property).2.1
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩; intro j hj; simpa [← sat j hj] using extx j
  let idx (r : B) := (ok r).min' (ex r)
  have compat (r : B) : idx r∈ok r := min'_mem _ _
  have free (r : B) : ∃ j ∈ S (idx r),r.val j=none := by
    by_contra! no
    obtain ⟨x,extx,reject⟩ := (mem_filter.mp r.property).2.2
    apply reject; refine ⟨idx r,?_⟩; intro j hj
    exact Option.some.inj (((extx j).resolve_left (no j hj)).symm.trans
      (((mem_filter.mp (compat r)).2 j hj).resolve_left (no j hj)))
  let j (r : B) := (free r).choose
  have inTerm (r : B) : j r ∈ S (idx r) := (free r).choose_spec.1
  have empty (r : B) : r.val (j r)=none := (free r).choose_spec.2
  let fix (r : B) := Function.update r.val (j r) (some (z (idx r) (j r)))
  have subset (r : B) : ok (fix r) ⊆ ok r := by
    intro i hi; refine mem_filter.mpr ⟨mem_univ _,?_⟩; intro t ht
    by_cases hit : t=j r
    · exact Or.inl (hit ▸ empty r)
    · simpa [fix,Function.update_of_ne hit] using (mem_filter.mp hi).2 t ht
  have retained (r : B) : idx r∈ok (fix r) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩; intro t ht; by_cases hit : t=j r
    · simp [fix,hit]
    · simpa [fix,Function.update_of_ne hit] using (mem_filter.mp (compat r)).2 t ht
  let rank (i : Fin m) (a : Fin n) : ℕ := if ha : a∈S i then ((S i).equivFin ⟨a,ha⟩).val else 0
  have rank_inj (i : Fin m) {a b : Fin n} (ha : a∈S i) (hb : b∈S i)
      (eq : rank i a=rank i b) : a=b := by
    have q : (S i).equivFin ⟨a,ha⟩=(S i).equivFin ⟨b,hb⟩ := Fin.ext (by simpa [rank,ha,hb] using eq)
    exact congrArg Subtype.val ((S i).equivFin.injective q)
  let tag (r : B) : Fin w := ⟨rank (idx r) (j r),by
    simpa [rank,inTerm] using (((S (idx r)).equivFin ⟨j r,inTerm r⟩).isLt.trans_le (width _))⟩
  let key (r : B) := (fix r,tag r)
  have inj : Function.Injective key := by
    intro r s same
    have ff : fix r=fix s := congrArg Prod.fst same
    have ids : idx r=idx s := le_antisymm ((ok r).min'_le _ (subset r (ff ▸ retained s)))
      ((ok s).min'_le _ (subset s (ff ▸ retained r)))
    have tags : tag r=tag s := congrArg Prod.snd same
    have js : j r=j s := by
      have H : rank (idx r) (j r)=rank (idx s) (j s) := congrArg Fin.val tags
      rw [ids] at H; exact rank_inj _ (ids ▸ inTerm r) (inTerm s) H
    apply Subtype.ext; funext t; by_cases hit : t=j r
    · simpa [hit,js] using (empty r).trans (empty s).symm
    · have other : t≠j s := by simpa [← js] using hit
      simpa [fix,Function.update_of_ne hit,Function.update_of_ne other] using congrFun ff t
  have prob (r : B) : μ r.val*(1-p)=2*p*μ (fix r) := by
    rw [show μ r.val=bit (r.val (j r))*∏ i ∈ univ.erase (j r),bit (r.val i) by
          exact (mul_prod_erase _ _ (mem_univ _)).symm,
      show μ (fix r)=bit ((fix r) (j r))*∏ i ∈ univ.erase (j r),bit ((fix r) i) by
          exact (mul_prod_erase _ _ (mem_univ _)).symm]
    have prodEq := prod_congr (s₁ := univ.erase (j r)) rfl fun i hi =>
      congrArg bit (Function.update_of_ne (mem_erase.mp hi).1 (some (z (idx r) (j r))) r.val)
    rw [show (∏ i ∈ univ.erase (j r),bit ((fix r) i))=∏ i ∈ univ.erase (j r),bit (r.val i) from
      prodEq,empty]; simp [fix,bit]; ring
  let F (v : (Fin n → Option Bool) × Fin w) := μ v.1
  have count : (∑ r : B,F (key r)) ≤ w := by
    have h := sum_le_univ_sum_of_nonneg (s := univ.image key) (fun v => non v.1)
    change (∑ v ∈ univ.image key,F v) ≤ ∑ v,F v at h
    rw [sum_image (fun a _ b _ e => inj e),Fintype.sum_prod_type] at h
    simpa [F, ← mul_sum,mass] using h
  have total : (∑ r ∈ B,μ r)*(1-p) ≤ 2*p*w := by
    rw [← sum_coe_sort B μ,sum_mul]; simp_rw [prob, ← mul_sum]
    exact mul_le_mul_of_nonneg_left count (by linarith [hp.1])
  change ∑ r ∈ B, μ r ≤ _; have ap := Nat.cast_nonneg (α := ℝ) w
  have scaled : 2*p*w ≤ 3*p*w*(1-p) := by
    nlinarith only [mul_nonneg (mul_nonneg hp.1 ap) (show 0≤1-3*p by linarith)]
  exact (mul_le_mul_iff_left₀ (show 0<1-p by linarith)).mp (total.trans scaled)

end MathlibExt.Complexity
