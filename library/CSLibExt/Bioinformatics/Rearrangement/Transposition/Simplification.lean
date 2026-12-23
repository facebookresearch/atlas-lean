/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Insertion
import Mathlib.Tactic.Linarith

/-!
# Reduction to cycles of length at most three

Every framed permutation has a simple representative whose alternating cycles have length at
most three and whose odd-cycle deficit is unchanged. Any move budget that sorts the representative
also suffices to sort the original permutation.

## References

* [T. Hartman and R. Shamir, *A simpler and faster 1.5-approximation algorithm for sorting
  by transpositions*
(§2.3, Lemmas 5–6)][hartmanShamir2006transpositions].
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private theorem support_bound {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    (σ.support.card : ℚ) + 2 * oddMass (SameCycle.setoid σ) ≤ 2 * Fintype.card α := by
  classical
  have point (x : α) : (if x ∈ σ.support then 1 else 0 : ℚ) +
      2 * oddWeight (cls (SameCycle.setoid σ) x).card ≤ 2 := by
    by_cases hx : x ∈ σ.support
    · have h2 : 1 < (cls (SameCycle.setoid σ) x).card := Finset.one_lt_card.2
        ⟨x, mem_cls.2 (SameCycle.refl _ _), σ x, mem_cls.2 (show σ.SameCycle x (σ x) from ⟨1,
            by simp⟩), (mem_support.1 hx).symm⟩
      have hr : (2 : ℚ) ≤ (cls (SameCycle.setoid σ) x).card := by exact_mod_cast h2
      simp only [hx, ↓reduceIte, oddWeight]
      split_ifs
      · rw [mul_one_div]
        have hq : (2 : ℚ) / (cls (SameCycle.setoid σ) x).card ≤ 1 :=
          (div_le_iff₀ (by linarith)).2 (by simpa using hr)
        linarith
      · norm_num
    · rw [cls_fixed (notMem_support.1 hx)]
      simp [hx, oddWeight]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_comm (Fintype.card α : ℚ), oddMass] using hs

/-- An orbit returning in a positive number of steps has at most that many points. -/
theorem card_cls_le_of_period {α : Type*} [Fintype α] {σ : Perm α} {x : α} {k : ℕ}
    (hk : 0 < k) (hf : (σ ^ k) x = x) : (cls (SameCycle.setoid σ) x).card ≤ k := by
  classical
  have hperiod : Function.IsPeriodicPt σ k x := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, σ.iterate_eq_pow] using hf
  have inside : cls (SameCycle.setoid σ) x ⊆ (Finset.range k).image (fun j : ℕ => (σ ^ j) x) := by
    intro z hz
    obtain ⟨j, rfl⟩ := (mem_cls.1 hz : σ.SameCycle x z).exists_nat_pow_eq
    exact Finset.mem_image.2 ⟨j % k, Finset.mem_range.2 (Nat.mod_lt _ hk),
        by simpa only [σ.iterate_eq_pow] using hperiod.iterate_mod_apply j⟩
  exact (Finset.card_le_card inside).trans (Finset.card_image_le.trans_eq (Finset.card_range k))

private theorem four_nodup {α : Type*} [Fintype α] (σ : Perm α) (x : α)
    (h : 3 < (cls (SameCycle.setoid σ) x).card) : [x, σ x, σ (σ x), σ (σ (σ x))].Nodup := by
  have not_per (k : ℕ) (lo : 0 < k) (hi : k ≤ 3) : (σ ^ k) x ≠ x :=
    fun eq => (not_lt_of_ge ((card_cls_le_of_period lo eq).trans hi)) h
  have h1 : σ x ≠ x := by simpa using not_per 1 (by decide) (by decide)
  have h2 : σ (σ x) ≠ x := by
    simpa [pow_succ', Perm.mul_apply] using not_per 2 (by decide) (by decide)
  have h3 : σ (σ (σ x)) ≠ x := by
    simpa [pow_succ', Perm.mul_apply] using not_per 3 (by decide) (by decide)
  simp [σ.injective.eq_iff, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem split_support {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) {x a b y : α}
    (hn : [x, a, b, y].Nodup) (hxa : σ x = a) (hby : σ b = y) :
    (swap none (some y) * (swap none (some a) * σ.optionCongr)).support.card = σ.support.card + 1 :=
        by
  classical
  let e : α ↪ Option α := ⟨some, Option.some_injective _⟩
  have neNone : none ∉ σ.support.map e := by simp [e]
  rw [← Finset.card_map (f := e) (s := σ.support), ← Finset.card_insert_of_notMem neNone]
  congr 1
  ext t
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  rcases t with _ | t
  · simp [Perm.mul_apply, swap_apply_def, hn.2.1.2, e, mem_support]
  · have hm : some t ∈ insert none (σ.support.map e) ↔ t ∈ σ.support := by simp [e]
    rw [hm, mem_support, mem_support, Perm.mul_apply, Perm.mul_apply]
    simp only [optionCongr_apply, Option.map_some]
    by_cases htx : t = x
    · subst t
      simp [hxa, Ne.symm hn.1.1, Ne.symm hn.1.2.2]
    by_cases htb : t = b
    · subst t
      simp [hby, swap_apply_def, Ne.symm hn.2.1.2, Ne.symm hn.2.2]
    have h1 : σ t ≠ a := fun he => htx (σ.injective (he.trans hxa.symm))
    have h2 : σ t ≠ y := fun he => htb (σ.injective (he.trans hby.symm))
    simp [swap_apply_def, h1, h2]

private theorem support_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {σ : Perm α} {τ : Perm β} (e : α ≃ β) (h : ∀ a, τ (e a) = e (σ a)) : τ.support.card =
        σ.support.card := by
  symm
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha
    rw [mem_support, h, e.injective.ne_iff]
    exact mem_support.1 ha
  · exact fun _ _ _ _ he => e.injective he
  · intro b hb
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, mem_support.2 (fun he => mem_support.1 hb ((h a).trans (congrArg e he))), rfl⟩

private theorem Framed.support_le {n : ℕ} {w : List ℕ} (h : Framed n w) :
    h.cyc.support.card + 2 * oddCycles n w ≤ 2 * (n + 1) := by
  have hs := support_bound h.cyc
  rw [← h.oddCycles_add_one, Fintype.card_fin] at hs
  push_cast at hs
  exact_mod_cast (show (h.cyc.support.card : ℚ) + 2 * oddCycles n w ≤ 2 * (n + 1) by linarith)

/-- The framed list invariants imply well-formedness with certificate budget zero. -/
theorem Framed.toWF {n : ℕ} {w : List ℕ} (h : Framed n w) :
    MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions.WellFormed (w, 0) := by
  change 2 ≤ w.length ∧ w.Perm (List.range w.length) ∧ w.getD 0 0 = 0 ∧ w.getD (w.length - 1) 0 =
      w.length - 1
  rw [h.length_eq, show n + 2 - 1 = n + 1 by omega]
  exact ⟨by omega, h.perm, h.head, h.last⟩

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private theorem Framed.toSimple {n : ℕ} {w : List ℕ} (h : Framed n w) :
    ∃ (N : ℕ) (q : List ℕ), Framed N q ∧ (∀ i ∈ Finset.Icc 1 (N + 1), (cycleOf N q i).card ≤ 3) ∧
      N + oddCycles n w = n + oddCycles N q ∧
      ∀ m, SortingByTranspositionsFeasible (q, m) → SortingByTranspositionsFeasible (w, m) := by
  classical
  by_cases short : ∀ i ∈ Finset.Icc 1 (n + 1), (cycleOf n w i).card ≤ 3
  · exact ⟨n, w, h, short, rfl, fun _ hs => hs⟩
  push Not at short
  obtain ⟨i, hi, hlong⟩ := short
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  let x : Fin (n + 2) := ⟨i, by omega⟩
  have hx : x ≠ 0 := fun e => by have eq : i = 0 := congrArg Fin.val e; omega
  have cl := h.cycleOf_eq_map hx
  change cycleOf n w i = _ at cl
  rw [cl, Finset.card_map] at hlong
  let a := h.cyc x
  let b := h.cyc a
  let y := h.cyc b
  have hn : [x, a, b, y].Nodup := four_nodup _ x hlong
  have hz (u : Fin (n + 2)) (h0 : u ≠ 0) : h.cyc u ≠ 0 :=
    fun e => h0 (h.cyc.injective (e.trans h.cyc_apply_zero.symm))
  have hy : y ≠ 0 := hz b (hz a (hz x hx))
  let z := entries (insertPerm h.toPerm x y)
  have h' : Framed (n + 1) z := h.inserted hx hy
  have gain : oddCycles (n + 1) z = oddCycles n w + 1 :=
    h.inserted_oddCycles x a b y hx rfl rfl rfl hn.tail
  have more : h'.cyc.support.card = h.cyc.support.card + 1 :=
    (support_equiv (gap x) (inserted_action h x y h')).trans (split_support h.cyc hn rfl rfl)
  have decreases : 2 * ((n + 1) + 1 - oddCycles (n + 1) z) - h'.cyc.support.card <
      2 * (n + 1 - oddCycles n w) - h.cyc.support.card := by
    have bound := h'.support_le
    rw [gain, more] at bound ⊢
    omega
  obtain ⟨N, q, fq, simple, same, proj⟩ := h'.toSimple
  exact ⟨N, q, fq, simple, by omega, fun m hm => h.sort_of_insertPerm hx hy (proj m hm)⟩
termination_by 2 * (n + 1 - oddCycles n w) - h.cyc.support.card
decreasing_by exact decreases

/-- A framed permutation can be made simple without changing its odd-cycle deficit. Every move
budget which sorts the simple permutation also sorts the original permutation. -/
theorem exists_equivalent_simple {n : ℕ} {p : List ℕ} (hlen : p.length = n + 2) (hp : WellFormed
    (p, 0)) :
    ∃ (N : ℕ) (q : List ℕ), q.length = N + 2 ∧ WellFormed (q, 0) ∧
      (∀ i ∈ Finset.Icc 1 (N + 1), (cycleOf N q i).card ≤ 3) ∧ N + oddCycles n p =
          n + oddCycles N q ∧
      ∀ m, SortingByTranspositionsFeasible (q, m) → SortingByTranspositionsFeasible (p, m) := by
  obtain ⟨N, q, h, simple, same, hs⟩ := (Framed.of_wellFormed hlen hp).toSimple
  exact ⟨N, q, h.length_eq, h.toWF, simple, same, hs⟩

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
