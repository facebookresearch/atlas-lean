/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting damaged placements by varying one nonroot slot
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Single free slot counting bound.** Keep a finite set $S$ of injections on $v$ slots.
At slot $z$ suppose any unused letter of a list $A$ can replace the current image while
remaining in $S$. With all other slots fixed, assume at most $b$ values at $z$ can give
the designated bad event. Then $(|A|-v)$ times the bad count is at most $b|S|$ (natural
subtraction). No uniformity of the other fibers or independence is assumed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted counts; slot comparison)][glockKuhnLoOsthus2023]. -/
public theorem free_slot_count {V W : Type*} [Fintype V] [DecidableEq W]
    (S : Finset (V ↪ W)) (z : V) (A : Finset W) (bad : (V ↪ W) → Prop) [DecidablePred bad] (b : ℕ)
    (stay : ∀ g ∈ S, ∀ y ∈ A, y ∉ Finset.univ.image g →
      g.trans (Equiv.swap (g z) y).toEmbedding ∈ S)
    (limited : ∀ g ∈ S, ∃ L : Finset W, L.card ≤ b ∧ ∀ f ∈ S,
      (∀ u, u ≠ z → f u = g u) → bad f → f z ∈ L) :
    (A.card - Fintype.card V) * (S.filter bad).card ≤ b * S.card := by
  classical
  let key (g : V ↪ W) (u : {u : V // u ≠ z}) := g u.val
  let X := S.image key
  let B := S.filter bad
  have sum (T : Finset (V ↪ W)) (sub : T ⊆ S) :
      (∑ x ∈ X, (T.filter (key · = x)).card) = T.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; apply congrArg Finset.card
    exact Finset.filter_eq_self.mpr fun g hg ↦ Finset.mem_image_of_mem _ (sub hg)
  rw [← sum B (Finset.filter_subset ..), ← sum S (fun _ h ↦ h),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum; intro x hx; obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
  let pool := A \ Finset.univ.image g
  let alter (y : W) := g.trans (Equiv.swap (g z) y).toEmbedding
  have atZ (y : W) : alter y z = y := Equiv.swap_apply_left ..
  have low : A.card - Fintype.card V ≤ (S.filter (key · = key g)).card := by
    have cap := Finset.card_sdiff_add_card_inter A (Finset.univ.image g)
    have cut := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := A) (s₂ := Finset.univ.image g))).trans
      (Finset.card_image_le.trans (Finset.card_univ.le))
    apply le_trans (show A.card - Fintype.card V ≤ pool.card by dsimp only [pool]; omega)
    apply Finset.card_le_card_of_injOn alter
    · intro y hy; obtain ⟨ya,fresh⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_filter.mpr ⟨stay g hg y ya fresh,?_⟩; funext u
      exact Equiv.swap_apply_of_ne_of_ne (fun eq ↦ u.property (g.injective eq))
        (fun eq ↦ fresh (eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ u.val)))
    · intro y _ w _ eq
      exact (atZ y).symm.trans ((congrArg (fun f : V ↪ W ↦ f z) eq).trans (atZ w))
  obtain ⟨L,count,values⟩ := limited g hg
  have high : (B.filter (key · = key g)).card ≤ b := by
    apply le_trans _ count
    apply Finset.card_le_card_of_injOn (fun f : V ↪ W ↦ f z)
    · intro f hf; obtain ⟨fb,eq⟩ := Finset.mem_filter.mp hf
      exact values f (Finset.mem_filter.mp fb).1 (fun u ne ↦ congrFun eq ⟨u,ne⟩)
        (Finset.mem_filter.mp fb).2
    · intro f hf h hh eq; apply Function.Embedding.ext; intro u
      by_cases he : u = z
      · exact he.symm ▸ eq
      · exact congrFun ((Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hh).2.symm) ⟨u,he⟩
  exact (Nat.mul_le_mul low high).trans_eq (Nat.mul_comm ..)

end MathlibExt.Combinatorics.UniversalCycles
