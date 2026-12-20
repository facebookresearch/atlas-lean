/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CoxeterExchangeDeletion
import Mathlib.Data.ZMod.Basic

/-! # Boundary cases for the exchange and deletion characterization -/

open MathlibExt.GroupTheory.CoxeterExchangeDeletionWanted

-- The empty generating set presents the trivial group: there is no non-reduced word.
example (W : Type*) [Group W] [Subsingleton W] :
    ∃ M : CoxeterMatrix (∅ : Set W), Nonempty (CoxeterSystem M W) := by
  have hg : Subgroup.closure (∅ : Set W) = ⊤ := by
    apply top_unique
    intro w _
    rw [Subsingleton.elim w 1]
    exact Subgroup.one_mem _
  obtain ⟨cs, se, ed⟩ := exchange_and_deletion_characterization W ∅ hg (fun s => s.property.elim)
  obtain ⟨M, sys, _⟩ := cs.mpr (se.mpr (ed.mpr (by
    intro v h
    cases v with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons s v => exact s.property.elim)))
  exact ⟨M, ⟨sys⟩⟩

-- Strong exchange accepts a non-reduced expression for the conjugate aba⁻¹:
-- the trailing pair bb cancels, and multiplying by the reflection gives the identity.
example {W : Type*} [Group W] {S : Set W} (hg : Subgroup.closure S = ⊤)
    (ho : ∀ s : S, orderOf (s : W) = 2) {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (hs : ∀ s, cs.simple s = (s : W)) (hm : ∀ s t, M s t = orderOf ((s : W) * t)) (a b : S) :
    ∃ i < 5, (([a, b, a, b, b].eraseIdx i).map (fun s => (s : W))).prod = 1 := by
  have strong := (exchange_and_deletion_characterization W S hg ho).1.mp ⟨M, cs, hs, hm⟩
  have sq (s : S) : (s : W) * s = 1 := hs s ▸ cs.simple_mul_simple_self s
  let t := (a : W) * b * (a : W)⁻¹
  let v := [a, b, a, b, b]
  let prod (u : List S) : W := (u.map (fun s => (s : W))).prod
  have hv : prod v = t := by
    change (a : W) * (b * (a * (b * (b * 1)))) = _
    simp [t, sq, (eq_inv_of_mul_eq_one_right (sq a)).symm, mul_assoc]
  have htprod : t * prod v = 1 := by rw [hv]; simp [t, mul_assoc, ← mul_assoc (b : W) b, sq]
  have ht : t ≠ 1 := by
    intro h
    have hb : (b : W) = 1 := by
      simpa [t, mul_assoc] using congrArg (fun w => (a : W)⁻¹ * w * (a : W)) h
    simpa [hb] using ho b
  let P := Group.Generators.ofSet hg
  obtain ⟨i, hi, he⟩ := strong v t ⟨a, b, rfl⟩ (by
    change P.wordLength (t * prod v) < P.wordLength (prod v)
    rw [htprod, hv, Group.Generators.wordLength_one]
    exact Nat.pos_of_ne_zero (by simpa using ht))
  exact ⟨i, hi, he.symm.trans htprod⟩

-- With all three involutions as generators of the Klein four-group, [a,b] represents
-- the third generator. Deleting both positions gives the identity instead.
local notation "K" => Multiplicative (ZMod 2 × ZMod 2)
local notation "gens" => Set.ofPred (fun x : K => x ≠ 1)

example : ¬∃ (M : CoxeterMatrix gens) (cs : CoxeterSystem M K),
    (∀ s : gens, cs.simple s = (s : K)) ∧ ∀ s t : gens, M s t = orderOf ((s : K) * t) := by
  have hg : Subgroup.closure gens = ⊤ := by
    apply top_unique
    intro w _
    by_cases hw : w = 1
    · rw [hw]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure hw
  have ho (s : gens) : orderOf (s : K) = 2 := by
    apply orderOf_eq_prime _ s.property
    rw [pow_two]
    exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
  obtain ⟨cs, se, ed⟩ := exchange_and_deletion_characterization K gens hg ho
  intro hc
  have hd := ed.mp (se.mp (cs.mp hc))
  let a : gens := ⟨Multiplicative.ofAdd (1, 0), by change ((1, 0) : ZMod 2 × ZMod 2) ≠ 0; decide⟩
  let b : gens := ⟨Multiplicative.ofAdd (0, 1), by change ((0, 1) : ZMod 2 × ZMod 2) ≠ 0; decide⟩
  let c : gens := ⟨(a : K) * b, by change ((1, 1) : ZMod 2 × ZMod 2) ≠ 0; decide⟩
  let P := Group.Generators.ofSet hg
  have hlen : P.wordLength (c : K) ≤ 1 := by
    simpa only [Group.Generators.wordProd_singleton, Bool.cond_true,
      show P.val c = (c : K) from rfl, List.length_cons, List.length_nil] using
      P.wordLength_wordProd_le [(c, true)]
  obtain ⟨i, j, hij, hj, he⟩ := hd [a, b] (by
    change P.wordLength ((a : K) * (b * 1)) < 2
    simpa [c] using Nat.lt_succ_of_le hlen)
  change j < 2 at hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  apply c.property
  simpa [a, b, c] using he
