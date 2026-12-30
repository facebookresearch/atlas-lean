/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.TranspositionOddCycles
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# One transposition gaining two odd cycles

Consecutive cuts can peel off singleton cycles. A framed successor has positive sign, so an
even cycle has a second even cycle available to absorb one of its pieces. A forward triple
also admits a single gain.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

section EvenMoves
variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}

-- Joining any cycle to an even cycle leaves the odd-cycle count unchanged.
private theorem oddMass_join_even {u z : α} (hd : ¬ σ.SameCycle u z)
    (hz : Even (cls (SameCycle.setoid σ) z).card) :
    oddMass (SameCycle.setoid (swap u z * σ)) = oddMass (SameCycle.setoid σ) := by
  have hjoin := oddMass_sup_swap (s := SameCycle.setoid σ) hd
  rw [← MetaMathlibExt.sameCycle_setoid_swap_mul_of_not_sameCycle hd] at hjoin
  have hsum := oddInd_add (cls (SameCycle.setoid σ) u).card (cls (SameCycle.setoid σ) z).card
  simp only [Nat.not_odd_iff_even.2 hz, and_false, ↓reduceIte] at hsum
  linarith

-- Cutting two consecutive points of an even cycle isolates one point. Both pieces are odd.
private theorem oddMass_split_consecutive {a b : α} (hab : a ≠ b) (hnext : σ a = b)
    (he : Even (cls (SameCycle.setoid σ) a).card) :
    oddMass (SameCycle.setoid (swap a b * σ)) = oddMass (SameCycle.setoid σ) + 2 := by
  have hs : σ.SameCycle a b := ⟨1, by simpa using hnext⟩
  obtain ⟨h, hparts, hdisj⟩ := oddMass_swap_mul_of_sameCycle hab hs
  have hfix : (swap a b * σ) a = a := by simp [Perm.mul_apply, hnext]
  have hone : cls (SameCycle.setoid (swap a b * σ)) a = {a} := by
    ext x
    rw [mem_cls, Finset.mem_singleton]
    exact ⟨fun hx => (SameCycle.eq_of_left hx hfix).symm, fun hx => hx ▸ SameCycle.refl _ _⟩
  have he' : Even (cls (SameCycle.setoid σ) b).card := by
    rwa [cls_eq_of_rel (s := SameCycle.setoid σ) hs]
  rw [hparts, Finset.card_union_of_disjoint hdisj, hone, Finset.card_singleton] at he'
  have hb : Odd (cls (SameCycle.setoid (swap a b * σ)) b).card := by
    obtain ⟨m, hm⟩ := he'
    exact ⟨m - 1, by omega⟩
  simpa [hone, hb] using h

-- In either orientation of the three cuts the second swap joins one of the odd pieces
-- to a different even cycle, so a total of two odd cycles is gained.
private theorem oddMass_three_even {a b z u : α} (hab : a ≠ b) (hnext : σ a = b)
    (hu : u = a ∨ u = b) (hd : ¬ σ.SameCycle a z)
    (ha : Even (cls (SameCycle.setoid σ) a).card) (hz : Even (cls (SameCycle.setoid σ) z).card) :
    oddMass (SameCycle.setoid (swap u z * (swap a b * σ))) = oddMass (SameCycle.setoid σ) + 2 := by
  let τ := swap a b * σ
  have hs : σ.SameCycle a b := ⟨1, by simpa using hnext⟩
  have href : SameCycle.setoid τ ≤ SameCycle.setoid σ := by
    rw [MetaMathlibExt.sameCycle_setoid_eq_swap_mul_sup hs]
    exact le_sup_left
  have hfar : ¬ (τ.SameCycle a z ∨ τ.SameCycle b z) := by
    rintro (h | h)
    · exact hd (href h)
    · exact hd (hs.trans (href h))
  have hclass := cls_sup_swap_of_not_rel (s := SameCycle.setoid τ) hfar
  rw [← MetaMathlibExt.sameCycle_setoid_eq_swap_mul_sup hs] at hclass
  have huz : ¬ τ.SameCycle u z := by
    rcases hu with rfl | rfl
    · exact fun h => hfar (.inl h)
    · exact fun h => hfar (.inr h)
  rw [oddMass_join_even huz (hclass ▸ hz)]
  exact oddMass_split_consecutive hab hnext ha

-- Removing the point immediately preceding `b` in its cycle leaves the rest through `b`.
private theorem oddMass_peel {a b : α} (hab : a ≠ b) (hnext : σ a = b) :
    let τ := swap a b * σ
    let old := (cls (SameCycle.setoid σ) b).card
    let rest := (cls (SameCycle.setoid τ) b).card
    oddMass (SameCycle.setoid τ) + oddInd old = oddMass (SameCycle.setoid σ) + 1 + oddInd rest ∧
      old = 1 + rest := by
  let τ := swap a b * σ
  have hs : σ.SameCycle a b := ⟨1, by simpa using hnext⟩
  have hd : ¬ τ.SameCycle a b := fun H => (MetaMathlibExt.sameCycle_swap_mul_iff hab).1 H hs
  have hm := oddMass_sup_swap (s := SameCycle.setoid τ) hd
  rw [← MetaMathlibExt.sameCycle_setoid_eq_swap_mul_sup hs] at hm
  obtain ⟨_, hparts, hdisj⟩ := oddMass_swap_mul_of_sameCycle hab hs
  have hfix : τ a = a := by simp [τ, Perm.mul_apply, hnext]
  have hone : (cls (SameCycle.setoid τ) a).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨a, Finset.ext fun t => ?_⟩
    rw [mem_cls, Finset.mem_singleton]
    exact ⟨fun ht => (SameCycle.eq_of_left ht hfix).symm, fun ht => ht ▸ SameCycle.refl _ _⟩
  have hcard := congrArg Finset.card hparts
  rw [Finset.card_union_of_disjoint hdisj, hone] at hcard
  rw [hone, ← hcard] at hm
  simpa only [show oddInd 1 = 1 by decide] using And.intro hm.symm hcard

private theorem oddMass_peel_two {i j k : α} (hij : i ≠ j) (hkj : k ≠ j)
    (hi : σ i = k) (hk : σ k = j) :
    oddMass (SameCycle.setoid ((swap i j * swap j k) * σ)) = oddMass (SameCycle.setoid σ) + 2 := by
  have h1 := oddMass_peel hkj hk
  let τ := swap k j * σ
  have hnext : τ i = j := by simp [τ, Perm.mul_apply, hi]
  have h2 := oddMass_peel hij hnext
  dsimp only at h1 h2
  have hcard : (cls (SameCycle.setoid σ) j).card =
      2 + (cls (SameCycle.setoid (swap i j * τ)) j).card := by
    have first := h1.2
    change _ = 1 + (cls (SameCycle.setoid τ) j).card at first
    rw [first, h2.2]
    omega
  have hind : oddInd (cls (SameCycle.setoid σ) j).card =
      oddInd (cls (SameCycle.setoid (swap i j * τ)) j).card := by
    simp only [hcard, oddInd, Nat.odd_iff]
    congr 2
    omega
  rw [mul_assoc, swap_comm j k]
  change oddMass (SameCycle.setoid (swap i j * τ)) = _
  linarith [h1.1, h2.1]

end EvenMoves

private theorem Framed.oddCycles_gain {n : ℕ} {p : List ℕ} (h : Framed n p)
    (i j k : Fin (n + 2)) (hi : 0 < i.val) (hij : i < j) (hjk : j < k)
    (hg : oddMass (SameCycle.setoid ((swap i j * swap j k) * h.cyc⁻¹)) =
      oddMass (SameCycle.setoid h.cyc⁻¹) + 2) :
    oddCycles n (transposition p i j k) = oddCycles n p + 2 := by
  have h1 : i.val < j.val := hij
  have h2 : j.val < k.val := hjk
  have hk : k.val ≤ n + 1 := by omega
  have hh := h.after hi h1 h2 hk
  have e := hh.oddCycles_add_one
  rw [h.cyc_transposition hh hi h1 h2 hk, oddMass_conj, ← oddMass_inv, mul_inv_rev,
    mul_inv_rev, swap_inv, swap_inv] at e
  rw [hg, oddMass_inv, ← h.oddCycles_add_one] at e
  exact_mod_cast (show (oddCycles n (transposition p i j k) : ℚ) = oddCycles n p + 2 by linarith)

private theorem orderedCuts {α : Type*} [LinearOrder α] {a b z : α} (hab : a ≠ b)
    (haz : a ≠ z) (hbz : b ≠ z) :
    ∃ i j k : α, (i = a ∨ i = b ∨ i = z) ∧ i < j ∧ j < k ∧
      (swap i j * swap j k = swap a z * swap a b ∨ swap i j * swap j k = swap b z * swap a b) := by
  have rotate (x y w : α) (hwx : w ≠ x) (hwy : w ≠ y) :
      swap x y * swap y w = swap x w * swap x y := by
    rw [mul_swap_eq_swap_mul, swap_apply_right, swap_apply_of_ne_of_ne hwx hwy]
  have cases : (a < b ∧ b < z) ∨ (a < z ∧ z < b) ∨ (b < a ∧ a < z) ∨
      (b < z ∧ z < a) ∨ (z < a ∧ a < b) ∨ (z < b ∧ b < a) := by grind
  rcases cases with h | h | h | h | h | h
  · exact ⟨a, b, z, .inl rfl, h.1, h.2, .inl (rotate _ _ _ haz.symm hbz.symm)⟩
  · refine ⟨a, z, b, .inl rfl, h.1, h.2, .inr ?_⟩
    rw [rotate _ _ _ hab.symm hbz, swap_comm a b, rotate _ _ _ hbz.symm haz.symm]
  · refine ⟨b, a, z, .inr (.inl rfl), h.1, h.2, .inr ?_⟩
    rw [rotate _ _ _ hbz.symm haz.symm, swap_comm b a]
  · refine ⟨b, z, a, .inr (.inl rfl), h.1, h.2, .inl ?_⟩
    rw [rotate _ _ _ hab haz, swap_comm b a, rotate _ _ _ haz.symm hbz.symm]
  · exact ⟨z, a, b, .inr (.inr rfl), h.1, h.2, .inl (by rw [swap_comm z a])⟩
  · exact ⟨z, b, a, .inr (.inr rfl), h.1, h.2, .inr (by rw [swap_comm z b, swap_comm b a])⟩

private theorem Framed.transposition_of_two_even {n : ℕ} {p : List ℕ} (h : Framed n p)
    (a z : Fin (n + 2)) (ha0 : a ≠ 0) (hz0 : z ≠ 0) (hd : ¬ h.cyc⁻¹.SameCycle a z)
    (ha : Even (cls (SameCycle.setoid h.cyc⁻¹) a).card)
    (hz : Even (cls (SameCycle.setoid h.cyc⁻¹) z).card) :
    ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧ k ≤ n + 1 ∧
      oddCycles n (transposition p i j k) = oddCycles n p + 2 := by
  let b := h.cyc⁻¹ a
  have hs : h.cyc⁻¹.SameCycle a b := ⟨1, by simp [b]⟩
  have hab : a ≠ b := by
    intro hx
    have hfix : h.cyc⁻¹ a = a := hx.symm
    have singleton : cls (SameCycle.setoid h.cyc⁻¹) a = {a} := by
      ext t
      rw [mem_cls, Finset.mem_singleton]
      exact ⟨fun ht => (SameCycle.eq_of_left ht hfix).symm, fun ht => ht ▸ SameCycle.refl _ _⟩
    simp [singleton] at ha
  have hb0 : b ≠ 0 := by
    intro hb
    apply ha0
    calc a = h.cyc b := (Equiv.apply_symm_apply h.cyc a).symm
      _ = 0 := hb ▸ h.cyc_apply_zero
  obtain ⟨i, j, k, hi, hij, hjk, hor⟩ := orderedCuts hab (fun he => hd (he ▸ SameCycle.refl _ _))
    (fun he => hd (he ▸ hs))
  have hi0 : i.val ≠ 0 := by
    intro hi0
    have he : i = 0 := Fin.ext hi0
    rcases hi with rfl | rfl | rfl <;> contradiction
  refine ⟨i, j, k, by omega, hij, hjk, by omega, h.oddCycles_gain i j k (by omega) hij hjk ?_⟩
  rcases hor with hT | hT <;> rw [hT, mul_assoc]
  · exact oddMass_three_even hab rfl (.inl rfl) hd ha hz
  · exact oddMass_three_even hab rfl (.inr rfl) hd ha hz

-- An even permutation cannot have a unique even cycle: exactly the even-length factors
-- contribute minus one to its sign.
private theorem second_even_factor {α : Type*} [Fintype α] [DecidableEq α] {σ c : Perm α}
    (hs : sign σ = 1) (hc : c ∈ σ.cycleFactorsFinset) (he : Even c.support.card) :
    ∃ d ∈ σ.cycleFactorsFinset, d ≠ c ∧ Even d.support.card := by
  by_contra! hn
  have others (d : Perm α) (hd : d ∈ σ.cycleFactorsFinset) (hne : d ≠ c) :
      -(-1 : ℤˣ) ^ d.support.card = 1 := by
    rw [(hn d hd hne).neg_one_pow, neg_neg]
  rw [sign_of_cycleType', cycleType_def, Multiset.map_map] at hs
  change ∏ d ∈ σ.cycleFactorsFinset, -(-1 : ℤˣ) ^ d.support.card = 1 at hs
  rw [Finset.prod_eq_single_of_mem c hc others, he.neg_one_pow] at hs
  exact (by decide : (-1 : ℤˣ) ≠ 1) hs

private theorem cls_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    {x : α} (hx : σ x ≠ x) : cls (SameCycle.setoid σ) x = (σ.cycleOf x).support := by
  ext y
  exact mem_cls.trans (mem_support_cycleOf_iff' hx).symm

/-- One legal transposition gains two odd cycles whenever there is an even alternating cycle. -/
theorem exists_gain_two_of_even_cycle {n : ℕ} {p : List ℕ} (hlen : p.length = n + 2)
    (hp : WellFormed (p, 0)) {a : ℕ} (ha : a ∈ Finset.Icc 1 (n + 1))
    (he : Even (cycleOf n p a).card) :
    ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧ k ≤ n + 1 ∧
      oddCycles n (transposition p i j k) = oddCycles n p + 2 := by
  classical
  have h := Framed.of_wellFormed hlen hp
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.1 ha
  let x : Fin (n + 2) := ⟨a, by omega⟩
  have hx : x ≠ 0 := fun e => by have he0 : a = 0 := congrArg Fin.val e; omega
  have ex := h.cycleOf_eq_map hx
  change cycleOf n p a = _ at ex
  rw [ex, Finset.card_map] at he
  have hxm : h.cyc x ≠ x := by
    intro hfix
    have singleton : cls (SameCycle.setoid h.cyc) x = {x} := by
      ext t
      rw [mem_cls, Finset.mem_singleton]
      exact ⟨fun ht => (SameCycle.eq_of_left ht hfix).symm, fun ht => ht ▸ SameCycle.refl _ _⟩
    simp [singleton] at he
  have hsign : sign h.cyc = 1 := by simp [Framed.cyc, mul_comm, mul_left_comm, mul_assoc]
  have hc := cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 hxm)
  have hxc := cls_eq_support_cycleOf hxm
  obtain ⟨c, hcf, hne, hce⟩ := second_even_factor hsign hc (hxc ▸ he)
  obtain ⟨y, hy⟩ := (mem_cycleFactorsFinset_iff.1 hcf).1.nonempty_support
  have hyc := cycle_is_cycleOf hy hcf
  have hym := mem_support.1 (mem_cycleFactorsFinset_support_le hcf hy)
  have hy0 : y ≠ 0 := by rintro rfl; exact hym h.cyc_apply_zero
  have hxy : ¬ h.cyc.SameCycle x y := fun e => hne (hyc.trans e.cycleOf_eq.symm)
  have hey : Even (cls (SameCycle.setoid h.cyc) y).card := by
    rwa [cls_eq_support_cycleOf hym, ← hyc]
  exact h.transposition_of_two_even x y hx hy0 (fun hs => hxy (sameCycle_inv.1 hs))
    (by rwa [MetaMathlibExt.sameCycle_setoid_inv]) (by rwa [MetaMathlibExt.sameCycle_setoid_inv])

/-- Transport the successor of an old marked label through a block exchange. -/
theorem Framed.cyc_at_old {n : ℕ} {p : List ℕ} (h : Framed n p)
    (i j k : Fin (n + 2)) (hi : 0 < i.val) (hij : i < j) (hjk : j < k)
    (h' : Framed n (transposition p i j k)) (t : Fin (n + 2)) :
    let s := shiftPerm n i j k hij hjk (by omega)
    h'.cyc (s⁻¹ t) = s⁻¹ (h.cyc (swap j k (swap i j t))) := by
  dsimp only
  rw [h.cyc_transposition h' hi hij hjk (by omega)]
  simp [Perm.mul_apply]

/-- Cutting a forward triple with two consecutive successor links gains two odd cycles. -/
theorem Framed.gain_of_forward {n : ℕ} {p : List ℕ} (h : Framed n p)
    (i j k : Fin (n + 2)) (hi : 0 < i.val) (hij : i < j) (hjk : j < k)
    (hy : h.cyc j = k) (hz : h.cyc k = i) :
    oddCycles n (transposition p i j k) = oddCycles n p + 2 := by
  apply h.oddCycles_gain i j k hi hij hjk
  exact oddMass_peel_two hij.ne hjk.ne' (Perm.inv_eq_iff_eq.2 hz.symm) (Perm.inv_eq_iff_eq.2
      hy.symm)

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
