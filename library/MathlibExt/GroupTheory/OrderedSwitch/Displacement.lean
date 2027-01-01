/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderedSwitch.Masks
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplicity by displacement

A double commutator with a masked interval action transfers the mask to any other family
and shifts its indices. This makes every finite label pattern available. Conversely, a
nonidentity element displaces a sufficiently sparse pattern, so its normal closure contains
all the switches on that pattern. Finitely many translates cover every cell.
-/

open Equiv Set
open scoped commutatorElement

namespace OrderedSwitch

-- Work in the ambient permutation group. In particular, splitting a permutation into two
-- restrictions does not require either factor to belong to the switch group.
private structure Stable (N : Subgroup (Perm ℚ)) : Prop where
  le : N ≤ switches
  conj : ∀ {d g}, d ∈ N → g ∈ switches → g * d * g⁻¹ ∈ N

private def Inside (N : Subgroup (Perm ℚ)) (i : ℤ) (A : Set ℤ) : Prop :=
  ∀ p ∈ localGroup, mask i A p ∈ N

variable {N : Subgroup (Perm ℚ)} {i j : ℤ} {A B : Set ℤ} {d g : Perm ℚ}

private lemma stable_self : Stable switches :=
  ⟨le_rfl, fun hd hg ↦ switches.mul_mem (switches.mul_mem hg hd) (switches.inv_mem hg)⟩

private lemma Stable.comm (hN : Stable N) (hd : d ∈ N) (hg : g ∈ switches) : ⁅d, g⁆ ∈ N := by
  rw [commutatorElement_def, mul_assoc d, mul_assoc d]
  exact N.mul_mem hd (hN.conj (N.inv_mem hd) hg)

private lemma Stable.double (hN : Stable N) (hd : d ∈ N) (hg : g ∈ switches)
    {f : Perm ℚ} (hf : f ∈ switches) : ⁅⁅f, d⁆, g⁆ ∈ N := by
  apply hN.comm _ hg
  exact N.mul_mem (hN.conj hd hf) (N.inv_mem hd)

private lemma inside_of_comm (h : ∀ p ∈ localGroup, ∀ q ∈ localGroup, mask i A ⁅p, q⁆ ∈ N) :
    Inside N i A := by
  have inc : localGroup ≤ N.comap (mask i A) := by
    calc
      localGroup = ⁅localGroup, localGroup⁆ := (Subgroup.isPerfect_iff.mp local_spec.2.1).symm
      _ ≤ _ := Subgroup.commutator_le.mpr h
  exact fun _ hp ↦ inc hp

private lemma Inside.inter (ha : Inside N i A) (hN : Stable N) (hb : Inside switches i B) :
    Inside N i (A ∩ B) := by
  apply inside_of_comm
  intro p hp q hq
  rw [mask_inter]
  exact hN.comm (ha p hp) (hb q hq)

private lemma Inside.union (ha : Inside N i A) (hN : Stable N) (hb : Inside N i B) :
    Inside N i (A ∪ B) := by
  intro p hp
  rw [mask_union]
  have hi := ha.inter hN (B := B) (fun q hq ↦ hN.le (hb q hq))
  exact N.mul_mem (N.mul_mem (ha p hp) (N.inv_mem (hi p hp))) (hb p hp)

private lemma Inside.compl (ha : Inside switches i A) : Inside switches i Aᶜ := by
  intro p hp
  have h := full_mem i hp
  rw [mask_split i A] at h
  simpa using switches.mul_mem (switches.inv_mem (ha p hp)) h

private def Off (d : Perm ℚ) (i : ℤ) (A B : Set ℤ) : Prop :=
  ∀ k ∈ A, ∀ x ∈ cell i k, ∀ l ∈ B, d x ∉ cell i l

private lemma Off.commute (h : Off d i A B) (p q : Perm Segment) :
    Commute (d * (mask i A p)⁻¹ * d⁻¹) (mask i B q) := by
  apply Perm.Disjoint.commute
  intro x
  obtain ⟨y, rfl⟩ := d.surjective x
  by_cases hy : mask i A p y = y
  · left
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Perm.inv_def, symm_apply_apply]
    rw [(mask i A p).symm_apply_eq.mpr hy.symm]
  · right
    obtain ⟨k, hk, e⟩ := mask_support hy
    by_contra he
    obtain ⟨l, hl, e'⟩ := mask_support he
    exact h k hk y e l hl e'

private lemma double_identity {G : Type} [Group G] (a b h g : G) (hb : Commute b h)
    (ha : Commute (h * a⁻¹ * h⁻¹) g) : ⁅⁅a * b, h⁆, g⁆ = ⁅a, g⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul a b h, hb.commutator_eq, mul_one,
    mul_inv_cancel, one_mul, commutatorElement_def a h, mul_assoc a h, mul_assoc a,
    commutatorElement_mul_left_eq_conj_mul, ha.commutator_eq, mul_one, mul_inv_cancel, one_mul]

private lemma extract (hN : Stable N) (hd : d ∈ N) (off : Off d i A B) (sub : A ⊆ B)
    (hb : Inside switches i B)
    (split : ∀ p ∈ localGroup, ∃ b : Perm ℚ, Commute b d ∧ mask i A p * b ∈ switches) :
    Inside N i A := by
  apply inside_of_comm
  intro p hp q hq
  obtain ⟨b, hbd, hf⟩ := split p hp
  have h := hN.double hd (hb q hq) hf
  rw [double_identity _ _ _ _ hbd (off.commute p q), ← mask_inter, inter_eq_left.mpr sub] at h
  exact h

private lemma transfer (hN : Stable N) (ha : Inside N i A) (j t : ℤ) :
    Inside N j {k | k + t ∈ A} := by
  let z : Segment := ⟨0, by constructor <;> norm_num⟩
  let w : Segment := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨p, hp, hp₀, _⟩ := local_spec.2.2.2 z z w (by change (0 : ℚ) < 1 / 2; norm_num)
  have pos : 0 < (p z).val := hp₀
  have lt : (p z).val < 1 := (p z).property.2
  let a : ℚ := i + 4 * (t : ℚ)
  obtain ⟨u, hu, cu⟩ := compress j (show a < a + (p z).val by linarith)
  let d := u⁻¹ * mask i A p * u
  have hd : d ∈ N := by simpa [d] using hN.conj (ha p hp) (switches.inv_mem hu)
  have eval (x : ℚ) : u (d x) = mask i A p (u x) := by simp [d, Perm.inv_def]
  have slot (k : ℤ) (x : ℚ) (hx : x ∈ cell j k) :
      u x ∈ cell i (k + t) ∧ point i (k + t) z < u x ∧ u x < point i (k + t) (p z) := by
    obtain ⟨h₁, h₂⟩ := cu k x hx
    dsimp [a] at h₁ h₂
    simp only [cell, mem_Ioo, point, Int.cast_add, z]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have fix (k : ℤ) (hk : k + t ∉ A) (x : ℚ) (hx : x ∈ cell j k) : d x = x := by
    apply u.injective
    rw [eval, mask_fixed (slot k x hx).1 hk]
  have off : Off d j {k | k + t ∈ A} univ := by
    intro k hk x hx l _ hl
    change k + t ∈ A at hk
    obtain ⟨hc, hlow, _⟩ := slot k x hx
    obtain ⟨hc', _, hhigh⟩ := slot l _ hl
    have e : u (d x) ∈ cell i (k + t) := by
      rw [eval]
      obtain ⟨s, hs⟩ := mem_cell_iff.mp hc
      rw [hs, mask_point]
      exact point_mem _ _ _
    have he : k + t = l + t := cell_unique e hc'
    have m : StrictMono (mask i A p) := switches_inc (hN.le (ha p hp))
    have low := m hlow
    rw [mask_point, ite_eq_left hk, ← eval, he] at low
    exact (not_lt_of_ge low.le) hhigh
  refine extract hN hd off (subset_univ _) (fun _ hq ↦ full_mem j hq) ?_
  intro q hq
  refine ⟨mask j {k | k + t ∈ A}ᶜ q, Perm.Disjoint.commute ?_, ?_⟩
  · intro x
    by_cases h : mask j {k | k + t ∈ A}ᶜ q x = x
    · exact .inl h
    obtain ⟨k, hk, hx⟩ := mask_support h
    exact .inr (fix k hk x hx)
  · rw [← mask_split]
    exact full_mem j hq

private lemma pattern (i : ℤ) (s : Finset ℤ) : Inside switches i (matchesAt s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show matchesAt ∅ = univ by ext; simp [matchesAt]]
    exact fun _ hp ↦ full_mem i hp
  | @insert r s _ ih =>
    have h : Inside switches 0 label := fun _ hp ↦ label_mem hp
    have tr := transfer stable_self h i r
    have e : matchesAt (insert r s) = matchesAt s ∩
        (if r ∈ label then {k | k + r ∈ label} else {k | k + r ∈ label}ᶜ) := by
      ext k
      by_cases hr : r ∈ label <;> simp [matchesAt, hr, add_comm k r, and_comm]
    rw [e]
    apply ih.inter stable_self
    split
    · exact tr
    · exact tr.compl

-- A nonidentity element need not fix anything outside the chosen cells. Both inputs to
-- the double commutator must now be restricted to a pattern already available in the group.
private lemma sparse (hN : Stable N) (hd : d ∈ N) {x : ℚ} (hx : x < d x) :
    ∃ s : Finset ℤ, Inside N 0 (matchesAt s) := by
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  obtain ⟨s, hs⟩ := replay (hN.le hd) x
  obtain ⟨t, ht⟩ := replay (hN.le hd) y
  obtain ⟨R, hr⟩ := exists_nat_gt (d y - x)
  obtain ⟨v, hv, sep⟩ := matchesAt_separate (s ∪ t) R
  obtain ⟨u, hu, cu⟩ := compress 0 hxy
  let f := u⁻¹ * d * u
  have hf : f ∈ N := by simpa [f] using hN.conj hd (switches.inv_mem hu)
  have off : Off f 0 (matchesAt v) (matchesAt v) := by
    intro k hk z hz l hl he
    obtain ⟨h₁, h₂⟩ := cu k z hz
    obtain ⟨h₃, h₄⟩ := cu l _ he
    have e : u (f z) = d (u z) := by simp [f, Perm.inv_def]
    rw [e] at h₃ h₄
    have m : StrictMono d := switches_inc (hN.le hd)
    have low := m h₁
    have high := m h₂
    rw [hs k (fun r h ↦ hk r (hv (Finset.mem_union_left _ h)))] at low
    rw [ht k (fun r h ↦ hk r (hv (Finset.mem_union_right _ h)))] at high
    rcases le_or_gt l k with h | h
    · linarith [show (l : ℚ) ≤ k by exact_mod_cast h]
    · have gap : (k : ℚ) + R < l := by exact_mod_cast sep k hk l hl h
      linarith
  have avail := pattern 0 v
  exact ⟨v, extract hN hf off (Subset.rfl) avail
    (fun p hp ↦ ⟨1, Commute.one_left _, by rw [mul_one]; exact avail p hp⟩)⟩

private lemma cover {s : Finset ℤ} (hN : Stable N) (ha : Inside N 0 (matchesAt s)) (i : ℤ) :
    Inside N i univ := by
  obtain ⟨M, hM, hm⟩ := matchesAt_period s
  let U (n : ℕ) := {k : ℤ | ∃ t : ℤ, 0 ≤ t ∧ t ≤ n ∧ k + t ∈ matchesAt s}
  have hu (n : ℕ) : Inside N i (U n) := by
    induction n with
    | zero =>
      have e : U 0 = {k : ℤ | k + 0 ∈ matchesAt s} := by
        ext k
        change (∃ t : ℤ, 0 ≤ t ∧ t ≤ (0 : ℕ) ∧ k + t ∈ matchesAt s) ↔ _
        constructor
        · rintro ⟨t, ht, ht', hk⟩
          rwa [show t = 0 by omega] at hk
        · exact fun h ↦ ⟨0, le_rfl, by simp, h⟩
      rw [e]
      exact transfer hN ha i 0
    | succ n ih =>
      have e : U (n + 1) = U n ∪ {k : ℤ | k + (n + 1 : ℕ) ∈ matchesAt s} := by
        ext k
        simp only [U, mem_ofPred_eq, mem_union]
        constructor
        · rintro ⟨t, h₁, h₂, h₃⟩
          by_cases h : t ≤ n
          · exact .inl ⟨t, h₁, h, h₃⟩
          · right
            rwa [show t = (n + 1 : ℕ) by omega] at h₃
        · rintro (⟨t, h₁, h₂, h₃⟩ | h)
          · exact ⟨t, h₁, by omega, h₃⟩
          · exact ⟨_, by omega, le_rfl, h⟩
      rw [e]
      exact ih.union hN (transfer hN ha i _)
  have e : U M.toNat = univ := by
    apply eq_univ_of_forall
    intro k
    refine ⟨-k % M, Int.emod_nonneg _ hM.ne', ?_, hm _ ?_⟩
    · have := Int.emod_lt_of_pos (-k) hM
      omega
    · exact ⟨-(-k / M), by rw [mul_neg]; linarith [Int.emod_add_mul_ediv (-k) M]⟩
  exact e ▸ hu M.toNat

private lemma total (hN : Stable N) (hd : d ∈ N) (hne : d ≠ 1) : switches ≤ N := by
  obtain ⟨x, hx⟩ : ∃ x, d x ≠ x := by
    by_contra! h
    exact hne (Perm.ext h)
  have h : ∃ s : Finset ℤ, Inside N 0 (matchesAt s) := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact sparse hN (N.inv_mem hd) (x := d x) (by simpa [Perm.inv_def] using h)
    · exact sparse hN hd h
  obtain ⟨s, hs⟩ := h
  refine switches_le (cover hN hs) ?_
  have e := (cover hN hs 0).inter hN (B := label) (fun _ hp ↦ label_mem hp)
  rwa [univ_inter] at e

/-- The finitely generated group of switches is nontrivial and simple. -/
public theorem switches_simple : IsSimpleGroup switches := by
  have : Nontrivial switches := by
    obtain ⟨g, hg, h⟩ := compress 0 (by norm_num : (1 : ℚ) < 2)
    have e := (h 0 0 (by simp [cell])).1
    refine ⟨⟨⟨g, hg⟩, 1, fun he ↦ ?_⟩⟩
    have eq : g = 1 := congrArg Subtype.val he
    norm_num [eq] at e
  constructor
  intro K hK
  by_cases h : K = ⊥
  · exact .inl h
  right
  rw [Subgroup.eq_bot_iff_forall] at h
  push Not at h
  obtain ⟨d, hd, hn⟩ := h
  let N := K.map switches.subtype
  have hN : Stable N := by
    refine ⟨Subgroup.map_subtype_le K, ?_⟩
    rintro _ g ⟨f, hf, rfl⟩ hg
    exact ⟨_, hK.conj_mem f hf ⟨g, hg⟩, rfl⟩
  have hle := total hN (d := d.val) ⟨d, hd, rfl⟩ (fun he ↦ hn (Subtype.ext he))
  apply (Subgroup.eq_top_iff' K).mpr
  intro g
  obtain ⟨f, hf, e⟩ := hle g.property
  exact (show f = g from Subtype.ext e) ▸ hf

end OrderedSwitch
