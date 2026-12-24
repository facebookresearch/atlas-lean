/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Erdős–Rado theorem

This file proves `partitionRelation_erdosRado`.
-/

@[expose] public section

open Cardinal Order

namespace MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

universe u

section Helpers

open Function Set

variable {X C I : Type u}

private theorem exists_finset_image [DecidableEq X] {f : I → X} (hf : Injective f)
    (s : Finset X) (hs : (s : Set X) ⊆ range f) :
    ∃ t : Finset I, t.image f = s := by
  classical
  refine ⟨s.preimage f hf.injOn, ?_⟩
  rw [Finset.image_preimage, Finset.filter_eq_self.mpr hs]

private theorem mk_finset_le {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hX : #X ≤ μ) :
    #(Finset X) ≤ μ := by
  let : Infinite μ.out := Cardinal.infinite_iff.mpr (by simpa using hμ)
  obtain ⟨e⟩ : Nonempty (X ↪ μ.out) := (Cardinal.le_def _ _).mp (by simpa using hX)
  calc
    #(Finset X) ≤ #(Finset μ.out) := Cardinal.mk_le_of_injective
      (Finset.mapEmbedding e).injective
    _ = μ := by rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_out]

private def colorPattern [Preorder I] [DecidableEq X] (c : Finset X → C)
    (i : I) (p : Iio i → X) (x : X) (t : Finset (Iio i)) : C :=
  c (insert x (t.image p))

private noncomputable def pivots [Preorder I] [WellFoundedLT I] [DecidableEq X]
    (pick : Set X → X) (c : Finset X → C) (x : X) : I → X :=
  wellFounded_lt.fix fun i prev ↦
    let p : Iio i → X := fun j ↦ prev j j.property
    pick {y | (∀ j : Iio i, y ≠ p j) ∧ colorPattern c i p y = colorPattern c i p x}

private theorem pivots_eq [Preorder I] [WellFoundedLT I] [DecidableEq X]
    (pick : Set X → X) (c : Finset X → C) (x : X) (i : I) :
    pivots (I := I) pick c x i =
      pick {y | (∀ j : Iio i, y ≠ pivots (I := I) pick c x ↑j) ∧
        colorPattern c i (fun j ↦ pivots (I := I) pick c x ↑j) y =
          colorPattern c i (fun j ↦ pivots (I := I) pick c x ↑j) x} := by
  unfold pivots
  exact wellFounded_lt.fix_eq _ i

-- A branch that never stops agrees with its reference point at every stage.
-- If every branch hits its reference point, the hit index and its color pattern determine it.
private theorem exists_end_homogeneous [DecidableEq X] {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hC : #C ≤ μ) (hX : (2 : Cardinal.{u}) ^ μ < #X)
    (c : Finset X → C) :
    ∃ (p : (succ μ).ord.ToType → X) (x : X), Injective p ∧
      ∀ (i : (succ μ).ord.ToType) (t : Finset (succ μ).ord.ToType),
        (∀ j ∈ t, j < i) → c (insert (p i) (t.image p)) = c (insert x (t.image p)) := by
  classical
  let J := (succ μ).ord.ToType
  have hJ : #J = succ μ := by simp [J]
  have hX₀ : Nonempty X := mk_ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt hX))
  let pick (s : Set X) : X := if h : s.Nonempty then h.choose else hX₀.some
  have hpick (s : Set X) (h : s.Nonempty) : pick s ∈ s := by
    simpa only [pick, dite_eq_left h] using h.choose_spec
  let p : X → J → X := pivots pick c
  let pat (x : X) (i : J) := colorPattern c i (fun j ↦ p x j) x
  have hstep (x : X) (i : J) (hi : ∀ j : Iio i, p x j ≠ x) :
      (∀ j : Iio i, p x i ≠ p x j) ∧ colorPattern c i (fun j ↦ p x j) (p x i) = pat x i := by
    change pivots pick c x i ∈ {y | (∀ j : Iio i, y ≠ p x j) ∧
      colorPattern c i (fun j ↦ p x j) y = pat x i}
    rw [pivots_eq]
    apply hpick
    exact ⟨x, fun j ↦ (hi j).symm, rfl⟩
  by_cases hstop : ∀ x, ∃ i, p x i = x
  · let hit (x : X) : J := (hstop x).choose
    have hhit (x : X) : p x (hit x) = x := (hstop x).choose_spec
    have hprefix (i : J) : #(Iio i) ≤ μ := by
      apply Order.lt_succ_iff.mp
      exact (mk_Iio_lt i (by simp [J])).trans_eq hJ
    let e (i : J) : Finset (Iio i) ↪ μ.out :=
      ((Cardinal.le_def _ _).mp ((mk_finset_le hμ (hprefix i)).trans_eq (mk_out _).symm)).some
    let defaultColor := c ∅
    let code (x : X) : J × (μ.out → C) :=
      (hit x, extend (e (hit x)) (pat x (hit x)) (fun _ ↦ defaultColor))
    have hinj : Injective code := by
      intro x y hxy
      have hi : hit x = hit y := congrArg Prod.fst hxy
      have hpat : pat x (hit x) = pat y (hit x) := by
        have he := congrArg Prod.snd hxy
        change extend (e (hit x)) (pat x (hit x)) _ =
          extend (e (hit y)) (pat y (hit y)) _ at he
        rw [← hi] at he
        funext t
        simpa only [(e (hit x)).injective.extend_apply] using
          congrFun he (e (hit x) t)
      suffices ∀ i ≤ hit x, p x i = p y i by
        rw [← hhit x, ← hhit y, ← hi, this _ le_rfl]
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        intro hi'
        have hp (j : Iio i) : p x j = p y j :=
          ih j j.property (j.property.le.trans hi')
        have hp' : (fun j : Iio i ↦ p x ↑j) = (fun j : Iio i ↦ p y ↑j) := funext hp
        -- The common pattern at the hit index determines the pattern on this earlier segment.
        have hsub (t : Finset (Iio i)) :
            pat x i t = pat y i t := by
          let f : Iio i ↪ Iio (hit x) :=
            Subtype.impEmbedding _ _ (fun _ hj ↦ hj.trans_le hi')
          have ht := congrFun hpat (t.map f)
          unfold pat colorPattern at ht ⊢
          simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, f,
            Subtype.impEmbedding] at ht
          exact ht
        change pivots pick c x i = pivots pick c y i
        rw [pivots_eq pick c x i, pivots_eq pick c y i]
        change pick {z | (∀ j : Iio i, z ≠ p x j) ∧
          colorPattern c i (fun j ↦ p x j) z = pat x i} =
          pick {z | (∀ j : Iio i, z ≠ p y j) ∧
            colorPattern c i (fun j ↦ p y j) z = pat y i}
        congr 1
        ext z
        have hne : (∀ j : Iio i, z ≠ p x j) ↔ (∀ j : Iio i, z ≠ p y j) :=
          forall_congr' fun j ↦ by rw [hp j]
        exact hne.and (by rw [funext hsub, hp'])
    have hpow : #(μ.out → C) ≤ (2 : Cardinal.{u}) ^ μ := by
      rw [mk_arrow, mk_out, lift_id, lift_id]
      calc
        #C ^ μ ≤ ((2 : Cardinal.{u}) ^ μ) ^ μ :=
          power_le_power_right (hC.trans (cantor μ).le)
        _ = 2 ^ μ := by rw [← power_mul, mul_eq_self hμ]
    have hJ' : #J ≤ (2 : Cardinal.{u}) ^ μ := hJ.trans_le (succ_le_of_lt (cantor μ))
    have hbound : #(J × (μ.out → C)) ≤ (2 : Cardinal.{u}) ^ μ := by
      rw [mk_prod, lift_id, lift_id]
      exact (mul_le_mul' hJ' hpow).trans_eq (mul_eq_self (hμ.trans (cantor μ).le))
    exact (hX.not_ge ((mk_le_of_injective hinj).trans hbound)).elim
  · push Not at hstop
    obtain ⟨x, hx⟩ := hstop
    have hinj : Injective (p x) := by
      intro i j hij
      rcases lt_trichotomy i j with h | rfl | h
      · exact ((hstep x j (fun k ↦ hx k)).1 ⟨i, h⟩ hij.symm).elim
      · rfl
      · exact ((hstep x i (fun k ↦ hx k)).1 ⟨j, h⟩ hij).elim
    refine ⟨p x, x, hinj, fun i t ht ↦ ?_⟩
    obtain ⟨r, hr⟩ := exists_finset_image (f := (Subtype.val : Iio i → J))
      Subtype.val_injective t (fun j hj ↦ ⟨⟨j, ht j hj⟩, rfl⟩)
    rw [← hr, Finset.image_image]
    exact congrFun (hstep x i (fun j ↦ hx j)).2 r

private theorem le_iterate_two_power (κ : Cardinal.{u}) (m : ℕ) :
    κ ≤ (fun μ : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ μ)^[m] κ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (cantor _).le
private theorem exists_homogeneous_finsets {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (m : ℕ) {X C : Type u} (hX : #X =
      succ ((fun μ : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ μ)^[m] κ))
    (hC : #C = κ) (c : Finset X → C) :
    ∃ (a : C) (H : Set X), #H = succ κ ∧
      ∀ s : Finset X, s.card = m + 1 → (s : Set X) ⊆ H → c s = a := by
  classical
  induction m generalizing X with
  | zero =>
    have hX' : #X = succ κ := hX
    have hbig : #C < #X := by rw [hC, hX']; exact lt_succ _
    obtain ⟨a, ha⟩ := infinite_pigeonhole_card_lt (fun x : X ↦ c {x}) hbig
      (hκ.trans (hX'.symm ▸ le_succ κ))
    refine ⟨a, (fun x : X ↦ c {x}) ⁻¹' {a}, ?_, ?_⟩
    · exact ((mk_set_le _).trans_eq hX').antisymm (succ_le_of_lt (hC ▸ ha))
    · intro s hs hsub
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
      exact hsub (Finset.mem_singleton_self x)
  | succ m ih =>
    let μ := (fun ν : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ ν)^[m] κ
    have hκμ : κ ≤ μ := le_iterate_two_power κ m
    have hX' : #X = succ ((2 : Cardinal.{u}) ^ μ) := by
      simpa only [Function.iterate_succ_apply', μ] using hX
    obtain ⟨p, x, hp, hend⟩ := exists_end_homogeneous (hκ.trans hκμ)
      (hC.trans_le hκμ) (hX'.symm ▸ lt_succ _) c
    obtain ⟨a, H, hH, hmono⟩ := ih (by simp [μ]) fun t ↦ c (insert x (t.image p))
    refine ⟨a, p '' H, (mk_image_eq hp).trans hH, fun s hs hsH ↦ ?_⟩
    obtain ⟨t, ht⟩ := exists_finset_image hp s (hsH.trans (image_subset_range _ _))
    have htcard : t.card = m + 1 + 1 := by
      rw [← ht, Finset.card_image_of_injective t hp] at hs
      exact hs
    have htH : (t : Set (succ μ).ord.ToType) ⊆ H := by
      intro j hj
      have hj' : p j ∈ s := ht ▸ Finset.mem_image_of_mem p hj
      obtain ⟨k, hk, he⟩ := hsH hj'
      exact hp he ▸ hk
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    -- The color is determined by the set obtained by removing the greatest index.
    let i := t.max' htne
    have hi : i ∈ t := Finset.max'_mem t htne
    have hsplit : insert (p i) ((t.erase i).image p) = s := by
      rw [← Finset.image_insert, Finset.insert_erase hi, ht]
    rw [← hsplit, hend i (t.erase i) (fun _ hj ↦ Finset.lt_max'_of_mem_erase_max' t htne hj)]
    exact hmono (t.erase i) (by rw [Finset.card_erase_of_mem hi, htcard]; omega)
      (fun _ hj ↦ htH (Finset.mem_of_mem_erase hj))

end Helpers

/-- **Erdős–Rado theorem.** For every infinite cardinal `κ` and positive natural number `n`,
let `E₀(κ) = κ` and `Eₘ₊₁(κ) = 2 ^ Eₘ(κ)`. Then `Eₙ₋₁(κ)⁺ → (κ⁺)ⁿ_κ`: every
`κ`-colouring of the `n`-element subsets of a set of cardinality `Eₙ₋₁(κ)⁺` has a
homogeneous subset of cardinality `κ⁺`.

Source: J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.7
and Corollary 24.8, http://euclid.colorado.edu/~monkd/full.pdf. -/
public theorem partitionRelation_erdosRado {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {n : ℕ} (hn : 0 < n) :
    MetaMathlibExt.PartitionRelation
      (succ ((fun μ : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ μ)^[n - 1] κ))
      (n : Cardinal.{u}) κ (fun _ ↦ succ κ)
    := by
  classical
  refine ⟨ne_of_gt (aleph0_pos.trans_le hκ), fun _ ↦ ⟨?_, ?_, ?_⟩, fun c ↦ ?_⟩
  · exact_mod_cast Nat.succ_le_of_lt hn
  · exact (natCast_lt_aleph0.trans_le (hκ.trans (le_succ _))).le
  · exact Order.succ_le_succ (le_iterate_two_power κ (n - 1))
  · let X := (succ ((fun μ : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ μ)^[n - 1] κ)).ord.ToType
    let C := κ.ord.ToType
    let : Nonempty C := mk_ne_zero_iff.mp (by simpa [C] using ne_of_gt (aleph0_pos.trans_le hκ))
    let col (s : Finset X) : C :=
      if hs : #(s : Set X) = (n : Cardinal.{u}) then c ⟨s, hs⟩ else Classical.choice inferInstance
    obtain ⟨a, H, hH, hmono⟩ := exists_homogeneous_finsets hκ (n - 1) (by simp [X])
      (by simp [C]) col
    refine ⟨a, H, hH, fun s hs ↦ ?_⟩
    have hf : s.val.Finite := Cardinal.lt_aleph0_iff_set_finite.mp
      (s.property.symm ▸ natCast_lt_aleph0)
    have hcard : hf.toFinset.card = n := by
      have he : (hf.toFinset.card : Cardinal.{u}) = n := by
        calc
          _ = #(↑hf.toFinset : Set X) := (mk_coe_finset (s := hf.toFinset)).symm
          _ = n := by rw [hf.coe_toFinset, s.property]
      exact_mod_cast he
    have hh := hmono hf.toFinset (hcard.trans (Nat.sub_add_cancel hn).symm)
      (by simpa only [hf.coe_toFinset] using hs)
    have he : #(hf.toFinset : Set X) = (n : Cardinal.{u}) := by
      rw [hf.coe_toFinset, s.property]
    have hs' : (⟨↑hf.toFinset, he⟩ : {t : Set X // #t = (n : Cardinal.{u})}) = s :=
      Subtype.ext hf.coe_toFinset
    simpa only [col, dite_eq_left he, hs'] using hh

end MathlibExt.SetTheory.InfinitaryCombinatoricsWanted
