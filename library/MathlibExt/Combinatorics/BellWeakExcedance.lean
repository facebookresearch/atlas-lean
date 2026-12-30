/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Combinatorics.Finpartition.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Bound
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

@[expose] public section

section

namespace MetaMathlibExt

private def wexSet (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ≤ σ i)

private theorem exists_hit (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ t, ⇑(σ ^ t) i ∈ wexSet n σ := by
  by_contra h
  simp only [not_exists] at h
  have desc : ∀ t, (⇑(σ ^ (t + 1)) i).val < (⇑(σ ^ t) i).val := by
    intro t
    have hmem := h t
    simp only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hlt : ⇑σ (⇑(σ ^ t) i) < ⇑(σ ^ t) i := lt_of_not_ge hmem
    have hpow : ⇑(σ ^ (t + 1)) i = ⇑σ (⇑(σ ^ t) i) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    exact hlt
  have bound : ∀ t, (⇑(σ ^ t) i).val + t ≤ i.val := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      have dk := desc k
      omega
  have hlast := bound (i.val + 1)
  omega

private def root (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  ⇑(σ ^ (Nat.find (exists_hit n σ i))) i

private theorem root_mem (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    root n σ i ∈ wexSet n σ :=
  Nat.find_spec (exists_hit n σ i)

private theorem root_eq_self (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i ∈ wexSet n σ) : root n σ i = i := by
  unfold root
  have h0 : (⇑(σ ^ 0) i) ∈ wexSet n σ := by simpa using hi
  have hfind : Nat.find (exists_hit n σ i) = 0 :=
    (Nat.find_eq_zero _).mpr h0
  rw [hfind]
  simp

private theorem root_le (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    root n σ i ≤ i := by
  unfold root
  suffices h : (⇑(σ ^ (Nat.find (exists_hit n σ i))) i).val ≤ i.val by
    exact Fin.mk_le_mk.mpr h
  have key : ∀ t, t ≤ Nat.find (exists_hit n σ i) →
      (⇑(σ ^ t) i).val + t ≤ i.val := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ k ih =>
      intro hle
      have hlt : k < Nat.find (exists_hit n σ i) := by omega
      have hnot : (⇑(σ ^ k) i) ∉ wexSet n σ :=
        Nat.find_min (exists_hit n σ i) hlt
      simp only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hlt2 : ⇑σ (⇑(σ ^ k) i) < ⇑(σ ^ k) i := lt_of_not_ge hnot
      have hpow : ⇑(σ ^ (k + 1)) i = ⇑σ (⇑(σ ^ k) i) := by
        rw [pow_succ']
        rfl
      have ih' := ih (by omega)
      rw [hpow]
      omega
  have := key _ le_rfl
  omega

private theorem root_idem (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    root n σ (root n σ i) = root n σ i :=
  root_eq_self n σ _ (root_mem n σ i)

/-! ## Part A: Finpartitions are counted by Bell numbers -/

private theorem card_finpartition_univ (n : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = Nat.bell n := by
  simpa using Finpartition.card_eq_bell (Finset.univ : Finset (Fin n))

/-! ## Part B: Valid perms biject with Finpartitions -/

private noncomputable def toPart (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (root n σ))

private theorem mem_toPart_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n} :
    b ∈ (toPart n σ).part a ↔ root n σ a = root n σ b := by
  unfold toPart
  classical
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

private theorem root_eq_self_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    root n σ i = i ↔ i ∈ wexSet n σ := by
  constructor
  · intro h
    rw [← h]
    exact root_mem n σ i
  · intro h
    exact root_eq_self n σ i h

private noncomputable def mins {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.image fun a =>
    (P.part a).min' (P.part_nonempty.mpr (Finset.mem_univ a))

private noncomputable def maxs {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.image fun a =>
    (P.part a).max' (P.part_nonempty.mpr (Finset.mem_univ a))

private theorem exists_part_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m : Fin n}
    (p : Finset (Fin n) → Prop) :
    (∃ a ∈ Finset.univ, m ∈ P.part a ∧ p (P.part a)) ↔ p (P.part m) := by
  constructor
  · rintro ⟨a, ha, hm, h⟩
    rwa [P.part_eq_of_mem (P.part_mem.mpr ha) hm]
  · exact fun h => ⟨m, Finset.mem_univ m, P.mem_part (Finset.mem_univ m), h⟩

private theorem mem_mins_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m : Fin n} :
    m ∈ mins P ↔ ∀ x ∈ P.part m, m ≤ x := by
  simp only [mins, Finset.mem_image, Finset.min'_eq_iff]
  exact exists_part_iff (fun s => ∀ x ∈ s, m ≤ x)

private theorem mem_maxs_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m : Fin n} :
    m ∈ maxs P ↔ ∀ x ∈ P.part m, x ≤ m := by
  simp only [maxs, Finset.mem_image, Finset.max'_eq_iff]
  exact exists_part_iff (fun s => ∀ x ∈ s, x ≤ m)

private theorem part_bijOn_representatives {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (pick : ∀ s : Finset (Fin n), s.Nonempty → Fin n) (hpick : ∀ s hs, pick s hs ∈ s) :
    Set.BijOn P.part (Finset.univ.image fun x =>
      pick (P.part x) (P.part_nonempty.mpr (Finset.mem_univ x))) P.parts := by
  have hpart (x : Fin n) :
      P.part (pick (P.part x) (P.part_nonempty.mpr (Finset.mem_univ x))) = P.part x :=
    P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) (hpick _ _)
  refine ⟨fun x _ => P.part_mem.mpr (Finset.mem_univ x), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hpart, hpart] at hab
    congr 1
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := P.part_surjOn hs
    exact ⟨_, Finset.mem_image_of_mem _ hx, hpart x⟩

private theorem card_mins_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (mins P).card = P.parts.card :=
  (part_bijOn_representatives P Finset.min' Finset.min'_mem).finsetCard_eq P.part

private theorem card_maxs_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (maxs P).card = P.parts.card :=
  (part_bijOn_representatives P Finset.max' Finset.max'_mem).finsetCard_eq P.part

private theorem wexSet_eq_mins_toPart (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    wexSet n σ = mins (toPart n σ) := by
  ext m
  rw [mem_mins_iff]
  constructor
  · intro hm x hx
    rw [mem_toPart_iff, root_eq_self n σ m hm] at hx
    exact hx.le.trans (root_le n σ x)
  · intro h
    have hmem : root n σ m ∈ (toPart n σ).part m :=
      mem_toPart_iff.mpr (root_idem n σ m).symm
    exact root_eq_self_iff.mp (le_antisymm (root_le n σ m) (h _ hmem))

private noncomputable def pred {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (u : Fin n)
    (hu : u ∉ mins P) : Fin n :=
  ((P.part u).filter (fun x => x < u)).max'
    (by
      have h := mt mem_mins_iff.mpr hu
      push Not at h
      exact Finset.filter_nonempty_iff.mpr h)

private theorem pred_mem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n}
    (hu : u ∉ mins P) : pred P u hu ∈ P.part u := by
  have hmem : pred P u hu ∈ (P.part u).filter (fun x => x < u) := by
    unfold pred
    exact Finset.max'_mem _ _
  exact Finset.mem_of_mem_filter _ hmem

private theorem pred_lt {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n}
    (hu : u ∉ mins P) : pred P u hu < u := by
  have hmem : pred P u hu ∈ (P.part u).filter (fun x => x < u) := by
    unfold pred
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private theorem le_pred_of_mem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u x : Fin n}
    (hu : u ∉ mins P) (hxB : x ∈ P.part u) (hxu : x < u) :
    x ≤ pred P u hu := by
  have hmem : x ∈ (P.part u).filter (fun y => y < u) :=
    Finset.mem_filter.mpr ⟨hxB, hxu⟩
  unfold pred
  exact Finset.le_max' _ _ hmem

private noncomputable def succ {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (y : Fin n)
    (hy : y ∉ maxs P) : Fin n :=
  ((P.part y).filter (fun x => y < x)).min'
    (by
      have h := mt mem_maxs_iff.mpr hy
      push Not at h
      exact Finset.filter_nonempty_iff.mpr h)

private theorem succ_mem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {y : Fin n}
    (hy : y ∉ maxs P) : succ P y hy ∈ P.part y := by
  have hmem : succ P y hy ∈ (P.part y).filter (fun x => y < x) := by
    unfold succ
    exact Finset.min'_mem _ _
  exact Finset.mem_of_mem_filter _ hmem

private theorem lt_succ {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {y : Fin n}
    (hy : y ∉ maxs P) : y < succ P y hy := by
  have hmem : succ P y hy ∈ (P.part y).filter (fun x => y < x) := by
    unfold succ
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private theorem succ_le_of_mem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {y x : Fin n}
    (hy : y ∉ maxs P) (hxB : x ∈ P.part y) (hyx : y < x) :
    succ P y hy ≤ x := by
  have hmem : x ∈ (P.part y).filter (fun z => y < z) :=
    Finset.mem_filter.mpr ⟨hxB, hyx⟩
  unfold succ
  exact Finset.min'_le _ _ hmem

private theorem succ_not_mem_mins {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {y : Fin n}
    (hy : y ∉ maxs P) : succ P y hy ∉ mins P := by
  intro hmem
  rw [mem_mins_iff, P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ y)) (succ_mem hy)] at hmem
  exact (lt_succ hy).not_ge (hmem y (P.mem_part (Finset.mem_univ y)))

private theorem pred_succ_eq {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {y : Fin n}
    (hy : y ∉ maxs P) :
    pred P (succ P y hy) (succ_not_mem_mins hy) = y := by
  have hpart := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ y)) (succ_mem hy)
  apply le_antisymm
  · have hmem := pred_mem (succ_not_mem_mins hy)
    rw [hpart] at hmem
    exact le_of_not_gt fun h => (pred_lt _).not_ge (succ_le_of_mem hy hmem h)
  · refine le_pred_of_mem _ ?_ (lt_succ hy)
    rw [hpart]
    exact P.mem_part (Finset.mem_univ y)

private theorem pred_injective {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))}
    {u1 u2 : Fin n} {hu1 : u1 ∉ mins P} {hu2 : u2 ∉ mins P}
    (hEq : pred P u1 hu1 = pred P u2 hu2) : u1 = u2 := by
  have hB1mem : P.part u1 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u1)
  have hB2mem : P.part u2 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u2)
  have hpred1_mem : pred P u1 hu1 ∈ P.part u1 := pred_mem hu1
  have hpred2_mem : pred P u2 hu2 ∈ P.part u2 := pred_mem hu2
  have hBeq : P.part u1 = P.part u2 := by
    have hmem1 : pred P u1 hu1 ∈ P.part u1 := hpred1_mem
    have hmem2 : pred P u1 hu1 ∈ P.part u2 := hEq ▸ hpred2_mem
    exact P.eq_of_mem_parts hB1mem hB2mem hmem1 hmem2
  have hu1_mem : u1 ∈ P.part u2 := by
    rw [← hBeq]
    exact P.mem_part (Finset.mem_univ u1)
  have hu2_mem : u2 ∈ P.part u1 := by
    rw [hBeq]
    exact P.mem_part (Finset.mem_univ u2)
  rcases lt_trichotomy u1 u2 with hlt | heq | hgt
  · have hle : u1 ≤ pred P u2 hu2 :=
      le_pred_of_mem hu2 hu1_mem hlt
    have hlt2 : pred P u1 hu1 < u1 := pred_lt hu1
    rw [hEq] at hlt2
    exact absurd (lt_of_lt_of_le hlt2 hle) (lt_irrefl _)
  · exact heq
  · have hle : u2 ≤ pred P u1 hu1 :=
      le_pred_of_mem hu1 hu2_mem hgt
    have hlt2 : pred P u2 hu2 < u2 := pred_lt hu2
    rw [← hEq] at hlt2
    exact absurd (lt_of_lt_of_le hlt2 hle) (lt_irrefl _)

private theorem pred_not_mem_maxs {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n}
    (hu : u ∉ mins P) : pred P u hu ∉ maxs P := by
  intro hmem
  rw [mem_maxs_iff, P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ u)) (pred_mem hu)] at hmem
  exact (pred_lt hu).not_ge (hmem u (P.mem_part (Finset.mem_univ u)))

private noncomputable def minOfBlock {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) : Fin n :=
  (P.part x).min' (P.part_nonempty.mpr (Finset.mem_univ x))

private theorem minOfBlock_eq_iff_part_eq {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {a b : Fin n} :
    minOfBlock P a = minOfBlock P b ↔ P.part a = P.part b := by
  constructor
  · intro h
    have ha : minOfBlock P a ∈ P.part a := Finset.min'_mem _ _
    rw [h] at ha
    exact P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ a))
      (P.part_mem.mpr (Finset.mem_univ b)) ha (Finset.min'_mem _ _)
  · intro h
    unfold minOfBlock
    congr 1

private theorem maxs_le_mins_card {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (t : Fin n) :
    ((maxs P).filter (fun x => x ≤ t)).card ≤
      ((mins P).filter (fun m => m ≤ t)).card := by
  refine Finset.card_le_card_of_injOn (minOfBlock P) ?_ ?_
  · intro x hx
    have hle : minOfBlock P x ≤ x := Finset.min'_le _ _ (P.mem_part (Finset.mem_univ x))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (minOfBlock P) (Finset.mem_univ x),
      hle.trans (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy hxy
    have hinj : Set.InjOn P.part (maxs P) :=
      (part_bijOn_representatives P Finset.max' Finset.max'_mem).injOn
    exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      (minOfBlock_eq_iff_part_eq.mp hxy)

private theorem interlacing {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∀ i : Fin P.parts.card,
      (mins P).orderEmbOfFin (card_mins_eq P) i ≤
        (maxs P).orderEmbOfFin (card_maxs_eq P) i := by
  intro i
  by_contra! hlt
  let eMax := (maxs P).orderEmbOfFin (card_maxs_eq P)
  let eMin := (mins P).orderEmbOfFin (card_mins_eq P)
  -- If eMax i < eMin i, at least i + 1 maxima but at most i minima lie below or at eMax i.
  have hmax : (Finset.Iic i).card ≤ ((maxs P).filter (· ≤ eMax i)).card := by
    refine Finset.card_le_card_of_injOn eMax ?_ eMax.injective.injOn
    intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem _ _ _, eMax.monotone (Finset.mem_Iic.mp hj)⟩
  have hmin : ((mins P).filter (· ≤ eMax i)).card ≤ (Finset.Iio i).card := by
    apply Finset.card_le_card_of_surjOn eMin
    intro m hm
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hm
    have hrange : m ∈ Set.range eMin := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hrange
    exact ⟨j, Finset.mem_Iio.mpr (eMin.lt_iff_lt.mp (hle.trans_lt hlt)), rfl⟩
  have h := hmax.trans ((maxs_le_mins_card P (eMax i)).trans hmin)
  simp at h

private noncomputable def ofPartFun {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Fin n → Fin n :=
  fun u =>
    if h : u ∈ mins P then
      (maxs P).orderEmbOfFin (card_maxs_eq P)
        (((mins P).orderIsoOfFin (card_mins_eq P)).symm ⟨u, h⟩)
    else pred P u h

private theorem ofPartFun_mem_maxs {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m : Fin n}
    (hm : m ∈ mins P) :
    ofPartFun P m ∈ maxs P := by
  unfold ofPartFun
  simp [hm]

private theorem ofPartFun_eq_pred {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n}
    (hu : u ∉ mins P) : ofPartFun P u = pred P u hu := by
  unfold ofPartFun
  simp [hu]

private theorem ofPartFun_eq_ofMem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n}
    (hu : u ∈ mins P) : ofPartFun P u =
      (maxs P).orderEmbOfFin (card_maxs_eq P)
        (((mins P).orderIsoOfFin (card_mins_eq P)).symm ⟨u, hu⟩) := by
  unfold ofPartFun
  simp only [hu, dite_true]

private theorem ofPartFun_injective {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Injective (ofPartFun P) := by
  intro a b hab
  by_cases ha : a ∈ mins P <;> by_cases hb : b ∈ mins P
  · rw [ofPartFun_eq_ofMem ha, ofPartFun_eq_ofMem hb] at hab
    have hIdx := ((maxs P).orderEmbOfFin (card_maxs_eq P)).injective hab
    have hSub := ((mins P).orderIsoOfFin (card_mins_eq P)).symm.injective hIdx
    exact Subtype.ext_iff.mp hSub
  · have haX : ofPartFun P a ∈ maxs P := ofPartFun_mem_maxs ha
    have hbX : ofPartFun P b ∉ maxs P := by
      rw [ofPartFun_eq_pred hb]
      exact pred_not_mem_maxs hb
    rw [hab] at haX
    exact absurd haX hbX
  · have haX : ofPartFun P a ∉ maxs P := by
      rw [ofPartFun_eq_pred ha]
      exact pred_not_mem_maxs ha
    have hbX : ofPartFun P b ∈ maxs P := ofPartFun_mem_maxs hb
    rw [← hab] at hbX
    exact absurd hbX haX
  · rw [ofPartFun_eq_pred ha, ofPartFun_eq_pred hb] at hab
    exact pred_injective hab

private noncomputable def ofPartPerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (ofPartFun P) (ofPartFun_injective P).bijective_of_finite

private theorem ofPartPerm_apply {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n} :
    ofPartPerm P u = ofPartFun P u := rfl

private theorem ofPartPerm_le_ofMem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m : Fin n}
    (hm : m ∈ mins P) : m ≤ ofPartPerm P m := by
  rw [ofPartPerm_apply, ofPartFun_eq_ofMem hm]
  have h := interlacing P (((mins P).orderIsoOfFin (card_mins_eq P)).symm ⟨m, hm⟩)
  rwa [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] at h

private theorem mem_wexSet_ofPartPerm_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n} :
    u ∈ wexSet n (ofPartPerm P) ↔ u ∈ mins P := by
  constructor
  · intro h
    simp only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    by_contra hu
    have hlt : ofPartPerm P u < u := by
      rw [ofPartPerm_apply, ofPartFun_eq_pred hu]
      exact pred_lt hu
    exact absurd h (not_le_of_gt hlt)
  · intro h
    simp only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ofPartPerm_le_ofMem h

private theorem ofPartPerm_valid {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∀ i j : Fin n, i < j → i ≤ ofPartPerm P i → j ≤ ofPartPerm P j →
      ofPartPerm P i < ofPartPerm P j := by
  intro i j hij hi hj
  have hmin (x : Fin n) (hx : x ≤ ofPartPerm P x) : x ∈ mins P :=
    mem_wexSet_ofPartPerm_iff.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  simp only [ofPartPerm_apply, ofPartFun_eq_ofMem (hmin i hi), ofPartFun_eq_ofMem (hmin j hj)]
  apply ((maxs P).orderEmbOfFin (card_maxs_eq P)).strictMono
  apply ((mins P).orderIsoOfFin (card_mins_eq P)).symm.strictMono
  exact hij

private theorem find_pos_of_notMem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {i : Fin n} (hi : i ∉ wexSet n σ) :
    0 < Nat.find (exists_hit n σ i) := by
  by_contra h
  push Not at h
  have h0 : Nat.find (exists_hit n σ i) = 0 := by omega
  have hspec := Nat.find_spec (exists_hit n σ i)
  rw [h0] at hspec
  have hmem : i ∈ wexSet n σ := by simpa using hspec
  exact hi hmem

private theorem pow_apply_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (m : ℕ) : ⇑(σ ^ m) (⇑σ i) = ⇑(σ ^ (m + 1)) i := by
  rw [pow_succ]
  rfl

private theorem root_step {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i ∉ wexSet n σ) : root n σ i = root n σ (⇑σ i) := by
  unfold root
  have hTpos := find_pos_of_notMem hi
  set T := Nat.find (exists_hit n σ i) with hT
  set S := Nat.find (exists_hit n σ (⇑σ i)) with hS
  have hmem : ⇑(σ ^ (T - 1)) (⇑σ i) ∈ wexSet n σ := by
    rw [pow_apply_succ, Nat.sub_add_cancel hTpos]
    exact Nat.find_spec (exists_hit n σ i)
  have hle1 : S ≤ T - 1 := Nat.find_min' _ hmem
  have hle2 : T - 1 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hspec := Nat.find_spec (exists_hit n σ (⇑σ i))
    rw [pow_apply_succ] at hspec
    have hmin := Nat.find_min (exists_hit n σ i) (by omega : S + 1 < T)
    exact hmin hspec
  have hEq : S = T - 1 := le_antisymm hle1 hle2
  have hT : T = S + 1 := by omega
  rw [hT, ← pow_apply_succ]

private theorem minOfBlock_eq_of_mem_mins {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u : Fin n}
    (hu : u ∈ mins P) : minOfBlock P u = u :=
  (Finset.min'_eq_iff _ _ _).mpr ⟨P.mem_part (Finset.mem_univ u), mem_mins_iff.mp hu⟩

private theorem minOfBlock_eq_of_mem_part {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {x y : Fin n}
    (h : y ∈ P.part x) : minOfBlock P y = minOfBlock P x :=
  minOfBlock_eq_iff_part_eq.mpr (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) h)

private theorem root_ofPart_eq_minOfBlock {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (u : Fin n) :
    root n (ofPartPerm P) u = minOfBlock P u := by
  have h : ∀ v : ℕ, ∀ w : Fin n, w.val = v →
      root n (ofPartPerm P) w = minOfBlock P w := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro w hw
      by_cases hwM : w ∈ mins P
      · have hwW : w ∈ wexSet n (ofPartPerm P) :=
          mem_wexSet_ofPartPerm_iff.mpr hwM
        rw [root_eq_self _ _ _ hwW, minOfBlock_eq_of_mem_mins hwM]
      · have hwW : w ∉ wexSet n (ofPartPerm P) := fun h =>
          hwM (mem_wexSet_ofPartPerm_iff.mp h)
        have hEq : ofPartPerm P w = pred P w hwM := by
          rw [ofPartPerm_apply, ofPartFun_eq_pred hwM]
        have hlt : ofPartPerm P w < w := hEq ▸ pred_lt hwM
        have hval : (ofPartPerm P w).val < v := by
          have hltV : (ofPartPerm P w).val < w.val := hlt
          omega
        have hIH := ih (ofPartPerm P w).val hval (ofPartPerm P w) rfl
        have hmem : ofPartPerm P w ∈ P.part w := hEq ▸ pred_mem hwM
        have hminEq := minOfBlock_eq_of_mem_part hmem
        calc root n (ofPartPerm P) w
            = root n (ofPartPerm P) (⇑(ofPartPerm P) w) := root_step hwW
          _ = minOfBlock P w := by rw [hIH]; exact hminEq
  exact h u.val u rfl

private theorem part_eq_toPart_ofPartPerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (a : Fin n) :
    (toPart n (ofPartPerm P)).part a = P.part a := by
  ext b
  rw [mem_toPart_iff, root_ofPart_eq_minOfBlock, root_ofPart_eq_minOfBlock,
    minOfBlock_eq_iff_part_eq]
  exact eq_comm.trans
    (P.mem_part_iff_part_eq_part (Finset.mem_univ b)
      (Finset.mem_univ a)).symm

private theorem toPart_ofPartPerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toPart n (ofPartPerm P) = P := by
  apply Finpartition.ext
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := (toPart n (ofPartPerm P)).nonempty_of_mem_parts ht
    have hEq := part_eq_toPart_ofPartPerm P a
    have hpart : (toPart n (ofPartPerm P)).part a = t :=
      (toPart n (ofPartPerm P)).part_eq_of_mem ht ha
    rw [hEq] at hpart
    rw [← hpart]
    exact P.part_mem.mpr (Finset.mem_univ a)
  · intro ht
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts ht
    have hEq := part_eq_toPart_ofPartPerm P a
    have hpart : P.part a = t := P.part_eq_of_mem ht ha
    have hQ : (toPart n (ofPartPerm P)).part a = t := hEq.trans hpart
    rw [← hQ]
    exact (toPart n (ofPartPerm P)).part_mem.mpr (Finset.mem_univ a)

private theorem pred_eq_of_injective {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (g : Fin n → Fin n)
    (hinj : Function.Injective g)
    (hmem : ∀ u : Fin n, u ∉ mins P → g u ∈ P.part u)
    (hlt : ∀ u : Fin n, u ∉ mins P → g u < u)
    (u : Fin n) (hu : u ∉ mins P) : g u = pred P u hu := by
  have h : ∀ v : ℕ, ∀ w : Fin n, w.val = v → ∀ hw : w ∉ mins P,
      g w = pred P w hw := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro w hw hwM
      have hle : g w ≤ pred P w hwM :=
        le_pred_of_mem hwM (hmem w hwM) (hlt w hwM)
      rcases lt_or_eq_of_le hle with hlt2 | hEq
      · have hgu : g w ∈ P.part w := hmem w hwM
        have hpu : pred P w hwM ∈ P.part (g w) := by
          rw [P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ w)) hgu]
          exact pred_mem hwM
        have hy : g w ∉ maxs P := fun hmax => hlt2.not_ge (mem_maxs_iff.mp hmax _ hpu)
        let vv := succ P (g w) hy
        have hleV : vv ≤ pred P w hwM := succ_le_of_mem hy hpu hlt2
        have hltV : vv < w :=
          lt_of_le_of_lt hleV (pred_lt hwM)
        have hvM : vv ∉ mins P := succ_not_mem_mins hy
        have hval : vv.val < v := by
          have hltW : vv.val < w.val := hltV
          omega
        have hgv : g vv = pred P vv hvM := ih vv.val hval vv rfl hvM
        have hps : pred P vv hvM = g w := pred_succ_eq hy
        have hcon : g vv = g w := hgv.trans hps
        exact absurd (hinj hcon) (ne_of_lt hltV)
      · exact hEq
  exact h u.val u rfl hu

private theorem perm_eq_pred_of_notMem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {u : Fin n} (hu : u ∉ mins (toPart n σ)) :
    ⇑σ u = pred (toPart n σ) u hu := by
  have hW : wexSet n σ = mins (toPart n σ) := wexSet_eq_mins_toPart n σ
  have hinj : Function.Injective ⇑σ := σ.injective
  have hmem : ∀ v : Fin n, v ∉ mins (toPart n σ) →
      ⇑σ v ∈ (toPart n σ).part v := by
    intro v hv
    have hvW : v ∉ wexSet n σ := fun h => hv (hW ▸ h)
    rw [mem_toPart_iff]
    exact root_step hvW
  have hlt : ∀ v : Fin n, v ∉ mins (toPart n σ) → ⇑σ v < v := by
    intro v hv
    have hvW : v ∉ wexSet n σ := fun h => hv (hW ▸ h)
    simp only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
    exact lt_of_not_ge hvW
  exact pred_eq_of_injective (toPart n σ) ⇑σ hinj hmem hlt u hu

private theorem perm_maps_wex_to_maxs {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {r : Fin n} (hr : r ∈ wexSet n σ) :
    ⇑σ r ∈ maxs (toPart n σ) := by
  have hW : wexSet n σ = mins (toPart n σ) := wexSet_eq_mins_toPart n σ
  set P : Finpartition (Finset.univ : Finset (Fin n)) := toPart n σ with hP
  set A : Finset (Fin n) := Finset.univ \ wexSet n σ with hA
  set B : Finset (Fin n) := Finset.univ \ maxs P with hB
  have hmaps : ∀ u ∈ A, ⇑σ u ∈ B := by
    intro u hu
    simp only [hA, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
    have huM : u ∉ mins P := by
      intro hcon
      apply hu
      rw [hW]
      exact hcon
    have hEq : ⇑σ u = pred P u huM := perm_eq_pred_of_notMem huM
    rw [hB, Finset.mem_sdiff]
    constructor
    · exact Finset.mem_univ _
    · rw [hEq]
      exact pred_not_mem_maxs huM
  have hcardW : (wexSet n σ).card = P.parts.card := by
    rw [hW]
    exact card_mins_eq P
  have hcardM : (maxs P).card = P.parts.card := card_maxs_eq P
  have hcardA : A.card = n - P.parts.card := by
    rw [hA, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcardW]
  have hcardB : B.card = n - P.parts.card := by
    rw [hB, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcardM]
  have himg_sub : A.image ⇑σ ⊆ B := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact hmaps u hu
  have himg_card : (A.image ⇑σ).card = B.card := by
    rw [Finset.card_image_of_injective A σ.injective, hcardA, hcardB]
  have himg_eq : A.image ⇑σ = B :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  by_contra hnot
  have hrB : ⇑σ r ∈ B := by
    rw [hB, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, hnot⟩
  rw [← himg_eq, Finset.mem_image] at hrB
  obtain ⟨u, hu, hEq⟩ := hrB
  have hEq2 : u = r := σ.injective hEq
  subst hEq2
  rw [hA, Finset.mem_sdiff] at hu
  exact hu.2 hr

private theorem bwe_perm_mins_to_maxs {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j : Fin n, i < j → i ≤ σ i → j ≤ σ j → σ i < σ j) :
    (fun x : Fin (toPart n σ).parts.card =>
      σ ((mins (toPart n σ)).orderEmbOfFin (card_mins_eq (toPart n σ)) x)) =
      (maxs (toPart n σ)).orderEmbOfFin (card_maxs_eq (toPart n σ)) := by
  apply Finset.orderEmbOfFin_unique (card_maxs_eq (toPart n σ))
  · intro x
    apply perm_maps_wex_to_maxs
    rw [wexSet_eq_mins_toPart]
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro a b hab
    apply hσ
    · exact ((mins (toPart n σ)).orderEmbOfFin
        (card_mins_eq (toPart n σ))).strictMono hab
    · have ha : (mins (toPart n σ)).orderEmbOfFin
          (card_mins_eq (toPart n σ)) a ∈ wexSet n σ := by
        rw [wexSet_eq_mins_toPart]
        exact Finset.orderEmbOfFin_mem _ _ _
      simpa only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and] using ha
    · have hb : (mins (toPart n σ)).orderEmbOfFin
          (card_mins_eq (toPart n σ)) b ∈ wexSet n σ := by
        rw [wexSet_eq_mins_toPart]
        exact Finset.orderEmbOfFin_mem _ _ _
      simpa only [wexSet, Finset.mem_filter, Finset.mem_univ, true_and] using hb

private theorem bwe_ofPartPerm_toPart {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j : Fin n, i < j → i ≤ σ i → j ≤ σ j → σ i < σ j) :
    ofPartPerm (toPart n σ) = σ := by
  apply Equiv.ext
  intro u
  rw [ofPartPerm_apply]
  by_cases hu : u ∈ mins (toPart n σ)
  · rw [ofPartFun_eq_ofMem hu]
    have hEq := congrFun (bwe_perm_mins_to_maxs hσ)
      (((mins (toPart n σ)).orderIsoOfFin (card_mins_eq (toPart n σ))).symm
        ⟨u, hu⟩)
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] at hEq
    exact hEq.symm
  · rw [ofPartFun_eq_pred hu, ← perm_eq_pred_of_notMem hu]

private noncomputable def bwe_validPermEquivFinpartition (n : ℕ) :
    { σ : Equiv.Perm (Fin n) //
      ∀ i j : Fin n, i < j → i ≤ σ i → j ≤ σ j → σ i < σ j } ≃
      Finpartition (Finset.univ : Finset (Fin n)) where
  toFun σ := toPart n σ
  invFun P := ⟨ofPartPerm P, ofPartPerm_valid P⟩
  left_inv σ := by
    apply Subtype.ext
    exact bwe_ofPartPerm_toPart σ.property
  right_inv P := toPart_ofPartPerm P

/--
**Bell numbers count permutations with increasing weak excedance letters.** A position $i$ is a
weak excedance of a permutation $\sigma$ when $i \le \sigma(i)$. For every $n$, the number of
permutations $\sigma$ of $\{0, 1, \dots, n-1\}$ such that $\sigma(i) < \sigma(j)$ whenever
$i < j$ are both weak excedances of $\sigma$ is the Bell number $B_n$.

Proves `Wanted` entry `bell_count_perm_increasing_weakExcedance_letters`.

Source: Fufa Beyene, Jörgen Backelin, Roberto Mantaci, and Samuel A.
Fufa, "Set Partitions and Other Bell Number Enumerated Objects,"
Journal of Integer Sequences 26 (2023), Article 23.1.8, Theorem,
lines 434–436,
https://cs.uwaterloo.ca/journals/JIS/VOL26/Beyene/beyene13.tex
-/
public theorem bell_count_perm_increasing_weakExcedance_letters (n : ℕ) :
    Fintype.card { σ : Equiv.Perm (Fin n) //
      ∀ i j : Fin n, i < j → i ≤ σ i → j ≤ σ j → σ i < σ j } = Nat.bell n := by
  exact (Fintype.card_congr (bwe_validPermEquivFinpartition n)).trans
    (card_finpartition_univ n)

end MetaMathlibExt
end
