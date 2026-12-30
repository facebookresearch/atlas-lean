/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MicrocodeBitOptimizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# MICROCODE BIT OPTIMIZATION belongs to NP

This module proves `microcodeBitOptimization_mem_NP`, showing that `microcodeBitOptimizationDec`
belongs to `Cslib.Complexity.NP`.

A sparse certificate is a list of block triples `(A, r, s) : List ℕ × ℕ × ℕ`:

* `A : List ℕ` lists explicit micro-commands placed in the block (pairwise disjoint across blocks,
  all below `a`, and covering every micro-command appearing in a micro-instruction);
* `r : ℕ` gives the count of unmentioned micro-commands in the block;
* `s : ℕ` gives the total block size `|A| + r > 0`.

The verifier checks decodability, instance well-formedness, disjointness and coverage of the
explicit lists, the per-block conflict and size equations, `∑ s = a`, and `∑ Nat.size s ≤ K` on
the raw bit strings using `FrameLoop`, `StreamScan`, `FrameMap`, `BanksWinner.nodupRaw`,
`ClosureCertificatesRaw.natMemRaw`, and `Partition.reduceToSubsetSum`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open FrameLoop FrameMap StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Field width as binary length -/

private theorem clog_two_succ (s : ℕ) : Nat.clog 2 (s + 1) = s.size :=
  le_antisymm
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_size_self s))
    (Nat.size_le.mpr ((Nat.clog_le_iff_le_pow one_lt_two).mp le_rfl))

private theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  rw [Nat.size_le, pow_add]
  have hx1 : 2 ≤ 2 ^ x.size :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x.size := Nat.pow_le_pow_right (by decide) (Nat.size_pos.mpr hx)
  have hy1 : 2 ≤ 2 ^ y.size :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ y.size := Nat.pow_le_pow_right (by decide) (Nat.size_pos.mpr hy)
  have hxs := Nat.lt_size_self x
  have hys := Nat.lt_size_self y
  nlinarith

private theorem size_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ i ∈ s, g i).size ≤ ∑ i ∈ s, (g i).size := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (size_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### Sparse block certificates -/

private abbrev Block := List ℕ × ℕ × ℕ

private def check (i : MicrocodeBitOptimizationInstance) (B : List Block) : Bool :=
  let flat := B.flatMap Prod.fst
  decide (0 < i.2.2) &&
    i.2.1.all (fun c => decide c.Nodup && c.all (fun u => decide (u < i.1))) &&
    decide flat.Nodup &&
    flat.all (fun u => decide (u < i.1)) &&
    i.2.1.all (fun c => c.all (fun u => flat.contains u)) &&
    B.all (fun b => decide (0 < b.2.2) && decide (b.1.length + b.2.1 = b.2.2)) &&
    decide ((B.map (fun b => b.2.2)).sum = i.1) &&
    i.2.1.all (fun c => B.all (fun b =>
      c.all (fun x => !b.1.contains x ||
        c.all (fun y => !b.1.contains y || decide (x = y))))) &&
    !decide (i.2.2 < (B.map (fun b => b.2.2.size)).sum)

private theorem check_iff (i : MicrocodeBitOptimizationInstance) (B : List Block) :
    check i B = true ↔
      WellFormed i ∧
      (B.flatMap Prod.fst).Nodup ∧
      (∀ u ∈ B.flatMap Prod.fst, u < i.1) ∧
      (∀ c ∈ i.2.1, ∀ u ∈ c, u ∈ B.flatMap Prod.fst) ∧
      (∀ b ∈ B, 0 < b.2.2 ∧ b.1.length + b.2.1 = b.2.2) ∧
      (B.map (fun b => b.2.2)).sum = i.1 ∧
      (∀ c ∈ i.2.1, ∀ b ∈ B, ∀ x ∈ c, x ∈ b.1 → ∀ y ∈ c, y ∈ b.1 → x = y) ∧
      (B.map (fun b => b.2.2.size)).sum ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, not_lt, List.all_eq_true, List.contains_iff_mem, Bool.eq_false_iff, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hK, hC⟩, hnd⟩, hlt⟩, hcov⟩, hblk⟩, hsum⟩, hconf⟩, hcost⟩
    refine ⟨⟨hC, hK⟩, hnd, hlt, hcov, hblk, hsum, ?_, hcost⟩
    intro c hc b hb x hxc hxb y hyc hyb
    rcases hconf c hc b hb x hxc with hnx | hrest
    · exact (hnx hxb).elim
    · rcases hrest y hyc with hny | hxy
      · exact (hny hyb).elim
      · exact hxy
  · rintro ⟨⟨hC, hK⟩, hnd, hlt, hcov, hblk, hsum, hconf, hcost⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hK, hC⟩, hnd⟩, hlt⟩, hcov⟩, hblk⟩, hsum⟩, ?_⟩, hcost⟩
    intro c hc b hb x hxc
    by_cases hxb : x ∈ b.1
    · refine Or.inr fun y hyc => ?_
      by_cases hyb : y ∈ b.1
      · exact Or.inr (hconf c hc b hb x hxc hxb y hyc hyb)
      · exact Or.inl hyb
    · exact Or.inl hxb

/-! ### Soundness -/

private theorem card_filter_mem_list {a : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ u ∈ l, u < a) :
    (Finset.univ.filter fun x : Fin a => (x : ℕ) ∈ l).card = l.length := by
  have himg : (Finset.univ.filter fun x : Fin a => (x : ℕ) ∈ l).image Fin.val = l.toFinset := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx, fun hu => ⟨⟨u, hlt u hu⟩, hu, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, List.toFinset_card_of_nodup hnd]

private theorem count_eq_card_filter_getElem {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (Finset.univ.filter fun k : Fin l.length => l[k] = a).card = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.count_cons]
    have hsplit : (Finset.univ.filter fun k : Fin (b :: l).length => (b :: l)[k] = a).card =
        (if b = a then 1 else 0) +
          (Finset.univ.filter fun k : Fin l.length => l[k] = a).card := by
      rw [Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin (l.length + 1), if (b :: l)[i] = a then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp [Fin.getElem_fin]
      by_cases hba : b = a <;> simp [hba]
    rw [hsplit, ih]
    by_cases h : b = a
    · simp [h]; omega
    · simp [h]

private theorem sound {i : MicrocodeBitOptimizationInstance} {B : List Block}
    (h : check i B = true) : WellFormed i ∧ MicrocodeBitOptimizationFeasible i := by
  classical
  obtain ⟨a, C, K⟩ := i
  obtain ⟨hw, hnd, hlt, hcov, hblk, hsum, hconf, hcost⟩ := (check_iff (a, C, K) B).mp h
  dsimp only at hnd hlt hcov hblk hsum hconf hcost
  refine ⟨hw, ?_⟩
  have hBlen : B.length ≤ a := by
    have h1 : B.length ≤ (B.map (fun b => b.2.2)).sum := by
      have := List.sum_le_sum (l := B) (f := fun _ => 1) (g := fun b => b.2.2)
        (fun b hb => (hblk b hb).1)
      simpa using this
    omega
  obtain ⟨hpart_nd, hpart_pw⟩ := List.nodup_flatMap.mp hnd
  have hpart_uniq : ∀ j₁ j₂ : Fin B.length, ∀ x, x ∈ B[j₁].1 → x ∈ B[j₂].1 → j₁ = j₂ := by
    intro j₁ j₂ x hx₁ hx₂
    have hpw := List.pairwise_iff_getElem.mp hpart_pw
    rcases lt_trichotomy j₁.1 j₂.1 with hlt' | heq | hgt
    · exact absurd hx₂ (hpw j₁.1 j₂.1 j₁.isLt j₂.isLt hlt' hx₁)
    · exact Fin.ext heq
    · exact absurd hx₁ (hpw j₂.1 j₁.1 j₂.isLt j₁.isLt hgt hx₂)
  let E : Finset (Fin a) := Finset.univ.filter fun x => (x : ℕ) ∈ B.flatMap Prod.fst
  let I : Finset (Fin a) := Finset.univ \ E
  have hEcard : E.card = (B.map (fun b => b.1.length)).sum := by
    rw [card_filter_mem_list hnd hlt, List.length_flatMap]
  have hsum_split : (B.map (fun b => b.1.length)).sum + (B.map (fun b => b.2.1)).sum = a := by
    rw [← hsum]
    have aux : ∀ L : List Block, (∀ b ∈ L, b.1.length + b.2.1 = b.2.2) →
        (L.map (fun b => b.1.length)).sum + (L.map (fun b => b.2.1)).sum =
          (L.map (fun b => b.2.2)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons b L ih =>
        have hb := hL b List.mem_cons_self
        have hrest := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons]
        omega
    exact aux B fun b hb => (hblk b hb).2
  have hIcard : I.card = (B.map (fun b => b.2.1)).sum := by
    have hs : I.card + E.card = a := by
      simpa [I] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
    omega
  -- Tag list assigning `B[j].2.1` isolated commands to each block index `j`.
  let tags : List ℕ :=
    (List.finRange B.length).flatMap fun j : Fin B.length => List.replicate B[j.1].2.1 j.1
  have htaglen : tags.length = I.card := by
    rw [hIcard]
    simp only [tags, List.length_flatMap, List.length_replicate]
    have hmap : (List.finRange B.length).map (fun j : Fin B.length => B[j.1].2.1) =
        B.map (fun b => b.2.1) := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        simp
    rw [hmap]
  have htaglt : ∀ t ∈ tags, t < B.length := by
    intro t ht
    simp only [tags, List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨j, -, -, rfl⟩ := ht
    exact j.isLt
  have htagcount : ∀ j : Fin B.length, tags.count (j : ℕ) = B[j].2.1 := by
    intro j
    have hcf : ∀ (L : List (Fin B.length)),
        (L.flatMap fun k : Fin B.length => List.replicate B[k.1].2.1 k.1).count j.1 =
          (L.map fun k : Fin B.length => if k = j then B[k.1].2.1 else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons k L ih =>
        simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
        congr 1
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
          simp [hkj, List.count_replicate, hne]
    rw [hcf (List.finRange B.length)]
    have hsum_fin : ((List.finRange B.length).map fun k : Fin B.length =>
        if k = j then B[k.1].2.1 else 0).sum =
        ∑ k : Fin B.length, if k = j then B[k.1].2.1 else 0 := by
      rw [← List.sum_toFinset _ (List.nodup_finRange B.length), List.toFinset_finRange]
    rw [hsum_fin, Finset.sum_ite_eq' Finset.univ j]
    simp
  let e : ↥I ≃ Fin tags.length := I.equivFin.trans (finCongr htaglen.symm)
  -- Block assignment `g : Fin a → Fin B.length`.
  have hexE : ∀ x : Fin a, x ∈ E → ∃ j : Fin B.length, (x : ℕ) ∈ B[j].1 := by
    intro x hx
    have hmem : (x : ℕ) ∈ B.flatMap Prod.fst := (Finset.mem_filter.mp hx).2
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hmem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    exact ⟨⟨k, hk⟩, hxb⟩
  let g : Fin a → Fin B.length := fun x =>
    if hx : x ∈ E then (hexE x hx).choose
    else ⟨tags[e ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩],
      htaglt _ (List.getElem_mem _)⟩
  have hgE : ∀ x : Fin a, (hx : x ∈ E) → ∀ j : Fin B.length, g x = j ↔ (x : ℕ) ∈ B[j].1 := by
    intro x hx j
    simp only [g, dite_eq_left hx]
    constructor
    · rintro rfl
      exact (hexE x hx).choose_spec
    · intro hxj
      exact hpart_uniq (hexE x hx).choose j (x : ℕ) (hexE x hx).choose_spec hxj
  let f : Fin a → Fin a := fun x => Fin.castLE hBlen (g x)
  have hfiber_lt : ∀ j : Fin B.length,
      (Finset.univ.filter fun x : Fin a => f x = Fin.castLE hBlen j).card = B[j].2.2 := by
    intro j
    have heq : (Finset.univ.filter fun x : Fin a => f x = Fin.castLE hBlen j) =
        (E.filter fun x => g x = j) ∪ (I.filter fun x => g x = j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, I,
        Finset.mem_sdiff, f, Fin.ext_iff, Fin.val_castLE]
      by_cases hx : x ∈ E <;> simp [hx]
    have hdisj : Disjoint (E.filter fun x => g x = j) (I.filter fun x => g x = j) :=
      Finset.disjoint_filter_filter (Finset.disjoint_sdiff)
    rw [heq, Finset.card_union_of_disjoint hdisj]
    have hEpart : (E.filter fun x => g x = j).card = B[j].1.length := by
      have hEf : (E.filter fun x => g x = j) =
          Finset.univ.filter fun x : Fin a => (x : ℕ) ∈ B[j].1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, hgx⟩
          exact (hgE x hx j).mp hgx
        · intro hxj
          have hx : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            List.mem_flatMap.mpr ⟨B[j], List.getElem_mem j.isLt, hxj⟩⟩
          exact ⟨hx, (hgE x hx j).mpr hxj⟩
      rw [hEf]
      have hndj : B[j].1.Nodup := hpart_nd B[j] (List.getElem_mem j.isLt)
      have hltj : ∀ u ∈ B[j].1, u < a := fun u hu =>
        hlt u (List.mem_flatMap.mpr ⟨B[j], List.getElem_mem j.isLt, hu⟩)
      exact card_filter_mem_list hndj hltj
    have hIpart : (I.filter fun x => g x = j).card = B[j].2.1 := by
      have hcard1 : (I.filter fun x => g x = j).card =
          (Finset.univ.filter fun x : ↥I => g x.1 = j).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ h
          exact congrArg Subtype.val h
        · intro ⟨x, hx⟩ hmem
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
      rw [hcard1]
      have hcard2 : (Finset.univ.filter fun x : ↥I => g x.1 = j).card =
          (Finset.univ.filter fun k : Fin tags.length => tags[k] = (j : ℕ)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro ⟨x, hx⟩ hmem
          have hgx : g x = j := (Finset.mem_filter.mp hmem).2
          have hnx : x ∉ E := (Finset.mem_sdiff.mp hx).2
          simp only [g, dite_eq_right hnx, Fin.ext_iff] at hgx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩
        · intro _ _ _ _ h
          exact e.injective h
        · intro k hk
          refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply k⟩
          have hnx : (e.symm k).1 ∉ E := (Finset.mem_sdiff.mp (e.symm k).2).2
          simp only [g, dite_eq_right hnx, Fin.ext_iff]
          have hsub : (⟨(e.symm k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx⟩⟩ : ↥I) =
              e.symm k := Subtype.ext rfl
          simp only [hsub, e.apply_symm_apply]
          exact (Finset.mem_filter.mp hk).2
      rw [hcard2, count_eq_card_filter_getElem, htagcount j]
    rw [hEpart, hIpart]
    exact (hblk B[j] (List.getElem_mem j.isLt)).2
  refine ⟨f, ?_, ?_⟩
  · intro b c hc
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hxb : (x : ℕ) ∈ B.flatMap Prod.fst := hcov c hc (x : ℕ) hx.2
    have hyb : (y : ℕ) ∈ B.flatMap Prod.fst := hcov c hc (y : ℕ) hy.2
    have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
    have hyE : y ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩
    have hblt : (b : ℕ) < B.length := by
      have : (f x : ℕ) = (b : ℕ) := congrArg Fin.val hx.1
      rw [← this]
      exact (g x).isLt
    let j : Fin B.length := ⟨b.1, hblt⟩
    have hxj : (x : ℕ) ∈ B[j].1 :=
      (hgE x hxE j).mp (Fin.ext (by simpa [f] using congrArg Fin.val hx.1))
    have hyj : (y : ℕ) ∈ B[j].1 :=
      (hgE y hyE j).mp (Fin.ext (by simpa [f] using congrArg Fin.val hy.1))
    exact Fin.ext (hconf c hc B[j] (List.getElem_mem j.isLt) (x : ℕ) hx.2 hxj (y : ℕ) hy.2 hyj)
  · have hzero : ∀ b : Fin a, ¬ (b : ℕ) < B.length →
        Nat.clog 2 ((Finset.univ.filter fun x : Fin a => f x = b).card + 1) = 0 := by
      intro b hge
      have hemp : (Finset.univ.filter fun x : Fin a => f x = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hfx
        have : (g x : ℕ) = (b : ℕ) := congrArg Fin.val hfx
        exact hge (this ▸ (g x).isLt)
      simp [hemp]
    calc ∑ b : Fin a, Nat.clog 2 ((Finset.univ.filter fun x => f x = b).card + 1)
        = ∑ b ∈ Finset.univ.filter (fun b : Fin a => (b : ℕ) < B.length),
            Nat.clog 2 ((Finset.univ.filter fun x => f x = b).card + 1) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun b : Fin a => (b : ℕ) < B.length)]
          have h0 : ∑ b ∈ Finset.univ.filter (fun b : Fin a => ¬ (b : ℕ) < B.length),
              Nat.clog 2 ((Finset.univ.filter fun x => f x = b).card + 1) = 0 :=
            Finset.sum_eq_zero fun b hb => hzero b (Finset.mem_filter.mp hb).2
          omega
      _ = ∑ j : Fin B.length,
            Nat.clog 2 ((Finset.univ.filter fun x => f x = Fin.castLE hBlen j).card + 1) := by
          refine (Finset.sum_bij (fun (j : Fin B.length) _ => Fin.castLE hBlen j) ?_ ?_ ?_ ?_).symm
          · intro j _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro j₁ _ j₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b hb
            exact ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _
            rfl
      _ = ∑ j : Fin B.length, B[j].2.2.size := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfiber_lt j, clog_two_succ]
      _ = (B.map (fun b => b.2.2.size)).sum := by
          rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange B.length)]
          congr 1
          apply List.ext_getElem
          · simp
          · intro k _ _
            simp
      _ ≤ K := hcost

/-! ### Completeness -/

private theorem complete {i : MicrocodeBitOptimizationInstance} (hw : WellFormed i)
    (hf : MicrocodeBitOptimizationFeasible i) :
    ∃ B : List Block, check i B = true ∧
      B.length ≤ i.2.1.flatten.length + 1 ∧
      (B.flatMap Prod.fst).length ≤ i.2.1.flatten.length ∧
      ∀ b ∈ B, b.2.1 ≤ i.1 ∧ b.2.2 ≤ i.1 ∧ ∀ u ∈ b.1, u < i.1 := by
  classical
  obtain ⟨a, C, K⟩ := i
  obtain ⟨f, hconf, hcost⟩ := hf
  let U : List ℕ := C.flatten.dedup
  have hUnd : U.Nodup := List.nodup_dedup _
  have hUlt : ∀ u ∈ U, u < a := by
    intro u hu
    obtain ⟨c, hc, huc⟩ := List.mem_flatten.mp (List.mem_dedup.mp hu)
    exact (hw.1 c hc).2 u huc
  have hUlen : U.length ≤ C.flatten.length := (List.dedup_sublist _).length_le
  -- Active block labels: those hit by at least one command in `U`.
  let activeBlocks : List (Fin a) :=
    (U.attach.map fun ⟨u, hu⟩ => f ⟨u, hUlt u hu⟩).dedup
  have hABnd : activeBlocks.Nodup := List.nodup_dedup _
  have hABlen : activeBlocks.length ≤ U.length := by
    calc activeBlocks.length ≤ (U.attach.map fun ⟨u, hu⟩ => f ⟨u, hUlt u hu⟩).length :=
          (List.dedup_sublist _).length_le
      _ = U.length := by simp
  let A_of (b : Fin a) : List ℕ :=
    U.filter fun u => if h : u < a then decide (f ⟨u, h⟩ = b) else false
  let r_of (b : Fin a) : ℕ :=
    (Finset.univ.filter fun x : Fin a => f x = b ∧ (x : ℕ) ∉ U).card
  let s_of (b : Fin a) : ℕ :=
    (Finset.univ.filter fun x : Fin a => f x = b).card
  have hA_mem (b : Fin a) (u : ℕ) :
      u ∈ A_of b ↔ ∃ hu : u < a, u ∈ U ∧ f ⟨u, hu⟩ = b := by
    simp only [A_of, List.mem_filter]
    constructor
    · rintro ⟨hu, hfb⟩
      have hlt := hUlt u hu
      simp only [dite_eq_left hlt, decide_eq_true_eq] at hfb
      exact ⟨hlt, hu, hfb⟩
    · rintro ⟨hlt, hu, hfb⟩
      exact ⟨hu, by simp [dite_eq_left hlt, hfb]⟩
  have hA_card (b : Fin a) :
      (A_of b).length = (Finset.univ.filter fun x : Fin a => f x = b ∧ (x : ℕ) ∈ U).card := by
    have hndA : (A_of b).Nodup := hUnd.filter _
    have hltA : ∀ u ∈ A_of b, u < a := fun u hu => ((hA_mem b u).mp hu).1
    rw [← card_filter_mem_list hndA hltA]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA_mem]
    constructor
    · rintro ⟨_, hxU, hfx⟩
      exact ⟨hfx, hxU⟩
    · rintro ⟨hfx, hxU⟩
      exact ⟨x.isLt, hxU, hfx⟩
  have hAr_eq (b : Fin a) : (A_of b).length + r_of b = s_of b := by
    rw [hA_card b]
    dsimp only [r_of, s_of]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : (x : ℕ) ∈ U <;> simp [h]
    · rw [Finset.disjoint_left]
      intro x h₁ h₂
      exact (Finset.mem_filter.mp h₂).2.2 (Finset.mem_filter.mp h₁).2.2
  have hA_pos : ∀ b ∈ activeBlocks, 0 < s_of b := by
    intro b hb
    simp only [activeBlocks, List.mem_dedup, List.mem_map, List.mem_attach, true_and,
      Subtype.exists] at hb
    obtain ⟨u, hu, rfl⟩ := hb
    exact Finset.card_pos.mpr ⟨⟨u, hUlt u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let pureSet : Finset (Fin a) := Finset.univ.filter fun b => b ∉ activeBlocks
  let R_pure : ℕ := ∑ b ∈ pureSet, s_of b
  let B_act : List Block := activeBlocks.map fun b => (A_of b, r_of b, s_of b)
  let B : List Block := if R_pure = 0 then B_act else B_act ++ [([], R_pure, R_pure)]
  have hB_flat : B.flatMap Prod.fst = activeBlocks.flatMap A_of := by
    dsimp only [B, B_act]
    split <;> simp [List.flatMap_map]
  have hflat_nd : (B.flatMap Prod.fst).Nodup := by
    rw [hB_flat]
    have hdisj : activeBlocks.Pairwise (Function.onFun List.Disjoint A_of) := by
      refine hABnd.imp fun {b₁ b₂} hne u hu₁ hu₂ => ?_
      obtain ⟨h₁, -, hf₁⟩ := (hA_mem b₁ u).mp hu₁
      obtain ⟨h₂, -, hf₂⟩ := (hA_mem b₂ u).mp hu₂
      exact hne (hf₁.symm.trans hf₂)
    exact List.nodup_flatMap.mpr ⟨fun b _ => hUnd.filter _, hdisj⟩
  have hflat_mem : ∀ u, u ∈ B.flatMap Prod.fst ↔ u ∈ U := by
    intro u
    rw [hB_flat, List.mem_flatMap]
    constructor
    · rintro ⟨b, -, hu⟩
      exact ((hA_mem b u).mp hu).2.1
    · intro hu
      let b := f ⟨u, hUlt u hu⟩
      have hb : b ∈ activeBlocks := by
        simp only [activeBlocks, List.mem_dedup, List.mem_map, List.mem_attach, true_and,
          Subtype.exists]
        exact ⟨u, hu, rfl⟩
      exact ⟨b, hb, (hA_mem b u).mpr ⟨hUlt u hu, hu, rfl⟩⟩
  have hflat_len : (B.flatMap Prod.fst).length = U.length := by
    have hp : (B.flatMap Prod.fst).Perm U :=
      (List.perm_ext_iff_of_nodup hflat_nd hUnd).mpr hflat_mem
    exact hp.length_eq
  have hAct_sum : (B_act.map fun blk => blk.2.2).sum =
      ∑ b ∈ activeBlocks.toFinset, s_of b := by
    simp only [B_act, List.map_map, Function.comp_def]
    rw [← List.sum_toFinset _ hABnd]
  have hR_sum : (∑ b ∈ activeBlocks.toFinset, s_of b) + R_pure = a := by
    have hpart : activeBlocks.toFinset ∪ pureSet = Finset.univ := by
      ext b
      by_cases hb : b ∈ activeBlocks <;> simp [pureSet, hb]
    have hdisj : Disjoint activeBlocks.toFinset pureSet := by
      rw [Finset.disjoint_left]
      intro b hb hp
      exact (Finset.mem_filter.mp hp).2 (List.mem_toFinset.mp hb)
    calc (∑ b ∈ activeBlocks.toFinset, s_of b) + R_pure
        = ∑ b ∈ activeBlocks.toFinset ∪ pureSet, s_of b :=
          (Finset.sum_union hdisj).symm
      _ = ∑ b : Fin a, (Finset.univ.filter fun x : Fin a => f x = b).card := by rw [hpart]
      _ = (Finset.univ : Finset (Fin a)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
      _ = a := by simp
  have hB_sum : (B.map fun blk => blk.2.2).sum = a := by
    dsimp only [B]
    split
    · next h0 => rw [hAct_sum]; omega
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, hAct_sum, hR_sum]
  have hB_cost : (B.map fun blk => blk.2.2.size).sum ≤ K := by
    have hAct_cost : (B_act.map fun blk => blk.2.2.size).sum =
        ∑ b ∈ activeBlocks.toFinset, (s_of b).size := by
      simp only [B_act, List.map_map, Function.comp_def]
      rw [← List.sum_toFinset _ hABnd]
    have hPure_cost : R_pure.size ≤ ∑ b ∈ pureSet, (s_of b).size :=
      size_finset_sum_le pureSet s_of
    have hpart : activeBlocks.toFinset ∪ pureSet = Finset.univ := by
      ext b
      by_cases hb : b ∈ activeBlocks <;> simp [pureSet, hb]
    have hdisj : Disjoint activeBlocks.toFinset pureSet := by
      rw [Finset.disjoint_left]
      intro b hb hp
      exact (Finset.mem_filter.mp hp).2 (List.mem_toFinset.mp hb)
    have htot :
        (∑ b ∈ activeBlocks.toFinset, (s_of b).size) + ∑ b ∈ pureSet, (s_of b).size ≤ K := by
      rw [← Finset.sum_union hdisj, hpart]
      simpa only [← clog_two_succ] using hcost
    dsimp only [B]
    split
    · rw [hAct_cost]; omega
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, hAct_cost]
      omega
  have hB_mem : ∀ blk ∈ B, (∃ b ∈ activeBlocks, blk = (A_of b, r_of b, s_of b)) ∨
      (R_pure ≠ 0 ∧ blk = ([], R_pure, R_pure)) := by
    intro blk hblk
    dsimp only [B] at hblk
    split at hblk
    · left
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hblk
      exact ⟨b, hb, rfl⟩
    · next hne =>
      rcases List.mem_append.mp hblk with h1 | h2
      · left
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1
        exact ⟨b, hb, rfl⟩
      · right
        exact ⟨hne, List.mem_singleton.mp h2⟩
  refine ⟨B, (check_iff (a, C, K) B).mpr ⟨hw, hflat_nd, ?_, ?_, ?_, hB_sum, ?_, hB_cost⟩,
    ?_, hflat_len.le.trans hUlen, ?_⟩
  · intro u hu
    exact hUlt u ((hflat_mem u).mp hu)
  · intro c hc u hu
    exact (hflat_mem u).mpr (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨c, hc, hu⟩))
  · intro blk hblk
    rcases hB_mem blk hblk with ⟨b, hb, rfl⟩ | ⟨hne, rfl⟩
    · exact ⟨hA_pos b hb, hAr_eq b⟩
    · exact ⟨Nat.pos_of_ne_zero hne, by simp⟩
  · intro c hc blk hblk x hxc hxb y hyc hyb
    rcases hB_mem blk hblk with ⟨b, -, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨hxlt, -, hfx⟩ := (hA_mem b x).mp hxb
      obtain ⟨hylt, -, hfy⟩ := (hA_mem b y).mp hyb
      have hcard := hconf b c hc
      rw [Finset.card_le_one] at hcard
      have heq := hcard (a := ⟨x, hxlt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx, hxc⟩)
        (b := ⟨y, hylt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy, hyc⟩)
      exact congrArg Fin.val heq
    · simp at hxb
  · dsimp only [B, B_act]
    split
    · simp only [List.length_map]; omega
    · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega
  · intro blk hblk
    rcases hB_mem blk hblk with ⟨b, -, rfl⟩ | ⟨-, rfl⟩
    · have hsle : s_of b ≤ a := by
        simpa [s_of] using Finset.card_le_univ (Finset.univ.filter fun x : Fin a => f x = b)
      have hrle : r_of b ≤ s_of b := by
        have := hAr_eq b; omega
      exact ⟨hrle.trans hsle, hsle, fun u hu => ((hA_mem b u).mp hu).1⟩
    · have hRle : R_pure ≤ a := Nat.le_of_add_left_le hR_sum.le
      exact ⟨hRle, hRle, fun u hu => by simp at hu⟩

/-! ### Certificate length bound -/

private theorem length_certificate_le {x : List Bool} {i : MicrocodeBitOptimizationInstance}
    (hx : bitDecode x = some i) {B : List Block}
    (hBlen : B.length ≤ i.2.1.flatten.length + 1)
    (hflatlen : (B.flatMap Prod.fst).length ≤ i.2.1.flatten.length)
    (hbounds : ∀ b ∈ B, b.2.1 ≤ i.1 ∧ b.2.2 ≤ i.1 ∧ ∀ u ∈ b.1, u < i.1) :
    (bitEncode B).length ≤ 25 * (x.length + 1) ^ 2 := by
  obtain ⟨a, C, K⟩ := i
  obtain ⟨ap, rest, rfl, hap, hrest⟩ := decoded_pair_parts hx
  obtain ⟨Cp, Kp, hrest_eq, hCp, -⟩ := decoded_pair_parts hrest
  dsimp only at hBlen hflatlen hbounds
  have ha_size : a.size ≤ ap.length + 1 := by
    rw [← Option.some.inj hap, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le ap
  have hCflat : C.flatten.length ≤ Cp.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hCp
  have htotal_len :
      (delimit ap ++ rest).length = 2 * ap.length + 1 + (2 * Cp.length + 1 + Kp.length) := by
    rw [hrest_eq]
    simp only [List.length_append, length_delimit]
  have hblock_le : ∀ b ∈ B,
      (delimit (bitEncode b)).length ≤ 4 * (b.1.length * (2 * a.size + 1)) + (6 * a.size + 5) := by
    intro ⟨A, r, s⟩ hb
    obtain ⟨hr, hs, hA⟩ := hbounds (A, r, s) hb
    have hAenc : (bitEncode A).length ≤ A.length * (2 * a.size + 1) :=
      list_nat_encode_length_le A a.size fun u hu => Nat.size_le_size (hA u hu).le
    have hrsize : r.size ≤ a.size := Nat.size_le_size hr
    have hssize : s.size ≤ a.size := Nat.size_le_size hs
    change (delimit (delimit (bitEncode A) ++ (delimit (bitEncode r) ++ bitEncode s))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hBenc : (bitEncode B).length ≤
      4 * ((B.flatMap Prod.fst).length * (2 * a.size + 1)) + B.length * (6 * a.size + 5) := by
    change (((B.map bitEncode).map delimit).flatten).length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    clear hBlen hflatlen hbounds hx hap hrest hrest_eq hCp ha_size hCflat htotal_len
    induction B with
    | nil => simp
    | cons b B ih =>
      have h1 := hblock_le b List.mem_cons_self
      have h2 := ih (fun c hc => hblock_le c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.flatMap_cons,
        List.length_append, List.length_cons, Nat.add_mul] at h1 h2 ⊢
      omega
  set n := (delimit ap ++ rest).length
  have ha_n : a.size ≤ n + 1 := by omega
  have hC_n : C.flatten.length ≤ n := by omega
  have h1 : (B.flatMap Prod.fst).length * (2 * a.size + 1) ≤ n * (2 * n + 3) :=
    Nat.mul_le_mul (hflatlen.trans hC_n) (by omega)
  have h2 : B.length * (6 * a.size + 5) ≤ (n + 1) * (6 * n + 11) :=
    Nat.mul_le_mul (hBlen.trans (by omega)) (by omega)
  nlinarith

/-! ### Finite-state scans and raw checks -/

/-- Step map of `flatFirst`: inside each outer frame, run `cutStep true false` to extract the
first inner frame's payload bits unframed, concatenating them across all outer frames. -/
private def flatFirstStep : Bool × Option Bool → Bool → (Bool × Option Bool) × List Bool
  | (false, q), true => ((true, q), [])
  | (false, _), false => ((false, some false), [])
  | (true, q), b => let r := cutStep true false q b; ((false, r.1), r.2)

/-- Extract and concatenate the first inner frame of every outer frame. -/
private def flatFirst : List Bool → List Bool :=
  scan flatFirstStep (fun _ => []) (false, some false)

private theorem flatFirst_frame (p r : List Bool) :
    flatFirst (delimit p ++ r) = firstFrame p ++ flatFirst r := by
  have aux : ∀ (q : Option Bool) (p : List Bool),
      scan flatFirstStep (fun _ => []) (false, q) (delimit p ++ r) =
        scan (cutStep true false) (fun _ => []) q p ++ flatFirst r := by
    intro q p
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      simp only [delimit, List.cons_append, scan, flatFirstStep, List.nil_append,
        List.append_assoc, ih]
  rw [flatFirst, aux (some false) p, firstFrame_eq]
  rfl

/-- Step map skipping two self-delimiting frames and copying the remaining suffix. -/
private def thirdStep : Fin 5 → Bool → Fin 5 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, _ => (0, [])
  | 2, true => (3, [])
  | 2, false => (4, [])
  | 3, _ => (2, [])
  | 4, b => (4, [b])

private theorem scan_thirdStep (p q r : List Bool) :
    scan thirdStep (fun _ => []) 0 (delimit p ++ (delimit q ++ r)) = r := by
  have h4 : ∀ s, scan thirdStep (fun _ => []) 4 s = s := by
    intro s; induction s with
    | nil => rfl
    | cons b s ih => simp [scan, thirdStep, ih]
  have h2 : ∀ s t, scan thirdStep (fun _ => []) 2 (delimit s ++ t) =
      scan thirdStep (fun _ => []) 4 t := by
    intro s t; induction s with
    | nil => rfl
    | cons b s ih => simpa [delimit, scan, thirdStep] using ih
  have h0 : ∀ s t, scan thirdStep (fun _ => []) 0 (delimit s ++ t) =
      scan thirdStep (fun _ => []) 2 t := by
    intro s t; induction s with
    | nil => rfl
    | cons b s ih => simpa [delimit, scan, thirdStep] using ih
  rw [h0, h2, h4]

/-- Extract the third field of every triple frame as a sequence of delimited frames. -/
private def extractThird : List Bool → List Bool :=
  FrameMap.frameMap thirdStep (fun _ => []) 0

/-- Emit one empty frame `[false]` per binary bit of each normalized natural payload. -/
private def widthMarks : List Bool → List Bool :=
  blocks [] (fun _ => [false]) (fun o => if o = some false then [false] else [])

private theorem widthMarks_eq {s : List Bool} {ns : List ℕ}
    (h : bitDecode (α := List ℕ) s = some ns) :
    widthMarks s =
      ((List.replicate (ns.map Nat.size).sum ([] : List Bool)).map delimit).flatten := by
  have hrep (m : ℕ) : ((List.replicate m ([] : List Bool)).map delimit).flatten =
      List.replicate m false := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, delimit]
  rw [hrep]
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hbs]
  clear h hbs
  induction bs with
  | nil => simp [widthMarks]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    unfold widthMarks at ih ⊢
    rw [blocks_frame, List.nil_append, ih, List.replicate_add]
    congr 1
    have hflat : p.flatMap (fun _ => [false]) = List.replicate p.length false := by
      induction p with
      | nil => rfl
      | cons _ p ihp =>
        simp only [List.flatMap_cons, List.singleton_append, List.length_cons,
          List.replicate_succ, ihp]
    have hsz : (decodeNat p).size = (normalizeNat p).length := by
      rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat]
    rw [hflat, hsz]
    cases hp : p.getLast? with
    | none => simp [normalizeNat, hp]
    | some b =>
      cases b
      · simp [normalizeNat, hp, List.replicate_add]
      · simp [normalizeNat, hp]

/-- Sum of a framed `List ℕ` via `Partition.reduceToSubsetSum`. -/
private def sumRaw (s : List Bool) : List Bool :=
  firstFrame (Partition.reduceToSubsetSum s)

private theorem sumRaw_eq {s : List Bool} {ns : List ℕ}
    (h : bitDecode (α := List ℕ) s = some ns) : sumRaw s = encodeNat ns.sum := by
  simp [sumRaw, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

private def rowWfRaw (ar cr : List Bool) : Bool :=
  BanksWinner.nodupRaw true cr &&
    allF (fun ar u => decide (decodeNat u < decodeNat ar)) ar cr

private def rowCovRaw (flat cr : List Bool) : Bool :=
  allF ClosureCertificatesRaw.natMemRaw flat cr

private def blockSizeRaw (_ blk : List Bool) : Bool :=
  let A := firstFrame blk
  let r := firstFrame (afterFrame blk)
  let s := afterFrame (afterFrame blk)
  !s.isEmpty && decide (decodeNat (sumRaw (marks (delimit [true]) A ++ delimit r)) = decodeNat s)

private def blockConflictRaw (cr blk : List Bool) : Bool :=
  allF (fun ctx x => !ClosureCertificatesRaw.natMemRaw (firstFrame ctx) x ||
    allF (fun ctx2 y => !ClosureCertificatesRaw.natMemRaw (firstFrame ctx2) y ||
      decide (decodeNat (afterFrame ctx2) = decodeNat y))
      (delimit (firstFrame ctx) ++ x) (afterFrame ctx))
    (delimit (firstFrame blk) ++ cr) cr

private def rowConflictRaw (w cr : List Bool) : Bool :=
  allF blockConflictRaw cr w

/-- The raw bitstring verifier on an instance `x` and sparse block certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let ar := firstFrame x
  let Cr := firstFrame (afterFrame x)
  let Kr := afterFrame (afterFrame x)
  let flat := flatFirst w
  let thirds := extractThird w
  (bitDecode (α := MicrocodeBitOptimizationInstance) x).isSome &&
    (bitDecode (α := List Block) w).isSome &&
    !Kr.isEmpty &&
    allF rowWfRaw ar Cr &&
    BanksWinner.nodupRaw true flat &&
    allF (fun ar u => decide (decodeNat u < decodeNat ar)) ar flat &&
    allF rowCovRaw flat Cr &&
    allF blockSizeRaw [] w &&
    decide (decodeNat (sumRaw thirds) = decodeNat ar) &&
    allF rowConflictRaw w Cr &&
    !frameLt Kr (widthMarks thirds)

/-! ### Correctness of the raw verifier on decoded inputs -/

private theorem decode_append_nat {x y : List Bool} {l₁ l₂ : List ℕ}
    (hx : bitDecode x = some l₁) (hy : bitDecode y = some l₂) :
    bitDecode (x ++ y) = some (l₁ ++ l₂) := by
  rw [decode_list_nat] at hx hy ⊢
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [blocks_decode_sound hbs, blocks_decode_sound hcs, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit]
  simp [List.map_append]

private theorem flatFirst_decode {w : List Bool} {B : List Block}
    (hw : bitDecode (α := List Block) w = some B) :
    bitDecode (α := List ℕ) (flatFirst w) = some (B.flatMap Prod.fst) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some B at hw
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hbs]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hw hbs hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, flatFirst_frame]
    exact decode_append_nat (decode_pair_fields hba).1 ih

private theorem extractThird_decode {w : List Bool} {B : List Block}
    (hw : bitDecode (α := List Block) w = some B) :
    bitDecode (α := List ℕ) (extractThird w) = some (B.map fun b => b.2.2) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some B at hw
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hbs, extractThird, FrameMap.frameMap_frames, decode_list_nat]
  rw [show (bs.map fun p => delimit (scan thirdStep (fun _ => []) 0 p)) =
      (bs.map (scan thirdStep (fun _ => []) 0)).map delimit by rw [List.map_map]; rfl,
    undelimitBlocks_flatten_delimit]
  simp only [Option.map_some, Option.some.injEq]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hw hbs hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    obtain ⟨A, rest, rfl, -, hrest⟩ := decoded_pair_parts hba
    obtain ⟨r, s, rfl, -, hs⟩ := decoded_pair_parts hrest
    simp only [List.map_cons, scan_thirdStep, Option.some.inj hs, ih]

private theorem blockSizeRaw_eq {ctx blk : List Bool} {b : Block}
    (hb : bitDecode (α := Block) blk = some b) :
    blockSizeRaw ctx blk = (decide (0 < b.2.2) && decide (b.1.length + b.2.1 = b.2.2)) := by
  obtain ⟨hA, hrest⟩ := decode_pair_fields hb
  obtain ⟨hr, hs⟩ := decode_pair_fields hrest
  have hs_pos : (!(afterFrame (afterFrame blk)).isEmpty) = decide (0 < b.2.2) := by
    rw [← Option.some.inj hs, Bool.eq_iff_iff, decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq,
      decodeNat_eq_zero_iff]
    cases afterFrame (afterFrame blk) <;> simp
  have hdec_marks : bitDecode (α := List ℕ)
      (marks (delimit [true]) (firstFrame blk) ++ delimit (firstFrame (afterFrame blk))) =
      some (List.replicate b.1.length 1 ++ [b.2.1]) := by
    rw [decode_list_nat] at hA ⊢
    obtain ⟨ps, hps, hps_eq⟩ := Option.map_eq_some_iff.mp hA
    rw [blocks_decode_sound hps, marks_frames]
    have hrep : (List.replicate ps.length (delimit [true])).flatten ++
        delimit (firstFrame (afterFrame blk)) =
        ((List.replicate ps.length [true] ++
          [firstFrame (afterFrame blk)]).map delimit).flatten := by
      simp [List.map_append, List.flatten_append, List.map_replicate]
    rw [hrep, undelimitBlocks_flatten_delimit]
    simp only [Option.map_some, Option.some.injEq, List.map_append, List.map_replicate,
      List.map_cons, List.map_nil, Option.some.inj hr, ← hps_eq, List.length_map]
    rfl
  simp only [blockSizeRaw, hs_pos, sumRaw_eq hdec_marks, decode_encodeNat, Option.some.inj hs,
    List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons, List.sum_nil,
    add_zero]

private theorem blockConflictRaw_eq {cr blk : List Bool} {c : List ℕ} {b : Block}
    (hc : bitDecode (α := List ℕ) cr = some c) (hb : bitDecode (α := Block) blk = some b) :
    blockConflictRaw cr blk =
      c.all (fun x => !b.1.contains x ||
        c.all (fun y => !b.1.contains y || decide (x = y))) := by
  have hA := (decode_pair_fields hb).1
  unfold blockConflictRaw
  refine allF_decode hc fun xr x hx => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, ClosureCertificatesRaw.natMemRaw_eq hA,
    Option.some.inj hx]
  congr 1
  refine allF_decode hc fun yr y hy => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, ClosureCertificatesRaw.natMemRaw_eq hA,
    Option.some.inj hx, Option.some.inj hy]

private theorem checkRaw_eq {x w : List Bool} {i : MicrocodeBitOptimizationInstance}
    {B : List Block} (hx : bitDecode x = some i) (hw : bitDecode w = some B) :
    checkRaw x w = check i B := by
  obtain ⟨a, C, K⟩ := i
  obtain ⟨ha, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  have hflat := flatFirst_decode hw
  have hthirds := extractThird_decode hw
  have hKpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [← Option.some.inj hK, Bool.eq_iff_iff, decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq,
      decodeNat_eq_zero_iff]
    cases afterFrame (afterFrame x) <;> simp
  have hwf : allF rowWfRaw (firstFrame x) (firstFrame (afterFrame x)) =
      C.all (fun c => decide c.Nodup && c.all (fun u => decide (u < a))) := by
    refine allF_decode hC fun cr c hc => ?_
    rw [rowWfRaw, BanksWinner.nodupRaw_nat hc]
    congr 1
    exact allF_decode hc fun ur u hu => by rw [Option.some.inj ha, Option.some.inj hu]
  have hcov : allF rowCovRaw (flatFirst w) (firstFrame (afterFrame x)) =
      C.all (fun c => c.all (fun u => (B.flatMap Prod.fst).contains u)) := by
    refine allF_decode hC fun cr c hc => ?_
    exact allF_decode hc fun ur u hu => by
      rw [ClosureCertificatesRaw.natMemRaw_eq hflat, Option.some.inj hu]
  have hlt_flat : allF (fun ar u => decide (decodeNat u < decodeNat ar)) (firstFrame x)
      (flatFirst w) = (B.flatMap Prod.fst).all (fun u => decide (u < a)) :=
    allF_decode hflat fun ur u hu => by rw [Option.some.inj ha, Option.some.inj hu]
  have hsz : allF blockSizeRaw [] w =
      B.all (fun b => decide (0 < b.2.2) && decide (b.1.length + b.2.1 = b.2.2)) :=
    allF_decode hw fun blk b hb => blockSizeRaw_eq hb
  have hconf : allF rowConflictRaw w (firstFrame (afterFrame x)) =
      C.all (fun c => B.all (fun b =>
        c.all (fun x => !b.1.contains x ||
          c.all (fun y => !b.1.contains y || decide (x = y))))) := by
    refine allF_decode hC fun cr c hc => ?_
    exact allF_decode hw fun blk b hb => blockConflictRaw_eq hc hb
  have hwidth : frameLt (afterFrame (afterFrame x)) (widthMarks (extractThird w)) =
      decide (K < (B.map (fun b => b.2.2.size)).sum) := by
    simp only [widthMarks_eq hthirds, frameLt, undelimitBlocks_flatten_delimit, Option.some.inj hK,
      List.length_replicate, List.map_map]
    rfl
  simp only [checkRaw, check, hx, hw, Option.isSome_some, Bool.true_and, hKpos, hwf,
    BanksWinner.nodupRaw_nat hflat, hlt_flat, hcov, hsz, sumRaw_eq hthirds, decode_encodeNat,
    Option.some.inj ha, hconf, hwidth]

/-! ### Polynomial-time verification -/

private theorem polyVerify : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSum : IsPolyTime sumRaw :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp hF
  have hRowWf : IsPolyTime fun s => rowWfRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (BanksWinner.polyNodupRaw true hA)
      (polyAllF (P := fun ar u => decide (decodeNat u < decodeNat ar)) (polyNatLt hA hF) hF hA)
  have hRowCov : IsPolyTime fun s => rowCovRaw (firstFrame s) (afterFrame s) :=
    polyAllF (ClosureCertificatesRaw.polyNatMemRaw hF hA) hF hA
  have hMarks : IsPolyTime (marks (delimit [true])) := polyBlocks _ _ _
  have hBlkSize : IsPolyTime fun s => blockSizeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (((hA.comp hA).comp hA).comp polyIsEmpty))
      (polyNatEq
        ((polyAppend ((hA.comp hF).comp hMarks)
          (((hA.comp hA).comp hF).comp polyDelimit)).comp hSum)
        ((hA.comp hA).comp hA))
  have hMemCtx : IsPolyTime fun s =>
      ClosureCertificatesRaw.natMemRaw (firstFrame (firstFrame s)) (afterFrame s) :=
    ClosureCertificatesRaw.polyNatMemRaw (hF.comp hF) hA
  have hInnerConf : IsPolyTime fun s =>
      !ClosureCertificatesRaw.natMemRaw (firstFrame (firstFrame s)) (afterFrame s) ||
        decide (decodeNat (afterFrame (firstFrame s)) = decodeNat (afterFrame s)) :=
    combine Bool.or (polyNotB hMemCtx) (polyNatEq (hF.comp hA) hA)
  have hOuterConf : IsPolyTime fun s =>
      !ClosureCertificatesRaw.natMemRaw (firstFrame (firstFrame s)) (afterFrame s) ||
        allF (fun ctx2 y => !ClosureCertificatesRaw.natMemRaw (firstFrame ctx2) y ||
          decide (decodeNat (afterFrame ctx2) = decodeNat y))
          (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    combine Bool.or (polyNotB hMemCtx)
      (polyAllF hInnerConf (polyPack (hF.comp hF) hA) (hF.comp hA))
  have hBlkConf : IsPolyTime fun s => blockConflictRaw (firstFrame s) (afterFrame s) :=
    polyAllF hOuterConf (polyPack (hA.comp hF) hF) hF
  have hRowConf : IsPolyTime fun s => rowConflictRaw (firstFrame s) (afterFrame s) :=
    polyAllF hBlkConf hA hF
  have hUn : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := hF.comp hUn
  have hW := hA.comp hUn
  have hAr := hX.comp hF
  have hCr := (hX.comp hA).comp hF
  have hKr := (hX.comp hA).comp hA
  have hFlat := hW.comp (polyScan flatFirstStep (fun _ => []) (false, some false))
  have hThirds := hW.comp (FrameMap.polyFrameMap thirdStep (fun _ => []) 0)
  have hWidth : IsPolyTime widthMarks := polyBlocks _ _ _
  have hInst : PolyDecodable MicrocodeBitOptimizationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hCert : PolyDecodable (List Block) :=
    polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hRaw : IsPolyTime fun s => checkRaw (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and
                  (combine Bool.and
                    (combine Bool.and
                      (combine Bool.and (hInst _ hX) (hCert _ hW))
                      (polyNotB (hKr.comp polyIsEmpty)))
                    (polyAllF hRowWf hAr hCr))
                  (BanksWinner.polyNodupRaw true hFlat))
                (polyAllF (P := fun ar u => decide (decodeNat u < decodeNat ar))
                  (polyNatLt hA hF) hAr hFlat))
              (polyAllF hRowCov hFlat hCr))
            (polyAllF hBlkSize (polyConst []) hW))
          (polyNatEq (hThirds.comp hSum) hAr))
        (polyAllF hRowConf hW hCr))
      (polyNotB (polyFrameLt hKr (hThirds.comp hWidth)))
  refine polyFromRaw hRaw fun ⟨p, t⟩ => ?_
  have hpair : bitEncode (p, t) = delimit (bitEncode p) ++ bitEncode t := rfl
  simp only [hpair, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ### Membership in NP -/

/-- **MICROCODE BIT OPTIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem microcodeBitOptimization_mem_NP :
    microcodeBitOptimizationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 25 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := MicrocodeBitOptimizationInstance) x with
  | none => simp [microcodeBitOptimizationDec, hx, checkRaw]
  | some i =>
    simp only [microcodeBitOptimizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨B, hB, hBlen, hflatlen, hbounds⟩ := complete hw hf
      refine ⟨bitEncode B, ?_, ?_⟩
      · simpa using length_certificate_le hx hBlen hflatlen hbounds
      · exact (checkRaw_eq hx (bitDecode_bitEncode B)).trans hB
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Block) w with
      | none => simp [checkRaw, hw] at hv
      | some B => exact sound ((checkRaw_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization
