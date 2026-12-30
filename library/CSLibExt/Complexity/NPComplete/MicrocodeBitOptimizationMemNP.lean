/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MicrocodeBitOptimizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MICROCODE BIT OPTIMIZATION belongs to NP

This module proves `microcodeBitOptimization_mem_NP`, showing that `microcodeBitOptimizationDec`
belongs to `Cslib.Complexity.NP`.

A sparse certificate is a list of block triples `(A, r, s) : List ℕ × ℕ × ℕ`:

* `A : List ℕ` lists explicit micro-commands placed in the block (pairwise disjoint across blocks,
  all below `a`, and covering every micro-command appearing in a micro-instruction);
* `r : ℕ` gives the count of unmentioned micro-commands in the block;
* `s : ℕ` gives the total block size `|A| + r > 0`.

The verifier `check` tests, on the decoded instance and certificate, instance well-formedness,
disjointness and coverage of the explicit lists, the per-block conflict and size equations,
`∑ s = a`, and `∑ Nat.size s ≤ K`. Membership follows from the framework for typed verifiers
(`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (sum_le_of_decode PolyDecodable polyDecodable_nat polyDecodable_prod
  polyDecodable_list)

/-! ### Field width as binary length -/

private theorem clog_two_succ (s : ℕ) : Nat.clog 2 (s + 1) = s.size :=
  le_antisymm
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_size_self s))
    (Nat.size_le.mpr ((Nat.clog_le_iff_le_pow one_lt_two).mp le_rfl))

private theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size := by
  have h := Cslib.Complexity.PolyTimeKit.size_add_le x y
  rcases x.eq_zero_or_pos with rfl | hx
  · simp
  rcases y.eq_zero_or_pos with rfl | hy
  · simp
  have hxs := Nat.size_pos.mpr hx
  have hys := Nat.size_pos.mpr hy
  omega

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
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_attachFin l.toFinset (by simpa using hlt)]
  congr 1
  ext
  simp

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
    rw [← hsum, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun b hb => (hblk b hb).2)
  have hIcard : I.card = (B.map (fun b => b.2.1)).sum := by
    have hs : I.card + E.card = a := by
      simpa [I] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
    omega
  -- Tag list assigning `B[j].2.1` isolated commands to each block index `j`.
  let tags : List ℕ :=
    (List.finRange B.length).flatMap fun j : Fin B.length => List.replicate B[j.1].2.1 j.1
  have htaglen : tags.length = I.card := by
    rw [hIcard]
    simp only [tags, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]
    exact Fin.sum_univ_fun_getElem B fun b => b.2.1
  have htaglt : ∀ t ∈ tags, t < B.length := by
    intro t ht
    simp only [tags, List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨j, -, -, rfl⟩ := ht
    exact j.isLt
  have htagcount : ∀ j : Fin B.length, tags.count (j : ℕ) = B[j].2.1 := by
    intro j
    simp [tags, List.count_flatMap, Function.comp_def, List.count_replicate, Fin.val_inj,
      ← Fin.sum_univ_def]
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
      rw [hcard2, ← htagcount j]
      exact (List.Vector.count_toList _ ⟨tags, rfl⟩).symm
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
          exact Fin.sum_univ_fun_getElem B fun b => b.2.2.size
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
  let pureSet : Finset (Fin a) := activeBlocks.toFinsetᶜ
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
    calc (∑ b ∈ activeBlocks.toFinset, s_of b) + R_pure
        = ∑ b : Fin a, (Finset.univ.filter fun x : Fin a => f x = b).card :=
          Finset.sum_add_sum_compl _ _
      _ = (Finset.univ : Finset (Fin a)).card :=
          (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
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
      Finset.le_sum_of_subadditive Nat.size Nat.size_zero.le size_add_le pureSet s_of
    have htot :
        (∑ b ∈ activeBlocks.toFinset, (s_of b).size) + ∑ b ∈ pureSet, (s_of b).size ≤ K := by
      rw [Finset.sum_add_sum_compl]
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

private theorem length_certificate_le (i : MicrocodeBitOptimizationInstance) {B : List Block}
    (hBlen : B.length ≤ i.2.1.flatten.length + 1)
    (hflatlen : (B.flatMap Prod.fst).length ≤ i.2.1.flatten.length)
    (hbounds : ∀ b ∈ B, b.2.1 ≤ i.1 ∧ b.2.2 ≤ i.1 ∧ ∀ u ∈ b.1, u < i.1) :
    (bitEncode B).length ≤ 8 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨a, C, K⟩ := i
  dsimp only at hBlen hflatlen hbounds
  have hC : C.flatten.length ≤ (bitEncode C).length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode C)
  have hn : (bitEncode (a, C, K)).length = 2 * (bitEncode a).length + 1 +
      (2 * (bitEncode C).length + 1 + (bitEncode K).length) := by
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
  set n := (bitEncode (a, C, K)).length
  refine (PolyRaw.length_encode_list_le B (2 * (n * (2 * n + 1)) + 3 * n + 2)
    fun b hb => ?_).trans ?_
  · obtain ⟨hr, hs, hA⟩ := hbounds b hb
    have hbn : b.1.length ≤ n := by
      have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Prod.fst) hb)).length_le
      rw [← List.flatMap_def] at this
      omega
    have hAn := (PolyRaw.length_encode_list_le b.1 n fun u hu =>
      (PolyRaw.length_encode_nat_mono (hA u hu).le).trans (by omega)).trans
        (Nat.mul_le_mul_right _ hbn)
    have hr' := PolyRaw.length_encode_nat_mono hr
    have hs' := PolyRaw.length_encode_nat_mono hs
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    omega
  · exact (Nat.mul_le_mul_right _ (by omega : B.length ≤ n + 1)).trans (by nlinarith)

/-! ### Membership in NP -/

@[local fun_prop]
private theorem polySize {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) :
    PolyRaw fun a => (f a).size :=
  (hf.comp .encLen).congr fun _ => BinaryNatEncoding.length_bitEncode _

attribute [local fun_prop] PolyRaw.listSum

private theorem polyCheck :
    PolyRaw fun z : MicrocodeBitOptimizationInstance × List Block => check z.1 z.2 := by
  simp only [check, List.contains_eq_mem, ← List.dedup_eq_self]
  fun_prop

/-- **MICROCODE BIT OPTIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem microcodeBitOptimization_mem_NP :
    microcodeBitOptimizationDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ci : PolyCanonical MicrocodeBitOptimizationInstance :=
    polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn)
  have di : PolyDecodable MicrocodeBitOptimizationInstance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn)
  have cB : PolyCanonical (List Block) :=
    polyCanonical_list (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cn cn))
  have dB : PolyDecodable (List Block) :=
    polyDecodable_list (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw ci di cB dB
    (P := fun i => WellFormed i ∧ MicrocodeBitOptimizationFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) (8 * (Polynomial.X + 1) ^ 3) fun i h => ?_
  · cases hx : bitDecode (α := MicrocodeBitOptimizationInstance) x <;>
      simp [microcodeBitOptimizationDec, hx]
  · obtain ⟨B, hB, hBlen, hflatlen, hbounds⟩ := complete h.1 h.2
    exact ⟨B, hB, by simpa using length_certificate_le i hBlen hflatlen hbounds⟩

end MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization
