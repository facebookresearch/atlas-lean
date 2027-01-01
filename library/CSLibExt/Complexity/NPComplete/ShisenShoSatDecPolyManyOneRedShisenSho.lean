/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.ShisenShoDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.AlonFriedlandKalai
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Finset.Max

/-!
# SAT reduces to GENERALIZED SHISEN-SHO

The master column selects one sign per variable, tests each clause, and releases the
other signs. A separate column for each occurrence keeps tests independent: releasing
a literal makes its token available but does not force the player to use that token.

Wall columns separate the stacks. Until the button at the bottom of the master is
removed, every legal move uses two stack tops. For the converse, a satisfying assignment
gives removal times for the stack tiles. The button then opens a rectangular vault to
the right. Its contents account for the other copies of the wall labels and occurrence
keys, and can be removed in a fixed order.

Source for the NP-hardness result: C. Iwamoto, Y. Wada and K. Morita, *Generalized
Shisen-Sho is NP-Complete*, IEICE Transactions on Information and Systems E95-D(11)
(2012), 2712-2715, doi:10.1587/transinf.E95.D.2712 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShisenSho

open Cslib.Complexity.Karp.EmitClique (map_getD_range)
open MathlibExt.Combinatorics.AlonFriedlandKalai (getD_mem')
open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible)

/-! ### The piles -/

-- Slots are positions, not variable names. Even a very large binary name contributes
-- only one slot per occurrence, and only its first slot carries keys.
private def lit (f : CNF) (k : ℕ) : ℕ × Bool :=
  (f.getD (k / 3) []).getD (k % 3) (0, false)

private def names (f : CNF) := f.flatten.map Prod.fst

private def slot (f : CNF) (k : ℕ) := (names f).idxOf (lit f k).1

private def source (f : CNF) (k : ℕ) := (slot f k, (lit f k).2)

private theorem get_spec {α : Type} {l : List α} {a : α} (h : a ∈ l) (d : α) :
    ∃ j < l.length, l.getD j d = a := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hj]⟩

private def Triples (f : CNF) := ∀ c ∈ f, c.length = 3

private theorem lit_mem {f : CNF} (hf : Triples f) {k : ℕ} (hk : k < 3 * f.length) :
    lit f k ∈ f.getD (k / 3) [] := by
  have hc := hf _ (getD_mem' f [] (k / 3) (by omega))
  exact getD_mem' _ _ _ (by omega)

private theorem name_mem {f : CNF} (hf : Triples f) {k : ℕ} (hk : k < 3 * f.length) :
    (lit f k).1 ∈ names f := by
  exact List.mem_map.mpr ⟨_, List.mem_flatten.mpr
    ⟨_, getD_mem' f [] (k / 3) (by omega), lit_mem hf hk⟩, rfl⟩

private theorem slot_lt {f : CNF} (hf : Triples f) {k : ℕ} (hk : k < 3 * f.length) :
    slot f k < (names f).length := List.idxOf_lt_length_of_mem (name_mem hf hk)

private def Hits (f : CNF) (a : ℕ → Bool) :=
  ∀ j < f.length, ∃ k < 3 * f.length, k / 3 = j ∧ a (slot f k) = (lit f k).2

private theorem feasible_iff_hits (i : MonotoneThreeSatInstance)
    (hi : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ ∃ a, Hits i.2 a := by
  have hf : Triples i.2 := fun c hc => (hi c hc).1
  constructor
  · rintro ⟨xs, _, hs⟩
    refine ⟨fun v => xs.getD ((names i.2).getD v 0) false, fun j hj => ?_⟩
    have hc := getD_mem' i.2 [] j hj
    obtain ⟨l, hl, ht⟩ := hs _ hc
    obtain ⟨b, hb, h⟩ := get_spec hl (0, false)
    rw [hf _ hc] at hb
    let k := 3 * j + b
    have hk : k < 3 * i.2.length := by dsimp [k]; omega
    have hd : k / 3 = j := by dsimp [k]; omega
    have he : lit i.2 k = l := by
      rw [lit, hd, show k % 3 = b by dsimp [k]; omega, h]
    refine ⟨k, hk, hd, ?_⟩
    have hm := name_mem hf hk
    have hn : (names i.2).getD (slot i.2 k) 0 = (lit i.2 k).1 := by
      exact (List.getD_eq_getElem _ _ (slot_lt hf hk)).trans (List.getElem_idxOf
        (List.idxOf_lt_length_of_mem hm))
    dsimp only
    rw [hn, he]
    exact CNFLiteral.satisfies_def.mp ht
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn fun x : Fin i.1 => a ((names i.2).idxOf x.val), by simp, ?_⟩
    intro c hc
    obtain ⟨j, hj, hjc⟩ := get_spec hc []
    obtain ⟨k, hk, hd, ht⟩ := ha j hj
    have hl := lit_mem hf hk
    rw [hd, hjc] at hl
    have hb := (hi c hc).2.1 _ hl
    refine ⟨_, hl, CNFLiteral.satisfies_def.mpr ?_⟩
    simpa [List.getD_eq_getElem?_getD, hb, slot] using ht

private inductive Tile where
  | select (v : ℕ)
  | test (j : ℕ)
  | release (v : ℕ)
  | sign (v : ℕ) (b : Bool)
  | send (k : ℕ)
  | receive (k : ℕ)
  | token (k : ℕ)
  deriving DecidableEq

open Tile

private def symbol : Tile → ℕ
  | .select v | .release v | .sign v _ => 3 * v
  | .test j => 3 * j + 1
  | .token k => 3 * (k / 3) + 1
  | .send k | .receive k => 3 * k + 2

private def master (f : CNF) : List Tile :=
  let vs := List.range (names f).length
  vs.map select ++ (List.range f.length).map test ++ vs.map release

private def branch (f : CNF) (v : ℕ) (b : Bool) : List Tile :=
  sign v b :: ((List.range (3 * f.length)).filter (fun k => source f k == (v, b))).map send

private def piles (f : CNF) : List (List Tile) :=
  [master f] ++ ((List.range (names f).length).flatMap fun v =>
    [branch f v true, branch f v false]) ++
    (List.range (3 * f.length)).map fun k => [receive k, token k]

private def Live (f : CNF) : Tile → Prop
  | .select v | .release v | .sign v _ => v < (names f).length
  | .test j => j < f.length
  | .send k | .receive k | .token k => k < 3 * f.length

private theorem live_iff {f : CNF} (hf : Triples f) (p : Tile) :
    p ∈ (piles f).flatten ↔ Live f p := by
  have key (k : ℕ) (hk : k < 3 * f.length) :
      ∃ v < (names f).length, source f k = (v, true) ∨ source f k = (v, false) := by
    refine ⟨_, slot_lt hf hk, ?_⟩
    simp only [source, Prod.mk.injEq, true_and]
    cases (lit f k).2 <;> simp
  cases p <;> simp only [piles, master, branch, List.flatten_eq_flatMap,
    List.flatMap_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
    List.append_nil, List.cons_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, beq_iff_eq, Live, id_eq,
    reduceCtorEq, select.injEq, sign.injEq, release.injEq, test.injEq, send.injEq, receive.injEq,
    token.injEq, and_false, exists_false, false_or, exists_eq_right, exists_eq_right',
    or_self]
  case sign v b => cases b <;> simp
  case send k =>
    constructor
    · rintro ⟨a, _, h | h⟩ <;> exact h.1
    · intro hk
      obtain ⟨a, ha, he⟩ := key k hk
      exact ⟨a, ha, by simp [hk, he]⟩

-- Until the wall opens, removal times on each stack increase, and each move
-- removes exactly two tiles with the same symbol. The later times are immaterial.
private def Matched (f : CNF) (t : Tile → ℕ) (p : Tile) :=
  ∃ q, Live f q ∧ q ≠ p ∧ symbol q = symbol p ∧ t q = t p ∧
    ∀ r, Live f r → t r = t p → r = p ∨ r = q

private def Ordered (f : CNF) (t : Tile → ℕ) (cut : ℕ) :=
  ∀ l ∈ piles f, l.Pairwise (fun p q => t q < cut → t p < t q)

private theorem select_partner {v : ℕ} {p : Tile} (hn : p ≠ select v)
    (h : symbol p = symbol (select v)) : p = release v ∨ ∃ b, p = sign v b := by
  cases p <;> simp [symbol] at h hn ⊢ <;> omega

private theorem test_partner {j : ℕ} {p : Tile} (hn : p ≠ test j)
    (h : symbol p = symbol (test j)) : ∃ k, p = token k ∧ k / 3 = j := by
  cases p <;> simp [symbol] at h hn ⊢ <;> omega

private theorem receive_partner {k : ℕ} {p : Tile} (hn : p ≠ receive k)
    (h : symbol p = symbol (receive k)) : p = send k := by
  cases p <;> simp [symbol] at h hn ⊢ <;> omega

private theorem hits_of_play {f : CNF} (hf : Triples f) {t : Tile → ℕ} {cut : ℕ}
    (hm : ∀ p ∈ master f, t p < cut) (ho : Ordered f t cut)
    (hp : ∀ p, Live f p → t p < cut → Matched f t p) : ∃ a, Hits f a := by
  have ord := ho (master f) (by simp [piles])
  rw [master, List.pairwise_append, List.pairwise_append] at ord
  have early (v : ℕ) (hv : v < (names f).length) : t (select v) < cut :=
    hm _ (by simp [master, hv])
  have late (v : ℕ) (hv : v < (names f).length) : t (release v) < cut :=
    hm _ (by simp [master, hv])
  have pick (v : ℕ) (hv : v < (names f).length) :
      ∃ b, t (sign v b) = t (select v) ∧
        ∀ r, Live f r → t r = t (select v) → r = select v ∨ r = sign v b := by
    obtain ⟨p, _, hn, he, ht, hu⟩ := hp (select v) hv (early v hv)
    rcases select_partner hn he with rfl | ⟨b, rfl⟩
    · have hlt := ord.2.2 (select v) (by simp [hv]) (release v) (by simp [hv]) (late v hv)
      omega
    · exact ⟨b, ht, hu⟩
  let a := fun v => decide (t (sign v true) = t (select v))
  have chosen (v : ℕ) (hv : v < (names f).length) (b : Bool)
      (hb : t (sign v b) < t (release v)) : a v = b := by
    obtain ⟨c, hc, hu⟩ := pick v hv
    have eq : b = c := by
      by_contra hbc
      obtain ⟨p, _, hn, he, ht, uniq⟩ := hp (sign v b) hv (hb.trans (late v hv))
      have hs : t (sign v b) ≠ t (select v) := by
        intro h
        simpa [hbc] using hu (sign v b) hv h
      have hne : p ≠ select v := by rintro rfl; exact hs ht.symm
      rcases select_partner (v := v) hne he with rfl | ⟨d, rfl⟩
      · omega
      · have hdb : d ≠ b := by simpa using hn
        have hdc : d = c := by revert hdb hbc; cases b <;> cases c <;> cases d <;> simp
        exact hs (ht.symm.trans (hdc ▸ hc))
    subst b
    cases c
    · have h : t (sign v true) ≠ t (select v) := by
        intro he
        simpa using hu (sign v true) hv he
      simp [a, h]
    · simp [a, hc]
  refine ⟨a, fun j hj => ?_⟩
  have ht := hm (test j) (by simp [master, hj])
  obtain ⟨p, hl, hn, he, htime, _⟩ := hp (test j) hj ht
  obtain ⟨k, rfl, hkj⟩ := test_partner hn he
  change k < 3 * f.length at hl
  have hrec := ho [receive k, token k] (by simp [piles, hl])
  have hr := (List.pairwise_cons.mp hrec).1 (token k) (by simp) (htime.trans_lt ht)
  obtain ⟨q, _, hn', he', hs, _⟩ := hp (receive k) hl (hr.trans (htime.trans_lt ht))
  have hq := receive_partner hn' he'
  subst q
  have hv := slot_lt hf hl
  have hb := ho (branch f (slot f k) (lit f k).2) (by
    simp only [piles, List.mem_append, List.mem_flatMap, List.mem_range]
    exact .inl (.inr ⟨_, hv, by cases (lit f k).2 <;> simp⟩))
  rw [branch, List.pairwise_cons] at hb
  have hslt := hb.1 (send k) (by simp [source, hl]) (by omega)
  have htest := ord.2.2 (test j) (by simp [hj]) (release (slot f k)) (by simp [hv]) (late _ hv)
  exact ⟨k, hl, hkj, chosen _ hv _ (by omega)⟩

/-! ### A play from an assignment -/

-- In order: choose the signs, send their keys, test the clauses, release the other
-- signs, send the remaining keys, then pair the two tokens left for each clause.
private def stamp (f : CNF) (a : ℕ → Bool) (w : ℕ → ℕ) : Tile → ℕ
  | .select v => v
  | .sign v b => if a v = b then v else (names f).length + 4 * f.length + v
  | .release v => (names f).length + 4 * f.length + v
  | .send k | .receive k =>
    if a (slot f k) = (lit f k).2 then (names f).length + k
    else 2 * (names f).length + 4 * f.length + k
  | .test j => (names f).length + 3 * f.length + j
  | .token k => if w (k / 3) = k then (names f).length + 3 * f.length + k / 3
    else 2 * (names f).length + 7 * f.length + k / 3

private structure Choice (f : CNF) (a : ℕ → Bool) (w : ℕ → ℕ) : Prop where
  clause : ∀ j < f.length, w j / 3 = j
  holds : ∀ j < f.length, a (slot f (w j)) = (lit f (w j)).2

private theorem stamp_ordered {f : CNF} {a : ℕ → Bool} {w : ℕ → ℕ}
    (hw : Choice f a w) : ∀ l ∈ piles f, l.Pairwise (fun p q => stamp f a w p < stamp f a w q) := by
  have hb (v : ℕ) (hv : v < (names f).length) (b : Bool) :
      (branch f v b).Pairwise (fun p q => stamp f a w p < stamp f a w q) := by
    rw [branch, List.pairwise_cons, List.pairwise_map]
    constructor
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      simp only [List.mem_filter, beq_iff_eq, source, Prod.mk.injEq] at hk
      simp only [stamp, hk.2.1, hk.2.2]
      split <;> omega
    · refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
      intro i j hi hj hij
      simp only [List.mem_filter, beq_iff_eq, source, Prod.mk.injEq] at hi hj
      simp only [stamp, hi.2.1, hi.2.2, hj.2.1, hj.2.2]
      split <;> omega
  intro l hl
  simp only [piles, List.mem_append, List.not_mem_nil, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_map, or_false] at hl
  rcases hl with (rfl | ⟨v, hv, rfl | rfl⟩) | ⟨k, hk, rfl⟩
  · simp only [master, List.pairwise_append, List.pairwise_map, List.mem_append, List.mem_map,
      List.mem_range, forall_exists_index, and_imp, or_imp, forall_and]
    refine ⟨⟨List.pairwise_lt_range, List.pairwise_lt_range.imp ?_, ?_⟩,
      List.pairwise_lt_range.imp ?_, ?_, ?_⟩ <;>
      intros <;> subst_vars <;> simp only [stamp] <;> omega
  · exact hb _ hv _
  · exact hb _ hv _
  · have hc : w (k / 3) = k → a (slot f k) = (lit f k).2 := by
      intro h
      simpa only [h] using hw.holds (k / 3) (by omega)
    simp [stamp]
    split_ifs <;> try omega
    exact False.elim (by apply ‹a (slot f k) ≠ _›; exact hc (by assumption))

private theorem matched_pair {f : CNF} {t : Tile → ℕ} {p q : Tile}
    (hp : Live f p) (hq : Live f q) (hn : p ≠ q) (he : symbol p = symbol q)
    (ht : t p = t q) (hu : ∀ r, Live f r → t r = t p → r = p ∨ r = q) :
    Matched f t p ∧ Matched f t q :=
  ⟨⟨q, hq, hn.symm, he.symm, ht.symm, hu⟩,
    ⟨p, hp, hn, he, ht, fun r hr h => (hu r hr (h.trans ht.symm)).symm⟩⟩

private theorem stamp_matched {f : CNF} {a : ℕ → Bool} {w : ℕ → ℕ}
    (hw : Choice f a w) : ∀ p, Live f p → Matched f (stamp f a w) p := by
  have hsel (v : ℕ) (hv : v < (names f).length) :
      Matched f (stamp f a w) (select v) ∧ Matched f (stamp f a w) (sign v (a v)) := by
    refine matched_pair hv hv (by simp) rfl (by simp [stamp]) ?_
    intro r hr ht
    cases r <;> simp only [Live, stamp, reduceCtorEq, or_self,
      select.injEq, sign.injEq, false_or, or_false] at hr ht ⊢ <;>
      try (first | omega | split_ifs at ht <;> omega)
    case sign u b =>
      split at ht
      · subst u; exact ⟨rfl, Eq.symm (by assumption)⟩
      · omega
  have hrel (v : ℕ) (hv : v < (names f).length) :
      Matched f (stamp f a w) (release v) ∧ Matched f (stamp f a w) (sign v (!a v)) := by
    refine matched_pair hv hv (by simp) rfl (by simp [stamp]) ?_
    intro r hr ht
    cases r <;> simp only [Live, stamp, reduceCtorEq, or_self,
      release.injEq, sign.injEq, false_or, or_false] at hr ht ⊢ <;>
      try (first | omega | split_ifs at ht <;> omega)
    case sign u b =>
      split at ht
      · omega
      · have : u = v := by omega
        subst u
        rename_i h
        exact ⟨rfl, by revert h; cases b <;> cases a v <;> simp⟩
  have hkey (k : ℕ) (hk : k < 3 * f.length) :
      Matched f (stamp f a w) (send k) ∧ Matched f (stamp f a w) (receive k) := by
    refine matched_pair hk hk (by simp) rfl rfl ?_
    intro r hr ht
    cases r <;> simp [Live, stamp] at hr ht ⊢ <;> split_ifs at ht <;> omega
  have htest (j : ℕ) (hj : j < f.length) :
      Matched f (stamp f a w) (test j) ∧ Matched f (stamp f a w) (token (w j)) := by
    have hc := hw.clause j hj
    refine matched_pair hj (show w j < 3 * f.length by omega) (by simp)
      (by simp [symbol, hc]) (by simp [stamp, hc]) ?_
    intro r hr ht
    cases r <;> simp only [Live, stamp, reduceCtorEq, or_self,
      test.injEq, token.injEq, false_or, or_false] at hr ht ⊢ <;>
      try (first | omega | split_ifs at ht <;> omega)
    case token k =>
      split at ht
      · have : k / 3 = j := by omega
        simp_all
      · omega
  intro p hp
  cases p with
  | select v => exact (hsel v hp).1
  | release v => exact (hrel v hp).1
  | sign v b =>
    rcases show b = a v ∨ b = !a v by cases b <;> cases a v <;> simp with h | h
    · rw [h]; exact (hsel v hp).2
    · rw [h]; exact (hrel v hp).2
  | test j => exact (htest j hp).1
  | send k => exact (hkey k hp).1
  | receive k => exact (hkey k hp).2
  | token k =>
    change k < 3 * f.length at hp
    have hj : k / 3 < f.length := by omega
    by_cases h : w (k / 3) = k
    · simpa only [h] using (htest _ hj).2
    have hwk := hw.clause _ hj
    let u := 9 * (k / 3) + 3 - k - w (k / 3)
    have hu : u / 3 = k / 3 ∧ k ≠ u ∧ w (k / 3) ≠ u := by dsimp [u]; omega
    suffices Matched f (stamp f a w) (token k) ∧ Matched f (stamp f a w) (token u) from this.1
    refine matched_pair hp (show u < 3 * f.length by omega) (by simp [hu.2.1])
      (by simp [symbol, hu.1]) (by simp [stamp, hu.1, h, hu.2.2]) ?_
    intro r hr ht
    cases r <;> simp only [Live, stamp, h, ↓reduceIte, reduceCtorEq, or_self,
      token.injEq] at hr ht ⊢ <;>
      try (first | omega | split_ifs at ht <;> omega)
    case token l =>
      split at ht
      · omega
      · rename_i hne
        have he : l / 3 = k / 3 := by omega
        rw [he] at hne
        omega

private theorem play_iff (i : MonotoneThreeSatInstance) (hi : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ ∃ t : Tile → ℕ,
      (∀ l ∈ piles i.2, l.Pairwise (fun p q => t p < t q)) ∧
      ∀ p, Live i.2 p → Matched i.2 t p := by
  rw [feasible_iff_hits i hi]
  constructor
  · rintro ⟨a, ha⟩
    have exists_w (j : ℕ) : ∃ k, j < i.2.length →
        k / 3 = j ∧ a (slot i.2 k) = (lit i.2 k).2 := by
      by_cases hj : j < i.2.length
      · obtain ⟨k, _, h⟩ := ha j hj
        exact ⟨k, fun _ => h⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose w hw using exists_w
    have h : Choice i.2 a w := ⟨fun j hj => (hw j hj).1, fun j hj => (hw j hj).2⟩
    exact ⟨stamp i.2 a w, stamp_ordered h, stamp_matched h⟩
  · rintro ⟨t, ho, hp⟩
    refine hits_of_play (f := i.2) (t := t) (cut := ((master i.2).map t).sum + 1)
      (fun c hc => (hi c hc).1) ?_ (fun l hl => (ho l hl).imp
        (S := fun p q => t q < ((master i.2).map t).sum + 1 → t p < t q) fun h _ => h)
      (fun p hl _ => hp p hl)
    exact fun p hm => Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) (t p)
      (List.mem_map_of_mem hm))

/-! ### Exposure and removal -/

private abbrev Point := ℤ × ℤ

private def Adj (p q : Point) :=
  (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)) ∨
  (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1))

private theorem firstStep {p q : Point} (h : p.1 = q.1 ∨ p.2 = q.2) (hn : p ≠ q) :
    ∃ z, Adj p z ∧ OnSegment p q z := by
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! hh
    exact hn (Prod.ext hh.1 hh.2)
  rcases h with hr | hc
  · exact ⟨(p.1, if p.2 < q.2 then p.2 + 1 else p.2 - 1),
      .inl ⟨rfl, by dsimp; split <;> simp⟩, .inl ⟨hr, rfl, by dsimp; split <;> omega,
        by dsimp; split <;> omega⟩⟩
  · exact ⟨(if p.1 < q.1 then p.1 + 1 else p.1 - 1, p.2),
      .inr ⟨rfl, by dsimp; split <;> simp⟩, .inr ⟨hc, rfl, by dsimp; split <;> omega,
        by dsimp; split <;> omega⟩⟩

private theorem firstStep_exposed {o : Point → Prop} {a b : Point}
    (hn : a ≠ b) (h : Connectable o a b) : ∃ z, Adj a z ∧ (z = b ∨ ¬o z) := by
  obtain ⟨x, y, hx, hy, hz, he⟩ := h
  suffices ∃ z, Adj a z ∧ (OnSegment a x z ∨ OnSegment x y z ∨ OnSegment y b z) by
    obtain ⟨z, ha, hs⟩ := this
    refine ⟨z, ha, or_iff_not_imp_left.mpr (he z hs ?_)⟩
    rintro rfl
    unfold Adj at ha
    omega
  by_cases hax : a = x
  · subst x
    by_cases hay : a = y
    · subst y
      obtain ⟨z, ha, hs⟩ := firstStep hz hn
      exact ⟨z, ha, .inr (.inr hs)⟩
    · obtain ⟨z, ha, hs⟩ := firstStep hy hay
      exact ⟨z, ha, .inr (.inl hs)⟩
  · obtain ⟨z, ha, hs⟩ := firstStep hx hax
    exact ⟨z, ha, .inl hs⟩

private theorem connect_rev {o : Point → Prop} {a b : Point} (h : Connectable o a b) :
    Connectable o b a := by
  obtain ⟨x, y, hx, hy, hz, he⟩ := h
  have rev {p q z : Point} (h : OnSegment p q z) : OnSegment q p z := by
    unfold OnSegment at *
    omega
  refine ⟨y, x, hz.imp Eq.symm Eq.symm, hy.imp Eq.symm Eq.symm, hx.imp Eq.symm Eq.symm,
    fun z hs hb ha => he z ?_ ha hb⟩
  rcases hs with hs | hs | hs
  · exact .inr (.inr (rev hs))
  · exact .inr (.inl (rev hs))
  · exact .inl (rev hs)

private def Top (o : Point → Prop) (p : Point) :=
  ∀ q, o q → q.2 = p.2 → p.1 ≤ q.1

private theorem tops_connectable_outside {o : Point → Prop} {a b : Point}
    (h : ∀ z, o z → 0 ≤ z.1) (ha : Top o a) (hb : Top o b) : Connectable o a b := by
  refine ⟨(-1, a.2), (-1, b.2), .inr rfl, .inl rfl, .inr rfl, ?_⟩
  intro q hs hqa hqb ho
  have hq := h q ho
  specialize ha q ho
  specialize hb q ho
  rw [Ne, Prod.ext_iff] at hqa hqb
  simp only [OnSegment] at hs
  omega

private abbrev Moves := List (Point × Point)

private def ends (s : Point × Point) := [s.1, s.2]

private def Runs (i : ShisenShoInstance) (l : List Point) (ms : Moves) :=
  (ms.flatMap ends).Perm l ∧ ∀ j (hj : j < ms.length),
    label i ms[j].1 = label i ms[j].2 ∧
    Connectable (fun p => p ∈ l ∧ p ∉ (ms.take j).flatMap ends) ms[j].1 ms[j].2

-- The clock need not use consecutive times, so the construction can reserve a
-- whole interval for a phase independently of how many moves it makes there.
private def Clock (i : ShisenShoInstance) (l : List Point) (t : Point → ℕ) :=
  ∀ p ∈ l, ∃ q ∈ l, q ≠ p ∧ label i q = label i p ∧ t q = t p ∧
    (∀ r ∈ l, t r = t p → r = p ∨ r = q) ∧
    Connectable (fun r => r ∈ l ∧ t p ≤ t r) p q

private theorem cells_nodup (i : ShisenShoInstance) : (cells i).Nodup := by
  have cast (l : List ℕ) : (l.flatMap fun n : ℕ => [(n : ℤ)]) = l.map Nat.cast := by
    induction l <;> simp_all
  simp only [cells, List.bind_eq_flatMap, List.pure_def, cast, List.flatMap_map, List.map_map,
    Function.comp_def]
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => List.nodup_range.map (by intro u v h; simpa using h), ?_⟩
  apply List.nodup_range.imp
  intro u v h p hp hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, _, he⟩ := List.mem_map.mp hq
  exact h (by simpa using (congrArg Prod.fst he).symm)

private theorem runs_cons {i : ShisenShoInstance} {l : List Point} {ms : Moves} {a b : Point}
    (hd : (a :: b :: l).Nodup) :
    Runs i (a :: b :: l) ((a, b) :: ms) ↔
      label i a = label i b ∧ Connectable (fun p => p ∈ a :: b :: l) a b ∧ Runs i l ms := by
  have eq (k : ℕ) : (fun p => p ∈ a :: b :: l ∧
      p ∉ (((a, b) :: ms).take (k + 1)).flatMap ends) =
      (fun p => p ∈ l ∧ p ∉ (ms.take k).flatMap ends) := by
    funext p
    apply propext
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    simp only [List.take_succ_cons, List.flatMap_cons, ends, List.cons_append, List.nil_append,
      List.mem_cons, not_or]
    grind
  constructor
  · rintro ⟨h, hs⟩
    have h0 := hs 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.flatMap_nil, List.not_mem_nil,
      not_false_eq_true, and_true] at h0
    refine ⟨h0.1, h0.2, h.cons_inv.cons_inv, fun k hk => ?_⟩
    have hk' := hs (k + 1) (by simpa)
    rw [eq] at hk'
    exact hk'
  · rintro ⟨he, hc, hp, hs⟩
    refine ⟨.cons _ (.cons _ hp), fun j hj => ?_⟩
    cases j with
    | zero => simpa using And.intro he hc
    | succ k =>
      rw [eq]
      exact hs k (by simpa using hj)

private theorem clock_of_runs {i : ShisenShoInstance} {l : List Point} {ms : Moves}
    (hd : l.Nodup) (h : Runs i l ms) : ∃ t, Clock i l t := by
  induction ms generalizing l with
  | nil =>
    have hem : l = [] := List.Perm.eq_nil h.1.symm
    exact ⟨fun _ => 0, by simp [Clock, hem]⟩
  | cons s ms ih =>
    obtain ⟨a, b⟩ := s
    have perm := h.1
    have nd := perm.nodup_iff.mpr hd
    have h' : Runs i (a :: b :: ms.flatMap ends) ((a, b) :: ms) := by
      refine ⟨.refl _, fun j hj => ?_⟩
      have hn : (a :: b :: ms.flatMap ends).Perm l := perm
      simpa only [hn.mem_iff] using h.2 j hj
    obtain ⟨he, hc, hr⟩ := (runs_cons nd).mp h'
    obtain ⟨t, ht⟩ := ih nd.of_cons.of_cons hr
    let u := fun p => if p = a ∨ p = b then 0 else t p + 1
    have mem (p : Point) : p ∈ l ↔ p = a ∨ p = b ∨ p ∈ ms.flatMap ends := by
      simp [← perm.mem_iff, ends]
    have hne : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h, ends])
    have tail (p : Point) (hp : p ∈ ms.flatMap ends) : u p = t p + 1 := by
      have hpa : p ≠ a := by rintro rfl; exact (List.nodup_cons.mp nd).1 (.tail _ hp)
      have hpb : p ≠ b := by rintro rfl; exact (List.nodup_cons.mp nd.of_cons).1 hp
      simp [u, hpa, hpb]
    have occ : (fun p => p ∈ l ∧ 0 ≤ u p) = (fun p => p ∈ a :: b :: ms.flatMap ends) := by
      funext p; simp [mem]
    refine ⟨u, fun p hp => ?_⟩
    rcases (mem p).mp hp with rfl | rfl | hp
    · refine ⟨b, (mem _).mpr (by simp), hne.symm, he.symm, by simp [u], ?_, ?_⟩
      · intro r _ hr; rw [or_iff_not_imp_left]; simpa [u] using hr
      · rw [show u p = 0 by simp [u], occ]; exact hc
    · refine ⟨a, (mem _).mpr (by simp), hne, he, by simp [u], ?_, ?_⟩
      · intro r _ hr; rw [or_comm, or_iff_not_imp_left]; simpa [u] using hr
      · rw [show u p = 0 by simp [u], occ]; exact connect_rev hc
    · obtain ⟨q, hq, hn, heq, hte, hu, hconn⟩ := ht p hp
      have occ' : (fun r => r ∈ l ∧ u p ≤ u r) =
          (fun r => r ∈ ms.flatMap ends ∧ t p ≤ t r) := by
        funext r
        rw [tail p hp]
        apply propext
        constructor
        · rintro ⟨hr, hle⟩
          rcases (mem _).mp hr with rfl | rfl | hm
          · simp [u] at hle
          · simp [u] at hle
          · rw [tail _ hm] at hle; exact ⟨hm, by omega⟩
        · rintro ⟨hr, hle⟩
          exact ⟨(mem _).mpr (.inr (.inr hr)), by rw [tail _ hr]; omega⟩
      refine ⟨q, (mem _).mpr (.inr (.inr hq)), hn, heq,
        by rw [tail _ hq, tail _ hp, hte], ?_, by rw [occ']; exact hconn⟩
      intro r hr hrt
      rw [tail p hp] at hrt
      rcases (mem _).mp hr with rfl | rfl | hr
      · simp [u] at hrt
      · simp [u] at hrt
      · rw [tail _ hr] at hrt; exact hu _ hr (by omega)

private theorem runs_of_clock {i : ShisenShoInstance} {l : List Point} {t : Point → ℕ}
    (hd : l.Nodup) (h : Clock i l t) : ∃ ms, Runs i l ms := by
  by_cases hem : l = []
  · exact ⟨[], by simp [Runs, hem]⟩
  have hne : l.toFinset.Nonempty := by simpa using hem
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ t hne
  simp only [List.mem_toFinset] at ha hmin
  obtain ⟨b, hb, hn, he, ht, hu, hc⟩ := h _ ha
  let k := (l.erase a).erase b
  have perm : l.Perm (a :: b :: k) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase
      (hd.mem_erase_iff.mpr ⟨hn, hb⟩)).cons a)
  have hnd := perm.nodup_iff.mp hd
  have mem (p : Point) : p ∈ k ↔ p ∈ l ∧ t a < t p := by
    simp only [k, (hd.erase a).mem_erase_iff, hd.mem_erase_iff]
    constructor
    · rintro ⟨hpb, hpa, hp⟩
      exact ⟨hp, (hmin p hp).lt_of_ne fun eq => (hu p hp eq.symm).elim hpa hpb⟩
    · rintro ⟨hp, hlt⟩
      exact ⟨fun h => by subst p; omega, fun h => by subst p; omega, hp⟩
  have hk : Clock i k t := by
    intro p hp
    obtain ⟨hpl, hlt⟩ := (mem _).mp hp
    obtain ⟨q, hq, hne, heq, hte, huniq, hcon⟩ := h p hpl
    refine ⟨q, (mem q).mpr ⟨hq, by omega⟩, hne, heq, hte,
      fun r hr => huniq r ((mem r).mp hr).1, ?_⟩
    have ho : (fun r => r ∈ k ∧ t p ≤ t r) = (fun r => r ∈ l ∧ t p ≤ t r) := by
      funext r
      simp only [mem]
      exact propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hlt.trans_le h.2⟩, h.2⟩⟩
    rwa [ho]
  have hlen : k.length < l.length := by
    rw [perm.length_eq]
    simp
  obtain ⟨ms, hr⟩ := runs_of_clock hnd.of_cons.of_cons hk
  have ho : (fun r => r ∈ l ∧ t a ≤ t r) = (fun r => r ∈ a :: b :: k) := by
    funext r
    rw [← perm.mem_iff]
    exact propext (and_iff_left_of_imp (hmin r))
  rw [ho] at hc
  have h' := (runs_cons hnd).mpr ⟨he.symm, hc, hr⟩
  exact ⟨_, h'.1.trans perm.symm, fun j hj => by simpa only [← perm.mem_iff] using h'.2 j hj⟩
termination_by l.length

private theorem feasible_iff_clock (i : ShisenShoInstance) :
    ShisenShoFeasible i ↔ ∃ t, Clock i (cells i) t := by
  change (∃ ms, Runs i (cells i) ms) ↔ _
  exact ⟨fun ⟨_, h⟩ => clock_of_runs (cells_nodup i) h,
    fun ⟨_, h⟩ => runs_of_clock (cells_nodup i) h⟩

/-! ### The first wall move must use the button -/

-- A column's index is its place in the list of piles. Only the master has an
-- extra tile: the button paired with the first tile in the vault.
private def lanes (f : CNF) : List (List (Option Tile)) :=
  (piles f).zipIdx.map fun x => x.1.map some ++ if x.2 = 0 then [none] else []

private def loc (j r : ℕ) : Point := (r, 2 * (j : ℤ) + 1)

private def At (f : CNF) (p : Point) (x : Option Tile) :=
  ∃ (j : ℕ) (hj : j < (lanes f).length) (r : ℕ) (hr : r < (lanes f)[j].length),
    p = loc j r ∧ (lanes f)[j][r] = x

private def Active (f : CNF) (p : Point) := ∃ x, At f p x

private def button (f : CNF) := loc 0 (master f).length

private theorem lanes_spec {f : CNF} {j : ℕ} (hj : j < (lanes f).length) :
    (lanes f)[j] = ((piles f)[j]'(by simpa [lanes] using hj)).map some ++
      (if j = 0 then [none] else []) := by simp [lanes]

private theorem button_spec (f : CNF) : At f (button f) none := by
  have hj : 0 < (lanes f).length := by simp [lanes, piles]
  have h0 := lanes_spec hj
  have h0 : (lanes f)[0] = (master f).map some ++ [none] := by
    simpa [piles] using h0
  refine ⟨0, hj, (master f).length, by rw [h0]; simp, rfl, ?_⟩
  simp [h0]

private theorem at_spec {f : CNF} (hf : Triples f) (x : Option Tile) :
    (∃ p, At f p x) ↔ x.elim True (Live f) := by
  have hmem : (∃ p, At f p x) ↔ x ∈ (lanes f).flatten := by
    simp only [At, List.mem_flatten]
    constructor
    · rintro ⟨_, j, hj, r, hr, _, rfl⟩
      exact ⟨_, List.getElem_mem hj, List.getElem_mem hr⟩
    · rintro ⟨l, hl, hx⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨_, j, hj, r, hr, rfl, rfl⟩
  cases x with
  | none => exact iff_of_true ⟨_, button_spec f⟩ trivial
  | some x =>
    rw [hmem, Option.elim_some, ← live_iff hf]
    simp only [List.mem_flatten, lanes, List.mem_map, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨l, ⟨⟨cs, j⟩, hj, rfl⟩, h⟩
      exact ⟨cs, List.mem_of_getElem? hj, by split at h <;> simpa using h⟩
    · rintro ⟨l, hl, hx⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
      exact ⟨_, ⟨((piles f)[j], j), List.getElem?_eq_getElem hj, rfl⟩,
        List.mem_append.mpr (.inl (by simpa using hx))⟩

-- A wall point is exposed if it touches the outside or a playable lane.
private def Wall (i : ShisenShoInstance) (f : CNF) (p : Point) :=
  p ∈ cells i ∧ ¬ Active f p

private def Exposed (i : ShisenShoInstance) (f : CNF) (p : Point) :=
  ∃ q, Adj p q ∧ ¬ Wall i f q

private structure Guarded (i : ShisenShoInstance) (f : CNF) : Prop where
  inside : ∀ p, Active f p → p ∈ cells i
  injective : ∀ {p q x}, At f p x → At f q x → p = q
  symbol_eq : ∀ {p q x y}, At f p (some x) → At f q (some y) →
    (label i p = label i q ↔ symbol x = symbol y)
  sides : ∀ j (hj : j < (lanes f).length) r (_hr : r < (lanes f)[j].length) z,
    Adj (loc j r) z → ¬Wall i f z →
      z = ((r : ℤ) - 1, 2 * (j : ℤ) + 1) ∨ (r + 1 < (lanes f)[j].length ∧ z = loc j (r + 1))
  distinct : ∀ p ∈ cells i, ∀ q ∈ cells i, label i p = label i q → ¬Adj p q
  lock : ∀ p ∈ cells i, ∀ q ∈ cells i, p ≠ q → label i p = label i q →
    Exposed i f p → Exposed i f q → Wall i f p → q = button f

private theorem clock_neighbor {i : ShisenShoInstance} {t : Point → ℕ}
    {f : CNF} (g : Guarded i f) (h : Clock i (cells i) t) {p : Point} (hp : p ∈ cells i) :
    ∃ z, Adj p z ∧ (z ∈ cells i → t z < t p) := by
  obtain ⟨q, hq, hn, he, _, _, hc⟩ := h _ hp
  obtain ⟨z, ha, hz⟩ := firstStep_exposed hn.symm hc
  rcases hz with rfl | hz
  · exact (g.distinct _ hp _ hq he.symm ha).elim
  · exact ⟨_, ha, fun hm => lt_of_not_ge fun hge => hz ⟨hm, hge⟩⟩

private theorem order_before_wall {i : ShisenShoInstance} {f : CNF} (g : Guarded i f)
    {t : Point → ℕ} (h : Clock i (cells i) t) {cut : ℕ}
    (hw : ∀ p, Wall i f p → cut ≤ t p) (j : ℕ) (hj : j < (lanes f).length) :
    ∀ r < (lanes f)[j].length, t (loc j r) ≤ cut → ∀ k < r, t (loc j k) < t (loc j r) := by
  intro r hr hr'
  induction e : t (loc j r) using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    intro k hk
    have hp : Active f (loc j r) := ⟨_, j, hj, r, hr, rfl, rfl⟩
    obtain ⟨z, ha, hz⟩ := clock_neighbor g h (g.inside _ hp)
    have hn : ¬ Wall i f z := fun hw' => by have := hw z hw'; have := hz hw'.1; omega
    rcases g.sides j hj r hr z ha hn with hprev | ⟨hs, rfl⟩
    · have hpred : r - 1 < (lanes f)[j].length := by omega
      have hloc : z = loc j (r - 1) := by rw [hprev]; simp [loc, Int.ofNat_sub (by omega : 1 ≤ r)]
      clear hprev
      subst z
      have hlt := hz (g.inside _ ⟨_, j, hj, _, hpred, rfl, rfl⟩)
      rcases eq_or_lt_of_le (show k ≤ r - 1 by omega) with rfl | he
      · omega
      · exact (ih _ (by omega) _ hpred (by omega) rfl _ he).trans (by omega)
    · have hlt := hz (g.inside _ ⟨_, j, hj, _, hs, rfl, rfl⟩)
      have hback := ih _ (by omega) _ hs (by omega) rfl r (by omega)
      omega

private theorem vault_locked_until_master {i : ShisenShoInstance} {f : CNF} (g : Guarded i f)
    {t : Point → ℕ} (h : Clock i (cells i) t) : ∀ p, Wall i f p → t (button f) ≤ t p := by
  intro p hw
  induction e : t p using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_contra! hn
    have exp (x : Point) (hx : x ∈ cells i) (ht : t x = n) : Exposed i f x := by
      obtain ⟨z, ha, hz⟩ := clock_neighbor g h hx
      refine ⟨_, ha, fun hs => ?_⟩
      have hlt := hz hs.1
      exact hn.not_ge ((ih (t z) (by omega) z hs rfl).trans (by omega))
    obtain ⟨q, hq, hne, he, ht, _⟩ := h _ hw.1
    have hb := g.lock p hw.1 q hq hne.symm he.symm (exp p hw.1 e) (exp q hq (ht.trans e)) hw
    subst q
    omega

private theorem at_unique {p : Point} {x y : Option Tile} {f : CNF} (h : At f p x)
    (h' : At f p y) : x = y := by
  obtain ⟨j, hj, r, hr, rfl, rfl⟩ := h
  obtain ⟨k, hk, s, hs, he, rfl⟩ := h'
  simp only [loc, Prod.mk.injEq] at he
  have hjk : j = k := by omega
  have hrs : r = s := by omega
  subst k s
  rfl

private theorem guarded_sound {i : ShisenShoInstance} {f : CNF} (g : Guarded i f) (hf : Triples f)
    (hs : ShisenShoFeasible i) : ∃ a, Hits f a := by
  obtain ⟨t, ht⟩ := (feasible_iff_clock i).mp hs
  let cut := t (button f)
  have hw := vault_locked_until_master g ht
  have ho := order_before_wall g ht hw
  have hpos (x : Tile) : ∃ p, Live f x → At f p (some x) := by
    by_cases hl : Live f x
    · obtain ⟨p, hp⟩ := (at_spec hf (some x)).mpr hl
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0), fun h => (hl h).elim⟩
  choose pos hpos using hpos
  have eq {x p} (h : At f p (some x)) : p = pos x :=
    g.injective h (hpos x ((at_spec hf _).mp ⟨p, h⟩))
  have hs' (p) (hp : p ∈ cells i) (hlt : t p < cut) : ∃ x, At f p (some x) := by
    have ha : Active f p := by by_contra hn; exact hlt.not_ge (hw p ⟨hp, hn⟩)
    obtain ⟨_ | x, hx⟩ := ha
    · exact (hlt.ne (congrArg t (g.injective hx (button_spec f)))).elim
    · exact ⟨x, hx⟩
  have hloc (j) (hj : j < (piles f).length) (r) (hr : r < (piles f)[j].length) :
      loc j r = pos (piles f)[j][r] := by
    have hj' : j < (lanes f).length := by simpa [lanes] using hj
    apply eq
    refine ⟨j, hj', r, by rw [lanes_spec]; simp; omega, rfl, ?_⟩
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, lanes_spec, List.getElem?_append_left (by simpa),
      List.getElem?_map, List.getElem?_eq_getElem hr]; rfl
  refine hits_of_play hf (t := fun x => t (pos x)) (cut := cut) ?_ ?_ ?_
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hj : 0 < (lanes f).length := by simp [lanes, piles]
    have h0 := lanes_spec hj
    have h0 : (lanes f)[0] = (master f).map some ++ [none] := by
      simpa [piles] using h0
    have he : loc 0 r = pos (master f)[r] := by
      apply eq
      refine ⟨0, hj, r, by rw [h0]; simp; omega, rfl, ?_⟩
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, h0, List.getElem?_append_left (by simpa),
        List.getElem?_map, List.getElem?_eq_getElem hr]; rfl
    rw [← he]
    exact ho 0 hj (master f).length (by rw [h0]; simp) le_rfl r hr
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
    apply List.pairwise_iff_getElem.mpr
    intro r s hr hs hrs
    dsimp only
    rw [← hloc j hj r hr, ← hloc j hj s hs]
    have hj' : j < (lanes f).length := by simpa [lanes] using hj
    exact fun hlt => ho j hj' s (by rw [lanes_spec]; simp; omega) hlt.le r hrs
  · intro x hx hlt
    have hx' := hpos x hx
    obtain ⟨q, hq, hn, he, htime, hu, _⟩ := ht _ (g.inside _ ⟨_, hx'⟩)
    obtain ⟨y, hy⟩ := hs' q hq (htime.trans_lt hlt)
    have hxy : y ≠ x := by rintro rfl; exact hn (g.injective hy hx')
    have hpy := eq hy
    subst q
    refine ⟨y, (at_spec hf _).mp ⟨_, hy⟩, hxy, (g.symbol_eq hy hx').mp he, htime, ?_⟩
    intro z hz hz'
    have hzloc := hpos z hz
    rcases hu _ (g.inside _ ⟨_, hzloc⟩) hz' with heq | heq
    · exact .inl (Option.some.inj (at_unique (heq ▸ hzloc) hx'))
    · exact .inr (Option.some.inj (at_unique (heq ▸ hzloc) hy))

/-! ### Drawing the board -/

-- The six residue classes distinguish play, the button chain, individual wall
-- squares, filler rows, the bottom blocks and a spacer.
private def chain (c : ℕ) := 6 * c + 1
private def brick (r c : ℕ) := 6 * Nat.pair r c + 2
private def fill (r c : ℕ) := 6 * Nat.pair r c + 3
private def baseTile (j x : ℕ) := 6 * Nat.pair j x + 4
private def spacer := 5
private def ink (x : Option Tile) := x.elim (chain 0) (fun p => 6 * symbol p)

private def height (f : CNF) := 4 * ((names f).length + f.length + 3)

private def columns (f : CNF) :=
  ((lanes f).flatMap fun l => [[], l.map ink]) ++ [[], []]

-- The last column moves to the right of the vault. Its labels are still
-- indexed by their original coordinates here.
private def side (ls : List (List ℕ)) (r c : ℕ) :=
  (ls.getD c []).getD r (brick r c)

private def spare (ls : List (List ℕ)) (rs : List ℕ) :=
  rs.flatMap fun r => (List.range ls.length).flatMap fun c =>
    if r < (ls.getD c []).length then []
    else if r + c = 0 then [] else [brick r c]

private def keys (f : CNF) := (List.range (3 * f.length)).map fun k => 6 * (3 * k + 2)

private def half (s ks : List ℕ) := [brick 0 0, spacer] ++ s ++ ks ++ [spacer]

private def face (s ks : List ℕ) := s ++ half s ks ++ half s ks

private def bottom : List ℕ := [2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 0]

private def vault (h : ℕ) (d : List ℕ) (r c : ℕ) : ℕ :=
  let w := d.length
  if r = 0 then chain c
  else if r = 1 then if c + 1 < w then chain (c + 1) else brick 0 0
  else if r = 2 then chain (c % (w / 2))
  else if r = 3 then chain (w / 2 + c % (w / 2))
  else if r = 4 then d.getD c 0
  else if r < h - 4 then fill r (c % (w / 4))
  else baseTile (c / 3) (bottom.getD (3 * (r - (h - 4)) + c % 3) 0)

private def pixel (h : ℕ) (ls : List (List ℕ)) (d : List ℕ) (r c : ℕ) :=
  let b := ls.length - 1
  if c < b then side ls r c
  else if c < b + d.length then vault h d r (c - b)
  else side ls r b

private def draw (h : ℕ) (ls : List (List ℕ)) (d : List ℕ) : ShisenShoInstance :=
  (List.range h).map fun r => (List.range (ls.length + d.length)).map (pixel h ls d r)

private def panel (f : CNF) :=
  face (spare (columns f) (List.range (height f))) (keys f)

private def board (f : CNF) := draw (height f) (columns f) (panel f)

private def valid (i : MonotoneThreeSatInstance) :=
  i.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < i.1)) &&
    ((c.all fun l => l.2) || (c.all fun l => !l.2))

private def convert (i : MonotoneThreeSatInstance) : ShisenShoInstance :=
  if valid i then board i.2 else []

private theorem valid_iff (i : MonotoneThreeSatInstance)
    : valid i ↔ MonotoneThreeSat.WellFormed i := by
  simp only [valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', MonotoneThreeSat.WellFormed, and_assoc]

private theorem draw_rect {h : ℕ} (hh : 0 < h) (ls : List (List ℕ)) (d : List ℕ) :
    (draw h ls d).length = h ∧ ((draw h ls d).getD 0 []).length = ls.length + d.length ∧
      ∀ l ∈ draw h ls d, l.length = ls.length + d.length := by
  have hlen (l) (hl : l ∈ draw h ls d) : l.length = ls.length + d.length := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
    simp
  have he : (draw h ls d).length = h := by simp [draw]
  exact ⟨he, hlen _ (getD_mem' _ [] 0 (by omega)), hlen⟩

private theorem draw_mem {h : ℕ} (hh : 0 < h) {ls : List (List ℕ)} {d : List ℕ} {p : Point} :
    p ∈ cells (draw h ls d) ↔ 0 ≤ p.1 ∧ p.1 < h ∧ 0 ≤ p.2 ∧ p.2 < (ls.length + d.length : ℕ) := by
  obtain ⟨he, hl, _⟩ := draw_rect hh ls d
  simp only [cells, he, hl, List.mem_flatMap, List.mem_map, Prod.ext_iff,
    List.bind_eq_flatMap, List.pure_def, List.mem_singleton, List.mem_range]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, _, ⟨c, hc, rfl⟩, heq⟩; omega
  · intro hp
    exact ⟨p.1, ⟨p.1.toNat, by omega, by omega⟩, p.2, ⟨p.2.toNat, by omega, by omega⟩, rfl, rfl⟩

private theorem draw_label {h : ℕ} {ls : List (List ℕ)} {d : List ℕ} {r c : ℕ}
    (hr : r < h) (hc : c < ls.length + d.length) :
    label (draw h ls d) (r, c) = pixel h ls d r c := by
  simp [label, draw, List.getD_eq_getElem?_getD, hr, hc]

/-! ### Positions and labels in the play area -/

private theorem branch_mem {f : CNF} {v : ℕ} {b : Bool} {p : Tile} :
    p ∈ branch f v b ↔ p = sign v b ∨ ∃ k < 3 * f.length, source f k = (v, b) ∧ p = send k := by
  simp [branch, and_assoc, eq_comm (a := p)]

private theorem branch_disjoint {f : CNF} {v w : ℕ} {b d : Bool} (h : (v, b) ≠ (w, d)) :
    List.Disjoint (branch f v b) (branch f w d) := by
  intro p hp hq
  rcases branch_mem.mp hp with rfl | ⟨k, _, hk, rfl⟩ <;>
    rcases branch_mem.mp hq with he | ⟨j, _, hj, he⟩ <;> grind

private theorem pile_nodup (f : CNF) : (piles f).flatten.Nodup := by
  have hm : (master f).Nodup := by
    simp [master, List.nodup_append,
      List.nodup_range.map (f := select) (by intro a b h; simpa using h),
      List.nodup_range.map (f := test) (by intro a b h; simpa using h),
      List.nodup_range.map (f := release) (by intro a b h; simpa using h)]
    grind
  have hb (v : ℕ) (b : Bool) : (branch f v b).Nodup := by
    rw [branch, List.nodup_cons]
    exact ⟨by simp, (List.nodup_range.filter _).map (by intro a b h; simpa using h)⟩
  have hd : ((List.range (names f).length).flatMap fun v =>
      branch f v true ++ branch f v false).Nodup := by
    rw [List.nodup_flatMap]
    constructor
    · intro v _
      exact List.nodup_append.mpr ⟨hb _ _, hb _ _, fun p hp q hq he =>
        branch_disjoint (v := v) (w := v) (b := true) (d := false) (by simp) hp (he ▸ hq)⟩
    · apply List.nodup_range.imp
      intro v w hv p hp hq
      rcases List.mem_append.mp hp with hp | hp <;>
        rcases List.mem_append.mp hq with hq | hq <;>
        exact branch_disjoint (by simp [hv]) hp hq
  have ht : ((List.range (3 * f.length)).flatMap fun k => [receive k, token k]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨by simp, List.nodup_range.imp ?_⟩
    intro u v huv p hp hq
    simp only [List.mem_cons] at hp hq
    grind
  simp only [piles, List.flatten_eq_flatMap, List.flatMap_assoc,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, id_eq,
    List.flatMap_map]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hm, hd, ?_⟩, ht, ?_⟩
  · intro p hp q hq h
    simp only [master, List.mem_append, List.mem_map, List.mem_flatMap, branch_mem] at hp hq
    grind
  · intro p hp q hq h
    simp only [master, List.mem_append, List.mem_map, List.mem_flatMap, branch_mem,
      List.mem_cons] at hp hq
    grind

private theorem at_iff_some {f : CNF} {p : Point} {x : Tile} : At f p (some x) ↔
    ∃ (j : ℕ) (hj : j < (piles f).length) (r : ℕ) (hr : r < (piles f)[j].length),
      p = loc j r ∧ (piles f)[j][r] = x := by
  constructor
  · rintro ⟨j, hj, r, hr, rfl, he⟩
    have hs := lanes_spec hj
    have hj' : j < (piles f).length := by simpa [lanes] using hj
    have hget := (List.getElem?_eq_getElem hr).trans (congrArg some he)
    rw [hs] at hget
    by_cases hl : r < (piles f)[j].length
    · rw [List.getElem?_append_left (by simpa), List.getElem?_map,
        List.getElem?_eq_getElem hl] at hget
      exact ⟨j, hj', r, hl, rfl, by simpa using hget⟩
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hl), List.length_map] at hget
      rw [hs] at hr
      by_cases h : j = 0
      · simp [h] at hr
        simp [h] at hl
        have heq : r = (piles f)[j].length := by simp only [h]; omega
        simp [h, heq] at hget
      · simp [h] at hget
  · rintro ⟨j, hj, r, hr, rfl, rfl⟩
    have hj' : j < (lanes f).length := by simpa [lanes] using hj
    refine ⟨j, hj', r, by rw [lanes_spec]; simp; omega, rfl, ?_⟩
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, lanes_spec, List.getElem?_append_left (by simpa),
      List.getElem?_map, List.getElem?_eq_getElem hr]; rfl

private theorem at_none {f : CNF} {p : Point} (hp : At f p none) : p = button f := by
  obtain ⟨j, hj, r, hr, rfl, he⟩ := hp
  have hs := lanes_spec hj
  have hget := (List.getElem?_eq_getElem hr).trans (congrArg some he)
  rw [hs] at hget hr
  by_cases hl : r < ((piles f)[j]'(by simpa [lanes] using hj)).length
  · rw [List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hl] at hget
    simp at hget
  · by_cases h : j = 0
    · subst j
      simp [piles] at hl hr
      exact congrArg (loc 0) (show r = (master f).length by omega)
    · simp [h] at hr; omega

private theorem at_injective {f : CNF} {p q : Point} {x : Option Tile}
    (hp : At f p x) (hq : At f q x) : p = q := by
  cases x with
  | none => exact (at_none hp).trans (at_none hq).symm
  | some x =>
    obtain ⟨hn, hd⟩ := List.nodup_flatten.mp (pile_nodup f)
    obtain ⟨j, hj, r, hr, rfl, he⟩ := at_iff_some.mp hp
    obtain ⟨k, hk, s, hs, rfl, he'⟩ := at_iff_some.mp hq
    have hx : x ∈ (piles f)[j] := he ▸ List.getElem_mem hr
    have hy : x ∈ (piles f)[k] := he' ▸ List.getElem_mem hs
    have hjk : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · exact (List.pairwise_iff_getElem.mp hd _ _ hj hk h hx hy).elim
      · exact h
      · exact (List.pairwise_iff_getElem.mp hd _ _ hk hj h hy hx).elim
    subst k
    exact congrArg (loc j) ((hn _ (List.getElem_mem hj)).getElem_inj_iff.mp (he.trans he'.symm))

private theorem height_ge (f : CNF) : 12 ≤ height f := by unfold height; omega

private theorem lane_short {f : CNF} {j} (hj : j < (lanes f).length) :
    (lanes f)[j].length + 1 < height f := by
  have hb (v : ℕ) (b : Bool) : (branch f v b).length ≤ 3 * f.length + 1 := by
    simp only [branch, List.length_cons, List.length_map]
    have h := List.length_filter_le (fun k => source f k == (v, b)) (List.range (3 * f.length))
    rw [List.length_range] at h
    omega
  have hm : (master f).length = 2 * (names f).length + f.length := by simp [master]; omega
  have h (l) (hl : l ∈ piles f) : l.length + 2 < height f := by
    simp only [piles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at hl
    unfold height
    rcases hl with (rfl | ⟨v, _, rfl | rfl⟩) | ⟨k, _, rfl⟩
    · omega
    · have := hb v true; omega
    · have := hb v false; omega
    · simp; omega
  have hj' : j < (piles f).length := by simpa [lanes] using hj
  have := h _ (List.getElem_mem hj')
  rw [lanes_spec, List.length_append, List.length_map]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

private def striped (ls : List (List (Option Tile))) :=
  (ls.flatMap fun l => [[], l.map ink]) ++ [[], []]

private theorem striped_width (ls : List (List (Option Tile))) :
    (striped ls).length = 2 * ls.length + 2 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => change (_ :: _ :: striped ls).length = _; simp; omega

private theorem striped_spec {ls : List (List (Option Tile))} {c : ℕ}
    (hc : c < (striped ls).length) :
    (striped ls).getD c [] = if c % 2 = 1 then ((ls.getD (c / 2) []).map ink) else [] := by
  induction ls generalizing c with
  | nil =>
    rw [striped_width] at hc
    simp at hc
    interval_cases c <;> rfl
  | cons l ls ih =>
    cases c with
    | zero => rfl
    | succ c =>
      cases c with
      | zero => rfl
      | succ c =>
        have hc' : c < (striped ls).length := by
          rw [striped_width] at hc ⊢
          simp only [List.length_cons] at hc; omega
        rw [show (c + 1 + 1) % 2 = c % 2 by omega,
          show (c + 1 + 1) / 2 = c / 2 + 1 by omega]
        exact ih hc'

private theorem columns_length (f : CNF) : (columns f).length = 2 * (lanes f).length + 2 :=
  striped_width _

private theorem board_mem {f : CNF} {p : Point} : p ∈ cells (board f) ↔
    0 ≤ p.1 ∧ p.1 < height f ∧ 0 ≤ p.2 ∧
      p.2 < ((columns f).length + (panel f).length : ℕ) :=
  draw_mem (by have := height_ge f; omega)

private theorem active_inside {f : CNF} {p : Point} (hp : Active f p) : p ∈ cells (board f) := by
  obtain ⟨_, j, hj, r, hr, rfl, _⟩ := hp
  have := lane_short hj
  rw [board_mem, columns_length]
  simp only [loc]; omega

private theorem active_ink {f : CNF} {p : Point} {x : Option Tile} (hp : At f p x) :
    label (board f) p = ink x := by
  obtain ⟨j, hj, r, hr, rfl, rfl⟩ := hp
  have := lane_short hj
  have hc : 2 * j + 1 < (columns f).length - 1 := by rw [columns_length]; omega
  have he : loc j r = ((r : ℤ), ((2 * j + 1 : ℕ) : ℤ)) := by simp [loc]
  rw [he, board, draw_label (by omega) (by omega)]
  simp only [pixel, hc, ↓reduceIte, side]
  rw [show columns f = striped (lanes f) from rfl,
    striped_spec (ls := lanes f) (c := 2 * j + 1) (by rw [striped_width]; omega),
    show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
    List.getD_eq_getElem _ _ hj]
  simp [List.getD_eq_getElem?_getD, hr]

private theorem protected_sides {f : CNF} (j) (hj : j < (lanes f).length) (r)
    (hr : r < (lanes f)[j].length) (z : Point) (ha : Adj (loc j r) z) (hn : ¬Wall (board f) f z) :
    z = ((r : ℤ) - 1, 2 * (j : ℤ) + 1) ∨ (r + 1 < (lanes f)[j].length ∧ z = loc j (r + 1)) := by
  simp only [Adj, loc] at ha
  by_cases hz : z ∈ cells (board f)
  · obtain ⟨_, k, hk, s, hs, rfl, _⟩ := show Active f z from by
      by_contra h; exact hn ⟨hz, h⟩
    simp only [loc, Prod.mk.injEq, Nat.cast_add, Nat.cast_one] at ha ⊢
    have hjk : j = k := by omega
    subst k; omega
  · have := lane_short hj
    rw [board_mem, columns_length] at hz
    left; apply Prod.ext <;> dsimp <;> omega

/-! ### The exposed boundary of the wall -/

private def off (f : CNF) := (columns f).length - 1
private def putSide (f : CNF) (r c : ℕ) : Point :=
  (r, if c < off f then (c : ℤ) else ((off f + (panel f).length : ℕ) : ℤ))
private def putVault (f : CNF) (r c : ℕ) : Point := (r, ((off f + c : ℕ) : ℤ))

private theorem off_eq (f : CNF) : off f = 2 * (lanes f).length + 1 := by
  rw [off, columns_length]; omega

private theorem board_split {f : CNF} {p : Point} (hp : p ∈ cells (board f)) :
    ∃ r < height f, (∃ c ≤ off f, p = putSide f r c) ∨
      ∃ c < (panel f).length, p = putVault f r c := by
  rw [board_mem] at hp
  have hb := columns_length f
  have he := off_eq f
  refine ⟨p.1.toNat, by omega, ?_⟩
  by_cases hc : p.2.toNat < off f
  · left; exact ⟨p.2.toNat, by omega, by simp [putSide, Prod.ext_iff, hc]; omega⟩
  by_cases hw : p.2.toNat < off f + (panel f).length
  · right; exact ⟨p.2.toNat - off f, by omega, by simp [putVault, Prod.ext_iff]; omega⟩
  · left; exact ⟨off f, le_rfl, by simp [putSide, Prod.ext_iff]; omega⟩

private theorem side_label {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c ≤ off f) :
    label (board f) (putSide f r c) = side (columns f) r c := by
  have hb := columns_length f
  have he := off_eq f
  by_cases h : c < off f
  · simp only [putSide, h, ↓reduceIte, board, draw_label hr (show c < (columns f).length +
      (panel f).length by omega), pixel, show (columns f).length - 1 = off f from rfl]
  · have : c = off f := by omega
    subst c
    simp only [putSide, lt_self_iff_false, ↓reduceIte, board,
      draw_label hr
        (show off f + (panel f).length < (columns f).length + (panel f).length by omega),
      pixel, show (columns f).length - 1 = off f from rfl,
      show ¬ off f + (panel f).length < off f by omega]

private theorem inside_label {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c < (panel f).length) :
    label (board f) (putVault f r c) = vault (height f) (panel f) r c := by
  have hb := columns_length f
  have he := off_eq f
  rw [putVault, board, draw_label hr (by omega)]
  simp [pixel, show (columns f).length - 1 = off f from rfl, hc]

private theorem brick_label {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c ≤ off f)
    (hn : ¬ Active f (putSide f r c)) : label (board f) (putSide f r c) = brick r c := by
  have he := off_eq f
  rw [side_label hr hc, side, show columns f = striped (lanes f) from rfl,
    striped_spec (by rw [striped_width]; omega)]
  split
  · by_cases hj : c / 2 < (lanes f).length
    · rw [List.getD_eq_getElem _ _ hj]
      have hlen : (lanes f)[c / 2].length ≤ r := by
        by_contra! h
        apply hn
        refine ⟨_, c / 2, hj, r, h, ?_, rfl⟩
        simp [putSide, show c < off f by omega, loc]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
  · simp

private theorem inner_sealed {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c < (panel f).length)
    (he : Exposed (board f) f (putVault f r c)) : r = 0 ∨ r = height f - 1 := by
  obtain ⟨z, ha, hz⟩ := he
  have h := off_eq f
  have hw := columns_length f
  simp only [putVault, Adj] at ha
  by_contra! hne
  apply hz
  refine ⟨board_mem.mpr (by omega), ?_⟩
  rintro ⟨_, j, hj, s, hs, rfl, _⟩
  simp only [loc] at ha
  omega

private theorem exposed_label {f : CNF} {p : Point} (hw : Wall (board f) f p)
    (he : Exposed (board f) f p) :
    (∃ r c, p = putSide f r c ∧ label (board f) p = brick r c) ∨
    (∃ c, p = putVault f 0 c ∧ label (board f) p = chain c) ∨
    (∃ c, p = putVault f (height f - 1) c ∧
      label (board f) p = baseTile (c / 3) (2 - c % 3)) := by
  obtain ⟨r, hr, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩ := board_split hw.1
  · exact .inl ⟨_, _, rfl, brick_label hr hc hw.2⟩
  have hh := height_ge f
  rcases inner_sealed hr hc he with rfl | rfl
  · exact .inr (.inl ⟨_, rfl, inside_label hr hc⟩)
  · refine .inr (.inr ⟨c, rfl, ?_⟩)
    rw [inside_label hr hc]
    simp only [vault, show height f - 1 ≠ 0 by omega, show height f - 1 ≠ 1 by omega,
      show height f - 1 ≠ 2 by omega, show height f - 1 ≠ 3 by omega,
      show height f - 1 ≠ 4 by omega, show ¬height f - 1 < height f - 4 by omega,
      ↓reduceIte, show height f - 1 - (height f - 4) = 3 by omega]
    rcases (show c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 by omega) with h | h | h <;> rw [h] <;> rfl

private theorem exposed_ne {f : CNF} {p q : Point} (hp : Wall (board f) f p)
    (hq : Wall (board f) f q) (he : Exposed (board f) f p) (he' : Exposed (board f) f q)
    (hl : label (board f) p = label (board f) q) : p = q := by
  rcases exposed_label hp he with ⟨r, c, rfl, hx⟩ | ⟨c, rfl, hx⟩ | ⟨c, rfl, hx⟩ <;>
    rcases exposed_label hq he' with ⟨s, d, rfl, hy⟩ | ⟨d, rfl, hy⟩ | ⟨d, rfl, hy⟩ <;>
    rw [hx, hy] at hl <;> simp only [chain, brick, baseTile] at hl <;> try omega
  · have hh : Nat.pair r c = Nat.pair s d := by omega
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hh
    rfl
  · rw [show c = d by omega]
  · have hh : Nat.pair (c / 3) (2 - c % 3) = Nat.pair (d / 3) (2 - d % 3) := by omega
    have := Nat.pair_eq_pair.mp hh
    rw [show c = d by omega]

private theorem lock_proof (f : CNF) (p : Point) (hp : p ∈ cells (board f))
    (q : Point) (hq : q ∈ cells (board f)) (hne : p ≠ q)
    (he : label (board f) p = label (board f) q)
    (ep : Exposed (board f) f p) (eq : Exposed (board f) f q) (hw : Wall (board f) f p) :
    q = button f := by
  by_cases h : Active f q
  · obtain ⟨_ | x, hx⟩ := h
    · exact at_none hx
    rw [active_ink hx] at he
    rcases exposed_label ⟨hp, hw.2⟩ ep with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] at he <;> simp only [brick, chain, baseTile, ink, Option.elim_some] at he <;> omega
  · exact (hne (exposed_ne hw ⟨hq, h⟩ ep eq he)).elim

/-! ### Neighboring tiles have different labels -/

private theorem join_ne {l k : List ℕ} (hl : l.IsChain (· ≠ ·)) (hk : k.IsChain (· ≠ ·))
    (h : ∀ x ∈ l, ∀ y ∈ k, x ≠ y) : (l ++ k).IsChain (· ≠ ·) :=
  hl.append hk fun x hx y hy => h x (List.mem_of_mem_getLast? hx) y (List.mem_of_mem_head? hy)

private theorem master_ne (f : CNF) : ((master f).map symbol).IsChain (· ≠ ·) := by
  let a := (List.range (names f).length).map (fun x => 3 * x)
  let b := (List.range f.length).map (fun x => 3 * x + 1)
  have ha : a.Nodup := List.nodup_range.map (by intro u v h; dsimp at h; omega)
  have hb : b.Nodup := List.nodup_range.map (by intro u v h; dsimp at h; omega)
  have he : (master f).map symbol = a ++ b ++ a := by
    simp [master, a, b, List.map_map, Function.comp_def, symbol]
  rw [he]
  by_cases h : f = []
  · simp [a, b, names, h]
  have hne : b ≠ [] := by simp [b, h]
  have disj (x) (hx : x ∈ a) (y) (hy : y ∈ b) : x ≠ y := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    omega
  refine (join_ne ha.isChain hb.isChain disj).append ha.isChain ?_
  intro x hx y hy
  have hx' : x ∈ b := by
    rw [List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil hne] at hx
    have hx' : b.getLast hne = x := Option.some.inj hx
    exact hx' ▸ List.getLast_mem hne
  exact (disj y (List.mem_of_mem_head? hy) x hx').symm

private theorem pile_ne {f : CNF} {l} (hl : l ∈ piles f) : (l.map symbol).IsChain (· ≠ ·) := by
  have hb (v : ℕ) (b : Bool) : ((branch f v b).map symbol).Nodup := by
    simp only [branch, List.map_cons, List.map_map, Function.comp_def, symbol, List.nodup_cons]
    refine ⟨?_, (List.nodup_range.filter _).map ?_⟩
    · intro h; obtain ⟨k, _, he⟩ := List.mem_map.mp h; omega
    · intro i j h; dsimp at h; omega
  simp only [piles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hl
  rcases hl with (rfl | ⟨v, _, rfl | rfl⟩) | ⟨k, _, rfl⟩
  · exact master_ne _
  · exact (hb _ _).isChain
  · exact (hb _ _).isChain
  · simp [symbol]; omega

private theorem lane_ne {f : CNF} {j : ℕ} (hj : j < (lanes f).length) :
    ((lanes f)[j].map ink).IsChain (· ≠ ·) := by
  have hj' : j < (piles f).length := by simpa [lanes] using hj
  have h := pile_ne (List.getElem_mem hj')
  rw [lanes_spec, List.map_append, List.map_map]
  apply join_ne
  · rw [List.isChain_map]
    rw [List.isChain_map] at h
    exact h.imp (by intro p q he; simp [ink]; omega)
  · split <;> simp
  · intro x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    split at hy <;> simp [ink, chain] at hy ⊢; omega

private theorem active_ne {f : CNF} {p q : Point} {x y : Option Tile}
    (hp : At f p x) (hq : At f q y) (ha : Adj p q) : label (board f) p ≠ label (board f) q := by
  rw [active_ink hp, active_ink hq]
  obtain ⟨j, hj, r, hr, rfl, rfl⟩ := hp
  obtain ⟨k, hk, s, hs, rfl, rfl⟩ := hq
  simp only [loc, Adj] at ha
  have : j = k := by omega
  subst k
  have h := lane_ne hj
  rw [List.isChain_map, List.isChain_iff_getElem] at h
  rcases show r + 1 = s ∨ s + 1 = r by omega with h' | h'
  · subst s; exact h r hs
  · subst r; exact (h s hr).symm

private def extra (f : CNF) := spare (columns f) (List.range (height f))

private theorem spare_spec {ls : List (List ℕ)} {rs : List ℕ} {x : ℕ} : x ∈ spare ls rs ↔
    ∃ r ∈ rs, ∃ c < ls.length, (ls.getD c []).length ≤ r ∧ r + c ≠ 0 ∧ x = brick r c := by
  simp [spare, List.mem_flatMap, apply_ite (fun l : List ℕ => x ∈ l)]

private theorem extra_nodup (f : CNF) : (extra f).Nodup := by
  let row := fun r c => if r < ((columns f).getD c []).length then []
    else if r + c = 0 then [] else [brick r c]
  have mem {r c x} (h : x ∈ row r c) : x = brick r c := by
    unfold row at h; split_ifs at h <;> simp_all
  have inj {r c s d} (h : brick r c = brick s d) : r = s ∧ c = d := by
    apply Nat.pair_eq_pair.mp; unfold brick at h; omega
  apply List.nodup_flatMap.mpr
  constructor
  · intro r _
    apply List.nodup_flatMap.mpr
    constructor
    · intro c _; split_ifs <;> simp
    · apply List.nodup_range.imp
      intro c d hn x hx hy
      exact hn (inj ((mem hx).symm.trans (mem hy))).2
  · apply List.nodup_range.imp
    intro r s hn x hx hy
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hx
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hy
    exact hn (inj ((mem hc).symm.trans (mem hd))).1

private theorem extra_ink {f : CNF} {x : ℕ} (h : x ∈ extra f) :
    x % 6 = 2 ∧ x ≠ brick 0 0 := by
  obtain ⟨r, _, c, _, _, hn, rfl⟩ := spare_spec.mp h
  refine ⟨by unfold brick; omega, fun he => ?_⟩
  unfold brick at he
  have := Nat.pair_eq_pair.mp (show Nat.pair r c = Nat.pair 0 0 by omega)
  omega

private theorem extra_head (f : CNF) : ∃ s, extra f = brick 0 2 :: s := by
  have hh := height_ge f
  have hcol : ∃ cs, columns f = [] :: ((master f).map (fun p => 6 * symbol p) ++ [chain 0]) ::
      [] :: cs := by
    have he : ∃ a, lanes f = ((master f).map some ++ [none]) :: a := by
      have hl : 0 < (lanes f).length := by simp [lanes, piles]
      have h0 : (lanes f)[0] = (master f).map some ++ [none] := by
        simpa [piles] using lanes_spec hl
      generalize lanes f = l at hl h0 ⊢
      cases l with
      | nil => simp at hl
      | cons x xs => exact ⟨xs, by simpa using h0⟩
    obtain ⟨a, ha⟩ := he
    rw [columns, ha]
    cases a <;> simp [ink, Function.comp_def]
  obtain ⟨cs, hc⟩ := hcol
  have e₁ : List.range (height f) = 0 :: (List.range (height f - 1)).map (1 + ·) := by
    have he := List.range_add (n := 1) (m := height f - 1)
    rw [show 1 + (height f - 1) = height f by omega] at he
    exact he
  have e₂ : List.range (columns f).length =
      0 :: 1 :: 2 :: (List.range cs.length).map (3 + ·) := by
    rw [hc,
      show (([] :: ((master f).map (fun p => 6 * symbol p) ++ [chain 0]) :: [] :: cs)).length =
      3 + cs.length by simp; omega, List.range_add]
    rfl
  simp only [extra, spare, e₁, e₂]
  simp [hc, List.getD_eq_getElem?_getD]

private theorem panel_length (f : CNF) :
    (panel f).length = 3 * (extra f).length + 6 * f.length + 6 := by
  change (face (extra f) (keys f)).length = _
  simp [face, half, keys]; omega

private theorem panel_long (f : CNF) : 9 ≤ (panel f).length := by
  obtain ⟨s, hs⟩ := extra_head f
  rw [panel_length, hs, List.length_cons]; omega

private theorem panel_ends (f : CNF) : (panel f).getD 0 0 = brick 0 2 ∧
    (panel f).getD ((panel f).length - 1) 0 = spacer := by
  change (face (extra f) (keys f)).getD 0 0 = _ ∧ _
  constructor
  · obtain ⟨s, hs⟩ := extra_head f
    rw [face, hs]; rfl
  · rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?]
    rw [panel, face, List.getLast?_append, half, List.getLast?_append]
    rfl

private theorem panel_color {f : CNF} {c : ℕ} (hc : c < (panel f).length) :
    let x := (panel f).getD c 0
    x % 6 = 2 ∨ x % 6 = 0 ∨ x = spacer := by
  have hm := getD_mem' _ 0 c hc
  change _ ∈ face (extra f) (keys f) at hm
  simp only [face, half, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  have key (x) (hx : x ∈ keys f) : x % 6 = 0 := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    omega
  have br : brick 0 0 % 6 = 2 := by unfold brick; omega
  have ext (x) (h : x ∈ extra f) := (extra_ink h).1
  dsimp only
  grind

private theorem panel_ne (f : CNF) : (panel f).IsChain (· ≠ ·) := by
  have hn := extra_nodup f
  have hk : (keys f).Nodup := List.nodup_range.map (by intro x y h; dsimp at h; omega)
  have key (x) (hx : x ∈ keys f) : x % 6 = 0 := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    omega
  have he (x) (hx : x ∈ extra f) := extra_ink hx
  have h0 : brick 0 0 ≠ spacer := by decide
  have hs : spacer % 6 = 5 := by decide
  have ht := join_ne hn.isChain hk.isChain (by
    intro x hx y hy; have := he x hx; have := key y hy; omega)
  have ha : extra f ++ keys f ≠ [] := by
    obtain ⟨s, h⟩ := extra_head f; simp [h]
  have mid : ([brick 0 0, spacer] ++ (extra f ++ keys f)).IsChain (· ≠ ·) := by
    apply join_ne (by simp [h0]) ht
    rintro x hx y hy
    simp at hx
    have hb : brick 0 0 % 6 = 2 := by decide
    rcases List.mem_append.mp hy with hy | hy
    · have := he y hy; grind
    · have := key y hy; omega
  have hhalf : (half (extra f) (keys f)).IsChain (· ≠ ·) := by
    rw [half, List.append_assoc [brick 0 0, spacer] (extra f) (keys f)]
    apply mid.append (by simp)
    intro x hx y hy
    rw [List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil ha] at hx
    have hx' : (extra f ++ keys f).getLast ha = x := Option.some.inj hx
    have h := List.getLast_mem ha
    rw [hx'] at h
    have : y = spacer := by simpa [eq_comm] using hy
    rcases List.mem_append.mp h with hx | hx
    · have := he x hx; omega
    · have := key x hx; omega
  change (extra f ++ half (extra f) (keys f) ++ half (extra f) (keys f)).IsChain _
  refine List.IsChain.append ?_ hhalf ?_
  · apply hn.isChain.append hhalf
    intro x hx y hy
    have hy' : y = brick 0 0 := by simpa [half, eq_comm] using hy
    rw [hy']; exact (he x (List.mem_of_mem_getLast? hx)).2
  · intro x hx y hy
    have hy' : y = brick 0 0 := by simpa [half, eq_comm] using hy
    have hx' : x = spacer := by
      rw [List.getLast?_append, half, List.getLast?_append] at hx
      exact (Option.some.inj (show some spacer = some x from hx)).symm
    rw [hy', hx']; exact h0.symm

private theorem mod_step (c w : ℕ) (hw : 2 ≤ w) : c % w ≠ (c + 1) % w := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w by omega)]
  have h := Nat.mod_lt c (show 0 < w by omega)
  by_cases he : c % w + 1 = w
  · rw [he, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (show c % w + 1 < w by omega)]; omega

private theorem base_inj {i j x y : ℕ} (he : baseTile i x = baseTile j y) : i = j ∧ x = y := by
  unfold baseTile at he
  exact Nat.pair_eq_pair.mp (by omega)

private theorem fill_inj {i j x y : ℕ} (he : fill i x = fill j y) : i = j ∧ x = y := by
  unfold fill at he
  exact Nat.pair_eq_pair.mp (by omega)

private theorem vault_right {f : CNF} {r c : ℕ} (hr : r < height f)
    (hc : c + 1 < (panel f).length) :
    vault (height f) (panel f) r c ≠ vault (height f) (panel f) r (c + 1) := by
  have hw := panel_long f
  have hh := height_ge f
  by_cases h4 : r = 4
  · subst r
    have h := List.isChain_iff_getElem.mp (panel_ne f) c hc
    change (panel f).getD c 0 ≠ (panel f).getD (c + 1) 0
    rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ (by omega : c < (panel f).length)]
    exact h
  by_cases hlow : r < height f - 4
  · have hs := mod_step c ((panel f).length / 2) (by omega)
    have ht := mod_step c ((panel f).length / 4) (by omega)
    simp only [vault, h4, hlow, ↓reduceIte, chain, brick]
    split_ifs <;> try omega
    intro he
    exact ht (fill_inj he).2
  · simp only [vault, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, h4, hlow, ↓reduceIte]
    intro he
    obtain ⟨hj, hx⟩ := base_inj he
    have hn : r - (height f - 4) ≤ 3 := by omega
    have he' : (c + 1) % 3 = c % 3 + 1 := by omega
    have hc' : c % 3 ≤ 1 := by omega
    rw [he'] at hx
    generalize r - (height f - 4) = i at *
    generalize c % 3 = k at hx hc'
    interval_cases i <;> interval_cases k <;> contradiction

private theorem vault_down {f : CNF} {r c : ℕ} (hr : r + 1 < height f)
    (hc : c < (panel f).length) :
    vault (height f) (panel f) r c ≠ vault (height f) (panel f) (r + 1) c := by
  have hw := panel_long f
  have hh := height_ge f
  have hm := Nat.mod_lt c (by omega : 0 < (panel f).length / 2)
  have hle := Nat.mod_le c ((panel f).length / 2)
  have he := panel_color hc
  simp only [List.getD_eq_getElem?_getD, spacer] at he
  by_cases h : r ≤ 4
  · interval_cases r <;>
      norm_num [vault, chain, brick, fill, show 5 < height f - 4 by omega] <;>
      (try split_ifs) <;> omega
  · have h1 : r ≠ 1 := by omega
    simp only [vault, show r ≠ 0 by omega, h1, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega, show r + 1 ≠ 0 by omega,
      show r + 1 ≠ 1 by omega, show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega,
      show r + 1 ≠ 4 by omega, ↓reduceIte]
    by_cases hlow : r < height f - 4
    · simp only [hlow, ↓reduceIte]
      split
      · intro heq; have := (fill_inj heq).1; omega
      · unfold fill baseTile; omega
    · simp only [hlow, show ¬r + 1 < height f - 4 by omega, ↓reduceIte]
      intro heq
      have hx := (base_inj heq).2
      rw [show r + 1 - (height f - 4) = r - (height f - 4) + 1 by omega] at hx
      have hn : r - (height f - 4) ≤ 2 := by omega
      have hc' : c % 3 ≤ 2 := by omega
      generalize r - (height f - 4) = i at hx hn
      generalize c % 3 = k at hx hc'
      interval_cases i <;> interval_cases k <;> contradiction

private theorem adj_swap {p q : Point} (ha : Adj p q) : Adj q p := by unfold Adj at *; omega

private theorem wall_active_ne {f : CNF} {p q} (hw : Wall (board f) f p) (hq : Active f q)
    (ha : Adj p q) : label (board f) p ≠ label (board f) q := by
  have he : Exposed (board f) f p := ⟨q, ha, fun h => h.2 hq⟩
  obtain ⟨x, hx⟩ := hq
  rw [active_ink hx]
  cases x with
  | some x =>
    rcases exposed_label hw he with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] <;> simp only [brick, chain, baseTile, ink, Option.elim_some] <;> omega
  | none =>
    have h := at_none hx
    subst q
    have hn : 1 ≤ (lanes f).length := by simp [lanes, piles]
    have hb := off_eq f
    rcases exposed_label hw he with ⟨_, _, _, h⟩ | ⟨c, rfl, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] <;> simp only [brick, chain, baseTile, ink, Option.elim_none] <;> try omega
    simp only [putVault, button, loc, Adj] at ha
    omega

private theorem vault_side_ne {f : CNF} {r c s d : ℕ} (hr : r < height f) (hc : c ≤ off f)
    (hs : s < height f) (hd : d < (panel f).length)
    (hp : ¬ Active f (putSide f r c)) (ha : Adj (putSide f r c) (putVault f s d)) :
    label (board f) (putSide f r c) ≠ label (board f) (putVault f s d) := by
  rw [brick_label hr hc hp, inside_label hs hd]
  simp only [putSide, putVault, Adj] at ha
  split_ifs at ha <;> have : s = r := by omega
  · subst s
    have he : d = 0 := by omega
    subst d
    have hw := panel_long f
    have hh := height_ge f
    simp only [vault, (panel_ends f).1, show 0 + 1 < (panel f).length by omega, ↓reduceIte,
      fill, chain, brick, baseTile]
    split_ifs <;> try omega
    intro h
    have := Nat.pair_eq_pair.mp (show Nat.pair r c = Nat.pair 0 2 by omega)
    omega
  · subst s
    have he : d = (panel f).length - 1 := by omega
    have hend := (panel_ends f).2
    rw [← he] at hend
    simp only [vault, hend, show ¬d + 1 < (panel f).length by omega, ↓reduceIte,
      fill, chain, brick, baseTile, spacer]
    split_ifs <;> try omega
    intro h
    have := Nat.pair_eq_pair.mp (show Nat.pair r c = Nat.pair 0 0 by omega)
    omega

private theorem board_separate (f : CNF) (p : Point) (hp : p ∈ cells (board f))
    (q : Point) (hq : q ∈ cells (board f)) (he : label (board f) p = label (board f) q) :
    ¬Adj p q := by
  intro ha
  by_cases hpa : Active f p
  · by_cases hqa : Active f q
    · obtain ⟨x, hx⟩ := hpa
      obtain ⟨y, hy⟩ := hqa
      exact active_ne hx hy ha he
    · exact wall_active_ne ⟨hq, hqa⟩ hpa (adj_swap ha) he.symm
  by_cases hqa : Active f q
  · exact wall_active_ne ⟨hp, hpa⟩ hqa ha he
  obtain ⟨r, hr, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩ := board_split hp <;>
    obtain ⟨s, hs, ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩⟩ := board_split hq
  · rw [brick_label hr hc hpa, brick_label hs hd hqa] at he
    unfold brick at he
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair r c = Nat.pair s d by omega)
    unfold Adj at ha; omega
  · exact vault_side_ne hr hc hs hd hpa ha he
  · exact vault_side_ne hs hd hr hc hqa (adj_swap ha) he.symm
  · rw [inside_label hr hc, inside_label hs hd] at he
    simp only [putVault, Adj] at ha
    rcases (show (r = s ∧ c + 1 = d) ∨ (r = s ∧ d + 1 = c) ∨
        (c = d ∧ r + 1 = s) ∨ (c = d ∧ s + 1 = r) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact vault_right hr hd he
    · exact vault_right hr hc he.symm
    · exact vault_down hs hc he
    · exact vault_down hr hc he.symm

/-! ### Multiplicities in the side columns -/

private theorem split_flat {X : Type} (l : List X) (a b : X → List ℕ) :
    (l.flatMap fun x => a x ++ b x).Perm (l.flatMap a ++ l.flatMap b) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    apply List.perm_iff_count.mpr
    intro z
    have h := ih.count_eq z
    simp only [List.flatMap_cons, List.count_append] at h ⊢
    omega

private theorem transpose_flat {X Y : Type} (l : List X) (k : List Y) (a : X → Y → List ℕ) :
    (l.flatMap fun x => k.flatMap (a x)).Perm (k.flatMap fun y => l.flatMap fun x => a x y) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact ((List.Perm.refl _).append ih).trans (split_flat k (a x)
      (fun y => xs.flatMap fun z => a z y)).symm

private theorem take_column {h : ℕ} (l : List ℕ) (hl : l.length ≤ h) :
    ((List.range h).flatMap fun r => if r < l.length then [l.getD r 0] else []) = l := by
  have he : List.range h = List.range l.length ++
      (List.range (h - l.length)).map (l.length + ·) := by
    simpa [Nat.add_sub_of_le hl] using (List.range_add (n := l.length) (m := h - l.length))
  rw [he, List.flatMap_append, List.flatMap_map]
  have hp : ((List.range l.length).flatMap fun r => if r < l.length then [l.getD r 0] else []) =
      (List.range l.length).map fun r => l.getD r 0 := by
    rw [← List.flatMap_singleton' ((List.range l.length).map fun r => l.getD r 0), List.flatMap_map]
    exact List.flatMap_congr fun r hr => by simp [List.mem_range.mp hr]
  rw [hp, map_getD_range]
  simp only [Nat.not_lt.mpr (Nat.le_add_right l.length _), ↓reduceIte]
  rw [show ((List.range (h - l.length)).flatMap fun _ => ([] : List ℕ)) = [] from
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl, List.append_nil]

private def occupiedPart (ls : List (List ℕ)) (r c : ℕ) :=
  if r < (ls.getD c []).length then [(ls.getD c []).getD r 0] else []

private def wallPart (ls : List (List ℕ)) (r c : ℕ) :=
  if r < (ls.getD c []).length then [] else if r + c = 0 then [] else [brick r c]

private def originPart (r c : ℕ) := if r + c = 0 then [brick 0 0] else []

private theorem side_row (ls : List (List ℕ)) (hl : ls.getD 0 [] = []) (r : ℕ) :
    ((List.range ls.length).map (side ls r)).Perm
      (((List.range ls.length).flatMap (occupiedPart ls r) ++
        (List.range ls.length).flatMap (wallPart ls r)) ++
        (List.range ls.length).flatMap (originPart r)) := by
  let cs := List.range ls.length
  refine List.Perm.trans ?_ (((split_flat cs (occupiedPart ls r)
    (wallPart ls r)).append_right _).trans (List.Perm.refl _))
  refine List.Perm.trans ?_ (split_flat cs (fun c => occupiedPart ls r c ++ wallPart ls r c)
    (originPart r))
  rw [← List.flatMap_singleton' ((List.range ls.length).map (side ls r)), List.flatMap_map]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro c _
  by_cases h : r + c = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp only [occupiedPart, wallPart, originPart, side, hl]; rfl
  by_cases hc : r < (ls.getD c []).length
  · simp only [side, wallPart, occupiedPart, originPart, hc, h, ↓reduceIte,
      List.getD_eq_getElem _ _ hc, List.append_nil]
  · simp only [side, wallPart, occupiedPart, originPart, hc, h, ↓reduceIte,
      List.getD_eq_default _ _ (Nat.le_of_not_lt hc), List.nil_append, List.append_nil]

private theorem columns_at (f : CNF) (c : ℕ) (hc : c < (columns f).length) :
    ((columns f).getD c []).length ≤ height f := by
  rw [show columns f = striped (lanes f) from rfl, striped_spec hc]
  split
  · by_cases hj : c / 2 < (lanes f).length
    · rw [List.length_map, List.getD_eq_getElem _ _ hj]
      have := lane_short hj; omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp
  · simp

private theorem left_perm (f : CNF) :
    ((List.range (height f)).flatMap fun r => (List.range (columns f).length).map
      (side (columns f) r)).Perm ((columns f).flatten ++ extra f ++ [brick 0 0]) := by
  let ls := columns f
  let rs := List.range (height f)
  let cs := List.range ls.length
  let part := fun (a : ℕ → ℕ → List ℕ) r => cs.flatMap (a r)
  have hl : ls.getD 0 [] = [] := by
    change (striped (lanes f)).getD 0 [] = []
    rw [striped_spec (by rw [striped_width]; omega)]; rfl
  have h1 : (rs.flatMap (part (occupiedPart ls))).Perm ls.flatten := by
    apply (transpose_flat rs cs (occupiedPart ls)).trans
    have he : (cs.map fun c => ls.getD c []) = ls := map_getD_range _ _
    have he' : (cs.flatMap fun c => rs.flatMap fun r => occupiedPart ls r c) =
        cs.flatMap (fun c => ls.getD c []) :=
      List.flatMap_congr fun c hc => take_column _ (columns_at f _ (List.mem_range.mp hc))
    rw [he']
    have hflat := congrArg List.flatten he
    rw [List.flatten_eq_flatMap, List.flatMap_map] at hflat
    exact List.Perm.of_eq hflat
  have h3 : rs.flatMap (part originPart) = [brick 0 0] := by
    have hw := columns_length f
    have hh := height_ge f
    have he : rs = 0 :: (List.range (height f - 1)).map Nat.succ := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ height f)] using
        List.range_succ_eq_map (n := height f - 1)
    have hc : cs = 0 :: (List.range (ls.length - 1)).map Nat.succ := by
      have hh : 1 ≤ ls.length := by dsimp [ls]; omega
      simpa [cs, Nat.sub_add_cancel hh] using List.range_succ_eq_map (n := ls.length - 1)
    simp [he, part, hc, originPart, List.flatMap_map]
  have hperm := List.Perm.flatMap_left rs (fun r _ => side_row ls hl r)
  apply hperm.trans
  apply (split_flat rs (fun r => part (occupiedPart ls) r ++ part (wallPart ls) r)
    (part originPart)).trans
  rw [h3]
  exact ((split_flat rs (part (occupiedPart ls)) (part (wallPart ls))).trans
    (h1.append_right _)).append_right _

private def census (f : CNF) :=
  let vs := List.range (names f).length
  let js := List.range f.length
  let ks := List.range (3 * f.length)
  vs.map select ++ vs.map release ++ vs.map (sign · true) ++ vs.map (sign · false) ++
    js.map test ++ js.map (fun j => token (3 * j)) ++ js.map (fun j => token (3 * j + 1)) ++
    js.map (fun j => token (3 * j + 2)) ++ ks.map send ++ ks.map receive

private theorem census_nodup (f : CNF) : (census f).Nodup := by
  have inj {a : ℕ → Tile} (h : Function.Injective a) (n : ℕ) :=
    (List.nodup_range (n := n)).map h
  simp only [census, List.nodup_append]
  repeat' first | apply And.intro | (apply inj; intro i j he; simp at he; omega)
  all_goals
    intro p hp q hq he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_append, List.mem_map] at hp
    grind

private theorem census_perm {f : CNF} (hf : Triples f) : (piles f).flatten.Perm (census f) := by
  rw [List.perm_ext_iff_of_nodup (pile_nodup _) (census_nodup _)]
  intro p
  rw [live_iff hf]
  cases p <;> simp only [Live, census, List.mem_append, List.mem_map, List.mem_range,
    reduceCtorEq, select.injEq, sign.injEq, release.injEq, test.injEq, send.injEq, receive.injEq,
    token.injEq, and_false, exists_false, false_or, or_false, exists_eq_right, or_assoc, or_self]
  case sign v b => cases b <;> simp
  case token k =>
    constructor
    · intro hk
      have hj : k / 3 < f.length := by omega
      rcases show k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2 by omega
        with h | h | h
      · exact .inl ⟨_, hj, h.symm⟩
      · exact .inr (.inl ⟨_, hj, h.symm⟩)
      · exact .inr (.inr ⟨_, hj, h.symm⟩)
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega

private theorem flatten_striped (ls : List (List (Option Tile))) :
    (striped ls).flatten = ls.flatten.map ink := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (l.map ink ++ (striped ls).flatten) = _
    rw [ih, List.flatten_cons, List.map_append]

private theorem columns_perm (f : CNF) : (columns f).flatten.Perm
    (((piles f).flatten.map (fun p => 6 * symbol p)) ++ [chain 0]) := by
  have hcons : ∃ l ls, piles f = l :: ls := by simp [piles]
  rw [show columns f = striped (lanes f) from rfl, flatten_striped, lanes]
  obtain ⟨l, ls, he⟩ := hcons
  have aux (xs : List (List Tile)) (k : ℕ) :
      ((xs.zipIdx (k + 1)).map fun x => x.1.map some ++ if x.2 = 0 then [none] else []).flatten =
        xs.flatten.map some := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, ih]
      simp
  rw [he, List.zipIdx_cons, List.map_cons, List.flatten_cons, aux ls 0]
  apply List.perm_iff_count.mpr
  intro z
  simp [List.count_append, List.count_cons, ink, Function.comp_def]

private def varsList (f : CNF) := (List.range (names f).length).map fun v => 6 * (3 * v)
private def testsList (f : CNF) := (List.range f.length).map fun j => 6 * (3 * j + 1)

private theorem count_columns {f : CNF} (hf : Triples f) (z : ℕ) :
    (columns f).flatten.count z = 4 * ((varsList f).count z + (testsList f).count z) +
      2 * (keys f).count z + [chain 0].count z := by
  rw [(columns_perm f).count_eq, List.count_append, ((census_perm hf).map _).count_eq]
  have a (j : ℕ) : (3 * j + 1) / 3 = j := by omega
  have b (j : ℕ) : (3 * j + 2) / 3 = j := by omega
  simp only [census, List.map_append, List.map_map, Function.comp_def, symbol, a, b,
    List.count_append, varsList, testsList, keys, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  omega

private theorem width_div {f : CNF} (hf : Triples f) : 12 ∣ (panel f).length := by
  have hm := (columns_perm f).length_eq
  rw [List.length_append, List.length_map, (census_perm hf).length_eq] at hm
  simp only [census, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil] at hm
  have hp := (left_perm f).length_eq
  have len {α β : Type} (l : List α) (n : ℕ) (a : α → ℕ → β) :
      (l.flatMap fun x => (List.range n).map (a x)).length = l.length * n := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [len, List.length_range, List.length_append, List.length_append, List.length_singleton] at hp
  have e : 4 ∣ height f * (columns f).length := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [panel_length]
  omega

/-! ### Counting the vault rows -/

private theorem range_join (a b : ℕ) (g : ℕ → ℕ) :
    (List.range (a + b)).map g =
      (List.range a).map g ++ (List.range b).map fun i => g (a + i) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

private def storeRow (f : CNF) (r : ℕ) :=
  (List.range (panel f).length).map (vault (height f) (panel f) r)

private theorem row_perm (f : CNF) (r : ℕ) :
    ((List.range ((columns f).length + (panel f).length)).map
      (pixel (height f) (columns f) (panel f) r)).Perm
    (((List.range (columns f).length).map (side (columns f) r)) ++ storeRow f r) := by
  have h := columns_length f
  have he := off_eq f
  have hw : (columns f).length = off f + 1 := by omega
  let drawRow := pixel (height f) (columns f) (panel f) r
  have h1 : (List.range (off f)).map drawRow = (List.range (off f)).map (side (columns f) r) := by
    apply List.map_congr_left
    intro c hc
    simp only [drawRow, pixel, show (columns f).length - 1 = off f from rfl,
      List.mem_range.mp hc, ↓reduceIte]
  have h2 : ((List.range (panel f).length).map fun c => drawRow (off f + c)) = storeRow f r := by
    apply List.map_congr_left
    intro c hc
    simp [drawRow, pixel, show (columns f).length - 1 = off f from rfl, List.mem_range.mp hc]
  have h3 : drawRow (off f + (panel f).length) = side (columns f) r (off f) := by
    simp [drawRow, pixel, show (columns f).length - 1 = off f from rfl]
  dsimp only [drawRow] at h3
  rw [show (columns f).length + (panel f).length = off f + (panel f).length + 1 by omega,
    List.range_succ, List.map_append, range_join, h1, h2, List.map_singleton, h3, hw,
    List.range_succ, List.map_append, List.map_singleton]
  apply List.perm_iff_count.mpr
  intro z
  simp only [List.count_append]; omega

private theorem board_perm (f : CNF) : (board f).flatten.Perm
    (((columns f).flatten ++ extra f ++ [brick 0 0]) ++
      (List.range (height f)).flatMap (storeRow f)) := by
  unfold board draw
  rw [List.flatten_eq_flatMap, List.flatMap_map]
  apply (List.Perm.flatMap_left _ (fun r _ => row_perm f r)).trans
  exact (split_flat _ (fun r => (List.range (columns f).length).map (side (columns f) r))
    (storeRow f)).trans ((left_perm f).append_right _)

private theorem repeat_row (g : ℕ → ℕ) (n : ℕ) (k : ℕ) (z : ℕ) :
    ((List.range (k * n)).map fun c => g (c % n)).count z = k * ((List.range n).map g).count z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, range_join, List.count_append, ih, Nat.succ_mul]
    have h : ((List.range n).map fun i => g ((k * n + i) % n)) = (List.range n).map g := by
      apply List.map_congr_left
      intro j hj
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hj)]
    rw [h]

private theorem count_top {f : CNF} (hf : Triples f) (z : ℕ) :
    (storeRow f 0).count z + (storeRow f 1).count z + (storeRow f 2).count z +
      (storeRow f 3).count z + [chain 0].count z =
      4 * ((List.range (panel f).length).map chain).count z + [brick 0 0].count z := by
  let w := (panel f).length
  let n := w / 2
  have hw : 9 ≤ w := panel_long f
  have hd : 12 ∣ w := width_div hf
  have hn : w = 2 * n := by dsimp [n]; omega
  have h0 : storeRow f 0 = (List.range w).map chain := rfl
  have h1 : [chain 0] ++ storeRow f 1 = (List.range w).map chain ++ [brick 0 0] := by
    have h : List.range w = List.range (w - 1) ++ [w - 1] := by
      rw [← List.range_succ, show (w - 1).succ = w by omega]
    have h' : List.range w = 0 :: (List.range (w - 1)).map Nat.succ := by
      rw [← List.range_succ_eq_map, Nat.sub_add_cancel (by omega)]
    unfold storeRow
    change [chain 0] ++ (List.range w).map _ = _
    conv => lhs; rw [h, List.map_append, List.map_singleton]
    conv => rhs; rw [h', List.map_cons, List.map_map]
    have hlast : vault (height f) (panel f) 1 (w - 1) = brick 0 0 := by
      simp [vault, show ¬w - 1 + 1 < (panel f).length by change ¬w - 1 + 1 < w; omega]
    rw [hlast]
    simp only [List.cons_append, List.nil_append]
    congr 2
    exact List.map_congr_left fun i hi => by
      have hlt := List.mem_range.mp hi
      have he : i + 1 < (panel f).length := by change i + 1 < w; omega
      simp [vault, he]
  have h2 : (storeRow f 2).count z = 2 * ((List.range n).map chain).count z := by
    have h := repeat_row chain n 2 z
    rw [← hn] at h
    exact h
  have h3 : (storeRow f 3).count z = 2 * ((List.range n).map fun j => chain (n + j)).count z := by
    have h := repeat_row (fun i => chain (n + i)) n 2 z
    rw [← hn] at h
    exact h
  have he : (List.range w).map chain =
      (List.range n).map chain ++ (List.range n).map (fun i => chain (n + i)) := by
    exact (congrArg (fun k => (List.range k).map chain) (show w = n + n by omega)).trans
      (range_join _ _ _)
  have hc := congrArg (List.count z) h1
  change _ = 4 * ((List.range w).map chain).count z + _
  rw [h0, he, List.count_append]
  rw [he, List.count_append, List.count_append, List.count_append] at hc
  omega

private def deck (f : CNF) (r : ℕ) := ((List.range ((panel f).length / 4)).map (fill r))
private def middle (f : CNF) := (List.range (height f - 9)).map (5 + ·)
private def feet (f : CNF) := (List.range ((panel f).length / 3)).flatMap fun j =>
  [baseTile j 0, baseTile j 1, baseTile j 2]

private theorem count_middle {f : CNF} (hf : Triples f) (z : ℕ) :
    ((middle f).flatMap (storeRow f)).count z = 4 * ((middle f).flatMap (deck f)).count z := by
  have hm (r) (hr : r ∈ middle f) : (storeRow f r).count z = 4 * (deck f r).count z := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hi' := List.mem_range.mp hi
    have h : 4 * ((panel f).length / 4) = (panel f).length := by
      have := width_div hf; omega
    have he := repeat_row (fill (5 + i)) ((panel f).length / 4) 4 z
    rw [h] at he
    unfold storeRow vault
    simp only [show 5 + i ≠ 0 by omega, show 5 + i ≠ 1 by omega,
      show 5 + i ≠ 2 by omega, show 5 + i ≠ 3 by omega, show 5 + i ≠ 4 by omega,
      show 5 + i < height f - 4 by omega, ↓reduceIte]
    exact he
  generalize middle f = l at hm ⊢
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append,
      hm r (by simp), ih (fun x hx => hm _ (by simp [hx]))]
    omega

private theorem three_range (n : ℕ) : List.range (3 * n) =
    (List.range n).flatMap fun j => [3 * j, 3 * j + 1, 3 * j + 2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.range_succ (n := n), List.flatMap_append, ih]
    rfl

private def baseRows (f : CNF) := (List.range 4).map (height f - 4 + ·)

private theorem count_feet {f : CNF} (hf : Triples f) (z : ℕ) :
    ((baseRows f).flatMap (storeRow f)).count z = 4 * (feet f).count z := by
  let block := fun r j => ([0, 1, 2] : List ℕ).map fun k =>
    baseTile j (bottom.getD (3 * r + k) 0)
  let js := List.range ((panel f).length / 3)
  have row (r : ℕ) : storeRow f (height f - 4 + r) = js.flatMap (block r) := by
    have hh := height_ge f
    let s := height f - 4 + r
    have hs : 5 < s := by dsimp [s]; omega
    have hv (c : ℕ) : vault (height f) (panel f) (height f - 4 + r) c =
        baseTile (c / 3) (bottom.getD (3 * r + c % 3) 0) := by
      change vault _ _ s c = _
      simp only [vault, show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega,
        show s ≠ 3 by omega, show s ≠ 4 by omega, show ¬ s < height f - 4 by dsimp [s]; omega,
        ↓reduceIte]
      rw [show s - (height f - 4) = r by dsimp [s]; omega]
    have hrange : List.range (panel f).length =
        js.flatMap (fun j => [3 * j, 3 * j + 1, 3 * j + 2]) := by
      have hd := width_div hf
      exact (congrArg List.range
        (show (panel f).length = 3 * ((panel f).length / 3) by omega)).trans
        (three_range _)
    rw [storeRow, hrange, List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    simp only [List.map_cons, List.map_nil, hv, block,
      show 3 * j / 3 = j by omega, show (3 * j + 1) / 3 = j by omega,
      show (3 * j + 2) / 3 = j by omega, show 3 * j % 3 = 0 by omega,
      show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 2) % 3 = 2 by omega]
  have he : (baseRows f).flatMap (storeRow f) =
      (List.range 4).flatMap (fun r => js.flatMap (block r)) := by
    rw [baseRows, List.flatMap_map]
    exact List.flatMap_congr fun r _ => row r
  rw [he, (transpose_flat (List.range 4) js block).count_eq]
  have single (j : ℕ) : ((List.range 4).flatMap (fun r => block r j)).count z =
      4 * [baseTile j 0, baseTile j 1, baseTile j 2].count z := by
    change [baseTile j 2, baseTile j 1, baseTile j 2, baseTile j 0, baseTile j 2, baseTile j 0,
      baseTile j 1, baseTile j 0, baseTile j 1,
      baseTile j 2, baseTile j 1, baseTile j 0].count z = _
    simp only [List.count_cons, List.count_nil]; omega
  change _ = 4 * (js.flatMap fun j => [baseTile j 0, baseTile j 1, baseTile j 2]).count z
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append, single, ih]
    omega

private def palette (f : CNF) :=
  varsList f ++ testsList f ++ keys f ++ (List.range (panel f).length).map chain ++
    (brick 0 0 :: extra f) ++ (middle f).flatMap (deck f) ++ feet f ++ [spacer]

private theorem tagged_join {l k : List ℕ} {tag : ℕ} (hl : l.Nodup) (hk : k.Nodup)
    (h1 : ∀ x ∈ l, x % 6 < tag) (h2 : ∀ x ∈ k, x % 6 = tag) :
    (l ++ k).Nodup ∧ ∀ x ∈ l ++ k, x % 6 < tag + 1 := by
  refine ⟨List.nodup_append.mpr ⟨hl, hk, ?_⟩, ?_⟩
  · rintro x hx y hy rfl
    exact (h1 _ hx).ne (h2 _ hy)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (h1 x h).trans (by omega)
    · rw [h2 x h]; omega

private theorem palette_nodup (f : CNF) : (palette f).Nodup := by
  let game := varsList f ++ testsList f ++ keys f
  have ng : game.Nodup := by
    have n1 : (varsList f).Nodup := List.nodup_range.map (by intro a b he; dsimp at he; omega)
    have n2 : (testsList f).Nodup := List.nodup_range.map (by intro a b he; dsimp at he; omega)
    have n3 : (keys f).Nodup := List.nodup_range.map (by intro a b he; dsimp at he; omega)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n1, n2, ?_⟩, n3, ?_⟩
    · rintro _ hx _ hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      omega
    · intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hx | hx <;>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx <;> omega
  have tg : ∀ x ∈ game, x % 6 < 1 := by
    intro x hx
    simp only [game, List.mem_append] at hx
    rcases hx with (hx | hx) | hx <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx <;> omega
  have nc : ((List.range (panel f).length).map chain).Nodup :=
    List.nodup_range.map (by intro x y h; unfold chain at h; omega)
  have nw : (brick 0 0 :: extra f).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (extra_ink h).2 rfl, extra_nodup f⟩
  have nm : ((middle f).flatMap (deck f)).Nodup := by
    have h : (middle f).Nodup := List.nodup_range.map (by intro x y he; dsimp at he; omega)
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => List.nodup_range.map (fun _ _ he => (fill_inj he).2), h.imp ?_⟩
    intro i j hn p hi hj
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, h⟩ := List.mem_map.mp hj
    exact hn (fill_inj h).1.symm
  have nf : (feet f).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      simp [List.nodup_cons]
      grind [base_inj]
    · apply List.nodup_range.imp
      intro i j hn p hx hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with h | h | h <;> exact hn (base_inj h).1
  have hc := tagged_join ng nc tg (by
    intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; unfold chain; omega)
  have hw := tagged_join hc.1 nw hc.2 (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · decide
    · exact (extra_ink h).1)
  have hm := tagged_join hw.1 nm hw.2 (by
    intro x hx
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    unfold fill; omega)
  have hh := tagged_join hm.1 nf hm.2 (by
    intro x hx
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> unfold baseTile <;> omega)
  exact (tagged_join hh.1 (List.nodup_singleton spacer) hh.2 (by simp [spacer])).1

private theorem count_board {f : CNF} (hf : Triples f) (z : ℕ) :
    (board f).flatten.count z = 4 * (palette f).count z := by
  have hh := height_ge f
  have hmid : List.range (height f) = [0, 1, 2, 3, 4] ++ middle f ++ baseRows f := by
    have h := List.range_add (n := height f - 4) (m := 4)
    have he := List.range_add (n := 5) (m := height f - 9)
    rw [show 5 + (height f - 9) = height f - 4 by omega] at he
    rw [Nat.sub_add_cancel (by omega), he] at h
    exact h
  have hface : storeRow f 4 = panel f := map_getD_range (panel f) 0
  have hf' : (storeRow f 4).count z = 3 * (extra f).count z +
      2 * ([brick 0 0].count z + (keys f).count z) + 4 * [spacer].count z := by
    rw [hface]
    change (face (extra f) (keys f)).count z = _
    simp only [face, half, List.count_append, List.count_cons, List.count_nil]; omega
  have ht := count_top hf z
  rw [(board_perm f).count_eq z, hmid]
  have hb : brick 0 0 :: extra f = [brick 0 0] ++ extra f := rfl
  simp only [palette, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.count_append,
    List.count_nil, count_columns hf, count_middle hf, count_feet hf, hb]
  omega

private theorem four_copies (f : CNF) (hf : Triples f) (z : ℕ) (hz : z ∈ (board f).flatten) :
    (board f).flatten.count z = 4 := by
  have h := (List.count_pos_iff.mpr hz)
  have := List.nodup_iff_count_le_one.mp (palette_nodup f) z
  rw [count_board hf] at h ⊢
  omega

/-! ### Combining the play and the cleanup -/

-- After the play the only non-wall tile left is the button. Its column
-- is clear to the outside, like all the others awaiting cleanup.
private def Played (f : CNF) (p : Point) := ∃ x, At f p (some x)

open Classical in
private noncomputable def rest (f : CNF) := (cells (board f)).filter fun p => ¬ Played f p

private theorem mem_rest {f : CNF} {p : Point} :
    p ∈ rest f ↔ p ∈ cells (board f) ∧ ¬ Played f p := by simp [rest]

private theorem append_cleanup {f : CNF} (hf : Triples f) {t : Tile → ℕ}
    (ho : ∀ l ∈ piles f, l.Pairwise (fun p q => t p < t q))
    (hp : ∀ p, Live f p → Matched f t p) {u : Point → ℕ} (hu : Clock (board f) (rest f) u) :
    ShisenShoFeasible (board f) := by
  classical
  let offset := ((piles f).flatten.map t).sum + 1
  let time := fun p => if h : Played f p then t h.choose else offset + u p
  have stamp_at {p : Point} {x : Tile} (hx : At f p (some x)) : time p = t x := by
    have h : Played f p := ⟨x, hx⟩
    have heq := Option.some.inj (at_unique h.choose_spec hx)
    simp [time, h, heq]
  have after {p : Point} (h : ¬ Played f p) : time p = offset + u p := by simp [time, h]
  have early {p : Point} (h : Played f p) : time p < offset := by
    obtain ⟨x, hx⟩ := h
    rw [stamp_at hx]
    have hm := (live_iff hf x).mpr ((at_spec hf _).mp ⟨_, hx⟩)
    exact Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) (t x)
      (List.mem_map_of_mem hm))
  have top {p : Point} (h : Played f p) :
      Top (fun q => q ∈ cells (board f) ∧ time p ≤ time q) p := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨j, hj, r, hr, rfl, rfl⟩ := at_iff_some.mp hx
    rintro ⟨y, c⟩ ⟨hy, hle⟩ he
    have hy0 := (board_mem.mp hy).1
    simp only [loc] at he hy0 ⊢
    by_contra! hlt
    have hs : y.toNat < r := by omega
    have hy' : At f (y, c) (some ((piles f)[j][y.toNat]'(hs.trans hr))) :=
      at_iff_some.mpr ⟨j, hj, _, hs.trans hr, by simp [loc, he, Int.toNat_of_nonneg hy0], rfl⟩
    rw [stamp_at hx, stamp_at hy'] at hle
    exact hle.not_gt (List.pairwise_iff_getElem.mp (ho _ (List.getElem_mem hj)) _ _ _ _ hs)
  refine (feasible_iff_clock _).mpr ⟨time, fun p hpc => ?_⟩
  by_cases h : Played f p
  · obtain ⟨x, hx⟩ := h
    have hl : Live f x := (at_spec hf _).mp ⟨_, hx⟩
    obtain ⟨y, hy, hn, he, hte, huniq⟩ := hp x hl
    obtain ⟨q, hq⟩ := (at_spec hf (some y)).mpr hy
    have hne : q ≠ p := by rintro rfl; exact hn (Option.some.inj (at_unique hq hx))
    have eq : time q = time p := by rw [stamp_at hq, stamp_at hx, hte]
    refine ⟨q, active_inside ⟨_, hq⟩, hne, ?_, eq, ?_, ?_⟩
    · rw [active_ink hq, active_ink hx]; simp [ink, he]
    · intro r _ hrt
      have hr : Played f r := by
        by_contra hn
        have := early (p := p) ⟨_, hx⟩
        rw [after hn] at hrt; omega
      obtain ⟨z, hz⟩ := hr
      rw [stamp_at hz, stamp_at hx] at hrt
      rcases huniq z ((at_spec hf _).mp ⟨_, hz⟩) hrt with rfl | rfl
      · exact .inl (at_injective hz hx)
      · exact .inr (at_injective hz hq)
    · exact tops_connectable_outside (fun z hz => (board_mem.mp hz.1).1)
        (top ⟨_, hx⟩) (by rw [← eq]; exact top ⟨_, hq⟩)
  · obtain ⟨q, hq, hn, he, hte, huniq, hco⟩ := hu p (mem_rest.mpr ⟨hpc, h⟩)
    have hq' := mem_rest.mp hq
    refine ⟨q, hq'.1, hn, he, by rw [after hq'.2, after h, hte], ?_, ?_⟩
    · intro r hr ht
      have hn' : ¬ Played f r := fun ha => by have := early ha; rw [after h] at ht; omega
      exact huniq _ (mem_rest.mpr ⟨hr, hn'⟩) (by rw [after h, after hn'] at ht; omega)
    · have occ : (fun r => r ∈ cells (board f) ∧ time p ≤ time r) =
          (fun r => r ∈ rest f ∧ u p ≤ u r) := by
        funext r
        simp only [mem_rest, after h]
        by_cases hr : Played f r
        · have := early hr; simp [hr, show ¬ offset + u p ≤ time r by omega]
        · simp [hr, after hr]
      rwa [occ]

/-! ### Clearing a region by successively exposing pairs -/

private inductive Clear (i : ShisenShoInstance) : (Point → Prop) → Prop where
  | empty {p} (h : ∀ x, ¬p x) : Clear i p
  | step {p q} (a b : Point) (hn : a ≠ b) (he : label i a = label i b)
      (hp : ∀ x, p x ↔ x = a ∨ x = b ∨ q x) (ha : ¬q a) (hb : ¬q b)
      (hc : Connectable q a b) (h : Clear i q) : Clear i p

private theorem clear_clock {i : ShisenShoInstance} {P : Point → Prop} (h : Clear i P)
    {l : List Point} (hl : ∀ x, x ∈ l ↔ P x) : ∃ t, Clock i l t := by
  classical
  induction h generalizing l with
  | empty h => exact ⟨fun _ => 0, fun p hp => (h p ((hl p).mp hp)).elim⟩
  | @step p q a b hn he hp ha hb hc _ ih =>
    have sub (x) : x ∈ l ↔ x = a ∨ x = b ∨ q x := (hl x).trans (hp x)
    obtain ⟨u, hu⟩ := ih (l := l.filter fun x => q x) (by
      intro x; simp only [List.mem_filter, decide_eq_true_eq, sub]; tauto)
    have mem (x) : x ∈ l.filter (fun y => q y) ↔ q x := by
      simp only [List.mem_filter, decide_eq_true_eq, sub]; tauto
    let t := fun x => if q x then u x + 1 else 0
    have occ : (fun x => x ∈ l ∧ 0 ≤ t x) = (fun x => x = a ∨ x = b ∨ q x) := by
      funext x; simp [sub]
    have hc' : Connectable (fun x => x ∈ l ∧ 0 ≤ t x) a b := by
      obtain ⟨x, y, hx, hy, hz, hf⟩ := hc
      rw [occ]
      refine ⟨x, y, hx, hy, hz, fun z hza hzb hzc ht => ?_⟩
      exact hf z hza hzb hzc ((ht.resolve_left hzb).resolve_left hzc)
    have hz (x) (hx : x ∈ l) (ht : t x = 0) : x = a ∨ x = b := by
      rcases (sub _).mp hx with h | h | h
      · exact .inl h
      · exact .inr h
      · simp [t, h] at ht
    refine ⟨t, fun x hx => ?_⟩
    rcases (sub _).mp hx with h | h | h
    · subst x
      refine ⟨b, (sub _).mpr (by simp), hn.symm, he.symm, by simp [t, ha, hb], ?_, ?_⟩
      · rw [show t a = 0 by simp [t, ha]]; exact hz
      · rw [show t a = 0 by simp [t, ha]]; exact hc'
    · subst x
      refine ⟨a, (sub _).mpr (by simp), hn, he, by simp [t, ha, hb], ?_, ?_⟩
      · rw [show t b = 0 by simp [t, hb]]; exact fun r hr hr' => (hz r hr hr').symm
      · rw [show t b = 0 by simp [t, hb]]; exact connect_rev hc'
    · obtain ⟨y, hy, hne, heq, hte, huniq, hco⟩ := hu x ((mem x).mpr h)
      have hy' := (mem y).mp hy
      refine ⟨y, List.mem_of_mem_filter hy, hne, heq, by simp [t, h, hy', hte], ?_, ?_⟩
      · intro r _ hr
        by_cases hq : q r
        · exact huniq r ((mem _).mpr hq) (by simpa [t, h, hq] using hr)
        · simp [t, hq, h] at hr
      · have ho : (fun r => r ∈ l ∧ t x ≤ t r) =
            (fun r => r ∈ l.filter (fun z => q z) ∧ u x ≤ u r) := by
          funext r
          by_cases hq : q r <;> simp [sub, t, h, hq]
        rwa [ho]

private abbrev Mask := ℕ → ℕ → Prop

private def remArea (f : CNF) (ss : List ℕ) (v : Mask) (p : Point) :=
  (∃ r < height f, ∃ c ≤ off f, p = putSide f r c ∧ brick r c ∈ ss) ∨
    (∃ r < height f, ∃ c < (panel f).length, p = putVault f r c ∧ v r c)

private def Peel (f : CNF) (ss : List ℕ) (v : Mask) := Clear (board f) (remArea f ss v)

private theorem rem_nonneg {f : CNF} {ss : List ℕ} {v : Mask} (p) (hp : remArea f ss v p) :
    0 ≤ p.1 := by
  rcases hp with ⟨r, _, c, _, rfl, _⟩ | ⟨r, _, c, _, rfl, _⟩ <;> simp [putSide, putVault]

private theorem put_sep {f : CNF} {r c s d : ℕ} (hd : d < (panel f).length) :
    (putSide f r c).2 ≠ (putVault f s d).2 := by
  simp only [putSide, putVault]; split <;> omega

private theorem put_inj {f : CNF} {r c s d : ℕ}
    : putVault f r c = putVault f s d ↔ r = s ∧ c = d := by
  simp [putVault]

private theorem vault_rem {f : CNF} {ss : List ℕ} {v : Mask} {r c : ℕ}
    (hr : r < height f) (hc : c < (panel f).length) :
    remArea f ss v (putVault f r c) ↔ v r c := by
  constructor
  · rintro (⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, hv⟩)
    · exact (put_sep hc (congrArg Prod.snd he.symm)).elim
    · obtain ⟨rfl, rfl⟩ := put_inj.mp he; exact hv
  · exact fun h => .inr ⟨_, hr, _, hc, rfl, h⟩

private def Ahead (v : Mask) (r c : ℕ) := ∀ i, v i c → r ≤ i

private theorem vault_top {f : CNF} {ss : List ℕ} {v : Mask} {r c : ℕ}
    (hc : c < (panel f).length) (ht : Ahead v r c) : Top (remArea f ss v) (putVault f r c) := by
  rintro p (⟨_, _, _, _, rfl, _⟩ | ⟨s, _, d, _, rfl, h⟩) he
  · exact (put_sep hc he).elim
  · have he : d = c := by simpa [putVault] using he
    change (r : ℤ) ≤ (s : ℤ)
    subst d; exact_mod_cast ht s h

private theorem peel_vault {f : CNF} {ss : List ℕ} {v u : Mask}
    (r c s d : ℕ) (hr : r < height f) (hc : c < (panel f).length)
    (hs : s < height f) (hd : d < (panel f).length) (hn : ¬(r = s ∧ c = d))
    (he : vault (height f) (panel f) r c = vault (height f) (panel f) s d)
    (step : ∀ i < height f, ∀ j < (panel f).length,
      v i j ↔ i = r ∧ j = c ∨ i = s ∧ j = d ∨ u i j)
    (ha : ¬u r c) (hb : ¬u s d)
    (path : Connectable (remArea f ss u) (putVault f r c) (putVault f s d))
    (h : Peel f ss u) : Peel f ss v := by
  refine Clear.step _ _ (mt put_inj.mp hn) ((inside_label hr hc).trans
    (he.trans (inside_label hs hd).symm)) ?_ (mt (vault_rem hr hc).mp ha)
    (mt (vault_rem hs hd).mp hb) path h
  intro p
  constructor
  · rintro (hm | ⟨i, hi, j, hj, rfl, h⟩)
    · exact .inr (.inr (.inl hm))
    rcases (step i hi j hj).mp h with a | b | g
    · exact .inl (put_inj.mpr a)
    · exact .inr (.inl (put_inj.mpr b))
    · exact .inr (.inr (.inr ⟨i, hi, j, hj, rfl, g⟩))
  · rintro (rfl | rfl | hm | ⟨i, hi, j, hj, rfl, h⟩)
    · exact (vault_rem hr hc).mpr ((step _ hr _ hc).mpr (by simp))
    · exact (vault_rem hs hd).mpr ((step _ hs _ hd).mpr (by simp))
    · exact .inl hm
    · exact (vault_rem hi hj).mpr ((step _ hi _ hj).mpr (.inr (.inr h)))

private theorem peel_tops {f : CNF} {ss : List ℕ} {v u : Mask}
    (r c s d : ℕ) (hr : r < height f) (hc : c < (panel f).length)
    (hs : s < height f) (hd : d < (panel f).length) (hn : ¬(r = s ∧ c = d))
    (he : vault (height f) (panel f) r c = vault (height f) (panel f) s d)
    (step : ∀ i < height f, ∀ j < (panel f).length,
      v i j ↔ i = r ∧ j = c ∨ i = s ∧ j = d ∨ u i j)
    (ha : ¬u r c) (hb : ¬u s d) (ta : Ahead u r c) (tb : Ahead u s d)
    (h : Peel f ss u) : Peel f ss v :=
  peel_vault r c s d hr hc hs hd hn he step ha hb
    (tops_connectable_outside rem_nonneg (vault_top hc ta) (vault_top hd tb)) h

/-! ### Removing repeated rows from the top -/

private theorem peel_equiv {f : CNF} {ss : List ℕ} {v u : Mask} (h : Peel f ss u)
    (he : ∀ i < height f, ∀ j < (panel f).length, v i j ↔ u i j) : Peel f ss v := by
  have h' : remArea f ss v = remArea f ss u := by
    funext p
    unfold remArea
    apply propext
    exact or_congr_right (exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
      and_congr_right fun hj => and_congr_right fun _ => he i hi j hj)
  unfold Peel at *
  rwa [h']

private theorem backwards (P : ℕ → Prop) (n : ℕ) (last : P n)
    (step : ∀ k < n, P (k + 1) → P k) : P 0 := by
  induction n with
  | zero => exact last
  | succ n ih => exact ih (step n (by omega) last) (fun k hk => step k (by omega))

private def suffix (r k : ℕ) : Mask := fun i j => r < i ∨ (i = r ∧ k ≤ j)

private theorem twin_row {f : CNF} {ss : List ℕ} (r x m : ℕ) (hr : r < height f)
    (hw : (panel f).length = x + 2 * m)
    (matchRow : ∀ k < m, vault (height f) (panel f) r (x + k) =
      vault (height f) (panel f) r (x + m + k))
    (h : Peel f ss (suffix (r + 1) 0)) : Peel f ss (suffix r x) := by
  let u := fun k i j => r < i ∨ (i = r ∧ ((x + k ≤ j ∧ j < x + m) ∨ x + m + k ≤ j))
  have last : Peel f ss (u m) := by
    apply peel_equiv h
    intro i hi j hj; simp only [u, suffix]; omega
  have step (k) (hk : k < m) (ht : Peel f ss (u (k + 1))) : Peel f ss (u k) := by
    refine peel_tops r (x + k) r (x + m + k) hr (by omega) hr (by omega) (by omega)
      (matchRow k hk) ?_ ?_ ?_ ?_ ?_ ht
    all_goals simp only [Ahead, u]; intros; omega
  apply peel_equiv (backwards (fun k => Peel f ss (u k)) m last step)
  intro i hi j hj; simp only [u, suffix]; omega

private theorem peel_middle {f : CNF} (hf : Triples f)
    (h : Peel f [] (suffix (height f - 4) 0)) : Peel f [] (suffix 5 0) := by
  have hh := height_ge f
  have hd := width_div hf
  have hw := panel_long f
  let m := (panel f).length / 4
  have he : (panel f).length = 0 + 2 * (2 * m) := by dsimp [m]; omega
  apply backwards (fun k => Peel f [] (suffix (5 + k) 0)) (height f - 9)
  · rwa [show 5 + (height f - 9) = height f - 4 by omega]
  intro k hk ht
  refine twin_row _ _ _ (by omega) he ?_ ht
  intro c _
  simp only [vault, show 5 + k ≠ 0 by omega, show 5 + k ≠ 1 by omega, show 5 + k ≠ 2 by omega,
    show 5 + k ≠ 3 by omega, show 5 + k ≠ 4 by omega, show 5 + k < height f - 4 by omega,
    ↓reduceIte, zero_add]
  rw [Nat.add_comm (2 * m), Nat.add_mul_mod_self_right]

private theorem peel_panel_half (f : CNF) (h : Peel f [] (suffix 5 0)) :
    Peel f [] (suffix 4 (extra f).length) := by
  let s := extra f
  let b := half s (keys f)
  have he : panel f = s ++ b ++ b := rfl
  have hw : (panel f).length = s.length + 2 * b.length := by
    rw [he, List.length_append, List.length_append]; omega
  refine twin_row 4 s.length b.length (by have := height_ge f; omega) hw ?_ h
  intro k hk
  change (panel f).getD (s.length + k) 0 = (panel f).getD (s.length + b.length + k) 0
  rw [he, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
    List.getElem_append_right (by simp)]
  simp

private theorem peel_chain_rows {f : CNF} (hf : Triples f) (h : Peel f (extra f) (suffix 4 0)) :
    Peel f (extra f) (suffix 2 0) := by
  let m := (panel f).length / 2
  have hd := width_div hf
  have he : (panel f).length = 0 + 2 * m := by dsimp [m]; omega
  have hh := height_ge f
  refine twin_row 2 0 m (by omega) he ?_ (twin_row 3 0 m (by omega) he ?_ h)
  all_goals
    intro k hk
    simp [vault, Nat.add_mod_left, m]

/-! ### Matching the side columns against the vault -/

private theorem brick_inj {r c s d : ℕ} (he : brick r c = brick s d) : r = s ∧ c = d := by
  unfold brick at he; exact Nat.pair_eq_pair.mp (by omega)

private theorem side_column {f : CNF} {r c s d : ℕ} (hc : c ≤ off f) (hd : d ≤ off f)
    (he : (putSide f r c).2 = (putSide f s d).2) : c = d := by
  simp only [putSide] at he
  split_ifs at he <;> omega

private theorem side_vault {f : CNF} {ss : List ℕ} {u v : Mask} (r c s d : ℕ)
    (hr : r < height f) (hc : c ≤ off f) (hs : s < height f) (hd : d < (panel f).length)
    (he : label (board f) (putSide f r c) = vault (height f) (panel f) s d)
    (step : ∀ i < height f, ∀ j < (panel f).length, v i j ↔ i = s ∧ j = d ∨ u i j)
    (ha : ∀ i, brick i c ∈ ss → r < i) (hb : ¬ u s d) (ht : Ahead u s d)
    (h : Peel f ss u) : Peel f (brick r c :: ss) v := by
  have top : Top (remArea f ss u) (putSide f r c) := by
    rintro p (⟨i, _, j, hj, rfl, hi⟩ | ⟨i, _, j, hj, rfl, _⟩) hcol
    · have := side_column hj hc hcol
      subst j
      simpa [putSide] using (ha i hi).le
    · exact (put_sep hj hcol.symm).elim
  refine Clear.step (putSide f r c) (putVault f s d) (fun eq => put_sep hd (congrArg Prod.snd eq))
    (he.trans (inside_label hs hd).symm) ?_ ?_ (mt (vault_rem hs hd).mp hb)
    (tops_connectable_outside rem_nonneg top (vault_top hd ht)) h
  · intro x
    constructor
    · rintro (⟨i, hi, j, hj, rfl, hx⟩ | ⟨i, hi, j, hj, rfl, hx⟩)
      · rcases List.mem_cons.mp hx with h | h
        · obtain ⟨rfl, rfl⟩ := brick_inj h; exact .inl rfl
        · exact .inr (.inr (.inl ⟨_, hi, _, hj, rfl, h⟩))
      · rcases (step _ hi _ hj).mp hx with h | h
        · exact .inr (.inl (put_inj.mpr h))
        · exact .inr (.inr ((vault_rem hi hj).mpr h))
    · rintro (rfl | rfl | ⟨i, hi, j, hj, rfl, hx⟩ | ⟨i, hi, j, hj, rfl, hx⟩)
      · exact .inl ⟨_, hr, _, hc, rfl, .head _⟩
      · exact (vault_rem hs hd).mpr ((step _ hs _ hd).mpr (by simp))
      · exact .inl ⟨_, hi, _, hj, rfl, .tail _ hx⟩
      · exact (vault_rem hi hj).mpr ((step _ hi _ hj).mpr (.inr hx))
  · rintro (⟨i, _, j, hj, eq, hx⟩ | ⟨i, _, j, hj, eq, _⟩)
    · have := side_column hc hj (congrArg Prod.snd eq)
      have hri : r = i := by simpa [putSide] using congrArg Prod.fst eq
      subst j i
      exact (lt_irrefl r) (ha r hx)
    · exact put_sep hj (congrArg Prod.snd eq)

private theorem spare_order (f : CNF) : (extra f).Pairwise (fun x y =>
    ∀ r s c, x = brick r c → y = brick s c → r < s) := by
  let row := fun r => (List.range (columns f).length).flatMap (wallPart (columns f) r)
  have hm {x r} (h : x ∈ row r) : ∃ c, x = brick r c := by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
    exact ⟨c, by unfold wallPart at hc; split_ifs at hc <;> grind⟩
  have hn := extra_nodup f
  change ((List.range (height f)).flatMap row).Nodup at hn
  change ((List.range (height f)).flatMap row).Pairwise _
  rw [List.nodup_flatMap] at hn
  rw [List.pairwise_flatMap]
  constructor
  · intro r hr
    apply (hn.1 r hr).pairwise_of_forall_ne
    intro x hx y hy hne i j c ex ey
    obtain ⟨a, ha⟩ := hm hx
    obtain ⟨b, hb⟩ := hm hy
    obtain ⟨_, rfl⟩ := brick_inj (ha.symm.trans ex)
    obtain ⟨_, rfl⟩ := brick_inj (hb.symm.trans ey)
    exact (hne (ha.trans hb.symm)).elim
  · apply List.pairwise_lt_range.imp
    intro r s hrs x hx y hy i j c ex ey
    obtain ⟨a, ha⟩ := hm hx
    obtain ⟨b, hb⟩ := hm hy
    have := (brick_inj (ha.symm.trans ex)).1
    have := (brick_inj (hb.symm.trans ey)).1
    omega

private theorem spare_label {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c < (columns f).length)
    (he : ((columns f).getD c []).length ≤ r) : label (board f) (putSide f r c) = brick r c := by
  rw [side_label hr (by rw [off]; omega), side, List.getD_eq_default _ _ he]

private theorem peel_spare (f : CNF) (h : Peel f [] (suffix 4 (extra f).length)) :
    Peel f (extra f) (suffix 4 0) := by
  let P := fun k => Peel f ((extra f).drop k) (suffix 4 k)
  change P 0
  apply backwards P (extra f).length (by simpa [P] using h)
  intro k hk ht
  obtain ⟨r, hr, c, hc, he, _, hkey⟩ := spare_spec.mp (show (extra f)[k] ∈ extra f from
    List.getElem_mem hk)
  have hh := height_ge f
  have hl := panel_length f
  have hd : k < (panel f).length := by omega
  have hc' : c ≤ off f := by rw [off]; omega
  rw [List.mem_range] at hr
  unfold P
  rw [List.drop_eq_getElem_cons hk, hkey]
  refine side_vault r c 4 k hr hc' (by omega) hd ?_ ?_ ?_ ?_ ?_ ht
  · rw [spare_label hr hc he]
    change brick r c = (face (extra f) (keys f)).getD k 0
    rw [face, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left hk, hkey]
  · intro i hi j hj; unfold suffix; omega
  · intro i hi
    have hdrop := (spare_order f).sublist (List.drop_sublist k (extra f))
    rw [List.drop_eq_getElem_cons hk, List.pairwise_cons] at hdrop
    exact hdrop.1 _ hi r i c hkey rfl
  · unfold suffix; omega
  · intro i hi; unfold suffix at hi; omega

/-! ### The last four rows -/

-- The two middle pairs in a bottom block turn at the empty square
-- immediately to the right of their first endpoint.
private theorem corner {o : Point → Prop} (x y : ℤ) (h : ¬o (x, y + 1)) :
    Connectable o (x, y) (x + 1, y + 1) := by
  refine ⟨(x, y + 1), (x, y + 1), .inl rfl, .inl rfl, .inr rfl, ?_⟩
  intro q hq ha hb
  rw [Ne, Prod.ext_iff] at ha hb
  simp only [OnSegment] at hq
  have he : q = (x, y + 1) := by ext <;> simp <;> omega
  rwa [he]

private theorem vault_corner {f : CNF} {ss : List ℕ} {v : Mask} (r c : ℕ)
    (hr : r < height f) (hc : c + 1 < (panel f).length) (h : ¬v r (c + 1)) :
    Connectable (remArea f ss v) (putVault f r c) (putVault f (r + 1) (c + 1)) := by
  have hn := mt (vault_rem (ss := ss) hr hc).mp h
  simpa only [putVault, Nat.cast_add, Nat.cast_one, add_assoc] using
    corner (o := remArea f ss v) r ((off f + c : ℕ) : ℤ)
      (by simpa only [putVault, Nat.cast_add, Nat.cast_one, add_assoc] using hn)

-- The suffix to the right of this block remains full. Within the block
-- `k` says how many of its six pairs have been removed.
private def blockMask (b j k : ℕ) : Mask := fun r c =>
  (b ≤ r ∧ j + 3 ≤ c) ∨
  (k ≤ 0 ∧ r = b ∧ (c = j ∨ c = j + 2)) ∨
  (k ≤ 1 ∧ r = b + 1 ∧ (c = j ∨ c = j + 2)) ∨
  (k ≤ 2 ∧ (r = b ∧ c = j + 1 ∨ r = b + 2 ∧ c = j + 2)) ∨
  (k ≤ 3 ∧ (r = b + 2 ∧ c = j + 1 ∨ r = b + 3 ∧ c = j + 2)) ∨
  (k ≤ 4 ∧ (r = b + 2 ∧ c = j ∨ r = b + 3 ∧ c = j + 1)) ∨
  (k ≤ 5 ∧ (r = b + 1 ∧ c = j + 1 ∨ r = b + 3 ∧ c = j))

private theorem block_label (f : CNF) (j r c : ℕ) (hc : c < 3) :
    vault (height f) (panel f) (height f - 4 + r) (3 * j + c) =
      baseTile j (bottom.getD (3 * r + c) 0) := by
  have hh := height_ge f
  have he : (3 * j + c) / 3 = j := by omega
  have hm : (3 * j + c) % 3 = c := by omega
  simp only [vault, he, hm, Nat.add_sub_cancel_left]
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
-- The six moves need separate checks for every remaining square, including two internal turns.
private theorem bottom_block {f : CNF} (n : ℕ) (hn : 3 * n + 3 ≤ (panel f).length)
    (h : Peel f [] (fun r c => height f - 4 ≤ r ∧ 3 * n + 3 ≤ c)) :
    Peel f [] (fun r c => height f - 4 ≤ r ∧ 3 * n ≤ c) := by
  let b := height f - 4
  let j := 3 * n
  have hh := height_ge f
  have hb : b + 4 = height f := by dsimp [b]; omega
  have hj : j + 3 ≤ (panel f).length := hn
  have lab (r c : ℕ) (hc : c < 3) : vault (height f) (panel f) (b + r) (j + c) =
      baseTile n (bottom.getD (3 * r + c) 0) := block_label f n r c hc
  have h6 : Peel f [] (blockMask b j 6) := by
    apply peel_equiv h
    intro r hr c hc; norm_num [blockMask, j, b]
  have h5 : Peel f [] (blockMask b j 5) := by
    refine peel_tops (b + 1) (j + 1) (b + 3) (j + 0) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((lab 1 1 (by decide)).trans (lab 3 0 (by decide)).symm)
      ?_ ?_ ?_ ?_ ?_ h6
    all_goals norm_num [blockMask, Ahead]
    grind
  have h4 : Peel f [] (blockMask b j 4) := by
    refine peel_vault (b + 2) (j + 0) (b + 3) (j + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((lab 2 0 (by decide)).trans (lab 3 1 (by decide)).symm)
      ?_ ?_ ?_ (vault_corner (b + 2) j (by omega) (by omega) ?_) h5
    all_goals norm_num [blockMask]
    grind
  have h3 : Peel f [] (blockMask b j 3) := by
    refine peel_vault (b + 2) (j + 1) (b + 3) (j + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((lab 2 1 (by decide)).trans (lab 3 2 (by decide)).symm)
      ?_ ?_ ?_ (vault_corner (b + 2) (j + 1) (by omega) (by omega) ?_) h4
    all_goals norm_num [blockMask]
    all_goals grind
  have h2 : Peel f [] (blockMask b j 2) := by
    refine peel_tops (b + 0) (j + 1) (b + 2) (j + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((lab 0 1 (by decide)).trans (lab 2 2 (by decide)).symm)
      ?_ ?_ ?_ ?_ ?_ h3
    all_goals norm_num [blockMask, Ahead]
    grind
  have h1 : Peel f [] (blockMask b j 1) := by
    refine peel_tops (b + 1) (j + 0) (b + 1) (j + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((lab 1 0 (by decide)).trans (lab 1 2 (by decide)).symm)
      ?_ ?_ ?_ ?_ ?_ h2
    all_goals norm_num [blockMask, Ahead]
    grind
  have h0 : Peel f [] (blockMask b j 0) := by
    refine peel_tops (b + 0) (j + 0) (b + 0) (j + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((lab 0 0 (by decide)).trans (lab 0 2 (by decide)).symm)
      ?_ ?_ ?_ ?_ ?_ h1
    all_goals norm_num [blockMask, Ahead]
    grind
  apply peel_equiv h0
  intro r hr c hc
  change (b ≤ r ∧ j ≤ c) ↔ _
  norm_num [blockMask]
  constructor
  · rintro ⟨hbr, hjc⟩
    by_cases hright : j + 3 ≤ c
    · exact .inl ⟨hbr, hright⟩
    rcases show c = j ∨ c = j + 1 ∨ c = j + 2 by omega with rfl | rfl | rfl <;> omega
  · rintro (h | h | h | h | h | h | h) <;> omega

private theorem peel_bottom {f : CNF} (hf : Triples f) : Peel f [] (suffix (height f - 4) 0) := by
  have hd := width_div hf
  let P := fun k => Peel f [] (fun r c => height f - 4 ≤ r ∧ 3 * k ≤ c)
  have endP : P ((panel f).length / 3) := by
    apply Clear.empty
    rintro x (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, hc, _, _, h⟩)
    · simp at h
    · omega
  have start := backwards P _ endP (fun k hk ih => bottom_block k (by omega) (by
    rw [← Nat.mul_succ]; exact ih))
  apply peel_equiv start
  intro i hi j hj; unfold suffix; omega

/-! ### Opening the vault and assembling the cleanup -/

private def latch (k : ℕ) : Mask := fun r c => 2 ≤ r ∨ (r = 0 ∧ k ≤ c) ∨ (r = 1 ∧ k ≤ c + 1)

private theorem peel_latch {f : CNF} (hf : Triples f) :
    Peel f (brick 0 0 :: extra f) (latch 1) := by
  have hh := height_ge f
  have hw := panel_long f
  have hx := peel_chain_rows hf (peel_spare f (peel_panel_half f (peel_middle hf (peel_bottom hf))))
  have l : label (board f) (putSide f 0 0) = brick 0 0 := by
    apply spare_label (by omega) (by rw [columns_length]; omega)
    rw [show columns f = striped (lanes f) from rfl, striped_spec (by rw [striped_width]; omega)]
    exact le_rfl
  have hlast : Peel f (brick 0 0 :: extra f) (latch (panel f).length) := by
    refine side_vault 0 0 1 ((panel f).length - 1) (by omega) (Nat.zero_le _) (by omega)
      (by omega) ?_ ?_ ?_ ?_ ?_ hx
    · rw [l]; simp [vault, Nat.sub_add_cancel (by omega : (1 : ℕ) ≤ (panel f).length)]
    · intro i hi j hj; unfold latch suffix; omega
    · intro i hi
      by_contra! ht
      exact (extra_ink hi).2 (by rw [show i = 0 by omega])
    · unfold suffix; omega
    · intro i hi; unfold suffix at hi; omega
  let P := fun k => Peel f (brick 0 0 :: extra f) (latch (k + 1))
  apply backwards P ((panel f).length - 1)
  · unfold P; rwa [Nat.sub_add_cancel (by omega)]
  intro k hk ht
  refine peel_tops 0 (k + 1) 1 k (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ht
  · simp [vault, show k + 1 < (panel f).length by omega]
  all_goals simp only [Ahead, latch]; intros; omega

private theorem side_inside {f : CNF} {r c : ℕ} (hr : r < height f) :
    putSide f r c ∈ cells (board f) := by
  have he := off_eq f
  have hl := columns_length f
  rw [board_mem]; simp only [putSide]; split <;> omega

private theorem side_free {f : CNF} {r c : ℕ} (hc : c ≤ off f) :
    ¬ Active f (putSide f r c) ↔ ((columns f).getD c []).length ≤ r := by
  have he := off_eq f
  have hw := columns_length f
  rw [show columns f = striped (lanes f) from rfl, striped_spec (by rw [striped_width]; omega)]
  constructor
  · intro hn
    by_contra! hlt
    split at hlt
    · rw [List.length_map] at hlt
      have hj : c / 2 < (lanes f).length := by
        by_contra! hn
        rw [List.getD_eq_default _ _ hn] at hlt
        simp at hlt
      rw [List.getD_eq_getElem _ _ hj] at hlt
      apply hn
      refine ⟨_, c / 2, hj, _, hlt, ?_, rfl⟩
      simp [loc, putSide, show c < off f by omega]; omega
    · simp at hlt
  · rintro hl ⟨_, j, hj, s, hs, heq, _⟩
    simp only [putSide, loc, Prod.mk.injEq] at heq
    split_ifs at heq <;> try omega
    simp only [show c % 2 = 1 by omega, ↓reduceIte, show c / 2 = j by omega,
      List.length_map, List.getD_eq_getElem _ _ hj] at hl
    omega

private theorem outside_iff {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c ≤ off f) :
    brick r c ∈ brick 0 0 :: extra f ↔ ¬ Active f (putSide f r c) := by
  rw [side_free hc, List.mem_cons]
  have he := off_eq f
  have hw := columns_length f
  constructor
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := brick_inj h
      rw [show columns f = striped (lanes f) from rfl, striped_spec (by rw [striped_width]; omega)]
      exact le_rfl
    · obtain ⟨i, _, j, _, hle, _, eq⟩ := spare_spec.mp h
      obtain ⟨rfl, rfl⟩ := brick_inj eq
      exact hle
  · intro hle
    by_cases h : r + c = 0
    · left; rw [show r = 0 by omega, show c = 0 by omega]
    exact .inr (spare_spec.mpr ⟨_, List.mem_range.mpr hr, _, by omega, hle, h, rfl⟩)

private theorem vault_inside {f : CNF} {r c : ℕ} (hr : r < height f) (hc : c < (panel f).length) :
    Wall (board f) f (putVault f r c) := by
  have he := off_eq f
  have hw := columns_length f
  refine ⟨board_mem.mpr (by simp only [putVault]; omega), ?_⟩
  rintro ⟨_, j, hj, s, hs, h, _⟩
  simp only [putVault, loc, Prod.mk.injEq] at h
  omega

private theorem rest_iff (f : CNF) (p : Point) : p ∈ rest f ↔
    p = button f ∨ p = putVault f 0 0 ∨ remArea f (brick 0 0 :: extra f) (latch 1) p := by
  rw [mem_rest]
  have hw := panel_long f
  have hh := height_ge f
  have cover (h : Wall (board f) f p) : p ∈ cells (board f) ∧ ¬ Played f p :=
    ⟨h.1, fun ⟨_, hx⟩ => h.2 ⟨_, hx⟩⟩
  constructor
  · rintro ⟨hp, hn⟩
    by_cases ha : Active f p
    · obtain ⟨_ | x, hx⟩ := ha
      · exact .inl (at_none hx)
      · exact (hn ⟨_, hx⟩).elim
    obtain ⟨r, hr, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩ := board_split hp
    · exact .inr (.inr (.inl ⟨_, hr, _, hc, rfl, (outside_iff hr hc).mpr ha⟩))
    · right; rw [put_inj, vault_rem hr hc]; unfold latch; omega
  · rintro (rfl | rfl | ⟨r, hr, c, hc, rfl, h⟩ | ⟨r, hr, c, hc, rfl, _⟩)
    · exact ⟨active_inside ⟨_, button_spec f⟩, fun ⟨x, hx⟩ => by
        have := at_unique hx (button_spec f); contradiction⟩
    · exact cover (vault_inside (by omega) (by omega))
    · exact cover ⟨side_inside hr, (outside_iff hr hc).mp h⟩
    · exact cover (vault_inside hr hc)

private theorem cleanup (f : CNF) (hf : Triples f) : ∃ u, Clock (board f) (rest f) u := by
  have hw := panel_long f
  have hh := height_ge f
  have he := off_eq f
  have hn : 0 < (lanes f).length := by simp [lanes, piles]
  have ha : Active f (button f) := ⟨_, button_spec f⟩
  let q := remArea f (brick 0 0 :: extra f) (latch 1)
  have hc : 0 < (panel f).length := by omega
  have hb : Top q (button f) := by
    rintro x (⟨r, hr, c, hc, rfl, h⟩ | ⟨r, hr, c, hc, rfl, h⟩) hcol
    · simp only [putSide, button, loc] at hcol ⊢
      split_ifs at hcol <;> try omega
      have := (side_free hc).mp ((outside_iff hr hc).mp h)
      rw [show c = 1 by omega, show columns f = striped (lanes f) from rfl,
        striped_spec (by rw [striped_width]; omega)] at this
      have h0 := lanes_spec hn
      have h0 : (lanes f)[0] = (master f).map some ++ [none] := by
        simpa [piles] using h0
      change (((lanes f).getD 0 []).map ink).length ≤ r at this
      rw [List.getD_eq_getElem _ _ hn, h0] at this
      simp at this; omega
    · simp only [putVault, button, loc] at hcol; omega
  refine clear_clock (P := fun x => x ∈ rest f) ?_ (fun _ => .rfl)
  refine Clear.step (button f) (putVault f 0 0) ?_ ?_ (rest_iff f) ?_ ?_
    (tops_connectable_outside rem_nonneg hb (vault_top hc (fun _ _ => Nat.zero_le _)))
    (peel_latch hf)
  · simp [button, loc, putVault, Prod.ext_iff]; omega
  · rw [active_ink (button_spec f), inside_label (by omega) hc]; rfl
  · rintro (⟨r, hr, c, hc, eq, h⟩ | ⟨r, hr, c, hc, eq, _⟩)
    · exact (outside_iff hr hc).mp h (eq ▸ ha)
    · exact (vault_inside hr hc).2 (eq ▸ ha)
  · rw [vault_rem (by omega) hc]; unfold latch; omega

/-! ### Correctness on well-formed formulas -/

private theorem concrete_guard (f : CNF) : Guarded (board f) f := by
  refine ⟨fun _ => active_inside, at_injective, ?_, protected_sides, board_separate f, lock_proof f⟩
  intro p q x y hx hy
  rw [active_ink hx, active_ink hy]
  simp [ink]

private theorem board_correct (i : MonotoneThreeSatInstance) (hi : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ WellFormed (board i.2) ∧ ShisenShoFeasible (board i.2) := by
  have hf : Triples i.2 := fun c hc => (hi c hc).1
  constructor
  · intro hs
    obtain ⟨t, ho, hp⟩ := (play_iff i hi).mp hs
    obtain ⟨u, hu⟩ := cleanup i.2 hf
    refine ⟨?_, append_cleanup hf ho hp hu⟩
    have hh := height_ge i.2
    obtain ⟨he, hfirst, hrow⟩ := draw_rect (h := height i.2) (by omega) (columns i.2) (panel i.2)
    refine ⟨?_, ?_, fun l hl => (hrow _ hl).trans hfirst.symm, four_copies i.2 hf⟩
    · rw [← List.length_pos_iff, board, he]; omega
    · rw [← List.length_pos_iff, board, hfirst, columns_length]; omega
  · exact fun hs => (feasible_iff_hits i hi).mpr (guarded_sound (concrete_guard i.2) hf hs.2)

/-! ### Computing the layout in polynomial time -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open scoped Polynomial

section Raw
variable {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y]

private theorem rawHead : PolyRaw (fun p : List X × X => p.1.headD p.2) := by
  refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨l, d⟩
  cases l with
  | nil => simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  | cons x xs =>
    have h : delimit (bitEncode x) ≠ [] := by
      intro he
      simpa [length_delimit] using congrArg List.length he
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, h]

private theorem rawGet {l : X → List Y} {i : X → ℕ} {d : X → Y}
    (hl : PolyRaw l) (hi : PolyRaw i) (hd : PolyRaw d) :
    PolyRaw (fun x => (l x).getD (i x) (d x)) := by
  refine ((((hl.pair hi).comp PolyRaw.dropTakeOne).pair hd).comp rawHead).congr fun x => ?_
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
    List.getD_eq_getElem?_getD]

private theorem rawFilter {l : X → List Y} {p : X × Y → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun x => (l x).filter fun y => p (x, y)) := by
  refine (PolyRaw.listFlatMap (f := fun x y => if p (x, y) then [y] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons y ys ih => cases h : p (x, y) <;> simp [h, ih]

private theorem rawAll {l : X → List Y} {p : X × Y → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun x => (l x).all fun y => p (x, y)) := by
  have step := PolyRaw.boolOp Bool.and (PolyRaw.fst (α := Bool) (β := Bool)) PolyRaw.snd
  have fold := PolyRaw.foldl step (1 : ℕ[X]) (by intro c l; simp [PolyRaw.encode_bool])
  have spec (l : List Bool) (b : Bool) : l.foldl (· && ·) b = (b && l.all id) := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  exact ((PolyRaw.const true).pair (PolyRaw.listMap (f := fun a b => p (a, b)) hl hp)
    |>.comp fold).congr fun a => by simp [spec, List.all_map]

private theorem rawEq {f g : X → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : X → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawIfLt {f g : X → ℕ} {l r : X → Y} (hf : PolyRaw f) (hg : PolyRaw g)
    (hl : PolyRaw l) (hr : PolyRaw r) : PolyRaw (fun x => if f x < g x then l x else r x) :=
  (PolyRaw.ite (rawLt hf hg) hl hr).congr fun _ => by simp

private theorem rawIfEq {f g : X → ℕ} {l r : X → Y} (hf : PolyRaw f) (hg : PolyRaw g)
    (hl : PolyRaw l) (hr : PolyRaw r) : PolyRaw (fun x => if f x = g x then l x else r x) :=
  (PolyRaw.ite (rawEq hf hg) hl hr).congr fun _ => by simp

private theorem rawPair {f g : X → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => Nat.pair (f x) (g x)) :=
  rawIfLt hf hg ((hg.natMul hg).natAdd hf) (((hf.natMul hf).natAdd hf).natAdd hg)

private theorem rawMod {f g : X → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x % g x) :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

-- Build runs from lengths rather than expanding a binary natural.
private def Short (f : X → ℕ) := PolyRaw (fun x => List.range (f x))

private theorem Short.const (n : ℕ) : Short (fun _ : X => n) := PolyRaw.const _

private theorem short_length {l : X → List Y} (hl : PolyRaw l) : Short (fun x => (l x).length) :=
  hl.comp PolyRaw.rangeLength

private theorem Short.add {f g : X → ℕ} (hf : Short f) (hg : Short g) :
    Short (fun x => f x + g x) := by
  unfold Short at *
  exact ((hf.append hg).comp PolyRaw.rangeLength).congr fun _ => by simp

private theorem Short.mul (n : ℕ) {f : X → ℕ} (hf : Short f) : Short (fun x => n * f x) := by
  induction n with
  | zero => simpa using (Short.const (X := X) 0)
  | succ n ih => simpa [Nat.succ_mul] using ih.add hf

private theorem Short.raw {f : X → ℕ} (hf : Short f) : PolyRaw f := by
  unfold Short at hf
  exact (hf.comp PolyRaw.length).congr fun _ => List.length_range

private theorem rawIndex : PolyRaw (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  have hq : PolyRaw (fun p : (List ℕ × ℕ) × (ℕ × ℕ) => p.2.1 == p.1.2) :=
    (rawEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd)).congr fun _ =>
      Bool.eq_iff_iff.mpr (by simp)
  have hc := rawFilter (PolyRaw.fst.comp PolyRaw.zipIdx) hq
  have hm := PolyRaw.listMap (f := fun _ p => p.2) hc (PolyRaw.snd.comp PolyRaw.snd)
  exact ((hm.pair (PolyRaw.fst.comp PolyRaw.length)).comp rawHead).congr fun ⟨l, a⟩ => by
    simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
      List.findIdx?_eq_fst_find?_zipIdx]
end Raw

section Compute
open PolyRaw (id const fst snd pair listMap listFlatMap append singleton cons nil boolOp)

private theorem rawValid : PolyRaw valid := by
  have hc : PolyRaw (fun p : MonotoneThreeSatInstance × CNFClause => p.2) := snd
  have hb : PolyRaw (fun p : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => p.2.2) :=
    snd.comp snd
  have ht := rawLt (snd.comp fst) (fst.comp (fst.comp fst))
    (X := (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool))
  exact rawAll snd (boolOp Bool.and
    (boolOp Bool.and (rawEq (hc.comp PolyRaw.length) (const 3)) (rawAll hc ht))
    (boolOp Bool.or (rawAll hc hb) (rawAll hc (boolOp (fun x _ => !x) hb hb))))

private theorem rawNames : PolyRaw names :=
  listMap (h := fun f : CNF => f.flatten) (f := fun _ x => x.1) PolyRaw.flatten (snd.comp fst)

private theorem shortKeys : Short (fun f : CNF => 3 * f.length) :=
  Short.mul 3 (short_length PolyRaw.id)

private theorem shortHeight : Short height :=
  Short.mul 4 (((short_length rawNames).add (short_length PolyRaw.id)).add (.const 3))

private theorem rawSource : PolyRaw (fun p : CNF × ℕ => source p.1 p.2) := by
  have hk : PolyRaw (fun p : CNF × ℕ => p.2) := snd
  have hx : PolyRaw (fun p : CNF × ℕ => lit p.1 p.2) :=
    rawGet (rawGet fst (hk.natDiv (const 3)) nil) (rawMod hk (const 3)) (const (0, false))
  exact (((fst.comp rawNames).pair (hx.comp fst)).comp rawIndex).pair (hx.comp snd)

private def encodedPile (l : List Tile) := l.map fun p => 6 * symbol p

private theorem rawBranch (b : Bool) :
    PolyRaw (fun p : CNF × ℕ => encodedPile (branch p.1 p.2 b)) := by
  have hs : PolyRaw (fun p : (CNF × ℕ) × ℕ => source p.1.1 p.2) :=
    ((fst.comp fst).pair snd).comp rawSource
  have hb : PolyRaw (fun p : (CNF × ℕ) × ℕ => source p.1.1 p.2 == (p.1.2, b)) :=
    (boolOp Bool.and (rawEq (hs.comp fst) (fst.comp snd))
      (boolOp (· == ·) (hs.comp snd) (const b))).congr fun p => by
        apply Bool.eq_iff_iff.mpr
        simp [Prod.ext_iff]
  have hr : PolyRaw (fun p : CNF × ℕ => List.range (3 * p.1.length)) := fst.comp shortKeys
  have hk := listMap (f := fun _ k => 6 * (3 * k + 2)) (rawFilter hr hb)
    ((const 6).natMul (((const 3).natMul snd).natAdd (const 2)))
  exact (cons ((const 6).natMul ((const 3).natMul snd)) hk).congr fun _ => by
    simp [encodedPile, branch, symbol, Function.comp_def]

private theorem rawMaster : PolyRaw (fun f : CNF => encodedPile (master f)) := by
  have hv := listMap (f := fun _ v => 6 * (3 * v)) (rawNames.comp PolyRaw.rangeLength)
    ((const 6).natMul ((const 3).natMul snd))
  have hc := listMap (h := fun f : CNF => List.range f.length)
    (f := fun _ j => 6 * (3 * j + 1)) PolyRaw.rangeLength
    ((const 6).natMul (((const 3).natMul snd).natAdd (const 1)))
  exact ((hv.append hc).append hv).congr fun f => by
    simp [encodedPile, master, Function.comp_def, symbol]

private theorem rawPiles : PolyRaw (fun f => (piles f).map encodedPile) := by
  have hb := listFlatMap (f := fun f v =>
    [encodedPile (branch f v true), encodedPile (branch f v false)])
    (rawNames.comp PolyRaw.rangeLength) ((rawBranch true).cons (rawBranch false).singleton)
  have hk := listMap (h := fun f : CNF => List.range (3 * f.length))
    (f := fun _ k => [6 * (3 * k + 2), 6 * (3 * (k / 3) + 1)]) shortKeys
    (cons ((const 6).natMul (((const 3).natMul snd).natAdd (const 2)))
      (singleton ((const 6).natMul (((const 3).natMul (snd.natDiv (const 3))).natAdd (const 1)))))
  exact ((rawMaster.singleton.append hb).append hk).congr fun f => by
    simp [piles, List.map_flatMap, encodedPile, symbol, Function.comp_def]

private theorem rawColumns : PolyRaw columns := by
  have hv : PolyRaw (fun z : CNF × List ℕ × ℕ => z.2.1 ++ if z.2.2 = 0 then [chain 0] else []) :=
    (snd.comp fst).append (rawIfEq (snd.comp snd) (const 0) (const [chain 0]) nil)
  have hl := PolyRaw.listFlatMapIdx (f := fun _ x =>
    [[], x.1 ++ if x.2 = 0 then [chain 0] else []]) rawPiles (cons nil hv.singleton)
  refine (hl.append (const [[], []])).congr fun f => ?_
  simp only [columns, lanes, List.zipIdx_map, List.flatMap_map, List.map_append, List.map_map,
    Function.comp_def]
  congr 2
  funext x
  rcases x with ⟨l, j⟩
  dsimp only [Prod.map, _root_.id]
  split <;> rfl

private theorem rawKeys : PolyRaw keys :=
  listMap (h := fun f : CNF => List.range (3 * f.length)) (f := fun _ k => 6 * (3 * k + 2))
    shortKeys ((const 6).natMul (((const 3).natMul snd).natAdd (const 2)))

private theorem rawSpare {X : Type} [BitstringEncoding X] {ls : X → List (List ℕ)}
    {rs : X → List ℕ} (hl : PolyRaw ls) (h : PolyRaw rs) :
    PolyRaw (fun x => spare (ls x) (rs x)) := by
  have hrs : PolyRaw (fun z : X × ℕ => List.range (ls z.1).length) :=
    fst.comp (hl.comp PolyRaw.rangeLength)
  have hr : PolyRaw (fun z : (X × ℕ) × ℕ => z.1.2) := fst.comp snd
  have hc : PolyRaw (fun z : (X × ℕ) × ℕ => z.2) := snd
  have hk := rawIfLt hr ((rawGet ((fst.comp fst).comp hl) hc nil).comp PolyRaw.length) nil
    (rawIfEq (hr.natAdd hc) (const 0) nil
      (singleton (((const 6).natMul (rawPair hr hc)).natAdd (const 2))))
  exact listFlatMap (f := fun x r => (List.range (ls x).length).flatMap fun c =>
      if r < ((ls x).getD c []).length then []
      else if r + c = 0 then [] else [brick r c]) h
      (listFlatMap (f := fun z c => if z.2 < ((ls z.1).getD c []).length then []
        else if z.2 + c = 0 then [] else [brick z.2 c]) hrs hk)

private theorem rawPanel : PolyRaw panel := by
  have hs := rawSpare (rs := fun f => List.range (height f)) rawColumns shortHeight
  have hh := (((const [brick 0 0, spacer]).append hs).append rawKeys).append (const [spacer])
  exact (hs.append hh).append hh

private theorem rawVault {X : Type} [BitstringEncoding X] {h : X → ℕ} {d : X → List ℕ}
    {r c : X → ℕ} (hh : PolyRaw h) (hd : PolyRaw d) (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw (fun x => vault (h x) (d x) (r x) (c x)) := by
  have hw := hd.comp PolyRaw.length
  have link {u : X → ℕ} (hu : PolyRaw u) : PolyRaw (fun x => chain (u x)) :=
    ((const 6).natMul hu).natAdd (const 1)
  have hz := rawGet (const bottom)
    (((const 3).natMul (hr.natSub (hh.natSub (const 4)))).natAdd (rawMod hc (const 3))) (const 0)
  exact rawIfEq hr (const 0) (link hc)
    (rawIfEq hr (const 1) (rawIfLt (hc.natAdd (const 1)) hw (link (hc.natAdd (const 1)))
      (const (brick 0 0)))
    (rawIfEq hr (const 2) (link (rawMod hc (hw.natDiv (const 2))))
    (rawIfEq hr (const 3) (link ((hw.natDiv (const 2)).natAdd (rawMod hc (hw.natDiv (const 2)))))
    (rawIfEq hr (const 4) (rawGet hd hc (const 0))
    (rawIfLt hr (hh.natSub (const 4))
      (((const 6).natMul (rawPair hr (rawMod hc (hw.natDiv (const 4))))).natAdd (const 3))
      (((const 6).natMul (rawPair (hc.natDiv (const 3)) hz)).natAdd (const 4)))))))

private theorem rawBoard : PolyRaw board := by
  have h : PolyRaw (fun z : (CNF × ℕ) × ℕ => height z.1.1) := fst.comp (fst.comp shortHeight.raw)
  have hr : PolyRaw (fun z : (CNF × ℕ) × ℕ => z.1.2) := fst.comp snd
  have hc : PolyRaw (fun z : (CNF × ℕ) × ℕ => z.2) := snd
  have hl : PolyRaw (fun z : (CNF × ℕ) × ℕ => columns z.1.1) := fst.comp (fst.comp rawColumns)
  have hd : PolyRaw (fun z : (CNF × ℕ) × ℕ => panel z.1.1) := fst.comp (fst.comp rawPanel)
  have hb := (hl.comp PolyRaw.length).natSub (const 1)
  have hs {g : (CNF × ℕ) × ℕ → ℕ} (hg : PolyRaw g) :
      PolyRaw (fun z => side (columns z.1.1) z.1.2 (g z)) :=
    rawGet (rawGet hl hg nil) hr (((const 6).natMul (rawPair hr hg)).natAdd (const 2))
  have hp := rawIfLt hc hb (hs hc) (rawIfLt hc (hb.natAdd (hd.comp PolyRaw.length))
    (rawVault h hd hr (hc.natSub hb)) (hs hb))
  have hw := (short_length rawColumns).add (short_length rawPanel)
  exact listMap (f := fun f r => (List.range ((columns f).length + (panel f).length)).map
    (pixel (height f) (columns f) (panel f) r)) shortHeight
    (listMap (h := fun z : CNF × ℕ => List.range ((columns z.1).length + (panel z.1).length))
      (f := fun z c => pixel (height z.1) (columns z.1) (panel z.1) z.2 c) (fst.comp hw) hp)

private theorem rawConvert : PolyRaw convert := PolyRaw.ite rawValid (snd.comp rawBoard) nil
end Compute

/-- **SAT reduces to GENERALIZED SHISEN-SHO.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Iwamoto, Wada and Morita (2012). -/
public theorem satDec_polyManyOneRed_shisenSho :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shisenShoDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim [] convert),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        rawConvert []).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [MonotoneThreeSat.monotoneThreeSatDec, shisenShoDec, hx, bitDecode_bitEncode,
      WellFormed]
  | some i =>
    simp only [MonotoneThreeSat.monotoneThreeSatDec, shisenShoDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    apply decide_eq_decide.mpr
    by_cases hi : MonotoneThreeSat.WellFormed i
    · simp only [convert, (valid_iff i).mpr hi, ↓reduceIte, hi, true_and]
      exact board_correct i hi
    · simp [hi, convert, valid_iff, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.ShisenSho
