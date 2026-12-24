/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RikudoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Zip

/-!
# RIKUDO is NP-complete

The certificate lists the labels in board order. The verifier checks all successor pairs,
so a separate search for paths in the board is unnecessary.

For hardness, `rikudo_npComplete` uses a reduction from exact hitting set derived here.
Successive rows traverse the board in opposite directions. The prescribed pairs leave one
binary choice per column. The labels at the turns test the number of hits in each input set.
`Board.correct` relates arbitrary solutions to these choices, and `solution` recovers a hitting
set. The reduction uses the list of occurrences, not the possibly much larger universe.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Rikudo

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem connected_of_labels {l : List HexCell} (hl : 0 < l.length) {s : HexCell → ℕ}
    (hb : Set.BijOn s {c | c ∈ l} (Set.Icc 1 l.length))
    (ha : ∀ c ∈ l, ∀ d ∈ l, s c + 1 = s d → HexAdj c d) :
    (hexGraph.induce {c | c ∈ l}).Connected := by
  obtain ⟨a, ha', h₁⟩ := hb.surjOn (Set.mem_Icc.mpr ⟨le_rfl, hl⟩)
  let start : {c | c ∈ l} := ⟨a, ha'⟩
  have reach (n : ℕ) (v : {c | c ∈ l}) (hv : s v = n) :
      (hexGraph.induce {c | c ∈ l}).Reachable start v := by
    have hm := Set.mem_Icc.mp (hb.mapsTo v.property)
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · have he : v = start := Subtype.ext (hb.injOn v.property ha' (by dsimp [start]; omega))
        rw [he]
      obtain ⟨b, hbl, hbn⟩ := hb.surjOn (Set.mem_Icc.mpr (show 1 ≤ n ∧ n ≤ l.length by omega))
      have ne : b ≠ v.val := fun e => by rw [e] at hbn; omega
      exact (ih ⟨b, hbl⟩ hbn (Set.mem_Icc.mp (hb.mapsTo hbl))).trans
        (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr
          ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne, Or.inl (ha b hbl _ v.property (by omega))⟩)))
  have : Nonempty {c | c ∈ l} := ⟨start⟩
  exact ⟨fun u v => (reach _ u rfl).symm.trans (reach _ v rfl)⟩

section Lists

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih => cases h : p a b <;> simp [h, ih]

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  refine ((PolyRaw.pair ((rawFilter (p := p) hl hp).comp PolyRaw.length)
    (hl.comp PolyRaw.length)).comp PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_filter_eq_length_iff, List.all_eq_true]

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun b _ => !b) hp hp

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).any (p a) :=
  (rawNot (rawAll (p := fun a b => !p a b) hl (rawNot hp))).congr fun _ =>
    List.any_eq_not_all_not.symm

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawCellEq {f g : α → HexCell} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := by
  refine (PolyRaw.boolOp Bool.and (rawEq (hf.comp PolyRaw.fst) (hg.comp PolyRaw.fst))
    (rawEq (hf.comp PolyRaw.snd) (hg.comp PolyRaw.snd))).congr fun a => ?_
  simp [Prod.ext_iff]

private theorem rawDistinct [DecidableEq β]
    (he : PolyRaw fun q : β × β => decide (q.1 = q.2)) :
    PolyRaw fun l : List β => decide l.Nodup := by
  have hf := rawFilter (l := fun q : List β × β => q.1)
    (p := fun q x => decide (x = q.2)) PolyRaw.fst
    ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp he)
  refine (rawAll (l := fun l : List β => l)
    (p := fun l y => decide ((l.filter fun x => decide (x = y)).length = 1)) PolyRaw.id
    (rawEq (hf.comp PolyRaw.length) (PolyRaw.const 1))).congr fun l => ?_
  rw [Bool.eq_iff_iff]
  simp [List.nodup_iff_count_eq_one, List.count_eq_length_filter, beq_eq_decide]

end Lists

private def near (c d : HexCell) : Bool :=
  (decide (c.1 + 1 = d.1) && (decide (c.2 = d.2) || decide (c.2 = d.2 + 1))) ||
  (decide (c.1 = d.1 + 1) && (decide (c.2 = d.2) || decide (c.2 + 1 = d.2))) ||
  (decide (c.1 = d.1) && (decide (c.2 + 1 = d.2) || decide (c.2 = d.2 + 1)))

private theorem near_iff (c d : HexCell) : near c d = true ↔ HexAdj c d := by
  simp [near, HexAdj, Prod.ext_iff]
  omega

private theorem rawNear : PolyRaw fun q : HexCell × HexCell => near q.1 q.2 := by
  have a : PolyRaw fun q : HexCell × HexCell => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have b : PolyRaw fun q : HexCell × HexCell => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have c : PolyRaw fun q : HexCell × HexCell => q.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have d : PolyRaw fun q : HexCell × HexCell => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  exact PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.and (rawEq (a.comp PolyRaw.succ) c)
      (PolyRaw.boolOp Bool.or (rawEq b d) (rawEq b (d.comp PolyRaw.succ))))
    (PolyRaw.boolOp Bool.and (rawEq a (c.comp PolyRaw.succ))
      (PolyRaw.boolOp Bool.or (rawEq b d) (rawEq (b.comp PolyRaw.succ) d))))
    (PolyRaw.boolOp Bool.and (rawEq a c) (PolyRaw.boolOp Bool.or
      (rawEq (b.comp PolyRaw.succ) d) (rawEq b (d.comp PolyRaw.succ))))

private def check (q : RikudoInstance × List ℕ) : Bool :=
  let i := q.1
  let t := i.1.zip q.2
  let n := i.1.length
  decide (0 < n) && decide i.1.Nodup && decide (n = q.2.length) && decide q.2.Nodup &&
    decide (i.2.1.map Prod.fst).Nodup && decide (i.2.1.map Prod.snd).Nodup &&
    ((List.range n).all fun k => q.2.any fun a => decide (a = k + 1)) &&
    (t.all fun a => decide (0 < a.2) && decide (a.2 < n + 1) &&
      t.all fun b => !decide (a.2 + 1 = b.2) || near a.1 b.1) &&
    (i.2.1.all fun e => t.any fun a => decide (a.1 = e.1) && decide (a.2 = e.2)) &&
    (i.2.2.all fun e => near e.1 e.2 && t.any fun a => decide (a.1 = e.1) &&
      t.any fun b => decide (b.1 = e.2) &&
        (decide (a.2 + 1 = b.2) || decide (b.2 + 1 = a.2)))

private theorem check_iff (i : RikudoInstance) (w : List ℕ) :
    check (i, w) = true ↔ WellFormed i ∧ ∃ s : HexCell → ℕ,
      w = i.1.map s ∧ Set.BijOn s {c | c ∈ i.1} (Set.Icc 1 i.1.length) ∧
      (∀ c ∈ i.1, ∀ d ∈ i.1, s c + 1 = s d → HexAdj c d) ∧
      (∀ e ∈ i.2.1, s e.1 = e.2) ∧
      ∀ e ∈ i.2.2, s e.1 + 1 = s e.2 ∨ s e.2 + 1 = s e.1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, near_iff, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, nd⟩, len⟩, nw⟩, nm⟩, nv⟩, cover⟩, steps⟩, given⟩, req⟩
    let t := i.1.zip w
    have left : t.map Prod.fst = i.1 := List.map_fst_zip len.le
    have right : t.map Prod.snd = w := List.map_snd_zip len.ge
    obtain ⟨s, hs⟩ : ∃ s : HexCell → ℕ, ∀ a ∈ t, s a.1 = a.2 := by
      have hd : (t.map Prod.fst).Nodup := by rw [left]; exact nd
      have ex (c : HexCell) : ∃ k : ℕ, ∀ a ∈ t, a.1 = c → k = a.2 := by
        by_cases h : c ∈ t.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          exact ⟨p.2, fun a ha e => congrArg Prod.snd (List.inj_on_of_nodup_map hd hp ha e.symm)⟩
        · exact ⟨0, fun a ha e => (h (List.mem_map.mpr ⟨a, ha, e⟩)).elim⟩
      choose s hs using ex
      exact ⟨s, fun a ha => hs a.1 a ha rfl⟩
    have mem (a : HexCell × ℕ) (h : a ∈ t) : a.1 ∈ i.1 :=
      left ▸ List.mem_map_of_mem (f := Prod.fst) h
    have lift (x : HexCell) (hx : x ∈ i.1) : (x, s x) ∈ t := by
      rw [← left] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simpa [hs p hp] using hp
    have eq : w = i.1.map s := by
      rw [← left, ← right, List.map_map]
      exact List.map_congr_left fun p hp => (hs p hp).symm
    have hb : Set.BijOn s {c | c ∈ i.1} (Set.Icc 1 i.1.length) := by
      refine ⟨fun x hx => ?_, ?_, fun y hy => ?_⟩
      · have h := (steps _ (lift x hx)).1
        simp only [Set.mem_Icc]; omega
      · rw [eq] at nw
        exact (List.inj_on_of_nodup_map nw)
      · obtain ⟨h₁, h₂⟩ := Set.mem_Icc.mp hy
        obtain ⟨a, ha, he⟩ := cover (y - 1) (by omega)
        rw [eq] at ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact ⟨x, hx, by omega⟩
    have ha : ∀ c ∈ i.1, ∀ d ∈ i.1, s c + 1 = s d → HexAdj c d :=
      fun c hc d hd h => ((steps _ (lift c hc)).2 _ (lift d hd)).resolve_left (not_not.mpr h)
    have clue (e) (he : e ∈ i.2.1) : e.1 ∈ i.1 ∧ s e.1 = e.2 := by
      obtain ⟨a, h, h₁, h₂⟩ := given e he
      rw [← h₁, ← h₂]
      exact ⟨mem a h, hs a h⟩
    have edge (e) (he : e ∈ i.2.2) : e.1 ∈ i.1 ∧ e.2 ∈ i.1 ∧ HexAdj e.1 e.2 ∧
        (s e.1 + 1 = s e.2 ∨ s e.2 + 1 = s e.1) := by
      obtain ⟨h, a, ha, h₁, b, hb, h₂, h₃⟩ := req e he
      refine ⟨h₁ ▸ mem a ha, h₂ ▸ mem b hb, h, ?_⟩
      rwa [← h₁, ← h₂, hs a ha, hs b hb]
    refine ⟨⟨nd, connected_of_labels hn hb ha, fun e he => ?_, nm, nv, fun e he => ?_⟩,
      s, eq, hb, ha, fun e he => (clue e he).2, fun e he => (edge e he).2.2.2⟩
    · obtain ⟨hc, heq⟩ := clue e he
      exact ⟨hc, heq ▸ Set.mem_Icc.mp (hb.mapsTo hc)⟩
    · exact ⟨(edge e he).1, (edge e he).2.1, (edge e he).2.2.1⟩
  · rintro ⟨⟨nd, conn, clues, nm, nv, edges⟩, s, rfl, hb, ha, hg, hr⟩
    have zip : i.1.zip (i.1.map s) = i.1.map fun x => (x, s x) := by
      simpa using (List.zip_map' (f := id) (g := s) (l := i.1))
    rw [zip]
    obtain ⟨⟨a, ha'⟩⟩ := conn.nonempty
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨List.length_pos_of_mem ha', nd⟩, by simp⟩,
      nd.map_on (fun _ hx _ hy => hb.injOn hx hy)⟩, nm⟩, nv⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro k hk
      obtain ⟨x, hx, he⟩ := hb.surjOn (Set.mem_Icc.mpr (show 1 ≤ k+1 ∧ k+1 ≤ i.1.length by omega))
      exact ⟨s x, List.mem_map_of_mem hx, he⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have hh := Set.mem_Icc.mp (hb.mapsTo hx)
      refine ⟨⟨hh.1, Nat.lt_succ_of_le hh.2⟩, fun q hq => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact or_iff_not_imp_left.mpr fun h => ha _ hx _ hy (not_not.mp h)
    · intro e he
      exact ⟨_, List.mem_map_of_mem (f := fun x => (x, s x)) (clues e he).1, rfl, hg e he⟩
    · intro e he
      obtain ⟨h₁, h₂, h₃⟩ := edges e he
      exact ⟨h₃, _, List.mem_map_of_mem (f := fun x => (x, s x)) h₁, rfl, _,
        List.mem_map_of_mem (f := fun x => (x, s x)) h₂, rfl, hr e he⟩

private theorem rawCheck : PolyRaw check := by
  let Q := RikudoInstance × List ℕ
  have cells : PolyRaw fun q : Q => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have nums : PolyRaw fun q : Q => q.2 := PolyRaw.snd
  have clues : PolyRaw fun q : Q => q.1.2.1 := PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have links : PolyRaw fun q : Q => q.1.2.2 := PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have labels := (cells.pair nums).comp PolyRaw.zip
  have n := cells.comp PolyRaw.length
  have nd := rawDistinct PolyRaw.natEq
  have nc := rawDistinct (rawCellEq PolyRaw.fst PolyRaw.snd)
  have cover := rawAll (p := fun q k => q.2.any fun a => decide (a = k + 1))
    (cells.comp PolyRaw.rangeLength)
    (rawAny (p := fun q a => decide (a = q.2 + 1)) (PolyRaw.fst.comp nums)
      (rawEq PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.succ))))
  have steps := rawAll (p := fun q a => decide (0 < a.2) && decide (a.2 < q.1.1.length + 1) &&
      (q.1.1.zip q.2).all fun b => !decide (a.2 + 1 = b.2) || near a.1 b.1) labels
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
      (rawLt (PolyRaw.const 0) (PolyRaw.snd.comp PolyRaw.snd))
      (rawLt (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp (n.comp PolyRaw.succ))))
      (rawAll (p := fun (q : Q × (HexCell × ℕ)) b => !decide (q.2.2 + 1 = b.2) || near q.2.1 b.1)
        (PolyRaw.fst.comp labels) (PolyRaw.boolOp Bool.or
          (rawNot (rawEq (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.succ)))
            (PolyRaw.snd.comp PolyRaw.snd)))
          (((PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)).pair
            (PolyRaw.snd.comp PolyRaw.fst)).comp rawNear))))
  have given := rawAll (p := fun q e => (q.1.1.zip q.2).any fun a =>
      decide (a.1 = e.1) && decide (a.2 = e.2)) clues
    (rawAny (p := fun (q : Q × (HexCell × ℕ)) a => decide (a.1 = q.2.1) && decide (a.2 = q.2.2))
      (PolyRaw.fst.comp labels) (PolyRaw.boolOp Bool.and
        (rawCellEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)))
        (rawEq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)))))
  have link : PolyRaw fun q : ((Q × (HexCell × HexCell)) × (HexCell × ℕ)) × (HexCell × ℕ) =>
      decide (q.2.1 = q.1.1.2.2) &&
        (decide (q.1.2.2 + 1 = q.2.2) || decide (q.2.2 + 1 = q.1.2.2)) := by
    refine PolyRaw.boolOp Bool.and (rawCellEq (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)))) ?_
    exact PolyRaw.boolOp Bool.or
      (rawEq (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.succ)))
        (PolyRaw.snd.comp PolyRaw.snd))
      (rawEq (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.succ))
        (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)))
  have required := rawAll (p := fun q e => near e.1 e.2 && (q.1.1.zip q.2).any fun a =>
      decide (a.1 = e.1) && (q.1.1.zip q.2).any fun b => decide (b.1 = e.2) &&
        (decide (a.2 + 1 = b.2) || decide (b.2 + 1 = a.2))) links
    (PolyRaw.boolOp Bool.and (PolyRaw.snd.comp rawNear)
      (rawAny (p := fun (q : Q × (HexCell × HexCell)) a => decide (a.1 = q.2.1) &&
          (q.1.1.1.zip q.1.2).any fun b =>
          decide (b.1 = q.2.2) && (decide (a.2 + 1 = b.2) || decide (b.2 + 1 = a.2)))
        (PolyRaw.fst.comp labels) (PolyRaw.boolOp Bool.and
          (rawCellEq (PolyRaw.snd.comp PolyRaw.fst)
            (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)))
          (rawAny (p := fun (q : (Q × (HexCell × HexCell)) × (HexCell × ℕ)) b =>
              decide (b.1 = q.1.2.2) &&
              (decide (q.2.2 + 1 = b.2) || decide (b.2 + 1 = q.2.2)))
            (PolyRaw.fst.comp (PolyRaw.fst.comp labels)) link))))
  have board := PolyRaw.boolOp Bool.and (rawLt (PolyRaw.const 0) n) (cells.comp nc)
  have size := PolyRaw.boolOp Bool.and board (rawEq n (nums.comp PolyRaw.length))
  have vals := PolyRaw.boolOp Bool.and size (nums.comp nd)
  have dom := PolyRaw.boolOp Bool.and vals
    ((PolyRaw.listMap (f := fun _ e => e.1) clues (PolyRaw.snd.comp PolyRaw.fst)).comp nc)
  have ran := PolyRaw.boolOp Bool.and dom
    ((PolyRaw.listMap (f := fun _ e => e.2) clues (PolyRaw.snd.comp PolyRaw.snd)).comp nd)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and ran cover) steps) given) required

private theorem member : rikudoDec ∈ NP := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ci : PolyCanonical RikudoInstance := polyCanonical_prod (polyCanonical_list hc)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc polyCanonical_nat))
      (polyCanonical_list (polyCanonical_prod hc hc)))
  have di : PolyDecodable RikudoInstance := polyDecodable_prod (polyDecodable_list hd)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod hd hd)))
  let R (x w : List Bool) := (bitDecode (delimit x ++ w)).elim false check
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ RikudoFeasible i) (check := fun i w => check (i, w)) (R := R)
    (fun x => ?_) ?_ di (polyDecodable_list polyDecodable_nat) ?_
    ((Polynomial.X + 1) * (Polynomial.C 2 * (Polynomial.X + 1) + 1)) ?_ ?_
  · cases h : bitDecode (α := RikudoInstance) x <;> simp [rikudoDec, h]
  · intro x w i c hx hw
    unfold R
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hx, hw]
  · intro X W hX hW
    exact (polyPack hX hW).comp (PolyRaw.decodeElim
      (polyCanonical_prod ci (polyCanonical_list polyCanonical_nat))
      (polyDecodable_prod di (polyDecodable_list polyDecodable_nat)) rawCheck false)
  · intro i w h
    obtain ⟨hw, s, -, hs⟩ := (check_iff i w).mp h
    exact ⟨hw, s, hs⟩
  · rintro x i hx ⟨hw, s, hb, hs⟩
    have hlen : i.1.length ≤ x.length := decoded_fst_list_length_le hx
    refine ⟨i.1.map s, (check_iff _ _).mpr ⟨hw, s, rfl, hb, hs⟩, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    apply bounded_nat_list_encode_length_le _ _ (by rw [List.length_map]; omega)
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact Nat.lt_succ_of_le ((Set.mem_Icc.mp (hb.mapsTo hc)).2.trans hlen)

/-! ## The board

Number the horizontal rows from `0` to `h`. In each column there is a gap in each row, and
between successive rows there is one short horizontal bridge. Its two ends can be attached to
the row on either side. Only the first and last rows can go straight across a gap. Thus each
column has two choices: use every bridge from the row below, or every bridge from the row above.
The number at the turn after row `r` counts exactly the bridges in strip `r` already used.
-/

private structure Board where
  n : ℕ
  h : ℕ
  long : ℕ → ℕ → Bool
  target : ℕ → ℕ

namespace Board

variable (b : Board)

private def cap (r : ℕ) := decide (r = 0) || decide (r = b.h)

private def v (r x : ℕ) : HexCell := (b.h + 1 - r + x, 2 * r + 1)

private def u (r x : ℕ) : HexCell := (b.h + 1 - r + x, 2 * r + 2)

private def mark (r : ℕ) : HexCell :=
  (b.h + 2 - r + if r % 2 = 0 then 0 else 4 * b.n + 1, 2 * r)

private def arm (r j : ℕ) := b.v r (4*j+2)

private def tip (r j : ℕ) := b.v r (if b.cap r then 4*j+3 else 4*j+4)

private def west (r j : ℕ) := b.u r (if b.long r j then 4*j+1 else 4*j+2)

private def east (r j : ℕ) := b.u r (4*j+3)

private def bridge (r j : ℕ) : List HexCell :=
  (if b.long r j then [b.u r (4*j+1)] else []) ++ [b.u r (4*j+2), b.east r j]

private def tile (r j : ℕ) (l : List HexCell) : List HexCell :=
  [b.v r (4*j+1), b.arm r j] ++ l ++
    (if b.cap r then [b.v r (4*j+3)] else []) ++ [b.v r (4*j+4)]

private def row (r : ℕ) (f : ℕ → List HexCell) : List HexCell :=
  [b.v r 0] ++ (List.range b.n).flatMap (fun j => b.tile r j (f j)) ++ [b.v r (4*b.n+1)]

private def plain (r : ℕ) := b.row r fun _ => []

private def strip (r : ℕ) :=
  if r < b.h then (List.range b.n).flatMap (b.bridge r) else []

private def part (r : ℕ) := [b.mark r] ++ b.plain r ++ b.strip r

private def bank (k : ℕ) := (List.range k).flatMap b.part

private def cells := b.bank (b.h+1) ++ [b.mark (b.h+1)]

private def number (r : ℕ) := (b.bank r).length + (b.plain r).length + 2 + b.target r

private def clues := (b.mark 0, 1) :: (List.range (b.h+1)).map fun r =>
  (b.mark (r+1), b.number r)

private def turns (r : ℕ) :=
  if r % 2 = 0 then [(b.mark r, b.v r 0), (b.v r (4*b.n+1), b.mark (r+1))]
  else [(b.mark r, b.v r (4*b.n+1)), (b.v r 0, b.mark (r+1))]

private def rails (r : ℕ) :=
  (List.range (b.n+1)).map (fun j => (b.v r (4*j), b.v r (4*j+1))) ++
    (List.range b.n).flatMap fun j => (b.v r (4*j+1), b.arm r j) ::
      if b.cap r then [(b.v r (4*j+3), b.v r (4*j+4))] else []

private def bars (r : ℕ) := (List.range b.n).flatMap fun j =>
  (b.u r (4*j+2), b.east r j) ::
    if b.long r j then [(b.u r (4*j+1), b.u r (4*j+2))] else []

private def fixed := (List.range (b.h+1)).flatMap (fun r => b.turns r ++ b.rails r) ++
  (List.range b.h).flatMap b.bars

private def puzzle : RikudoInstance := (b.cells, b.clues, b.fixed)

private def Valid : Prop := 0 < b.h ∧ b.target b.h = 0 ∧
  ∀ r < b.h, r = 0 ∨ r+1 = b.h → ∀ j < b.n, b.long r j = true

private def take (z : ℕ → Bool) (r j : ℕ) :=
  if r < b.h ∧ z j then b.bridge r j else []

private def leave (z : ℕ → Bool) (r j : ℕ) :=
  if r < b.h ∧ ¬z j then b.bridge r j else []

private def takeAll (z : ℕ → Bool) (r : ℕ) := (List.range b.n).flatMap (b.take z r)

private def leftOver (z : ℕ → Bool) (r : ℕ) := (List.range b.n).flatMap (b.leave z r)

private def below (z : ℕ → Bool) (r j : ℕ) :=
  if r = 0 then [] else b.leave z (r-1) j

private def cross (z : ℕ → Bool) (r j : ℕ) := b.below z r j ++ b.take z r j

private def run (z : ℕ → Bool) (r : ℕ) :=
  let l := b.row r (b.cross z r)
  if r % 2 = 0 then l else l.reverse

private def route (z : ℕ → Bool) (k : ℕ) :=
  (List.range k).flatMap fun r => b.mark r :: b.run z r

private def tour (z : ℕ → Bool) := b.route z (b.h+1) ++ [b.mark (b.h+1)]

private theorem run_perm (z : ℕ → Bool) (r : ℕ) :
    (b.run z r).Perm (b.plain r ++ (List.range b.n).flatMap (b.below z r) ++ b.takeAll z r) := by
  have a : (b.run z r).Perm (b.row r (b.cross z r)) := by
    unfold run
    dsimp only
    split
    · rfl
    · exact List.reverse_perm _
  have t (j : ℕ) : (b.tile r j (b.cross z r j)).Perm (b.tile r j [] ++ b.cross z r j) := by
    simp only [tile, List.append_nil, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc (if b.cap r then [b.v r (4*j+3)] else [])]
    exact List.perm_append_comm
  have h := (List.Perm.flatMap_left (List.range b.n) (fun j _ => t j)).trans
    (List.flatMap_append_perm _ (fun j => b.tile r j []) (b.cross z r)).symm
  have k := (List.flatMap_append_perm (List.range b.n) (b.below z r) (b.take z r)).symm
  apply a.trans
  unfold plain row takeAll
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine (h.append_right _).trans ?_
  rw [List.append_assoc]
  apply List.Perm.append_left
  exact List.perm_append_comm.trans (k.append_left _)

private theorem split_strip (z : ℕ → Bool) (r : ℕ) :
    (b.takeAll z r ++ b.leftOver z r).Perm (b.strip r) := by
  refine (List.flatMap_append_perm (List.range b.n) (b.take z r) (b.leave z r)).trans ?_
  by_cases hr : r < b.h
  · simp only [strip, hr, ↓reduceIte]
    apply List.Perm.flatMap_left
    intro j _
    cases h : z j <;> simp [take, leave, hr, h]
  · simp [take, leave, strip, hr]

private theorem route_perm (z : ℕ → Bool) (r : ℕ) :
    (b.route z r ++ (List.range b.n).flatMap (b.below z r)).Perm (b.bank r) := by
  induction r with
  | zero => simp [below, bank, route]
  | succ r ih =>
    have ll : (List.range b.n).flatMap (b.below z (r+1)) = b.leftOver z r := by
      have a : b.below z (r+1) = b.leave z r := by funext; simp [below]
      rw [a, leftOver]
    rw [ll]
    have a := b.run_perm z r
    have e := b.split_strip z r
    simp only [route, bank, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, List.cons_append, part] at ih ⊢
    refine List.Perm.trans (List.Perm.append_left _ ((a.append_right _).cons _)) ?_
    rw [List.append_assoc, List.append_assoc]
    have p := List.perm_append_comm (l₁ := b.mark r :: b.plain r)
      (l₂ := (List.range b.n).flatMap (b.below z r))
    have w := (p.append e)
    simp only [List.append_assoc, List.cons_append] at w
    exact (w.append_left _).trans (by rw [← List.append_assoc]; exact ih.append_right _)

private theorem tour_perm (z : ℕ → Bool) : (b.tour z).Perm b.cells := by
  have h := b.route_perm z (b.h+1)
  have e : b.below z (b.h+1) = fun _ => [] := by funext; simp [below, leave]
  have nil : (List.range b.n).flatMap (fun _ => ([] : List HexCell)) = [] := by simp
  rw [e, nil, List.append_nil] at h
  exact h.append_right _

private theorem route_length (z : ℕ → Bool) (r : ℕ) :
    (b.route z (r+1)).length + 1 = b.number r ↔ (b.takeAll z r).length = b.target r := by
  have h := (b.route_perm z r).length_eq
  have k := (b.run_perm z r).length_eq
  have e : b.route z (r+1) = b.route z r ++ b.mark r :: b.run z r := by
    simp [route, List.range_succ]
  rw [e, number]
  simp only [List.length_append, List.length_cons] at h k ⊢
  omega

private theorem blocks_nd {n : ℕ} {f : ℕ → List HexCell}
    (d : ∀ i < n, (f i).Nodup)
    (sep : ∀ i < n, ∀ j < n, ∀ x ∈ f i, x ∈ f j → i = j) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => d i (List.mem_range.mp hi), ?_⟩
  exact List.nodup_range.imp_of_mem fun hi hj ne _ hx hy =>
    ne (sep _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) _ hx hy)

private theorem tile_bounds {r j : ℕ} {x : HexCell} (h : x ∈ b.tile r j []) :
    x.2 = 2*r+1 ∧ b.h+1-r+4*j < x.1 ∧ x.1 ≤ b.h+1-r+4*j+4 := by
  cases hc : b.cap r <;> simp [tile, arm, v, hc, Prod.ext_iff] at h <;> omega

private theorem plain_nd (r : ℕ) : (b.plain r).Nodup := by
  have ht : ((List.range b.n).flatMap (fun j => b.tile r j [])).Nodup := by
    apply blocks_nd
    · intro j _
      cases hc : b.cap r <;> simp [tile, hc, arm, v, Prod.ext_iff]
    · intro i _ j _ x hi hj
      have := b.tile_bounds hi
      have := b.tile_bounds hj
      omega
  have h (x) (hx : x ∈ (List.range b.n).flatMap fun j => b.tile r j []) :
      b.h+1-r < x.1 ∧ x.1 ≤ b.h+1-r+4*b.n := by
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    have := List.mem_range.mp hj
    have := b.tile_bounds hx
    omega
  rw [plain, row, List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, ht, ?_⟩, by simp, ?_⟩
  · intro x hx y hy e
    simp only [List.mem_singleton] at hx
    have := (h y hy).1
    rw [← e, hx, v] at this
    omega
  · intro x hx y hy e
    simp only [List.mem_singleton] at hy
    rw [e, hy] at hx
    rcases List.mem_append.mp hx with h' | h'
    · simp [v] at h'
    · have := (h _ h').2
      simp [v] at this

private theorem plain_y {r : ℕ} {x : HexCell} (h : x ∈ b.plain r) : x.2 = 2*r+1 := by
  simp only [plain, row, List.mem_append, List.mem_singleton, List.mem_flatMap] at h
  rcases h with (rfl | ⟨j, _, hx⟩) | rfl
  · rfl
  · exact (b.tile_bounds hx).1
  · rfl

private theorem bridge_bounds {r j : ℕ} {x : HexCell} (h : x ∈ b.bridge r j) :
    x.2 = 2*r+2 ∧ b.h+1-r+4*j < x.1 ∧ x.1 ≤ b.h+1-r+4*j+3 := by
  cases hc : b.long r j <;> simp [bridge, east, u, hc, Prod.ext_iff] at h <;> omega

private theorem strip_bounds {r : ℕ} {x : HexCell} (h : x ∈ b.strip r) :
    x.2 = 2*r+2 ∧ b.h+1-r < x.1 ∧ x.1 < b.h+1-r+4*b.n := by
  unfold strip at h
  split at h
  · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp h
    have := b.bridge_bounds hx
    have := List.mem_range.mp hj
    omega
  · contradiction

private theorem part_nd (r : ℕ) : (b.part r).Nodup := by
  have hs : (b.strip r).Nodup := by
    unfold strip
    split
    · apply blocks_nd
      · intro j _
        cases hc : b.long r j <;> simp [bridge, hc, east, u, Prod.ext_iff]
      · intro i _ j _ x hi hj
        have := b.bridge_bounds hi
        have := b.bridge_bounds hj
        omega
    · simp
  rw [part, List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, b.plain_nd r, ?_⟩, hs, ?_⟩
  · rintro x hx y hy rfl
    obtain rfl := List.mem_singleton.mp hx
    have := b.plain_y hy
    simp [mark] at this
  · rintro x hx y hy rfl
    have := (b.strip_bounds hy).1
    rcases List.mem_append.mp hx with h | h
    · obtain rfl := List.mem_singleton.mp h
      simp [mark] at this
    · have := b.plain_y h
      omega

private theorem part_cases {r : ℕ} {x : HexCell} (hx : x ∈ b.part r) :
    (x.2 = 2*r ∧ (x.1 = b.h+2-r ∨ x.1 = b.h+2-r+4*b.n+1)) ∨ x.2 = 2*r+1 ∨
    (x.2 = 2*r+2 ∧ b.h+1-r < x.1 ∧ x.1 < b.h+1-r+4*b.n) := by
  simp only [part, List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | h) | h
  · left
    unfold mark
    split <;> dsimp <;> omega
  · exact Or.inr (Or.inl (b.plain_y h))
  · exact Or.inr (Or.inr (b.strip_bounds h))

private theorem cells_nd : b.cells.Nodup := by
  rw [cells, List.nodup_append]
  refine ⟨blocks_nd (fun i _ => b.part_nd i) ?_, by simp, ?_⟩
  · intro i hi j hj x hx hy
    have := b.part_cases hx
    have := b.part_cases hy
    omega
  · intro x hx y hy e
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    have := List.mem_range.mp hi
    have h := b.part_cases hx
    rw [e, List.mem_singleton.mp hy, mark] at h
    split at h <;> dsimp at h <;> omega

private abbrev Rel := HexCell → HexCell → Prop

private def Along (R : Rel) (l : List (HexCell × HexCell)) := ∀ e ∈ l, R e.1 e.2

private def Across (R : Rel) (z : ℕ → Bool) (r j : ℕ) :=
  (b.arm r j :: (b.cross z r j ++ [b.tip r j])).IsChain R

private theorem tile_chain (R : Rel) (z : ℕ → Bool) (r j : ℕ) :
    (b.tile r j (b.cross z r j) ++ [b.v r (4*(j+1)+1)]).IsChain R ↔
      R (b.v r (4*j+1)) (b.arm r j) ∧ b.Across R z r j ∧
      (b.cap r = true → R (b.v r (4*j+3)) (b.v r (4*j+4))) ∧
      R (b.v r (4*(j+1))) (b.v r (4*(j+1)+1)) := by
  rw [show 4*(j+1) = 4*j+4 by omega]
  cases hc : b.cap r <;>
    simp only [Across, tile, tip, hc, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append, List.isChain_cons_cons] <;>
    rw [← List.cons_append, List.isChain_split] <;>
    simp only [List.isChain_cons_cons, List.isChain_singleton, List.cons_append] <;> tauto

private theorem row_chain (R : Rel) (z : ℕ → Bool) (r : ℕ) :
    (b.row r (b.cross z r)).IsChain R ↔
      Along R (b.rails r) ∧ ∀ j < b.n, b.Across R z r j := by
  let f := fun j => b.tile r j (b.cross z r j)
  have aux (k : ℕ) : ([b.v r 0] ++ (List.range k).flatMap f ++ [b.v r (4*k+1)]).IsChain R ↔
      (∀ j < k+1, R (b.v r (4*j)) (b.v r (4*j+1))) ∧
      (∀ j < k, R (b.v r (4*j+1)) (b.arm r j) ∧
        (b.cap r = true → R (b.v r (4*j+3)) (b.v r (4*j+4)))) ∧
      ∀ j < k, b.Across R z r j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        List.append_assoc _ (f k)]
      have e : ∃ l, f k ++ [b.v r (4*(k+1)+1)] = b.v r (4*k+1) :: l := by
        unfold f tile
        exact ⟨_, rfl⟩
      obtain ⟨l, hl⟩ := e
      rw [hl, List.isChain_split, ← hl, ih, b.tile_chain]
      simp only [Nat.forall_lt_succ_right]
      tauto
  refine (aux b.n).trans ?_
  simp only [Along, rails, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.mem_range, List.forall_mem_cons]
  cases hc : b.cap r <;> simp [and_assoc]

private theorem run_chain (R : Rel) (sym : ∀ x y, R x y → R y x) (z : ℕ → Bool) (r : ℕ) :
    (b.mark r :: (b.run z r ++ [b.mark (r+1)])).IsChain R ↔
      Along R (b.turns r ++ b.rails r) ∧ ∀ j < b.n, b.Across R z r j := by
  have e (a c : HexCell) (l : List HexCell) :
      (a :: (l ++ [c])).IsChain R ↔ l.IsChain R ∧
        (∀ x ∈ l.head?, R a x) ∧ (∀ x ∈ l.getLast?, R x c) ∧ (l = [] → R a c) := by
    cases l with
    | nil => simp
    | cons x t =>
      rw [← List.cons_append, List.isChain_append]
      simp [List.isChain_cons_cons, and_assoc, and_left_comm, and_comm]
  have hr : (fun x y => R y x) = R := by
    funext x y
    exact propext ⟨sym _ _, sym _ _⟩
  have hd : (b.row r (b.cross z r)).head? = some (b.v r 0) := rfl
  have ht : (b.row r (b.cross z r)).getLast? = some (b.v r (4*b.n+1)) := by
    rw [row, List.getLast?_concat]
  have hn : b.row r (b.cross z r) ≠ [] := fun h => by rw [h] at hd; contradiction
  rw [e]
  unfold run turns
  dsimp only
  split <;> simp only [List.isChain_reverse, hr, List.head?_reverse, List.getLast?_reverse,
    List.reverse_eq_nil_iff, hd, ht, hn, b.row_chain, Along, List.forall_mem_append,
    List.forall_mem_cons, List.not_mem_nil, Option.mem_def, Option.some.injEq] <;>
    simp <;> tauto

private theorem tour_chain (R : Rel) (sym : ∀ x y, R x y → R y x) (z : ℕ → Bool) :
    (b.tour z).IsChain R ↔
      (∀ r ≤ b.h, Along R (b.turns r ++ b.rails r)) ∧
      ∀ r ≤ b.h, ∀ j < b.n, b.Across R z r j := by
  have aux (k : ℕ) : (b.route z k ++ [b.mark k]).IsChain R ↔
      (∀ r < k, Along R (b.turns r ++ b.rails r)) ∧
      ∀ r < k, ∀ j < b.n, b.Across R z r j := by
    induction k with
    | zero => simp [route]
    | succ k ih =>
      have h : b.route z (k+1) = b.route z k ++ b.mark k :: b.run z k := by
        simp [route, List.range_succ]
      rw [h, List.append_assoc, List.cons_append, List.isChain_split, ih, b.run_chain R sym]
      rw [Nat.forall_lt_succ_right, Nat.forall_lt_succ_right]
      tauto
  simpa only [tour, Nat.lt_succ_iff] using aux (b.h+1)

private def Attach (R : Rel) (r i j : ℕ) :=
  R (b.arm r j) (b.west i j) ∧ R (b.tip r j) (b.east i j)

private theorem crossing (R : Rel) (sym : ∀ x y, R x y → R y x) (z : ℕ → Bool)
    (r j : ℕ) (hr : r ≤ b.h) :
    b.Across R z r j ↔
      if z j then
        if r < b.h then b.Attach R r r j ∧ (b.bridge r j).IsChain R
        else R (b.arm r j) (b.tip r j)
      else if r = 0 then R (b.arm r j) (b.tip r j)
        else b.Attach R r (r-1) j ∧ (b.bridge (r-1) j).IsChain R := by
  have e (i : ℕ) : (b.arm r j :: (b.bridge i j ++ [b.tip r j])).IsChain R ↔
      b.Attach R r i j ∧ (b.bridge i j).IsChain R := by
    have h : R (b.east i j) (b.tip r j) ↔ R (b.tip r j) (b.east i j) := ⟨sym _ _, sym _ _⟩
    cases hl : b.long i j <;> simp [bridge, Attach, west, hl, h] <;> tauto
  unfold Across cross below take leave
  cases hz : z j
  · by_cases h : r = 0
    · simp [h]
    · simp [h, show r-1 < b.h by omega, e]
  · by_cases h : r < b.h <;> simp [h, e]

private def Select (R : Rel) (z : ℕ → Bool) := ∀ j < b.n,
  R (b.arm (if z j then b.h else 0) j) (b.tip (if z j then b.h else 0) j) ∧
    ∀ i < b.h, b.Attach R (if z j then i else i+1) i j

private theorem fixed_iff (R : Rel) : Along R b.fixed ↔
    (∀ r ≤ b.h, Along R (b.turns r ++ b.rails r)) ∧
    ∀ r < b.h, ∀ j < b.n, (b.bridge r j).IsChain R := by
  simp only [Along, fixed, List.forall_mem_append, List.forall_mem_flatMap,
    List.mem_range, Nat.lt_succ_iff, bars, List.forall_mem_cons]
  refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ =>
    forall_congr' fun j => forall_congr' fun _ => ?_
  cases h : b.long r j <;> simp [bridge, h, and_comm]

private theorem trace (R : Rel) (sym : ∀ x y, R x y → R y x) (z : ℕ → Bool) :
    (b.tour z).IsChain R ↔ Along R b.fixed ∧ b.Select R z := by
  rw [b.tour_chain R sym, b.fixed_iff, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have use (i j : ℕ) (hi : i < b.h) (hj : j < b.n) :
        b.Attach R (if z j then i else i+1) i j ∧ (b.bridge i j).IsChain R := by
      cases hz : z j
      · have e := (b.crossing R sym z (i+1) j hi).mp (h _ hi j hj)
        simpa [hz] using e
      · have e := (b.crossing R sym z i j hi.le).mp (h _ hi.le j hj)
        simpa [hz, hi] using e
    refine ⟨fun i hi j hj => (use i j hi hj).2, fun j hj =>
      ⟨?_, fun i hi => (use i j hi hj).1⟩⟩
    cases hz : z j
    · simpa [hz] using (b.crossing R sym z 0 j (Nat.zero_le _)).mp (h _ (Nat.zero_le _) j hj)
    · simpa [hz] using (b.crossing R sym z b.h j le_rfl).mp (h _ le_rfl j hj)
  · rintro ⟨bars, pick⟩ r hr j hj
    apply (b.crossing R sym z r j hr).mpr
    obtain ⟨endpt, side⟩ := pick j hj
    cases hz : z j <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at side endpt ⊢
    · split
      · subst r; exact endpt
      · have h : r-1 < b.h := by omega
        exact ⟨by simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using side _ h, bars _ h j hj⟩
    · split
      · rename_i h; exact ⟨side r h, bars r h j hj⟩
      · obtain rfl : r = b.h := by omega
        exact endpt

private theorem hex_sym (x y : HexCell) (h : HexAdj x y) : HexAdj y x := by
  simp [HexAdj, Prod.ext_iff] at h ⊢
  omega

private theorem fixed_hex : Along HexAdj b.fixed := by
  rw [b.fixed_iff]
  have hv (r x : ℕ) : HexAdj (b.v r x) (b.v r (x+1)) := by
    simp [HexAdj, v]
  have hu (r x : ℕ) : HexAdj (b.u r x) (b.u r (x+1)) := by
    simp [HexAdj, u]
  constructor
  · intro r hr
    simp only [Along, List.forall_mem_append]
    constructor
    · have step (x : ℕ) : HexAdj (b.h+2-r+x, 2*r) (b.v r x) ∧
          HexAdj (b.v r x) (b.h+2-(r+1)+x, 2*(r+1)) := by
        simp only [HexAdj, v, List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
        omega
      have he : (r+1)%2 = 0 ↔ r%2 ≠ 0 := by omega
      by_cases h : r%2 = 0
      · simpa [turns, mark, h, he] using And.intro (step 0).1 (step (4*b.n+1)).2
      · simpa [turns, mark, h, he] using And.intro (step (4*b.n+1)).1 (step 0).2
    · simp only [rails, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
        List.forall_mem_cons]
      refine ⟨fun j _ => hv _ _, fun j _ => ⟨hv _ _, ?_⟩⟩
      split
      · simpa only [List.forall_mem_singleton] using hv r (4*j+3)
      · simp
  · intro r _ j _
    cases hl : b.long r j <;> simp [bridge, hl, east, hu]

private theorem selected_hex (hv : b.Valid) (z : ℕ → Bool) : b.Select HexAdj z := by
  intro j hj
  constructor
  · cases hz : z j <;> simp [arm, tip, cap, HexAdj, v]
  intro i hi
  have sub : (i = 0 ∨ i+1 = b.h) → b.long i j = true := fun h => hv.2.2 i hi h j hj
  cases hz : z j <;> simp only [Attach, arm, tip, west, east, cap, v, u, HexAdj,
    Bool.false_eq_true, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil] <;> split_ifs <;> omega

private def Link (s : HexCell → ℕ) (x y : HexCell) :=
  x ∈ b.cells ∧ y ∈ b.cells ∧ (s x + 1 = s y ∨ s y + 1 = s x)

private theorem flip (s : HexCell → ℕ) (x y : HexCell) (h : b.Link s x y) : b.Link s y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private def rank (z : ℕ → Bool) (c : HexCell) := (b.tour z).idxOf c + 1

private theorem tour_nd (z : ℕ → Bool) : (b.tour z).Nodup :=
  (b.tour_perm z).nodup_iff.mpr b.cells_nd

private theorem tour_mark (z : ℕ → Bool) (k : ℕ) (hk : k ≤ b.h + 1) :
    ∃ l, b.tour z = b.route z k ++ b.mark k :: l := by
  have aux (m : ℕ) (hm : k ≤ m) :
      ∃ l, b.route z m ++ [b.mark m] = b.route z k ++ b.mark k :: l := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨[], rfl⟩
    | succ m hm ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨l ++ b.run z m ++ [b.mark (m+1)], ?_⟩
      have e := congrArg (fun t => t ++ b.run z m ++ [b.mark (m+1)]) hl
      simpa [route, List.range_succ, List.append_assoc] using e
  exact aux _ hk

private theorem mark_rank (z : ℕ → Bool) (k : ℕ) (hk : k ≤ b.h + 1) :
    b.rank z (b.mark k) = (b.route z k).length+1 := by
  obtain ⟨l, hl⟩ := b.tour_mark z k hk
  have hn := b.tour_nd z
  rw [hl, List.nodup_append] at hn
  have h : b.mark k ∉ b.route z k := fun hx => hn.2.2 _ hx _ (by simp) rfl
  rw [rank, hl, List.idxOf_append_of_notMem h]
  simp

private theorem mark_mem (k : ℕ) (hk : k ≤ b.h + 1) : b.mark k ∈ b.cells := by
  let z := fun _ : ℕ => true
  obtain ⟨l, hl⟩ := b.tour_mark z k hk
  rw [← (b.tour_perm z).mem_iff, hl]
  simp

private def Numbering (s : HexCell → ℕ) :=
  Set.BijOn s {c | c ∈ b.cells} (Set.Icc 1 b.cells.length) ∧
    s (b.mark 0) = 1 ∧ s (b.mark (b.h+1)) = b.cells.length

private theorem rank_numbering (z : ℕ → Bool) : b.Numbering (b.rank z) := by
  have h := b.tour_perm z
  refine ⟨⟨fun x hx => ?_, fun x hx y _ e => ?_, fun k hk => ?_⟩, ?_, ?_⟩
  · have ht := List.idxOf_lt_length_of_mem (h.mem_iff.mpr hx)
    rw [Set.mem_Icc, rank, ← h.length_eq]
    omega
  · exact (List.idxOf_inj (h.mem_iff.mpr (show x ∈ b.cells from hx))).mp (Nat.succ.inj e)
  · obtain ⟨h₁, h₂⟩ := Set.mem_Icc.mp hk
    rw [← h.length_eq] at h₂
    have hi : k-1 < (b.tour z).length := by omega
    refine ⟨(b.tour z)[k-1], h.mem_iff.mp (List.getElem_mem hi), ?_⟩
    rw [rank, (b.tour_nd z).idxOf_getElem]
    omega
  · rw [b.mark_rank z 0 (by omega)]
    simp [route]
  · rw [b.mark_rank z _ le_rfl, ← h.length_eq, tour, List.length_append]
    rfl

private theorem rank_chain (z : ℕ → Bool) : (b.tour z).IsChain (b.Link (b.rank z)) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have m := b.tour_perm z
  refine ⟨m.mem_iff.mp (List.getElem_mem _), m.mem_iff.mp (List.getElem_mem _), Or.inl ?_⟩
  rw [rank, rank, (b.tour_nd z).idxOf_getElem, (b.tour_nd z).idxOf_getElem]

private theorem rank_elim {R : Rel} {z : ℕ → Bool} (sym : ∀ x y, R x y → R y x)
    (hc : (b.tour z).IsChain R) {x y : HexCell} (he : b.Link (b.rank z) x y) : R x y := by
  have f (a c : HexCell) (ha : a ∈ b.cells) (hd : c ∈ b.cells)
      (h : b.rank z a + 1 = b.rank z c) : R a c := by
    have h₁ := List.idxOf_lt_length_of_mem ((b.tour_perm z).mem_iff.mpr ha)
    have h₂ := List.idxOf_lt_length_of_mem ((b.tour_perm z).mem_iff.mpr hd)
    have hi : (b.tour z).idxOf a + 1 = (b.tour z).idxOf c := Nat.succ.inj h
    have hstep := List.isChain_iff_getElem.mp hc _ (hi.symm ▸ h₂ : (b.tour z).idxOf a+1 < _)
    simpa only [hi, List.getElem_idxOf] using hstep
  exact he.2.2.elim (f _ _ he.1 he.2.1) fun h => sym _ _ (f _ _ he.2.1 he.1 h)

private theorem rank_edges (z : ℕ → Bool) : Along (b.Link (b.rank z)) b.fixed ∧
    b.Select (b.Link (b.rank z)) z :=
  (b.trace _ (b.flip _) z).mp (b.rank_chain z)

private theorem numbered_tour {s : HexCell → ℕ} (hs : b.Numbering s) (z : ℕ → Bool)
    (h : (b.tour z).IsChain (b.Link s)) : ∀ x ∈ b.cells, s x = b.rank z x := by
  have perm := b.tour_perm z
  have step := List.isChain_iff_getElem.mp h
  have lab (k : ℕ) (hk : k < (b.tour z).length) : s (b.tour z)[k] = k+1 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        obtain ⟨l, hl⟩ := b.tour_mark z 0 (by omega)
        simp [hl, route, hs.2.1]
      | succ k =>
        have e := (step k hk).2.2
        have h₀ := ih k (by omega) (by omega)
        cases k with
        | zero =>
          have := (Set.mem_Icc.mp (hs.1.mapsTo (perm.mem_iff.mp (List.getElem_mem hk)))).1
          omega
        | succ i =>
          have h₁ := ih i (by omega) (by omega)
          have ne : s (b.tour z)[i] ≠ s (b.tour z)[i+1+1] := by
            intro he
            have := hs.1.injOn (perm.mem_iff.mp (List.getElem_mem (by omega)))
              (perm.mem_iff.mp (List.getElem_mem hk)) he
            have := (b.tour_nd z).getElem_inj_iff.mp this
            omega
          omega
  intro x hx
  have hx' := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr hx)
  simpa only [List.getElem_idxOf, rank] using lab _ hx'

private def Matches (z : ℕ → Bool) := ∀ r ≤ b.h, (b.takeAll z r).length = b.target r

private theorem clues_iff (z : ℕ → Bool) :
    (∀ e ∈ b.clues, b.rank z e.1 = e.2) ↔ b.Matches z := by
  simp only [clues, List.forall_mem_cons, List.forall_mem_map, List.mem_range,
    Nat.lt_succ_iff, (b.rank_numbering z).2.1, true_and, Matches]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [b.mark_rank z _ (by omega)]
  exact b.route_length z r

private theorem clues_nd : (b.clues.map Prod.fst).Nodup := by
  have inj : Function.Injective b.mark := fun i j h => by
    have he := congrArg Prod.snd h
    simp [mark] at he
    omega
  simp only [clues, List.map_cons, List.map_map, List.nodup_cons]
  refine ⟨?_, List.nodup_range.map (fun i j h => Nat.succ.inj (inj h))⟩
  simp [Function.comp_def, inj.eq_iff]

private theorem accept (hv : b.Valid) (z : ℕ → Bool) (h : b.Matches z) :
    WellFormed b.puzzle ∧ RikudoFeasible b.puzzle := by
  have hb := (b.rank_numbering z).1
  have hhex := (b.trace HexAdj hex_sym z).mpr ⟨b.fixed_hex, b.selected_hex hv z⟩
  have ha : ∀ c ∈ b.cells, ∀ d ∈ b.cells, b.rank z c + 1 = b.rank z d → HexAdj c d :=
    fun _ hc _ hd e => b.rank_elim hex_sym hhex ⟨hc, hd, Or.inl e⟩
  have hl := (b.rank_edges z).1
  have hg := (b.clues_iff z).mpr h
  have mem (e) (he : e ∈ b.clues) : e.1 ∈ b.cells := by
    simp only [clues, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨r, hr, rfl⟩ <;> apply b.mark_mem <;> omega
  refine ⟨⟨b.cells_nd, connected_of_labels (List.length_pos_of_mem (b.mark_mem 0 (by omega)))
    hb ha, fun e he => ⟨mem e he, ?_⟩, b.clues_nd, ?_, fun e he => ?_⟩,
    b.rank z, hb, ha, hg, fun e he => (hl e he).2.2⟩
  · rw [← hg e he]
    exact Set.mem_Icc.mp (hb.mapsTo (mem e he))
  · exact (List.Nodup.of_map _ b.clues_nd).map_on fun e he d hd eq =>
      List.inj_on_of_nodup_map b.clues_nd he hd (hb.injOn (mem e he) (mem d hd)
        (by rw [hg e he, hg d hd, eq]))
  · exact ⟨(hl e he).1, (hl e he).2.1, b.fixed_hex e he⟩

/-! ## Reading a numbering

Compare the given numbering to the tour using every bridge from below. At each cell the two
paths have the same degree, because their endpoints agree. Therefore a lost edge at a cell means
a new edge there, and conversely. A lost edge cannot be prescribed. Its two ends must be ports.
-/

private theorem exchange {s t : HexCell → ℕ} (hs : b.Numbering s) (ht : b.Numbering t)
    {x y : HexCell} (h : b.Link s x y) (miss : ¬ b.Link t x y) :
    ∃ w, b.Link t x w ∧ ¬ b.Link s x w := by
  by_contra! incl
  obtain ⟨hx, hy, he⟩ := h
  have neq : ∀ w, b.Link t x w → s w ≠ s y := by
    intro w hw ew
    apply miss
    rwa [← hs.1.injOn hw.2.1 hy ew]
  have hmx := Set.mem_Icc.mp (ht.1.mapsTo hx)
  have hmy := Set.mem_Icc.mp (hs.1.mapsTo hy)
  have lo (e : 1 < t x) : ∃ a, b.Link t x a ∧ t a + 1 = t x := by
    obtain ⟨a, ha, ea⟩ := ht.1.surjOn (Set.mem_Icc.mpr
      (show 1 ≤ t x - 1 ∧ t x - 1 ≤ b.cells.length by omega))
    exact ⟨a, ⟨hx, ha, Or.inr (by omega)⟩, by omega⟩
  have hi (e : t x < b.cells.length) : ∃ a, b.Link t x a ∧ t x + 1 = t a := by
    obtain ⟨a, ha, ea⟩ := ht.1.surjOn (Set.mem_Icc.mpr
      (show 1 ≤ t x+1 ∧ t x+1 ≤ b.cells.length by omega))
    exact ⟨a, ⟨hx, ha, Or.inl ea.symm⟩, ea.symm⟩
  by_cases h₁ : t x = 1
  · have ex := ht.1.injOn hx (b.mark_mem 0 (by omega)) (h₁.trans ht.2.1.symm)
    have sx : s x = 1 := ex.symm ▸ hs.2.1
    obtain ⟨a, ha, -⟩ := hi (by clear hi lo; omega)
    clear hi lo
    have := neq a ha
    have := (incl a ha).2.2
    have := Set.mem_Icc.mp (hs.1.mapsTo ha.2.1)
    omega
  obtain ⟨a, ha, ea⟩ := lo (by clear hi lo; omega)
  clear lo
  have := neq a ha
  have := (incl a ha).2.2
  by_cases h₂ : t x = b.cells.length
  · clear hi
    have ex := ht.1.injOn hx (b.mark_mem _ le_rfl) (h₂.trans ht.2.2.symm)
    have sx : s x = b.cells.length := ex.symm ▸ hs.2.2
    have := Set.mem_Icc.mp (hs.1.mapsTo ha.2.1)
    omega
  obtain ⟨c, hc, ec⟩ := hi (by clear hi; omega)
  clear hi
  have ac : s a ≠ s c := fun eq => by
    rw [hs.1.injOn ha.2.1 hc.2.1 eq] at ea
    omega
  have := neq c hc
  have := (incl c hc).2.2
  omega

private def p (r j : ℕ) (d : Bool) := if d then b.tip r j else b.arm r j

private def q (r j : ℕ) (d : Bool) := if d then b.east r j else b.west r j

private def ref := b.rank (fun _ => true)

private def Lost (s : HexCell → ℕ) (x : HexCell) := ∃ y, b.Link b.ref x y ∧ ¬ b.Link s x y

private def New (s : HexCell → ℕ) (x y : HexCell) := b.Link s x y ∧ ¬ b.Link b.ref x y

private def Missing (s : HexCell → ℕ) (r j : ℕ) (d : Bool) :=
  ¬ b.Link s (b.p r j d) (if r < b.h then b.q r j d else b.p r j (!d))

private def Exposed (s : HexCell → ℕ) (x : HexCell) :=
  (∃ r ≤ b.h, ∃ j < b.n, ∃ d, x = b.p r j d ∧ b.Missing s r j d) ∨
  (∃ r < b.h, ∃ j < b.n, ∃ d, x = b.q r j d ∧ b.Missing s r j d)

private theorem ref_pq (r j : ℕ) (d : Bool) (hr : r < b.h) (hj : j < b.n) :
    b.Link b.ref (b.p r j d) (b.q r j d) := by
  have h := ((b.rank_edges (fun _ => true)).2 j hj).2 r hr
  cases d
  · exact h.1
  · exact h.2

private theorem ref_top (j : ℕ) (d : Bool) (hj : j < b.n) :
    b.Link b.ref (b.p b.h j d) (b.p b.h j (!d)) := by
  have h := ((b.rank_edges (fun _ => true)).2 j hj).1
  cases d
  · exact h
  · exact b.flip _ _ _ h

private theorem exposed {s : HexCell → ℕ} (fix : Along (b.Link s) b.fixed)
    {x : HexCell} (lost : b.Lost s x) : b.Exposed s x := by
  let R : Rel := fun x y => b.Link s x y ∨ (b.Exposed s x ∧ b.Exposed s y)
  have sym : ∀ x y, R x y → R y x := fun x y h =>
    h.imp (b.flip _ _ _) And.symm
  have e : b.Select R (fun _ => true) := by
    intro j hj
    constructor
    · change R (b.arm b.h j) (b.tip b.h j)
      by_cases h : b.Link s (b.arm b.h j) (b.tip b.h j)
      · exact Or.inl h
      refine Or.inr ⟨Or.inl ⟨_, le_rfl, j, hj, false, rfl, ?_⟩,
        Or.inl ⟨_, le_rfl, j, hj, true, rfl, ?_⟩⟩
      · simpa [Missing, p] using h
      · simpa [Missing, p] using (mt (b.flip s (b.tip b.h j) (b.arm b.h j)) h)
    · intro i hi
      have k (d : Bool) : R (b.p i j d) (b.q i j d) := by
        by_cases h : b.Link s (b.p i j d) (b.q i j d)
        · exact Or.inl h
        have m : b.Missing s i j d := by simpa [Missing, hi] using h
        exact Or.inr ⟨Or.inl ⟨_, hi.le, j, hj, d, rfl, m⟩, Or.inr ⟨_, hi, j, hj, d, rfl, m⟩⟩
      exact ⟨k false, k true⟩
  have hc := (b.trace R sym (fun _ => true)).mpr ⟨fun e he => Or.inl (fix e he), e⟩
  obtain ⟨y, hy, h⟩ := lost
  exact ((b.rank_elim sym hc hy).resolve_left h).1

private theorem pp_adj {r j i k : ℕ} {d e : Bool} (h : HexAdj (b.p r j d) (b.p i k e)) :
    r = i ∧ j = k ∧ e = !d ∧ (r = 0 ∨ r = b.h) := by
  have hr : r = i := by
    cases d <;> cases e <;> simp [p, arm, tip, v, HexAdj, Prod.ext_iff] at h <;> omega
  subst i
  have hc : b.cap r = true := by
    by_contra! he
    cases d <;> cases e <;> simp [p, arm, tip, he, v, HexAdj, Prod.ext_iff] at h <;> omega
  refine ⟨rfl, ?_, ?_, by simpa [cap] using hc⟩ <;>
    cases d <;> cases e <;> simp [p, arm, tip, hc, v, HexAdj, Prod.ext_iff] at h ⊢ <;> omega

private theorem qq_adj {r j i k : ℕ} {d e : Bool} (h : HexAdj (b.q r j d) (b.q i k e)) :
    r = i ∧ j = k ∧ e = !d ∧ b.long r j = false := by
  have hr : r = i := by
    cases d <;> cases e <;> simp [q, west, east, u, HexAdj, Prod.ext_iff] at h <;> omega
  subst i
  have hj : j = k := by
    cases d <;> cases e <;> cases hj : b.long r j <;> cases hk : b.long r k <;>
      simp [q, west, east, u, HexAdj, Prod.ext_iff, hj, hk] at h <;> omega
  subst k
  cases d <;> cases e <;> cases hl : b.long r j <;>
    simp [q, west, east, u, HexAdj, Prod.ext_iff, hl] at h ⊢

private theorem pq_adj (hv : b.Valid) {r j i k : ℕ} {d e : Bool}
    (hi : i < b.h) (hk : k < b.n)
    (h : HexAdj (b.p r j d) (b.q i k e)) : (r = i ∨ r = i+1) ∧ j = k ∧ d = e := by
  have row : r = i ∨ r = i+1 := by
    cases d <;> cases e <;> simp [p, arm, tip, q, west, east, u, v, HexAdj, Prod.ext_iff] at h <;>
      omega
  have capLong : (r = 0 ∨ r = b.h) → b.long i k = true := fun he =>
    hv.2.2 _ hi (by omega) _ hk
  refine ⟨row, ?_⟩
  by_cases endRow : r = 0 ∨ r = b.h
  · have hl := capLong endRow
    cases d <;> cases e <;>
      simp [p, tip, arm, cap, q, west, east, u, v, HexAdj, Prod.ext_iff, hl, endRow] at h ⊢ <;>
      omega
  · cases d <;> cases e <;> cases hl : b.long i k <;>
      simp [p, tip, arm, cap, q, west, east, u, v, HexAdj, Prod.ext_iff, hl, endRow] at h ⊢ <;>
      omega

private theorem ref_short {r j : ℕ} (d : Bool) (hr : r < b.h) (hj : j < b.n)
    (hl : b.long r j = false) : b.Link b.ref (b.q r j d) (b.q r j (!d)) := by
  have h := ((b.fixed_iff (b.Link b.ref)).mp (b.rank_edges (fun _ => true)).1).2 r hr j hj
  simp [bridge, hl] at h
  cases d
  · simpa [q, west, hl] using h
  · simpa [q, west, hl] using b.flip _ _ _ h

private structure Path (s : HexCell → ℕ) : Prop where
  num : b.Numbering s
  fix : Along (b.Link s) b.fixed
  hex : ∀ x y, b.Link s x y → HexAdj x y

private theorem replace {s : HexCell → ℕ} (hs : b.Path s) {x : HexCell} (h : b.Lost s x) :
    ∃ y, b.New s x y ∧ b.Exposed s y := by
  obtain ⟨w, hw, hn⟩ := h
  obtain ⟨y, hy, hny⟩ := b.exchange (b.rank_numbering _) hs.num hw hn
  have miss := mt (b.flip b.ref y x) hny
  exact ⟨y, ⟨hy, hny⟩, b.exposed hs.fix (b.exchange hs.num (b.rank_numbering _)
    (b.flip _ _ _ hy) miss)⟩

private theorem down (hv : b.Valid) {s : HexCell → ℕ} (hs : b.Path s) {r j : ℕ} {d : Bool}
    (hr : r ≤ b.h) (hj : j < b.n) (m : b.Missing s r j d) :
    if r = 0 then b.Link s (b.p 0 j d) (b.p 0 j (!d))
    else b.Missing s (r-1) j d ∧ b.Link s (b.p r j d) (b.q (r-1) j d) := by
  have lost : b.Lost s (b.p r j d) := by
    refine ⟨_, ?_, m⟩
    split
    · exact b.ref_pq _ _ _ (by omega) hj
    · obtain rfl : r = b.h := by omega
      exact b.ref_top _ _ hj
  obtain ⟨y, ⟨hy, hn⟩, ex⟩ := b.replace hs lost
  rcases ex with ⟨i, _, k, _, e, rfl, _⟩ | ⟨i, hi, k, hk, e, rfl, hm⟩
  · obtain ⟨rfl, rfl, rfl, he⟩ := b.pp_adj (hs.hex _ _ hy)
    rcases he with rfl | rfl
    · simpa using hy
    · exact (hn (b.ref_top _ _ hj)).elim
  · obtain ⟨he, rfl, rfl⟩ := b.pq_adj hv hi hk (hs.hex _ _ hy)
    rcases he with rfl | rfl
    · exact (hn (b.ref_pq _ _ _ hi hj)).elim
    · simpa using And.intro hm hy

private theorem up (hv : b.Valid) {s : HexCell → ℕ} (hs : b.Path s) {r j : ℕ} {d : Bool}
    (hr : r < b.h) (hj : j < b.n) (m : b.Missing s r j d) : b.Missing s (r+1) j d := by
  have lost : b.Lost s (b.q r j d) := by
    have h := b.ref_pq r j d hr hj
    simp only [Missing, hr, ↓reduceIte] at m
    exact ⟨_, b.flip _ _ _ h, mt (b.flip _ _ _) m⟩
  obtain ⟨y, ⟨hy, hn⟩, ex⟩ := b.replace hs lost
  rcases ex with ⟨i, _, k, _, e, rfl, hm⟩ | ⟨i, _, k, _, e, rfl, _⟩
  · obtain ⟨he, rfl, rfl⟩ := b.pq_adj hv hr hj (hex_sym _ _ (hs.hex _ _ hy))
    rcases he with rfl | rfl
    · exact (hn (b.flip _ _ _ (b.ref_pq _ _ _ hr hj))).elim
    · exact hm
  · obtain ⟨rfl, rfl, rfl, hl⟩ := b.qq_adj (hs.hex _ _ hy)
    exact (hn (b.ref_short _ hr hj hl)).elim

private theorem select_of_path (hv : b.Valid) {s : HexCell → ℕ} (hs : b.Path s) :
    ∃ z, b.Select (b.Link s) z := by
  classical
  refine ⟨fun j => decide (b.Link s (b.arm b.h j) (b.tip b.h j)), fun j hj => ?_⟩
  have prop (d : Bool) (r : ℕ) (hr : r ≤ b.h) :
      b.Missing s r j d ↔ b.Missing s b.h j d := by
    suffices ∀ k, r ≤ k → k ≤ b.h → (b.Missing s r j d ↔ b.Missing s k j d) from
      this _ hr le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ i _ ih =>
      intro hi
      refine (ih (by omega)).trans ⟨b.up hv hs hi hj, fun hm => ?_⟩
      have h := b.down hv hs hi hj hm
      rw [ite_eq_right (Nat.succ_ne_zero _)] at h
      exact h.1
  have top (d : Bool) : b.Missing s b.h j d ↔ ¬b.Link s (b.arm b.h j) (b.tip b.h j) := by
    cases d
    · simp [Missing, p]
    · simp only [Missing, lt_self_iff_false, ↓reduceIte, p, Bool.not_true,
        Bool.false_eq_true]
      exact not_congr ⟨b.flip _ _ _, b.flip _ _ _⟩
  split_ifs with h
  · have e := of_decide_eq_true h
    refine ⟨e, fun i hi => ?_⟩
    have a (d : Bool) : b.Link s (b.p i j d) (b.q i j d) := by
      have ht := (prop d i hi.le).trans (top d)
      simp only [Missing, hi, ↓reduceIte] at ht
      exact of_not_not fun hn => ht.mp hn e
    exact ⟨a false, a true⟩
  · have m (d : Bool) (r : ℕ) (hr : r ≤ b.h) : b.Missing s r j d :=
      (prop d r hr).mpr ((top d).mpr fun he => h (decide_eq_true he))
    refine ⟨?_, fun i hi => ?_⟩
    · have a := b.down hv hs (Nat.zero_le _) hj (m false 0 (Nat.zero_le _))
      rw [ite_eq_left rfl] at a
      exact a
    · have a (d : Bool) : b.Link s (b.p (i+1) j d) (b.q i j d) := by
        have e := b.down hv hs hi hj (m d _ hi)
        rw [ite_eq_right (Nat.succ_ne_zero _)] at e
        exact e.2
      exact ⟨a false, a true⟩

private theorem last_number (hv : b.Valid) : b.number b.h = b.cells.length := by
  let z := fun _ : ℕ => true
  have ht : b.take z b.h = fun _ => [] := by funext; simp [take]
  have he : (b.takeAll z b.h).length = b.target b.h := by simp [takeAll, ht, hv.2.1]
  rw [← (b.route_length z b.h).mpr he, ← b.mark_rank z _ le_rfl]
  exact (b.rank_numbering z).2.2

private theorem correct (hv : b.Valid) :
    WellFormed b.puzzle ∧ RikudoFeasible b.puzzle ↔ ∃ z, b.Matches z := by
  refine ⟨?_, fun ⟨z, hz⟩ => b.accept hv z hz⟩
  rintro ⟨hw, s, bij, adj, given, req⟩
  have g₀ : s (b.mark 0) = 1 := given _ (List.mem_cons_self ..)
  have g (r : ℕ) (hr : r ≤ b.h) : s (b.mark (r+1)) = b.number r :=
    given (b.mark (r+1), b.number r) (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩))
  have hs : b.Path s := by
    refine ⟨⟨bij, g₀, (g _ le_rfl).trans (b.last_number hv)⟩, fun e he => ?_, ?_⟩
    · obtain ⟨a, c, _⟩ := hw.2.2.2.2.2 e he
      exact ⟨a, c, req e he⟩
    · rintro x y ⟨hx, hy, h | h⟩
      · exact adj x hx y hy h
      · exact hex_sym _ _ (adj y hy x hx h)
  obtain ⟨z, hz⟩ := b.select_of_path hv hs
  have num := b.numbered_tour hs.num z ((b.trace _ (b.flip s) z).mpr ⟨hs.fix, hz⟩)
  refine ⟨z, fun r hr => (b.route_length z r).mp ?_⟩
  rw [← b.mark_rank z _ (by omega), ← num _ (b.mark_mem _ (by omega)), g r hr]

private theorem weight (z : ℕ → Bool) {r : ℕ} (hr : r < b.h) :
    (b.takeAll z r).length = 2 * ((List.range b.n).filter z).length +
      (((List.range b.n).filter (b.long r)).filter z).length := by
  unfold takeAll
  generalize List.range b.n = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    cases hz : z j <;> cases h : b.long r j <;> simp [take, bridge, hr, hz, h] <;> omega

end Board

/-! ## Exact hitting set

Let `m` be the number of occurrences in the input. Use the first occurrence of a label as
its column, and add `m` spare columns. The two outside strips have only long bridges, and
require exactly `m` columns to be selected. In an inside strip the long bridges are precisely
the columns of one input set. The required length `2*m + 1` then means one hit.
-/

open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

private abbrev Family := List (List ℕ)

private def border (f : Family) (r : ℕ) := decide (r = 0) || decide (r = f.length+1)

private def build (f : Family) : Board where
  n := f.flatten.length + f.flatten.length
  h := f.length + 2
  long r j := border f r || ((f.getD (r-1) []).any fun x => decide (f.flatten.idxOf x = j))
  target r := if r = f.length+2 then 0 else if border f r then 3*f.flatten.length
    else 2*f.flatten.length + 1

private theorem valid (f : Family) : (build f).Valid := by
  refine ⟨by simp [build], by simp [build], fun r hr he j _ => ?_⟩
  simp only [build] at he
  have : r = 0 ∨ r = f.length+1 := by omega
  simp [build, border, this]

private def votes (f : Family) (z : ℕ → Bool) := ((List.range (build f).n).filter z).length

private theorem count_border (f : Family) (z : ℕ → Bool) (r : ℕ) (h : border f r = true) :
    ((build f).takeAll z r).length = (build f).target r ↔ votes f z = f.flatten.length := by
  have hr : r < f.length+2 := by simp [border] at h; omega
  rw [(build f).weight z hr]
  have hl : (build f).long r = fun _ => true := by funext; simp [build, h]
  rw [hl]
  simp [votes, build, h, hr.ne]
  omega

private theorem active {f : Family} (i : ℕ) (hi : i < f.length) (nd : f[i].Nodup) :
    ((List.range (build f).n).filter ((build f).long (i+1))).Perm
      (f[i].map (fun x => f.flatten.idxOf x)) := by
  have mem (x) (hx : x ∈ f[i]) : x ∈ f.flatten :=
    List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hx⟩
  have d := nd.map_on (f := fun x => f.flatten.idxOf x)
    (fun x hx _ _ => (List.idxOf_inj (mem x hx)).mp)
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) d]
  intro j
  have h : border f (i+1) = false := by simp [border, hi.ne]
  have get : f.getD i [] = f[i] := by simp [List.getD_eq_getElem?_getD, hi]
  simp only [List.mem_filter, build, h, Bool.false_or, Nat.add_sub_cancel, get,
    List.any_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
  apply and_iff_right_of_imp
  rintro ⟨x, hx, rfl⟩
  have := List.idxOf_lt_length_of_mem (mem x hx)
  omega

private theorem fits {f : Family} (nd : ∀ t ∈ f, t.Nodup) (z : ℕ → Bool) :
    (build f).Matches z ↔ votes f z = f.flatten.length ∧
      ∀ t ∈ f, (t.filter fun x => z (f.flatten.idxOf x)).length = 1 := by
  have row (i : ℕ) (hi : i < f.length) (hv : votes f z = f.flatten.length) :
      ((build f).takeAll z (i+1)).length = (build f).target (i+1) ↔
        (f[i].filter fun x => z (f.flatten.idxOf x)).length = 1 := by
    have h : border f (i+1) = false := by simp [border, hi.ne]
    have sub := ((active i hi (nd _ (List.getElem_mem hi))).filter z).length_eq
    rw [List.filter_map, List.length_map] at sub
    rw [(build f).weight z (show i+1 < f.length+2 by omega), sub]
    change 2 * votes f z + _ = _ ↔ _
    rw [hv]
    simp [build, h, show i ≠ f.length+1 by omega, Function.comp_def]
  constructor
  · intro h
    have hv := (count_border f z 0 (by simp [border])).mp (h 0 (Nat.zero_le _))
    refine ⟨hv, fun t ht => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact (row i hi hv).mp (h _ (by simp [build]; omega))
  · rintro ⟨hv, hall⟩ r hr
    change r ≤ f.length+2 at hr
    by_cases he : r = f.length+2
    · subst r
      have ht : (build f).take z (f.length+2) = fun _ => [] := by
        funext; simp [Board.take, build]
      rw [Board.takeAll, ht]
      simp [build]
    by_cases hb : border f r = true
    · exact (count_border f z r hb).mpr hv
    have hn : r ≠ 0 ∧ r ≠ f.length+1 := by simpa [border] using hb
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1
    have hi : i < f.length := by omega
    exact (row i hi hv).mpr (hall _ (List.getElem_mem hi))

private theorem balance (f : Family) (g : ℕ → Bool) : ∃ z, votes f z = f.flatten.length ∧
    ∀ x ∈ f.flatten, z (f.flatten.idxOf x) = g (f.flatten.idxOf x) := by
  let m := f.flatten.length
  let z := fun i => if i < m then g i else !g (i-m)
  refine ⟨z, ?_, fun x hx => ite_eq_left (List.idxOf_lt_length_of_mem hx)⟩
  change ((List.range (m+m)).filter z).length = m
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have a : (List.range m).filter z = (List.range m).filter g := by
    apply List.filter_congr
    intro i hi
    simp [z, List.mem_range.mp hi]
  rw [a]
  simpa [Function.comp_def, z] using (List.length_eq_length_filter_add (l := List.range m) g).symm

private theorem solution (i : ExactHittingSetInstance) (hw : ExactHittingSet.WellFormed i) :
    (∃ z, (build i.2).Matches z) ↔ ExactHittingSetFeasible i := by
  have nd := fun t ht => (hw t ht).1
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(Finset.range i.1).filter (fun x => z (i.2.flatten.idxOf x)),
      fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1, fun t ht => ?_⟩
    rw [← ((fits nd z).mp hz).2 t ht]
    congr 1
    apply List.filter_congr
    intro x hx
    simp [(hw t ht).2 x hx]
  · rintro ⟨W, _, hw'⟩
    let g := fun k => decide (i.2.flatten.getD k 0 ∈ W)
    obtain ⟨z, hv, hz⟩ := balance i.2 g
    refine ⟨z, (fits nd z).mpr ⟨hv, fun t ht => ?_⟩⟩
    rw [← hw' t ht]
    congr 1
    apply List.filter_congr
    intro x hx
    have hmem := List.mem_flatten.mpr ⟨t, ht, hx⟩
    rw [hz x hmem]
    simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (List.idxOf_lt_length_of_mem hmem), Option.getD_some, List.getElem_idxOf]

/-! ## Polynomial time

All loops below run over the list of sets, the flattened list of occurrences, or lists built
from these by a fixed number of copies and added entries. The binary bound on the universe
is used only in comparisons.
-/

-- The frame projection and indexed search follow SerializabilityOfDatabaseHistoriesMemNP.
private theorem rawHead {α : Type} [BitstringEncoding α] :
    PolyRaw fun q : List α × α => q.1.headD q.2 := by
  refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨l, d⟩
  cases l with
  | nil => simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  | cons a l =>
    have h : delimit (bitEncode a) ≠ [] := by
      intro e
      simpa using congrArg List.length e
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, h]

private theorem rawIndex : PolyRaw fun p : List ℕ × ℕ => p.1.idxOf p.2 := by
  have h := rawFilter (l := fun p : List ℕ × ℕ => p.1.zipIdx)
    (p := fun p q => decide (q.1 = p.2)) (PolyRaw.fst.comp PolyRaw.zipIdx)
    (rawEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd))
  have m := PolyRaw.listMap (f := fun _ q => q.2) h (PolyRaw.snd.comp PolyRaw.snd)
  refine ((m.pair (PolyRaw.fst.comp PolyRaw.length)).comp rawHead).congr fun ⟨l, a⟩ => ?_
  simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
    List.findIdx?_eq_fst_find?_zipIdx, beq_eq_decide]

private theorem rawGet : PolyRaw fun p : Family × ℕ => p.1.getD p.2 [] := by
  refine ((PolyRaw.dropTakeOne.pair (PolyRaw.const ([] : List ℕ))).comp rawHead).congr
    fun ⟨l, i⟩ => ?_
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
    List.getD_eq_getElem?_getD]

section Emitter

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
  {f : α → Family} {r j x : α → ℕ}

private theorem rawIf {p : α → Prop} [DecidablePred p] {g h : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw fun a => if p a then g a else h a :=
  (hp.ite hg hh).congr fun a => by simp

private theorem rawN (hf : PolyRaw f) : PolyRaw fun a => (build (f a)).n := by
  have m := (hf.comp PolyRaw.flatten).comp PolyRaw.length
  exact m.natAdd m

private theorem rawH (hf : PolyRaw f) : PolyRaw fun a => (build (f a)).h :=
  (hf.comp PolyRaw.length).natAdd (PolyRaw.const 2)

private theorem cols (hf : PolyRaw f) : PolyRaw fun a => List.range (build (f a)).n := by
  have l := hf.comp PolyRaw.flatten
  exact ((l.append l).comp PolyRaw.rangeLength).congr fun _ => by rw [List.length_append]; rfl

private theorem rows (hf : PolyRaw f) : PolyRaw fun a => List.range (build (f a)).h := by
  refine ((hf.append (PolyRaw.const [[], []])).comp PolyRaw.rangeLength).congr fun a => ?_
  rw [List.length_append]; rfl

private theorem plusOne (hx : PolyRaw fun a => List.range (x a)) (h : PolyRaw x) :
    PolyRaw fun a => List.range (x a + 1) :=
  (hx.append h.singleton).congr fun _ => List.range_succ.symm

private theorem rawBorder (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => border (f a) (r a) :=
  PolyRaw.boolOp Bool.or (rawEq hr (PolyRaw.const 0))
    (rawEq hr ((hf.comp PolyRaw.length).comp PolyRaw.succ))

private theorem rawLong (hf : PolyRaw f) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw fun a => (build (f a)).long (r a) (j a) := by
  have l := (hf.pair (hr.natSub (PolyRaw.const 1))).comp rawGet
  exact PolyRaw.boolOp Bool.or (rawBorder hf hr)
    (rawAny (p := fun a x => decide ((f a).flatten.idxOf x = j a)) l
      (rawEq (((PolyRaw.fst.comp (hf.comp PolyRaw.flatten)).pair PolyRaw.snd).comp rawIndex)
        (PolyRaw.fst.comp hj)))

private theorem rawCap (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).cap (r a) :=
  PolyRaw.boolOp Bool.or (rawEq hr (PolyRaw.const 0)) (rawEq hr (rawH hf))

private theorem rawTarget (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).target (r a) := by
  have m := (hf.comp PolyRaw.flatten).comp PolyRaw.length
  exact rawIf (p := fun a => r a = (build (f a)).h) (rawEq hr (rawH hf)) (PolyRaw.const 0)
    ((rawBorder hf hr).ite ((PolyRaw.const 3).natMul m)
      (((PolyRaw.const 2).natMul m).comp PolyRaw.succ))

private theorem rawV (hf : PolyRaw f) (hr : PolyRaw r) (hx : PolyRaw x) :
    PolyRaw fun a => (build (f a)).v (r a) (x a) :=
  ((((rawH hf).comp PolyRaw.succ).natSub hr).natAdd hx).pair
    (((PolyRaw.const 2).natMul hr).comp PolyRaw.succ)

private theorem rawU (hf : PolyRaw f) (hr : PolyRaw r) (hx : PolyRaw x) :
    PolyRaw fun a => (build (f a)).u (r a) (x a) :=
  ((((rawH hf).comp PolyRaw.succ).natSub hr).natAdd hx).pair
    (((PolyRaw.const 2).natMul hr).natAdd (PolyRaw.const 2))

private theorem rawEven (hr : PolyRaw r) : PolyRaw fun a => decide (r a % 2 = 0) := by
  have h : PolyRaw fun p : ℕ × ℕ => p.1 % p.2 := BinaryNatArith.natMod_raw
  exact rawEq ((hr.pair (PolyRaw.const 2)).comp h) (PolyRaw.const 0)

private theorem rawMark (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).mark (r a) := by
  have w := ((PolyRaw.const 4).natMul (rawN hf)).comp PolyRaw.succ
  have off := rawIf (p := fun a => r a % 2 = 0) (rawEven hr) (PolyRaw.const 0) w
  exact ((((rawH hf).natAdd (PolyRaw.const 2)).natSub hr).natAdd off).pair
    ((PolyRaw.const 2).natMul hr)

private theorem rawTile (hf : PolyRaw f) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw fun a => (build (f a)).tile (r a) (j a) [] := by
  have v (k : ℕ) := rawV hf hr (((PolyRaw.const 4).natMul hj).natAdd (PolyRaw.const k))
  exact (((PolyRaw.cons (v 1) (v 2).singleton).append PolyRaw.nil).append
    ((rawCap hf hr).ite (v 3).singleton PolyRaw.nil)).append (v 4).singleton

private theorem rawBridge (hf : PolyRaw f) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw fun a => (build (f a)).bridge (r a) (j a) := by
  have u (k : ℕ) := rawU hf hr (((PolyRaw.const 4).natMul hj).natAdd (PolyRaw.const k))
  exact ((rawLong hf hr hj).ite (u 1).singleton PolyRaw.nil).append
    (PolyRaw.cons (u 2) (u 3).singleton)

private theorem rawPlain (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).plain (r a) := by
  have tiles := PolyRaw.listFlatMap (f := fun a j => (build (f a)).tile (r a) j []) (cols hf)
    (rawTile (PolyRaw.fst.comp hf) (PolyRaw.fst.comp hr) PolyRaw.snd)
  exact ((rawV hf hr (PolyRaw.const 0)).singleton.append tiles).append
    (rawV hf hr (((PolyRaw.const 4).natMul (rawN hf)).comp PolyRaw.succ)).singleton

private theorem rawPart (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).part (r a) := by
  have bridges := PolyRaw.listFlatMap (f := fun a j => (build (f a)).bridge (r a) j) (cols hf)
    (rawBridge (PolyRaw.fst.comp hf) (PolyRaw.fst.comp hr) PolyRaw.snd)
  exact ((rawMark hf hr).singleton.append (rawPlain hf hr)).append
    (rawIf (p := fun a => r a < (build (f a)).h) (rawLt hr (rawH hf)) bridges PolyRaw.nil)

private theorem rawBank (hf : PolyRaw f) (hr : PolyRaw fun a => List.range (r a)) :
    PolyRaw fun a => (build (f a)).bank (r a) :=
  PolyRaw.listFlatMap (f := fun a i => (build (f a)).part i) hr
    (rawPart (PolyRaw.fst.comp hf) PolyRaw.snd)

private theorem rawCells (hf : PolyRaw f) : PolyRaw fun a => (build (f a)).cells :=
  (rawBank (r := fun a => (build (f a)).h+1) hf (plusOne (rows hf) (rawH hf))).append
    (rawMark hf ((rawH hf).comp PolyRaw.succ)).singleton

private theorem rawClues (hf : PolyRaw f) : PolyRaw fun a => (build (f a)).clues := by
  have start := (rawMark hf (PolyRaw.const 0)).pair (PolyRaw.const (1 : ℕ))
  have g : PolyRaw fun t : α × ℕ => f t.1 := PolyRaw.fst.comp hf
  have k : PolyRaw fun t : α × ℕ => t.2 := PolyRaw.snd
  have earlier := rawFilter (p := fun t i => decide (i < t.2)) (rows g)
    (rawLt PolyRaw.snd (PolyRaw.fst.comp k))
  have acc := PolyRaw.listFlatMap (f := fun t i => (build (f t.1)).part i) earlier
    (rawPart (PolyRaw.fst.comp g) PolyRaw.snd)
  have pos := (((acc.comp PolyRaw.length).natAdd ((rawPlain g k).comp PolyRaw.length)).natAdd
    (PolyRaw.const 2)).natAdd (rawTarget g k)
  let clue := fun (a : α) (r : ℕ) =>
    let b := build (f a)
    let l := ((List.range b.h).filter fun i => decide (i < r)).flatMap b.part
    (b.mark (r+1), l.length + (b.plain r).length + 2 + b.target r)
  have cs := PolyRaw.listMap (f := clue) (plusOne (rows hf) (rawH hf))
    ((rawMark g (k.comp PolyRaw.succ)).pair pos)
  refine (start.cons cs).congr fun a => ?_
  rw [Board.clues]
  congr 1
  apply List.map_congr_left
  intro r hr
  have h : r ≤ (build (f a)).h := Nat.le_of_lt_succ (List.mem_range.mp hr)
  have eq : ((List.range (build (f a)).h).filter fun i => decide (i < r)) = List.range r := by
    generalize (build (f a)).h = n at h ⊢
    induction n, h using Nat.le_induction with
    | base => exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
    | succ n hn ih => simp [List.range_succ, List.filter_append, ih, Nat.not_lt.mpr hn]
  simp only [clue, eq, Board.number, Board.bank]

private theorem rawTurns (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).turns (r a) := by
  have l := rawV hf hr (PolyRaw.const 0)
  have u := rawV hf hr (((PolyRaw.const 4).natMul (rawN hf)).comp PolyRaw.succ)
  have a := rawMark hf hr
  have c := rawMark hf (hr.comp PolyRaw.succ)
  exact rawIf (p := fun t => r t % 2 = 0) (rawEven hr)
    ((a.pair l).cons (u.pair c).singleton) ((a.pair u).cons (l.pair c).singleton)

private theorem rawRails (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).rails (r a) := by
  have g : PolyRaw fun t : α × ℕ => f t.1 := PolyRaw.fst.comp hf
  have i : PolyRaw fun t : α × ℕ => r t.1 := PolyRaw.fst.comp hr
  have w : PolyRaw fun t : α × ℕ => 4*t.2 := (PolyRaw.const 4).natMul PolyRaw.snd
  have v (k : ℕ) := rawV g i (w.natAdd (PolyRaw.const k))
  have a := PolyRaw.listMap (f := fun a j =>
    ((build (f a)).v (r a) (4*j), (build (f a)).v (r a) (4*j+1)))
    (plusOne (cols hf) (rawN hf)) ((rawV g i w).pair (v 1))
  have c := PolyRaw.listFlatMap (f := fun a j =>
    let b := build (f a)
    (b.v (r a) (4*j+1), b.arm (r a) j) ::
      if b.cap (r a) then [(b.v (r a) (4*j+3), b.v (r a) (4*j+4))] else []) (cols hf)
    (((v 1).pair (v 2)).cons ((rawCap g i).ite ((v 3).pair (v 4)).singleton PolyRaw.nil))
  exact a.append c

private theorem rawBars (hf : PolyRaw f) (hr : PolyRaw r) :
    PolyRaw fun a => (build (f a)).bars (r a) := by
  have g : PolyRaw fun t : α × ℕ => f t.1 := PolyRaw.fst.comp hf
  have i : PolyRaw fun t : α × ℕ => r t.1 := PolyRaw.fst.comp hr
  have w : PolyRaw fun t : α × ℕ => 4*t.2 := (PolyRaw.const 4).natMul PolyRaw.snd
  have u (k : ℕ) := rawU g i (w.natAdd (PolyRaw.const k))
  exact PolyRaw.listFlatMap (f := fun a j =>
    let b := build (f a)
    (b.u (r a) (4*j+2), b.east (r a) j) ::
      if b.long (r a) j then [(b.u (r a) (4*j+1), b.u (r a) (4*j+2))] else []) (cols hf)
    (((u 2).pair (u 3)).cons ((rawLong g i PolyRaw.snd).ite
      ((u 1).pair (u 2)).singleton PolyRaw.nil))

private theorem rawPuzzle (hf : PolyRaw f) : PolyRaw fun a => (build (f a)).puzzle := by
  have g : PolyRaw fun t : α × ℕ => f t.1 := PolyRaw.fst.comp hf
  have a := PolyRaw.listFlatMap (f := fun a r =>
      (build (f a)).turns r ++ (build (f a)).rails r) (plusOne (rows hf) (rawH hf))
    ((rawTurns g PolyRaw.snd).append (rawRails g PolyRaw.snd))
  have c := PolyRaw.listFlatMap (f := fun a r => (build (f a)).bars r) (rows hf)
    (rawBars g PolyRaw.snd)
  exact (rawCells hf).pair ((rawClues hf).pair (a.append c))

end Emitter

private def good (i : ExactHittingSetInstance) :=
  i.2.all fun t => decide t.Nodup && t.all fun x => decide (x < i.1)

private theorem rawGood : PolyRaw good :=
  rawAll (l := fun i : ExactHittingSetInstance => i.2)
    (p := fun i t => decide t.Nodup && t.all fun x => decide (x < i.1)) PolyRaw.snd
    (PolyRaw.boolOp Bool.and (PolyRaw.snd.comp (rawDistinct PolyRaw.natEq))
      (rawAll (p := fun (q : ExactHittingSetInstance × List ℕ) x => decide (x < q.1.1))
        PolyRaw.snd (rawLt PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))))

private def reject : RikudoInstance := ([], [], [])

private theorem reject_no : rikudoDec (bitEncode reject) = false := by
  have h : ¬WellFormed reject := by
    intro hw
    obtain ⟨⟨c, hc⟩⟩ := hw.2.1.nonempty
    exact List.not_mem_nil hc
  simp [rikudoDec, bitDecode_bitEncode, h]

private def emit (i : ExactHittingSetInstance) := if good i then (build i.2).puzzle else reject

private theorem hardness : Cslib.CookLevin.PolyManyOneRed exactHittingSetDec rikudoDec := by
  classical
  have c := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have d := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  have e : PolyRaw emit := rawGood.ite (rawPuzzle PolyRaw.snd) (PolyRaw.const reject)
  refine ⟨_, (PolyRaw.decodeElim c d e reject).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases h : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [exactHittingSetDec, h, reject_no]
  | some i =>
    have hg : good i = true ↔ ExactHittingSet.WellFormed i := by
      simp [good, ExactHittingSet.WellFormed]
    by_cases hw : ExactHittingSet.WellFormed i
    · simp only [Function.comp_apply, exactHittingSetDec, h, Option.elim_some, emit, hg.mpr hw,
        ↓reduceIte, rikudoDec, bitDecode_bitEncode, (build i.2).correct (valid i.2),
        solution i hw, hw, true_and]
    · simp [exactHittingSetDec, h, hw, emit, hg, reject_no]

/-- **RIKUDO is NP-complete.** Source: Nguyen and Perrot (2022), Theorem 1. -/
public theorem rikudo_npComplete :
    rikudoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rikudoDec := by
  refine ⟨member, fun L hL => ?_⟩
  exact ((Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL).trans
    ExactHittingSet.satDec_polyManyOneRed_exactHittingSet).trans hardness

end MetaMathlibExt.Complexity.NPComplete.Rikudo
