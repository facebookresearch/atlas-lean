/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CycleRankDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# CYCLE RANK belongs to NP

Label vertices by the remaining elimination budget when they are removed, and give the
remaining acyclic part label zero. Every nontrivial strongly connected induced subgraph has
a unique highest label, which is positive. Conversely, removing the unique maximum in each
nontrivial component recovers the recursion defining `RankLE`.

A certificate lists only arc targets, since every vertex in a nontrivial strongly connected
set is a target. Each row gives a vertex, its label and a list closed under following arcs
to targets of at most that label. At equal labels distinct vertices must not occur in each
other's lists. Exact reachability lists witness completeness; soundness needs only closure.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CycleRank

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Ranking

variable {n : ℕ} {G : Digraph (Fin n)} {S T : Finset (Fin n)} {k : ℕ}

private def Strong (G : Digraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ReachIn G T a b

private theorem mem_comp {v u : Fin n} :
    u ∈ component G S v ↔ u ∈ S ∧ ReachIn G S v u ∧ ReachIn G S u v := by
  classical
  exact Finset.mem_filter

private theorem comp_sub (G : Digraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    component G S v ⊆ S := fun _ h => (mem_comp.mp h).1

private theorem comp_strong (G : Digraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    Strong G (component G S v) := by
  intro a ha b hb
  obtain ⟨_, hva, hav⟩ := mem_comp.mp ha
  obtain ⟨_, hvb, hbv⟩ := mem_comp.mp hb
  have h : ReachIn G S a b := Relation.ReflTransGen.trans hav hvb
  clear hb hvb
  induction h with
  | refl => exact .refl
  | @tail c b hac hcb ih =>
    have hcv : ReachIn G S c v := .head hcb hbv
    exact (ih hcb.1 hcv).tail ⟨mem_comp.mpr ⟨hcb.1, .trans hva hac, hcv⟩,
      mem_comp.mpr ⟨hcb.2.1, .trans hva (hac.tail hcb), hbv⟩, hcb.2.2⟩

private theorem comp_eq_of_strong (h : Strong G T) (hs : T ⊆ S) {a b : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) : component G S a = component G S b := by
  have lift {x y : Fin n} (hr : ReachIn G T x y) : ReachIn G S x y := by
    induction hr with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail ⟨hs he.1, hs he.2.1, he.2.2⟩
  have hab := lift (h a ha b hb)
  have hba := lift (h b hb a ha)
  ext x
  rw [mem_comp, mem_comp]
  exact ⟨fun ⟨hx, hax, hxa⟩ => ⟨hx, .trans hba hax, .trans hxa hab⟩,
    fun ⟨hx, hbx, hxb⟩ => ⟨hx, .trans hab hbx, .trans hxb hba⟩⟩

/-- Each nontrivial strongly connected set in `S` has a unique, positive maximum. -/
private def Peaks (G : Digraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → ℕ) : Prop :=
  ∀ T ⊆ S, Strong G T → IsNontrivial G T →
    ∃ x ∈ T, 0 < f x ∧ ∀ y ∈ T, y ≠ x → f y < f x

private theorem peaks_of_rank (h : RankLE G k S) :
    ∃ f : Fin n → ℕ, (∀ a ∈ S, f a ≤ k) ∧ Peaks G S f := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
    intro T hs ht hn
    obtain ⟨a, ha, b, hb, he⟩ := hn
    rw [RankLE] at h
    apply (h a (hs ha) _).elim
    refine ⟨a, mem_comp.mpr ⟨hs ha, .refl, .refl⟩, b, ?_, he⟩
    rw [comp_eq_of_strong ht hs ha hb]
    exact mem_comp.mpr ⟨hs hb, .refl, .refl⟩
  | succ k ih =>
    rw [RankLE] at h
    have localRank : ∀ C : Finset (Fin n), (∃ a ∈ S, component G S a = C) →
        ∃ f : Fin n → ℕ, (∀ a ∈ C, f a ≤ k + 1) ∧ Peaks G C f := by
      intro C hc
      by_cases hn : IsNontrivial G C
      · obtain ⟨a, ha, rfl⟩ := hc
        obtain ⟨x, hx, hr⟩ := h a ha hn
        obtain ⟨f, hf, hp⟩ := ih hr
        refine ⟨fun y => if y = x then k + 1 else f y, ?_, ?_⟩
        · intro y hy
          dsimp only
          split
          · exact le_rfl
          · exact Nat.le_succ_of_le (hf y (Finset.mem_erase.mpr ⟨by assumption, hy⟩))
        · intro T hs ht hnt
          by_cases hxt : x ∈ T
          · refine ⟨x, hxt, by simp, fun y hy hne => ?_⟩
            simpa [hne] using Nat.lt_succ_of_le (hf y (Finset.mem_erase.mpr ⟨hne, hs hy⟩))
          · have ne : ∀ y ∈ T, y ≠ x := fun y hy e => hxt (e ▸ hy)
            obtain ⟨z, hz, hpos, hmax⟩ := hp T
              (fun y hy => Finset.mem_erase.mpr ⟨ne y hy, hs hy⟩) ht hnt
            refine ⟨z, hz, by simpa [ne z hz] using hpos, fun y hy hne => ?_⟩
            simpa [ne z hz, ne y hy] using hmax y hy hne
      · refine ⟨fun _ => 0, fun _ _ => Nat.zero_le _, ?_⟩
        rintro T hs _ ⟨a, ha, b, hb, he⟩
        exact (hn ⟨a, hs ha, b, hs hb, he⟩).elim
    choose! f hf hp using localRank
    refine ⟨fun a => f (component G S a) a, fun a ha =>
      hf _ ⟨a, ha, rfl⟩ a (mem_comp.mpr ⟨ha, .refl, .refl⟩), ?_⟩
    intro T hs ht hn
    obtain ⟨a, ha, _⟩ := id hn
    have sub : T ⊆ component G S a := by
      intro b hb
      rw [comp_eq_of_strong ht hs ha hb]
      exact mem_comp.mpr ⟨hs hb, .refl, .refl⟩
    obtain ⟨x, hx, hpos, hmax⟩ := hp _ ⟨a, hs ha, rfl⟩ T sub ht hn
    refine ⟨x, hx, ?_, fun y hy hne => ?_⟩
    · simpa only [comp_eq_of_strong ht hs hx ha] using hpos
    · simpa only [comp_eq_of_strong ht hs hy ha, comp_eq_of_strong ht hs hx ha] using
        hmax y hy hne

private theorem rank_of_peaks {f : Fin n → ℕ} (hp : Peaks G S f)
    (hf : ∀ a ∈ S, f a ≤ k) : RankLE G k S := by
  induction k generalizing S with
  | zero =>
    rw [RankLE]
    intro a _ hn
    obtain ⟨x, hx, hpos, _⟩ := hp _ (comp_sub G S a) (comp_strong G S a) hn
    exact (hf x (comp_sub G S a hx)).not_gt hpos
  | succ k ih =>
    rw [RankLE]
    intro a _ hn
    obtain ⟨x, hx, _, hmax⟩ := hp _ (comp_sub G S a) (comp_strong G S a) hn
    refine ⟨x, hx, ih (fun T hs => hp T (hs.trans ((Finset.erase_subset _ _).trans
      (comp_sub G S a)))) ?_⟩
    intro y hy
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
    exact Nat.le_of_lt_succ ((hmax y hy' hne).trans_le (hf x (comp_sub G S a hx)))

end Ranking

/-! ### Local certificate conditions -/

private abbrev Row := ℕ × ℕ × List ℕ

private def Closed (r s : Row) (e : ℕ × ℕ) : Prop :=
  e.2 = s.1 → (e.1 = e.2 → s.2.1 ≠ 0) ∧
    (s.2.1 ≤ r.2.1 → e.1 ∈ r.2.2 → s.1 ∈ r.2.2)

private def Compatible (E : List (ℕ × ℕ)) (r s : Row) : Prop :=
  (r.2.1 = s.2.1 → s.1 ∈ r.2.2 → r.1 ∈ s.2.2 → r.1 = s.1) ∧ ∀ e ∈ E, Closed r s e

private def Valid (i : CycleRankInstance) (c : List Row) : Prop :=
  (∀ e ∈ i.2.1, ∃ s ∈ c, s.1 = e.2) ∧
    ∀ r ∈ c, r.2.1 ≤ i.2.2 ∧ r.1 ∈ r.2.2 ∧ ∀ s ∈ c, Compatible i.2.1 r s

private theorem valid_sound {i : CycleRankInstance} {c : List Row} (h : Valid i c) :
    CycleRankFeasible i := by
  classical
  have rows : ∀ x : Fin i.1, (∃ a, (Graph i).Adj a x) → ∃ r ∈ c, r.1 = x.val := by
    rintro x ⟨a, ha⟩
    exact h.1 (a.val, x.val) ha
  -- The checks quantify over all rows, so no uniqueness test on the vertex column is needed.
  choose! row hr hv using rows
  let f (x : Fin i.1) := if ∃ a, (Graph i).Adj a x then (row x).2.1 else 0
  apply rank_of_peaks (f := f)
  · intro T _ ht hn
    obtain ⟨a, ha, b, hb, he⟩ := hn
    have target : ∀ x ∈ T, ∃ y, (Graph i).Adj y x := by
      intro x hx
      rcases Relation.ReflTransGen.cases_tail (ht b hb x hx) with rfl | ⟨y, _, hy⟩
      · exact ⟨a, he⟩
      · exact ⟨y, hy.2.2⟩
    have lab (x) (hx : x ∈ T) : f x = (row x).2.1 := ite_eq_left (target x hx)
    have mem (x) (hx : x ∈ T) := hr x (target x hx)
    have val (x) (hx : x ∈ T) := hv x (target x hx)
    obtain ⟨x, hx, hm⟩ := T.exists_max_image f ⟨a, ha⟩
    have covers (u) (hu : u ∈ T) (hu' : f u = f x) : ∀ y ∈ T, y.val ∈ (row u).2.2 := by
      intro y hy
      have path := ht u hu y hy
      clear hy
      induction path with
      | refl => rw [← val u hu]; exact (h.2 _ (mem u hu)).2.1
      | @tail z y _ step ih =>
        have hy := step.2.1
        have cl := (h.2 _ (mem u hu)).2.2 _ (mem y hy)
        have le : (row y).2.1 ≤ (row u).2.1 := by
          rw [← lab y hy, ← lab u hu, hu']
          exact hm y hy
        rw [← val y hy]
        exact (cl.2 (z.val, y.val) step.2.2 (val y hy).symm).2 le ih
    have strict (y) (hy : y ∈ T) (hne : y ≠ x) : f y < f x := by
      refine lt_of_le_of_ne (hm y hy) fun eq => hne (Fin.ext ?_)
      have compat := (h.2 _ (mem y hy)).2.2 _ (mem x hx)
      rw [← val y hy, ← val x hx]
      apply compat.1 (by rw [← lab y hy, ← lab x hx, eq])
      · rw [val x hx]; exact covers y hy eq x hx
      · rw [val y hy]; exact covers x hx rfl y hy
    refine ⟨x, hx, ?_, strict⟩
    by_contra! hz
    have only (y) (hy : y ∈ T) : y = x := by
      by_contra hne
      exact (Nat.not_lt_zero _ ((strict y hy hne).trans_le hz))
    have hab := (only a ha).trans (only b hb).symm
    have loop := ((h.2 _ (mem b hb)).2.2 _ (mem b hb)).2 (a.val, b.val) he (val b hb).symm
    exact loop.1 (congrArg Fin.val hab) (by rw [← lab b hb, only b hb]; omega)
  · intro a _
    dsimp only [f]
    split
    · exact (h.2 _ (hr a (by assumption))).1
    · exact Nat.zero_le _

private def Short (i : CycleRankInstance) (c : List Row) : Prop :=
  c.length ≤ i.2.1.length ∧ ∀ r ∈ c, r.1 < i.1 ∧ r.2.2.length ≤ i.2.1.length ∧
    ∀ y ∈ r.2.2, y < i.1

private theorem valid_complete {i : CycleRankInstance} (hw : WellFormed i)
    (hf : CycleRankFeasible i) : ∃ c, Valid i c ∧ Short i c := by
  classical
  obtain ⟨f, bound, peaks⟩ := peaks_of_rank hf
  let A := Finset.univ.filter fun x : Fin i.1 => x.val ∈ i.2.1.map Prod.snd
  have len : A.toList.length ≤ i.2.1.length := by
    have sub : A.image Fin.val ⊆ (i.2.1.map Prod.snd).toFinset := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    simpa [Finset.card_image_of_injective _ Fin.val_injective] using h
  let low (x) := Finset.univ.filter fun y => f y ≤ f x
  let seen (x) := (A.toList.filter fun y => decide (ReachIn (Graph i) (low x) x y)).map Fin.val
  let row (x : Fin i.1) : Row := (x.val, f x, seen x)
  have mem (x y : Fin i.1) : y.val ∈ seen x ↔ y ∈ A ∧ ReachIn (Graph i) (low x) x y := by
    simp [seen, Fin.val_inj]
  refine ⟨A.toList.map row, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    let x : Fin i.1 := ⟨e.2, (hw.2 e he).2⟩
    refine ⟨row x, List.mem_map.mpr ⟨x, ?_, rfl⟩, rfl⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, List.mem_map.mpr ⟨e, he, rfl⟩⟩)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hxa := Finset.mem_toList.mp hx
    refine ⟨bound x (Finset.mem_univ _), (mem x x).mpr ⟨hxa, .refl⟩, ?_⟩
    intro s hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    have hya := Finset.mem_toList.mp hy
    constructor
    · change f x = f y → y.val ∈ seen x → x.val ∈ seen y → x.val = y.val
      intro eq hxy hyx
      have p := ((mem x y).mp hxy).2
      have q := ((mem y x).mp hyx).2
      have same : low y = low x := by simp [low, eq]
      rw [same] at q
      -- Mutual reachability below this threshold puts both tied maxima in the same
      -- component. If distinct, they make it nontrivial, contradicting `peaks`.
      let C := component (Graph i) (low x) x
      have xc : x ∈ C := mem_comp.mpr ⟨by simp [low], .refl, .refl⟩
      have yc : y ∈ C := mem_comp.mpr ⟨by simp [low, eq], p, q⟩
      by_contra ne
      have hn : IsNontrivial (Graph i) C := by
        rcases Relation.ReflTransGen.cases_head (comp_strong _ _ _ x xc y yc) with e | ⟨z, hz, _⟩
        · exact (ne (congrArg Fin.val e)).elim
        · exact ⟨x, xc, z, hz.2.1, hz.2.2⟩
      obtain ⟨z, hz, _, hm⟩ := peaks C (Finset.subset_univ _) (comp_strong _ _ _) hn
      have le : f z ≤ f x := (Finset.mem_filter.mp (mem_comp.mp hz).1).2
      have ex : x = z := by_contra fun h => le.not_gt (hm x xc h)
      have ey : y = z := by_contra fun h => le.not_gt (eq.symm ▸ hm y yc h)
      exact ne (congrArg Fin.val (ex.trans ey.symm))
    · intro e he
      change e.2 = y.val → (e.1 = e.2 → f y ≠ 0) ∧
        (f y ≤ f x → e.1 ∈ seen x → y.val ∈ seen x)
      intro ey
      constructor
      · intro loop
        have adj : (Graph i).Adj y y := by
          change (y.val, y.val) ∈ i.2.1
          rw [← ey, ← loop, show (e.1, e.1) = e from Prod.ext rfl loop]
          exact he
        have st : Strong (Graph i) {y} := by
          intro a ha b hb
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact .refl
        obtain ⟨z, hz, hp, _⟩ := peaks {y} (Finset.subset_univ _) st
          ⟨y, by simp, y, by simp, adj⟩
        rw [Finset.mem_singleton.mp hz] at hp
        exact hp.ne'
      · intro le hsrc
        let a : Fin i.1 := ⟨e.1, (hw.2 e he).1⟩
        have path := ((mem x a).mp hsrc).2
        have ha : a ∈ low x := by
          rcases Relation.ReflTransGen.cases_tail path with h | ⟨z, _, hz⟩
          · rw [h]; simp [low]
          · exact hz.2.1
        apply (mem x y).mpr
        refine ⟨hya, .tail path ⟨ha, by simp [low, le], ?_⟩⟩
        change (e.1, y.val) ∈ i.2.1
        rwa [← ey, Prod.mk.eta]
  · refine ⟨by simpa using len, ?_⟩
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    refine ⟨x.isLt, ?_, ?_⟩
    · change (seen x).length ≤ _
      unfold seen
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans len
    · intro y hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact z.isLt

/-! ### Loops on raw frames -/

open Cslib.Complexity.PolynomialEncoding
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)

private abbrev Bits := List Bool

private theorem readAll {α : Type} [BitstringEncoding α] {x ctx : Bits} {l : List α}
    {p : Bits → Bits → Bool} {q : α → Prop} (h : bitDecode x = some l)
    (hp : ∀ b a, bitDecode b = some a → (p ctx b = true ↔ q a)) :
    allF p ctx x = true ↔ ∀ a ∈ l, q a := by
  classical
  rw [allF_decode (P := p) (Q := fun a => decide (q a)) h (fun b a hb =>
    Bool.eq_iff_iff.mpr (by rw [hp b a hb, decide_eq_true_eq]))]
  simp

private theorem readAny {α : Type} [BitstringEncoding α] {x ctx : Bits} {l : List α}
    {p : Bits → Bits → Bool} {q : α → Prop} (h : bitDecode x = some l)
    (hp : ∀ b a, bitDecode b = some a → (p ctx b = true ↔ q a)) :
    anyF p ctx x = true ↔ ∃ a ∈ l, q a := by
  classical
  rw [anyF_decode (P := p) (Q := fun a => decide (q a)) h (fun b a hb =>
    Bool.eq_iff_iff.mpr (by rw [hp b a hb, decide_eq_true_eq]))]
  simp

private def eqN (x y : Bits) := decide (decodeNat x = decodeNat y)
private def ltN (x y : Bits) := decide (decodeNat x < decodeNat y)
private def impB (a b : Bool) := !a || b

private theorem impB_true (a b : Bool) : impB a b = true ↔ (a = true → b = true) := by
  cases a <;> simp [impB]

private theorem memN_true {x : Bits} {l : List ℕ} (h : bitDecode x = some l) (y : Bits) :
    anyF eqN y x = true ↔ decodeNat y ∈ l := by
  rw [readAny (q := fun a => decodeNat y = a) h (fun b a hb => by
    simp [eqN, Option.some.inj hb])]
  simp

private def rawArc (x : Bits) := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private theorem rawArc_eq {x : Bits} {e : ℕ × ℕ} (h : bitDecode x = some e) : rawArc x = e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

/-- Drop a frame unless its decoded arc occurs later. A duplicate stalls the scan. -/
private def peel (x : Bits) : Bits :=
  if anyF (fun p q => decide (rawArc p = rawArc q)) (firstFrame x) (afterFrame x)
  then x else afterFrame x

private def distinctArcs (x : Bits) : Bool := (peel^[(bitEncode x).length + 1] x).isEmpty

private theorem peel_iterate {x : Bits} {E : List (ℕ × ℕ)} (h : bitDecode x = some E)
    (m : ℕ) (hm : E.length ≤ m) : (peel^[m] x).isEmpty = true ↔ E.Nodup := by
  induction E generalizing x m with
  | nil =>
    obtain ⟨ps, rfl, hp⟩ := list_frames h
    cases hp
    have he : peel [] = [] := by unfold peel; split <;> rfl
    simp [Function.iterate_fixed he]
  | cons e E ih =>
    obtain ⟨ps, rfl, hp⟩ := list_frames h
    cases hp with
    | @cons p _ ps _ he _ =>
      let t := (ps.map delimit).flatten
      change bitDecode (delimit p ++ t) = some (e :: E) at h
      rw [decode_list_delimit, he] at h
      have ht : bitDecode t = some E := by simpa using h
      change (peel^[m] (delimit p ++ t)).isEmpty = true ↔ _
      have dup : anyF (fun a b => decide (rawArc a = rawArc b)) p t = true ↔ e ∈ E := by
        rw [readAny (q := fun a => e = a) ht (fun b a hb => by
          simp [rawArc_eq he, rawArc_eq hb])]
        simp
      rw [List.nodup_cons]
      by_cases hd : e ∈ E
      · have fix : peel (delimit p ++ t) = delimit p ++ t := by simp [peel, dup.mpr hd]
        rw [Function.iterate_fixed fix]
        have ne : delimit p ≠ [] := by
          intro hn
          have := length_delimit p
          rw [hn, List.length_nil] at this
          omega
        simp [hd, ne]
      · cases m with
        | zero => simp at hm
        | succ m =>
          have step : peel (delimit p ++ t) = t := by simp [peel, dup, hd]
          rw [Function.iterate_succ_apply, step, ih ht m (by simpa using hm)]
          simp [hd]

private theorem distinctArcs_true {x : Bits} {E : List (ℕ × ℕ)} (h : bitDecode x = some E) :
    distinctArcs x = true ↔ E.Nodup := by
  apply peel_iterate h
  have := decoded_list_length_le h
  rw [length_bitEncode_bits]
  omega

private theorem polyDistinctArcs : IsPolyTime distinctArcs := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have eq : IsPolyTime fun s => decide (rawArc (firstFrame s) = rawArc (afterFrame s)) := by
    convert combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA)) using 2 with s
    simp [rawArc]
  have step : IsPolyTime peel := polyIte
    (polyAnyF (P := fun p q => decide (rawArc p = rawArc q)) eq hF hA)
    (show IsPolyTime (fun x : Bits => x) from ⟨Turing.idComputableInPolyTime bitEncode⟩) hA
  refine (step.iterate 0 ?_).comp polyIsEmpty
  intro x
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_afterFrame_le x
  unfold peel
  split <;> omega

/-! ### The verifier and its decoding theorem -/

private def labelBits (r : Bits) := firstFrame (afterFrame r)
private def restBits (r : Bits) := afterFrame (afterFrame r)

private def closedRaw (rs e : Bits) : Bool :=
  let r := firstFrame rs
  let s := afterFrame rs
  impB (eqN (afterFrame e) (firstFrame s))
    (impB (eqN (firstFrame e) (afterFrame e)) (!eqN (labelBits s) []) &&
      impB (!ltN (labelBits r) (labelBits s))
        (impB (anyF eqN (firstFrame e) (restBits r)) (anyF eqN (firstFrame s) (restBits r))))

private def compatibleRaw (er s : Bits) : Bool :=
  let r := afterFrame er
  impB (eqN (labelBits r) (labelBits s))
    (impB (anyF eqN (firstFrame s) (restBits r)) (impB (anyF eqN (firstFrame r) (restBits s))
      (eqN (firstFrame r) (firstFrame s)))) &&
    allF closedRaw (delimit r ++ s) (firstFrame er)

private def rowRaw (xw r : Bits) : Bool :=
  let x := firstFrame xw
  !ltN (restBits x) (labelBits r) && (anyF eqN (firstFrame r) (restBits r) &&
    allF compatibleRaw (delimit (labelBits x) ++ r) (afterFrame xw))

private def edgeRaw (xw e : Bits) : Bool :=
  let n := firstFrame (firstFrame xw)
  (ltN (firstFrame e) n && ltN (afterFrame e) n) &&
    anyF (fun b s => eqN (firstFrame s) b) (afterFrame e) (afterFrame xw)

private def checkRaw (x w : Bits) :=
  distinctArcs (labelBits x) && (allF edgeRaw (delimit x ++ w) (labelBits x) &&
    allF rowRaw (delimit x ++ w) w)

private def verify (p : Bits × Bits) :=
  (bitDecode (α := CycleRankInstance) p.1).isSome &&
    (bitDecode (α := List Row) p.2).isSome && checkRaw p.1 p.2

private theorem fields {x : Bits} {r : Row} (h : bitDecode x = some r) :
    decodeNat (firstFrame x) = r.1 ∧ decodeNat (labelBits x) = r.2.1 ∧
      bitDecode (restBits x) = some r.2.2 := by
  obtain ⟨ha, ht⟩ := decode_pair_fields h
  obtain ⟨hb, hl⟩ := decode_pair_fields ht
  exact ⟨Option.some.inj ha, Option.some.inj hb, hl⟩

private theorem closedRaw_true {p q b : Bits} {r s : Row} {e : ℕ × ℕ}
    (hr : bitDecode p = some r) (hs : bitDecode q = some s) (he : bitDecode b = some e) :
    closedRaw (delimit p ++ q) b = true ↔ Closed r s e := by
  obtain ⟨_, hrl, hru⟩ := fields hr
  obtain ⟨hsv, hsl, _⟩ := fields hs
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  simp only [closedRaw, Closed, firstFrame_delimit, afterFrame_delimit, impB_true,
    Bool.and_eq_true, memN_true hru, eqN, ltN, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Option.some.inj ha, Option.some.inj hb, hsv, hrl, hsl,
    show decodeNat [] = 0 from rfl, ne_eq]

private theorem compatibleRaw_true {E p q : Bits} {es : List (ℕ × ℕ)} {r s : Row}
    (hE : bitDecode E = some es) (hr : bitDecode p = some r) (hs : bitDecode q = some s) :
    compatibleRaw (delimit E ++ p) q = true ↔ Compatible es r s := by
  obtain ⟨hrv, hrl, hru⟩ := fields hr
  obtain ⟨hsv, hsl, hsu⟩ := fields hs
  simp only [compatibleRaw, Compatible, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    impB_true, memN_true hru, memN_true hsu, eqN, decide_eq_true_eq, hrv, hrl, hsv, hsl]
  exact and_congr_right' (readAll hE fun _ _ he => closedRaw_true hr hs he)

private theorem rowRaw_true {x w p : Bits} {i : CycleRankInstance} {c : List Row} {r : Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (hr : bitDecode p = some r) :
    rowRaw (delimit x ++ w) p = true ↔
      r.2.1 ≤ i.2.2 ∧ r.1 ∈ r.2.2 ∧ ∀ s ∈ c, Compatible i.2.1 r s := by
  obtain ⟨hE, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  obtain ⟨hv, hl, hu⟩ := fields hr
  have hk' : decodeNat (restBits x) = i.2.2 := Option.some.inj hk
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, memN_true hu,
    ltN, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hv, hl, hk']
  exact and_congr_right' (and_congr_right' (readAll hw fun _ _ hs => compatibleRaw_true hE hr hs))

private theorem edgeRaw_true {x w b : Bits} {i : CycleRankInstance} {c : List Row} {e : ℕ × ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (he : bitDecode b = some e) :
    edgeRaw (delimit x ++ w) b = true ↔
      (e.1 < i.1 ∧ e.2 < i.1) ∧ ∃ s ∈ c, s.1 = e.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, ltN,
    decide_eq_true_eq, Option.some.inj (decode_pair_fields hx).1, Option.some.inj ha,
    Option.some.inj hb]
  refine and_congr_right' (readAny hw fun q s hs => ?_)
  simp [eqN, (fields hs).1, Option.some.inj hb]

private theorem checkRaw_true {x w : Bits} {i : CycleRankInstance} {c : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = true ↔ WellFormed i ∧ Valid i c := by
  have hE : bitDecode (labelBits x) = some i.2.1 := (decode_pair_fields (decode_pair_fields hx).2).1
  rw [checkRaw, Bool.and_eq_true, distinctArcs_true hE, Bool.and_eq_true,
    readAll hE (fun _ _ he => edgeRaw_true hx hw he),
    readAll hw (fun _ _ hr => rowRaw_true hx hw hr)]
  simp only [WellFormed, Valid, forall_and, and_assoc]

/-! ### Polynomial time on the actual encodings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyImpB {p q : Bits → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun b => impB (p b) (q b) := combine Bool.or (polyNotB hp) hq

private theorem polyMemN {a l : Bits → Bits} (ha : IsPolyTime a) (hl : IsPolyTime l) :
    IsPolyTime fun b => anyF eqN (a b) (l b) :=
  polyAnyF (P := eqN) (polyNatEq polyFirstFrame polyAfterFrame) ha hl

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun b => checkRaw (x b) (w b) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL : IsPolyTime labelBits := hA.comp hF
  have hR : IsPolyTime restBits := hA.comp hA
  have hr := hF.comp hF
  have hs := hF.comp hA
  have closed : IsPolyTime fun b => closedRaw (firstFrame b) (afterFrame b) :=
    polyImpB (polyNatEq (hA.comp hA) (hs.comp hF)) (combine Bool.and
      (polyImpB (polyNatEq (hA.comp hF) (hA.comp hA))
        (polyNotB (polyNatEq (hs.comp hL) (polyConst []))))
      (polyImpB (polyNotB (polyNatLt (hr.comp hL) (hs.comp hL)))
        (polyImpB (polyMemN (hA.comp hF) (hr.comp hR)) (polyMemN (hs.comp hF) (hr.comp hR)))))
  have compat : IsPolyTime fun b => compatibleRaw (firstFrame b) (afterFrame b) :=
    combine Bool.and
      (polyImpB (polyNatEq (hs.comp hL) (hA.comp hL))
        (polyImpB (polyMemN (hA.comp hF) (hs.comp hR))
          (polyImpB (polyMemN (hs.comp hF) (hA.comp hR)) (polyNatEq (hs.comp hF) (hA.comp hF)))))
      (polyAllF (P := closedRaw) closed (polyPack hs hA) hr)
  have row : IsPolyTime fun b => rowRaw (firstFrame b) (afterFrame b) :=
    combine Bool.and (polyNotB (polyNatLt (hr.comp hR) (hA.comp hL)))
      (combine Bool.and (polyMemN (hA.comp hF) (hA.comp hR))
        (polyAllF (P := compatibleRaw) compat (polyPack (hr.comp hL) hA) hs))
  have edge : IsPolyTime fun b => edgeRaw (firstFrame b) (afterFrame b) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) (hr.comp hF))
      (polyNatLt (hA.comp hA) (hr.comp hF)))
      (polyAnyF (P := fun a s => eqN (firstFrame s) a) (polyNatEq (hA.comp hF) hF)
        (hA.comp hA) hs)
  exact combine Bool.and ((hx.comp hL).comp polyDistinctArcs)
    (combine Bool.and (polyAllF (P := edgeRaw) edge (polyPack hx hw) (hx.comp hL))
      (polyAllF (P := rowRaw) row (polyPack hx hw) hw))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have inst : PolyDecodable CycleRankInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have cert : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hn)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
    (polyCheckRaw hx hw)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Polynomial bit length, even for noncanonical inputs -/

private theorem short_length {x : Bits} {i : CycleRankInstance} {c : List Row}
    (hx : bitDecode x = some i) (h : Valid i c) (hs : Short i c) :
    (bitEncode c).length ≤ 32 * (x.length + 1) ^ 3 := by
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, _⟩ := decoded_pair_parts hx
    have hsize : i.1.size ≤ p.length + 1 := Option.some.inj hp ▸ size_decodeNat_le p
    rw [List.length_append, length_delimit]
    omega
  have hk : i.2.2.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts hx
    obtain ⟨a, b, rfl, _, hb⟩ := decoded_pair_parts hq
    have hsize : i.2.2.size ≤ b.length + 1 := Option.some.inj hb ▸ size_decodeNat_le b
    simp only [List.length_append, length_delimit]
    omega
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  let m := x.length + 1
  have row : ∀ r ∈ c, (bitEncode r).length ≤ 4 * m + 2 + x.length * (2 * m + 1) := by
    intro r hr
    obtain ⟨hv, hl, hall⟩ := hs.2 r hr
    have hv' : r.1.size ≤ m := (Nat.size_le_size hv.le).trans hn
    have hk' : r.2.1.size ≤ m := (Nat.size_le_size (h.2 r hr).1).trans hk
    have hlist := (list_nat_encode_length_le r.2.2 m fun a ha =>
      (Nat.size_le_size (hall a ha).le).trans hn).trans (Nat.mul_le_mul_right _ (hl.trans he))
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  refine (length_encode_list_le c _ row).trans ((Nat.mul_le_mul_right _ (hs.1.trans he)).trans ?_)
  unfold m
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **CYCLE RANK belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem cycleRank_mem_NP :
    cycleRankDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CycleRankInstance) x with
  | none => simp [cycleRankDec, verify, hx]
  | some i =>
    simp only [cycleRankDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := valid_complete hw hf
      refine ⟨bitEncode c, by simpa using short_length hx hc hs, ?_⟩
      simpa [verify, hx] using (checkRaw_true hx (bitDecode_bitEncode c)).mpr ⟨hw, hc⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨hi, hc⟩ := (checkRaw_true hx hw).mp (Bool.and_eq_true_iff.mp hv).2
        exact ⟨hi, valid_sound hc⟩

end MetaMathlibExt.Complexity.NPComplete.CycleRank
