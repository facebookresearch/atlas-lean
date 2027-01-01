/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PerfectPhylogenyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Bioinformatics.Phylogenetics.Splits
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Fin.Tuple.Sort
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# PERFECT PHYLOGENY is NP-complete

A certificate lists the state vectors in order of first appearance from a root. Each vector
inherits all its previously seen states from one earlier vector. For hardness, two copies of
each symbol and a pair of anchors turn constraints on a linear order into tree cuts.
The bit-string reduction follows the encoding pattern of `BoundedOccurrenceThreeSatHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogeny

open SimpleGraph MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Bioinformatics.Phylogenetics.Splits

private abbrev Instance := PerfectPhylogenyInstance

section Cuts

variable {V : Type} {G : SimpleGraph V} {p v : V}

-- The side of a directed edge containing its second endpoint.
private def Beyond (G : SimpleGraph V) (p v z : V) : Prop :=
  G.dist z p = G.dist z v + 1

private theorem other_side (ht : G.IsTree) (e : G.Adj p v) (z : V) :
    ¬ Beyond G p v z ↔ Beyond G v p z := by
  unfold Beyond
  rcases ht.dist_eq_dist_add_one_of_adj z e with h | h <;> omega

-- A connected state class meeting both sides contains both endpoints.
private theorem crossing (ht : G.IsTree) (e : G.Adj p v) {S : Set V}
    (hc : (G.induce S).Preconnected) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hl : Beyond G v p a) (hr : Beyond G p v b) : p ∈ S ∧ v ∈ S := by
  by_contra hn
  have H : ∀ x : S, (G.induce S).Reachable ⟨a, ha⟩ x → Beyond G v p x.val := by
    intro x hx
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact hl
    | @tail y z _ hyz ih =>
      by_contra hz
      have h := (other_side ht e.symm z).mp hz
      have h1 := dist_add_dist_of_cross ht e ih h
      have h2 := dist_add_dist_of_cross ht e.symm h ih
      have d := dist_eq_one_iff_adj.mpr (show G.Adj y.val z.val from hyz)
      have d' := dist_eq_one_iff_adj.mpr (show G.Adj z.val y.val from hyz.symm)
      unfold Beyond at h ih
      have hv : v = z.val := ht.connected.dist_eq_zero_iff.mp (by omega)
      have hp : p = y.val := ht.connected.dist_eq_zero_iff.mp (by omega)
      exact hn ⟨hp.symm ▸ y.property, hv.symm ▸ z.property⟩
  exact (other_side ht e b).mpr (H ⟨b, hb⟩ (hc _ _)) hr

end Cuts

/-! ### Ordered certificates -/

private def Inherits {m n : ℕ} (L : Fin n → Fin m → ℕ) : Prop :=
  ∀ v, v.val ≠ 0 → ∃ p, p < v ∧ ∀ w, w < v → ∀ c, L v c = L w c → L p c = L v c

-- Give each vertex the indicated parent. Every state class is connected to its first vertex.
private theorem of_order {i : Instance} {n : ℕ} (hn : 0 < n) (L : Fin n → Fin i.1 → ℕ)
    (cover : ∀ s : Fin i.2.length, ∃ v, ∀ c, L v c = state i s c)
    (used : ∀ v c, ∃ s : Fin i.2.length, L v c = state i s c)
    (h : Inherits L) : PerfectPhylogenyFeasible i := by
  classical
  let r : Fin n := ⟨0, hn⟩
  have step : ∀ v, ∃ p, (v = r → p = v) ∧ (v ≠ r → p < v ∧
      ∀ w, w < v → ∀ c, L v c = L w c → L p c = L v c) := by
    intro v
    by_cases hv : v = r
    · exact ⟨v, fun _ => rfl, fun hn => (hn hv).elim⟩
    obtain ⟨p, hp⟩ := h v fun he => hv (Fin.ext he)
    exact ⟨p, fun he => (hv he).elim, fun _ => hp⟩
  choose p hp using step
  let T : TreewidthDuality.ParentTree :=
    { Node := Fin n, root := r, parent := p, depth := Fin.val, fixed := (hp r).1 rfl,
      down := fun v hv => ((hp v).2 hv).1 }
  choose f hf using cover
  refine ⟨n, T.graph, f, L, T.isTree, hf, used, ?_⟩
  intro c x a b
  let S := {v | L v c = x}
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter fun v => L v c = x).exists_min_image
    Fin.val ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
  have hux : L u c = x := (Finset.mem_filter.mp hu).2
  let rec up (v : S) : (T.graph.induce S).Reachable v ⟨u, hux⟩ := by
    by_cases he : v.val = u
    · rw [show v = (⟨u, hux⟩ : S) from Subtype.ext he]
    have lt : u < v.val := lt_of_le_of_ne
      (hmin v.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩)) (Ne.symm he)
    have ne : v.val ≠ r := fun e => by rw [e] at lt; exact Nat.not_lt_zero _ lt
    have hv : L v.val c = x := v.property
    have hpc := ((hp v.val).2 ne).2 u lt c (hv.trans hux.symm)
    have adj : T.graph.Adj v.val (p v.val) := T.adj_parent (t := v.val) ne
    exact (show (T.graph.induce S).Adj v ⟨p v.val, hpc.trans hv⟩ from adj).reachable.trans
      (up ⟨p v.val, hpc.trans hv⟩)
  termination_by v.val.val
  decreasing_by exact ((hp v.val).2 ne).1
  exact (up a).trans (up b).symm

-- On first entering a state from the root, no other vertex at this depth or above has it.
private theorem first_entry {V : Type} {G : SimpleGraph V} (ht : G.IsTree) {r v p w : V}
    (e : G.Adj v p) (hd : G.dist r p + 1 = G.dist r v)
    {S : Set V} (hc : (G.induce S).Preconnected) (hv : v ∈ S) (hw : w ∈ S)
    (le : G.dist r w ≤ G.dist r v) (ne : w ≠ v) : p ∈ S := by
  have left : Beyond G v p w := by
    rw [← other_side ht e.symm]
    intro h
    have := dist_add_dist_of_cross ht e.symm hd.symm h
    exact ne (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist v w = 0)).symm
  exact (crossing ht e.symm hc hw hv left (by
    change G.dist v p = G.dist v v + 1
    rw [dist_self, dist_eq_one_iff_adj.mpr e])).1

-- Keep the root and a shallowest vertex for each observed state of each character.
-- All omitted vertices have the same state vector as their parent, by `first_entry`.
private theorem short_order {i : Instance} (h : PerfectPhylogenyFeasible i) :
    ∃ n ≤ i.2.length * i.1 + 1, ∃ L : Fin n → Fin i.1 → ℕ, Inherits L ∧
      (∀ s : Fin i.2.length, ∃ v, ∀ c, L v c = state i s c) ∧
      ∀ v c, ∃ s : Fin i.2.length, L v c = state i s c := by
  classical
  obtain ⟨N, G, f, lab, ht, hf, used, hc⟩ := h
  obtain ⟨r⟩ := ht.connected.nonempty
  let d := G.dist r
  have least (q : Fin i.2.length × Fin i.1) : ∃ v, lab v q.2 = state i q.1 q.2 ∧
      ∀ w, lab w q.2 = state i q.1 q.2 → d v ≤ d w := by
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun w => lab w q.2 = state i q.1 q.2) d
      ⟨f q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf _ _⟩⟩
    exact ⟨v, (Finset.mem_filter.mp hv).2, fun w hw => hmin w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
  choose top ht₀ using least
  let S := insert r (Finset.univ.image top)
  have hr : r ∈ S := Finset.mem_insert_self ..
  have bound : Fintype.card S ≤ i.2.length * i.1 + 1 := by
    rw [Fintype.card_coe]
    apply (Finset.card_insert_le ..).trans
    exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1
  let rec represent (v : Fin N) : ∃ w : S, lab w = lab v ∧ d w ≤ d v := by
    by_cases hv : v ∈ S
    · exact ⟨⟨v, hv⟩, rfl, le_rfl⟩
    obtain ⟨p, e, hd⟩ := exists_parent ht.connected (show v ≠ r from fun h => hv (h ▸ hr))
    obtain ⟨w, he, hw⟩ := represent p
    refine ⟨w, he.trans (funext fun c => ?_), hw.trans (Nat.le_of_succ_le hd.le)⟩
    obtain ⟨s, hs⟩ := used v c
    have hm : top (s, c) ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ _))
    exact first_entry ht e hd (hc c (lab v c)) rfl ((ht₀ (s, c)).1.trans hs.symm)
      ((ht₀ (s, c)).2 v hs) (fun h => hv (h ▸ hm))
  termination_by G.dist r v
  decreasing_by exact Nat.lt_of_succ_le hd.le
  let a := (Fintype.equivFin S).symm
  let D := fun j => d (a j).val
  let b := (Tuple.sort D).trans a
  have mono : Monotone (fun j => d (b j).val) := Tuple.monotone_sort D
  refine ⟨_, bound, fun j => lab (b j), ?_, ?_, fun j => used _⟩
  · intro j hj
    have ne : (b j).val ≠ r := by
      intro he
      let z : Fin (Fintype.card S) := ⟨0, by omega⟩
      have hz : z < j := Nat.pos_of_ne_zero hj
      have le := mono hz.le
      change G.dist r (b z).val ≤ G.dist r (b j).val at le
      rw [he, dist_self] at le
      exact hz.ne (b.injective (Subtype.ext ((ht.connected.dist_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero le)).symm.trans he.symm)))
    obtain ⟨p, e, hd⟩ := exists_parent ht.connected ne
    obtain ⟨w, hw, hwp⟩ := represent p
    obtain ⟨k, rfl⟩ := b.surjective w
    have lt : k < j := lt_of_not_ge fun h =>
      (Nat.lt_of_succ_le hd.le).not_ge ((mono h).trans hwp)
    refine ⟨k, lt, fun u hu c eq => ?_⟩
    change lab (b k) c = lab (b j) c
    rw [hw]
    exact first_entry ht e hd (hc c (lab (b j) c)) rfl eq.symm (mono hu.le)
      (fun h => hu.ne (b.injective (Subtype.ext h)))
  · intro s
    obtain ⟨w, hw, _⟩ := represent (f s)
    obtain ⟨j, rfl⟩ := b.surjective w
    exact ⟨j, fun c => (congrFun hw c).trans (hf _ _)⟩

private abbrev Cert := List (List ℕ)

private def allIdx {α : Type} (l : List α) (f : ℕ → Bool) := (List.range l.length).all f
private def anyIdx {α : Type} (l : List α) (f : ℕ → Bool) := (List.range l.length).any f

private theorem allIdx_iff {α : Type} {l : List α} {f : ℕ → Bool} :
    allIdx l f = true ↔ ∀ j : Fin l.length, f j = true := by
  simp [allIdx, List.all_eq_true, Fin.forall_iff]

private theorem anyIdx_iff {α : Type} {l : List α} {f : ℕ → Bool} :
    anyIdx l f = true ↔ ∃ j : Fin l.length, f j = true := by
  simp [anyIdx, List.any_eq_true, Fin.exists_iff]

private def valid (i : Instance) :=
  decide (0 < i.2.length) && i.2.all fun r => decide (r.length = i.1)

private theorem valid_iff (i : Instance) : valid i = true ↔ WellFormed i := by
  simp [valid, WellFormed, List.all_eq_true, List.length_pos_iff]

-- An entry points at a species, not at a number in a possibly very large state alphabet.
private def entry (i : Instance) (t : Cert) (v c : ℕ) :=
  let s := (t.getD v []).getD c 0
  state i (if s < i.2.length then s else 0) c

private def check (i : Instance) (t : Cert) :=
  let cs := i.2.getD 0 []
  valid i && (allIdx i.2 fun s => anyIdx t fun v => allIdx cs fun c =>
    decide (entry i t v c = state i s c)) &&
    allIdx t fun v => decide (v = 0) || anyIdx t fun p => decide (p < v) &&
      allIdx t fun w => !decide (w < v) || allIdx cs fun c =>
        !decide (entry i t v c = entry i t w c) || decide (entry i t p c = entry i t v c)

private theorem check_iff (i : Instance) (t : Cert) : check i t = true ↔
    WellFormed i ∧ (∀ s : Fin i.2.length, ∃ v : Fin t.length,
      ∀ c : Fin i.1, entry i t v c = state i s c) ∧
      Inherits (m := i.1) (n := t.length) (fun v c => entry i t v c) := by
  simp only [check, Bool.and_eq_true, valid_iff, and_assoc]
  refine and_congr_right fun hw => ?_
  have hn := List.length_pos_iff.mpr hw.1
  have hcs : (i.2.getD 0 []).length = i.1 := by
    rw [List.getD_eq_getElem _ _ hn]
    exact hw.2 _ (List.getElem_mem _)
  simp only [allIdx_iff, anyIdx_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Inherits, Fin.lt_def, ← imp_iff_not_or,
    ← or_iff_not_imp_left, Fin.forall_iff, hcs]

private theorem sound (i : Instance) (t : Cert) (h : check i t = true) :
    WellFormed i ∧ PerfectPhylogenyFeasible i := by
  obtain ⟨hw, cover, inh⟩ := (check_iff i t).mp h
  have hn := List.length_pos_iff.mpr hw.1
  obtain ⟨v, _⟩ := cover ⟨0, hn⟩
  refine ⟨hw, of_order (Nat.zero_lt_of_lt v.isLt) _ cover ?_ inh⟩
  intro j c
  simp only [entry]
  split
  · exact ⟨⟨_, by assumption⟩, rfl⟩
  · exact ⟨⟨0, hn⟩, rfl⟩

private theorem complete {i : Instance} (hw : WellFormed i) (h : PerfectPhylogenyFeasible i) :
    ∃ t, check i t = true ∧ t.length ≤ i.2.length * i.1 + 1 ∧
      ∀ r ∈ t, r.length = i.1 ∧ ∀ x ∈ r, x < i.2.length := by
  obtain ⟨n, hn, L, inh, cover, used⟩ := short_order h
  choose s hs using used
  let t := List.ofFn fun v => List.ofFn fun c => (s v c).val
  have len : t.length = n := List.length_ofFn
  have eq (v : Fin n) (c : Fin i.1) : entry i t v c = L v c := by
    unfold entry
    rw [List.getD_eq_getElem _ _ (show v.val < t.length by rw [len]; exact v.isLt)]
    simp only [t, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_ofFn, Fin.eta, ite_eq_left (s v c).isLt]
    exact (hs v c).symm
  refine ⟨t, (check_iff i t).mpr ⟨hw, ?_⟩, len.le.trans hn, ?_⟩
  · rw [len]
    simp only [eq]
    exact ⟨cover, inh⟩
  · intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨List.length_ofFn, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
    exact (s v c).isLt

/-! ### Polynomial-time list operations -/

section Raw

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  h.comp PolyRaw.fst

private theorem rawSnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  h.comp PolyRaw.snd

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !(f a) :=
  PolyRaw.boolOp (fun a _ => !a) hf hf

private theorem rawLen {f : α → List β} (hf : PolyRaw f) : PolyRaw fun a => (f a).length :=
  hf.comp PolyRaw.length

private theorem rawGet {f : α → List β} {g : α → ℕ} (d : β) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).getD (g a) d := by
  have h := PolyRaw.foldl (PolyRaw.snd (α := β) (β := β)) Polynomial.X (by
    intro c l
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_pair, length_delimit]; omega
    | cons a l ih =>
      specialize ih a
      simp only [PolyRaw.encode_pair, PolyRaw.encode_cons, List.length_append, length_delimit,
        Polynomial.eval_X, List.foldl_cons] at ih ⊢
      omega)
  refine ((PolyRaw.pair (PolyRaw.const d) ((hf.pair hg).comp PolyRaw.dropTakeOne)).comp h).congr
    fun a => ?_
  by_cases e : g a < (f a).length
  · simp only [List.drop_eq_getElem_cons e, List.getD_eq_getElem _ _ e]
    rfl
  · simp [List.drop_eq_nil_of_le (not_lt.mp e), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (not_lt.mp e)]

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have hx := PolyRaw.listFlatMap (f := fun a b => if p a b then [] else [true]) hl
    (PolyRaw.ite hp (PolyRaw.const []) (PolyRaw.const [true]))
  refine (rawEq (rawLen hx) (PolyRaw.const 0)).congr fun a => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [List.all_eq_true]

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).any (p a) := by
  exact (rawNot (rawAll (p := fun a b => !p a b) hl (rawNot hp))).congr
    fun _ => List.any_eq_not_all_not.symm

private theorem rawRange {l : α → List β} (hl : PolyRaw l) :
    PolyRaw fun a => List.range (l a).length := hl.comp PolyRaw.rangeLength

private theorem rawZipIdx {l : α → List β} (hl : PolyRaw l) :
    PolyRaw fun a => (l a).zipIdx := hl.comp PolyRaw.zipIdx

private theorem rawIf {p : α → Prop} [∀ a, Decidable (p a)] {f g : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun _ => by simp

end Raw

local macro "raw_list" : tactic => `(tactic| with_reducible
  repeat' first
    | exact PolyRaw.id
    | apply PolyRaw.const
    | apply rawFst
    | apply rawSnd
    | apply rawGet
    | apply rawLen
    | apply rawRange
    | apply rawEq
    | apply rawLt
    | apply rawNot
    | apply PolyRaw.boolOp Bool.and
    | apply PolyRaw.boolOp Bool.or
    | apply rawAll
    | apply rawAny
    | apply rawZipIdx
    | apply PolyRaw.ite
    | apply rawIf
    | apply PolyRaw.pair
    | apply PolyRaw.cons
    | apply PolyRaw.append
    | apply PolyRaw.natAdd
    | apply PolyRaw.natMul
    | apply PolyRaw.listMap
    | apply PolyRaw.listFlatMap)

private theorem polyCheck : PolyRaw fun q : Instance × Cert => check q.1 q.2 := by
  unfold check valid allIdx anyIdx entry state
  dsimp only
  raw_list

private theorem width_bound {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) : i.1 ≤ x.length := by
  obtain ⟨m, rows⟩ := i
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨ps, rfl, hp⟩ := MinimumEquivalentDigraph.list_frames hr
  cases hp with
  | nil => exact (hw.1 rfl).elim
  | @cons b row _ _ hb _ =>
    have h := decoded_list_length_le hb
    have e : row.length = m := hw.2 row (by simp)
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    omega

private theorem membership : perfectPhylogenyDec ∈ NP := by
  let R := fun x w => (bitDecode (α := Instance × Cert) (delimit x ++ w)).elim false
    fun q => check q.1 q.2
  have hd : PolyDecodable Cert := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat hd
  have hc : PolyCanonical Cert := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  let X := (Polynomial.X : Polynomial ℕ)
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check (P := fun i => WellFormed i ∧
    PerfectPhylogenyFeasible i) ?_ (check := check) (R := R) ?_ hi hd ?_
    ((X * X + 1) * (2 * (X * (2 * X + 1)) + 1)) sound ?_
  · intro x
    cases h : bitDecode (α := Instance) x <;> simp [perfectPhylogenyDec, h]
  · intro x w i t hx hw
    have he : bitDecode (α := Instance × Cert) (delimit x ++ w) = some (i, t) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp [hx, hw]
    simp [R, he]
  · intro U W hU hW
    exact (polyPack hU hW).comp (PolyRaw.decodeElim
      (polyCanonical_prod (polyCanonical_prod polyCanonical_nat hc) hc)
      (polyDecodable_prod hi hd) polyCheck false)
  · rintro x i hx ⟨hw, h⟩
    obtain ⟨t, ht, hn, hb⟩ := complete hw h
    have hr : i.2.length ≤ x.length := decoded_snd_list_length_le hx
    have hm := width_bound hx hw
    refine ⟨t, ht, ?_⟩
    simp only [X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    refine (MinimumEquivalentDigraph.length_encode_list_le t (x.length * (2 * x.length + 1))
      ?_).trans (Nat.mul_le_mul_right _ (hn.trans (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 1)))
    intro row hh
    obtain ⟨hlen, hrow⟩ := hb row hh
    exact bounded_nat_list_encode_length_le row x.length (hlen.le.trans hm)
      fun a ha => (hrow a ha).trans_le hr

/-! ### Encoding cuts as columns

The two lists in a column specify its states 0 and 1. Every other row gets a private state.
The row numbers in the lists are names, not indices: repeated names are harmless.
-/

private abbrev Column := List ℕ × List ℕ

private def names (C : List Column) := 0 :: C.flatMap fun d => d.1 ++ d.2

private def cell (r j : ℕ) (d : Column) :=
  if d.1.any (fun a => decide (r = a)) then 0
  else if d.2.any (fun a => decide (r = a)) then 1 else j + 2

private def matrix (C : List Column) : Instance :=
  (C.length, (List.range (names C).length).map fun j =>
    C.map (cell ((names C).getD j 0) j))

private theorem matrix_length (C : List Column) : (matrix C).2.length = (names C).length := by
  simp [matrix]

private theorem matrix_wf (C : List Column) : WellFormed (matrix C) := by
  simp [WellFormed, matrix, names]

private theorem matrix_state {C : List Column} (s : Fin (matrix C).2.length) (c : Fin C.length) :
    state (matrix C) s c = cell ((names C).getD s 0) s (C.get c) := by
  unfold state
  rw [List.getD_eq_getElem _ _ s.isLt]
  simp only [matrix, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

private theorem named {C : List Column} {d : Column} (hd : d ∈ C) {r : ℕ}
    (hr : r ∈ d.1 ∨ r ∈ d.2) : r ∈ names C :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d, hd, List.mem_append.mpr hr⟩)

private theorem cell_zero {r j : ℕ} {d : Column} (h : r ∈ d.1) : cell r j d = 0 := by
  simp [cell, List.any_eq_true, h]

private theorem cell_one {r j : ℕ} {d : Column} (h : r ∈ d.2) (hn : r ∉ d.1) : cell r j d = 1 := by
  simp [cell, List.any_eq_true, h, hn]

-- A column can change value once along the spine, in either direction.
private def Step (ρ : ℕ → ℕ) (d : Column) (g : ℕ → ℕ) : Prop :=
  (∀ j, g j = 0 ∨ g j = 1) ∧ (∀ a b c, a ≤ b → b ≤ c → g a = g c → g b = g c) ∧
  (∀ r ∈ d.1, g (ρ r) = 0) ∧ ∀ r ∈ d.2, g (ρ r) = 1

private theorem Step.cell_value {ρ g : ℕ → ℕ} {d : Column} (h : Step ρ d g) (r j : ℕ) :
    cell r j d = g (ρ r) ∨ cell r j d = j + 2 := by
  by_cases hl : r ∈ d.1
  · exact Or.inl ((cell_zero hl).trans (h.2.2.1 _ hl).symm)
  by_cases hr : r ∈ d.2
  · exact Or.inl ((cell_one hr hl).trans (h.2.2.2 _ hr).symm)
  simp [cell, List.any_eq_true, hl, hr]

private def Clean (C : List Column) := ∀ d ∈ C, ∀ r ∈ d.1, r ∉ d.2

-- The first K vertices form a path. Attach row j at position ρ of its name.
private theorem spine {C : List Column} {ρ : ℕ → ℕ} {K : ℕ} (hρ : ∀ r, ρ r < K)
    (nonempty : ∀ d ∈ C, d.1 ≠ [] ∧ d.2 ≠ [])
    (steps : ∀ d ∈ C, ∃ g, Step ρ d g) :
    Clean C ∧ PerfectPhylogenyFeasible (matrix C) := by
  have clean : Clean C := by
    intro d hd r hl hr
    obtain ⟨g, _, _, h₀, h₁⟩ := steps d hd
    exact Nat.zero_ne_one ((h₀ r hl).symm.trans (h₁ r hr))
  have st (c : Fin C.length) := steps (C.get c) (List.get_mem ..)
  choose g hg using st
  let n := K + (matrix C).2.length
  let row := fun j => (names C).getD j 0
  let L : Fin n → Fin C.length → ℕ := fun v c =>
    if v.val < K then g c v else cell (row (v.val - K)) (v.val - K) (C.get c)
  have attach (s : Fin (matrix C).2.length) : ∃ v, ∀ c, L v c = state (matrix C) s c := by
    refine ⟨⟨K + s.val, Nat.add_lt_add_left s.isLt K⟩, fun c => ?_⟩
    rw [matrix_state s c]
    simp [L, row]
  have occurs (r : ℕ) (hr : r ∈ names C) : ∃ s : Fin (matrix C).2.length, row s = r := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
    exact ⟨⟨j, by rw [matrix_length]; exact hj⟩, (List.getD_eq_getElem _ _ hj).trans he⟩
  refine ⟨clean, of_order (i := matrix C) (n := n) (by have := hρ 0; unfold n; omega) L
    attach ?_ ?_⟩
  · intro v c
    change Fin C.length at c
    by_cases hv : v.val < K
    · obtain ⟨h₀, h₁⟩ := nonempty (C.get c) (List.get_mem ..)
      rw [show L v c = g c v from ite_eq_left hv]
      rcases (hg c).1 v with h | h
      · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h₀
        obtain ⟨s, hs⟩ := occurs r (named (List.get_mem C c) (Or.inl hr))
        refine ⟨s, ?_⟩
        rw [matrix_state s c, h]
        exact (cell_zero (hs.symm ▸ hr : row s ∈ (C.get c).1)).symm
      · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h₁
        obtain ⟨s, hs⟩ := occurs r (named (List.get_mem C c) (Or.inr hr))
        refine ⟨s, ?_⟩
        rw [matrix_state s c, h]
        have hm : row s ∈ (C.get c).2 := hs.symm ▸ hr
        exact (cell_one hm (fun hl => clean _ (List.get_mem C c) _ hl hm)).symm
    · let s : Fin (matrix C).2.length := ⟨v.val - K, by unfold n at v; omega⟩
      refine ⟨s, ?_⟩
      rw [matrix_state s c]
      exact ite_eq_right hv
  · intro v hv
    by_cases h : v.val < K
    · let p : Fin n := ⟨v.val - 1, by omega⟩
      refine ⟨p, show p.val < v.val by dsimp [p]; omega, fun w hw c he => ?_⟩
      have hp : p.val < K := by dsimp [p]; omega
      have hw' : w.val < K := Nat.lt_trans hw h
      simp only [L, ite_eq_left h, ite_eq_left hp, ite_eq_left hw'] at he ⊢
      exact (hg c).2.1 w p v (by dsimp [p]; omega) (by dsimp [p]; omega) he.symm
    · let j := v.val - K
      let p : Fin n := ⟨ρ (row j), (hρ _).trans_le (Nat.le_add_right _ _)⟩
      have hp : p.val < K := hρ _
      refine ⟨p, show p.val < v.val by omega, fun w hw c he => ?_⟩
      simp only [L, ite_eq_right h, ite_eq_left hp] at he ⊢
      rcases (hg c).cell_value (row j) j with h₀ | h₀
      · exact h₀.symm
      have bound : L w c < j + 2 := by
        unfold L
        split
        · have := (hg c).1 w; omega
        · have := (hg c).cell_value (row (w.val - K)) (w.val - K)
          have := (hg c).1 (ρ (row (w.val - K)))
          dsimp [j]
          omega
      exact (bound.ne (he.symm.trans h₀)).elim

section ReadCuts

variable {V : Type} {G : SimpleGraph V} {F : ℕ → V}

private def Displays (G : SimpleGraph V) (F : ℕ → V) (d : Column) : Prop :=
  ∃ g : V → ℕ, (∀ x, (G.induce {v | g v = x}).Preconnected) ∧
    (∀ r ∈ d.1, g (F r) = 0) ∧ ∀ r ∈ d.2, g (F r) = 1

private theorem displays {C : List Column} (h : PerfectPhylogenyFeasible (matrix C))
    (hd : Clean C) : ∃ n, ∃ G : SimpleGraph (Fin n), ∃ F, G.IsTree ∧ ∀ d ∈ C, Displays G F d := by
  obtain ⟨n, G, f, lab, ht, hf, _, hc⟩ := h
  have pos : 0 < (matrix C).2.length := List.length_pos_iff.mpr (matrix_wf C).1
  let s := fun r => if hm : r ∈ names C then
    (⟨(names C).idxOf r, by rw [matrix_length]; exact List.idxOf_lt_length_of_mem hm⟩ :
      Fin (matrix C).2.length) else ⟨0, pos⟩
  refine ⟨n, G, fun r => f (s r), ht, fun d hm => ?_⟩
  obtain ⟨c, rfl⟩ := List.mem_iff_get.mp hm
  have eq (r : ℕ) (hr : r ∈ (C.get c).1 ∨ r ∈ (C.get c).2) :
      lab (f (s r)) c = cell r (s r) (C.get c) := by
    refine (hf (s r) c).trans ((matrix_state (s r) c).trans ?_)
    have hn := named hm hr
    simp only [s, dite_eq_left hn, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hn),
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hn)]
  exact ⟨fun v => lab v c, hc c, fun r hr => (eq r (.inl hr)).trans (cell_zero hr),
    fun r hr => (eq r (.inr hr)).trans (cell_one hr (fun hl => hd _ hm _ hl hr))⟩

-- Twice the position on the A–B path, measured from A.
private noncomputable def position (G : SimpleGraph V) (A B u : V) :=
  G.dist A u + G.dist B A - G.dist B u

private theorem threshold (ht : G.IsTree) {A B p v : V} (e : G.Adj p v)
    (ha : Beyond G v p A) (hb : Beyond G p v B) (x : V) :
    Beyond G p v x ↔ position G A B p < position G A B x := by
  have h1 := ht.connected.dist_triangle (u := B) (v := A) (w := p)
  have h2 := ht.connected.dist_triangle (u := B) (v := v) (w := x)
  have h3 := ht.connected.dist_triangle (u := A) (v := p) (w := x)
  unfold position
  constructor
  · intro hx
    have h := dist_add_dist_of_cross ht e ha hx
    unfold Beyond at ha hb
    omega
  · intro hx
    by_contra hn
    have h := dist_add_dist_of_cross ht e.symm hb ((other_side ht e x).mp hn)
    omega

private def Cut (G : SimpleGraph V) (A B a b : V) (k : ℕ) : Prop :=
  position G A B a ≤ k ∧ k < position G A B b ∧
    ∃ p v, G.Adj p v ∧ ∀ x, Beyond G p v x ↔ k < position G A B x

private theorem anchor_cut [Finite V] (ht : G.IsTree) {A B a b : V} {g : V → ℕ}
    (hc : ∀ x, (G.induce {v | g v = x}).Preconnected)
    (hA : g A = 0) (ha : g a = 0) (hb : g b = 1) (hB : g B = 1) :
    ∃ k, Cut G A B a b k := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v, hv, hmin⟩ := (Finset.univ.filter fun v => g v = 1).exists_min_image
    (G.dist A) ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩
  have hv₁ := (Finset.mem_filter.mp hv).2
  obtain ⟨p, e, hd⟩ := exists_parent ht.connected (show v ≠ A by rintro rfl; omega)
  have hp : g p ≠ 1 := fun he => (Nat.lt_of_succ_le hd.le).not_ge
    (hmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  have hv' : Beyond G p v v := by simp [Beyond, dist_eq_one_iff_adj.mpr e]
  have right (z : V) (hz : g z = 1) : Beyond G p v z := by
    by_contra hn
    exact hp (crossing ht e.symm (hc 1) hz hv₁ ((other_side ht e.symm z).mp hn) hv').1
  have th := threshold ht e.symm hd.symm (right B hB)
  refine ⟨_, le_of_not_gt ?_, (th b).mp (right b hb), p, v, e.symm, th⟩
  intro lt
  have h₀ : g v = 0 := (crossing ht e.symm (hc 0) hA ha hd.symm ((th a).mpr lt)).2
  omega

private def Outside (a b c : ℕ) := (a < b ∧ c < b) ∨ (b < a ∧ b < c)

-- If both copies of b have one state, the other state cannot cross b's cut.
private theorem outside_cut (ht : G.IsTree) {A B a a' b b' c c' : V} {i j k : ℕ}
    (ca : Cut G A B a a' i) (cb : Cut G A B b b' j) (cc : Cut G A B c c' k)
    {g : V → ℕ} (hc : ∀ x, (G.induce {v | g v = x}).Preconnected)
    (ha : g a = 0) (ha' : g a' = 0) (hb : g b = 1) (hb' : g b' = 1)
    (hz : g c = 0) (hz' : g c' = 0) : Outside i j k := by
  obtain ⟨hl, hr, p, v, e, th⟩ := cb
  have left (x : V) (h : position G A B x ≤ j) :=
    (other_side ht e x).mp (fun hx => h.not_gt ((th x).mp hx))
  have hv : g v = 1 := (crossing ht e (hc 1) hb hb' (left b hl) ((th b').mpr hr)).2
  have mono (x y : V) (hx : g x = 0) (hy : g y = 0) (h : position G A B x ≤ j) :
      position G A B y ≤ j := by
    by_contra! lt
    have hv₀ : g v = 0 := (crossing ht e (hc 0) hx hy (left x h) ((th y).mpr lt)).2
    omega
  have h₁ := mono a a' ha ha'
  have h₂ := mono a c' ha hz'
  have h₃ := mono c a hz ha
  obtain ⟨_, _, _⟩ := ca
  obtain ⟨_, _, _⟩ := cc
  unfold Outside
  omega

end ReadCuts

/-! ### Nonbetweenness -/

private abbrev Test := ℕ × ℕ × ℕ

private def Realizes (σ : ℕ → ℕ) (t : Test) := Outside (σ t.1) (σ t.2.1) (σ t.2.2)
private def lo (x : ℕ) := 2 * x + 2
private def hi (x : ℕ) := 2 * x + 3
private def anchor (x : ℕ) : Column := ([0, lo x], [hi x, 1])
private def exclude (t : Test) : Column :=
  ([lo t.1, hi t.1, lo t.2.2, hi t.2.2], [lo t.2.1, hi t.2.1])
private def symbols (ts : List Test) := ts.flatMap fun t => [t.1, t.2.1, t.2.2]
private def columns (ts : List Test) := (symbols ts).map anchor ++ ts.map exclude

private def place (σ : ℕ → ℕ) (r : ℕ) :=
  if r = 0 then 0 else if r = 1 then 19 else 2 * σ ((r - 2) / 2) + r % 2

private theorem place_lo (σ : ℕ → ℕ) (x : ℕ) : place σ (lo x) = 2 * σ x := by
  unfold place lo
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * x + 2 - 2) / 2 = x by omega]
  omega

private theorem place_hi (σ : ℕ → ℕ) (x : ℕ) : place σ (hi x) = 2 * σ x + 1 := by
  unfold place hi
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * x + 3 - 2) / 2 = x by omega]
  omega

private theorem step_left {ρ : ℕ → ℕ} {d : Column} (u : ℕ)
    (hl : ∀ r ∈ d.1, ρ r ≤ u) (hr : ∀ r ∈ d.2, u < ρ r) : ∃ g, Step ρ d g := by
  refine ⟨fun j => if j ≤ u then 0 else 1, fun j => ?_, ?_, fun r h => ite_eq_left (hl r h),
    fun r h => ite_eq_right (hr r h).not_ge⟩
  · dsimp only
    split <;> simp
  · intro a b c hab hbc he
    dsimp only at he ⊢
    split_ifs at he ⊢ <;> omega

private theorem step_right {ρ : ℕ → ℕ} {d : Column} (u : ℕ)
    (hl : ∀ r ∈ d.1, u ≤ ρ r) (hr : ∀ r ∈ d.2, ρ r < u) : ∃ g, Step ρ d g := by
  refine ⟨fun j => if u ≤ j then 0 else 1, fun j => ?_, ?_, fun r h => ite_eq_left (hl r h),
    fun r h => ite_eq_right (hr r h).not_ge⟩
  · dsimp only
    split <;> simp
  · intro a b c hab hbc he
    dsimp only at he ⊢
    split_ifs at he ⊢ <;> omega

private theorem make_tree {ts : List Test} {σ : ℕ → ℕ} (hσ : ∀ x, σ x < 9)
    (h : ∀ t ∈ ts, Realizes σ t) :
    Clean (columns ts) ∧ PerfectPhylogenyFeasible (matrix (columns ts)) := by
  apply spine (ρ := place σ) (K := 20)
  · intro r
    have := hσ ((r - 2) / 2)
    unfold place
    split_ifs <;> omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h <;> obtain ⟨x, _, rfl⟩ := List.mem_map.mp h <;>
      simp [anchor, exclude]
  · intro d hd
    rcases List.mem_append.mp hd with ha | he
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      apply step_left (2 * σ x)
      · simp [anchor, place_lo, show place σ 0 = 0 from rfl]
      · have := hσ x
        simp [anchor, place_hi, show place σ 1 = 19 from rfl]
        omega
    · obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := List.mem_map.mp he
      have hh : Outside (σ a) (σ b) (σ c) := h _ ht
      rcases hh with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · apply step_left (2 * σ b - 1) <;> simp [exclude, place_lo, place_hi] <;> omega
      · apply step_right (2 * σ b + 2) <;> simp [exclude, place_lo, place_hi]
        omega

private theorem read_tree {ts : List Test} (cl : Clean (columns ts))
    (h : PerfectPhylogenyFeasible (matrix (columns ts))) : ∃ σ, ∀ t ∈ ts, Realizes σ t := by
  classical
  obtain ⟨n, G, F, ht, disp⟩ := displays h cl
  have getCut (x : ℕ) : ∃ k, x ∈ symbols ts → Cut G (F 0) (F 1) (F (lo x)) (F (hi x)) k := by
    by_cases hx : x ∈ symbols ts
    · obtain ⟨g, hc, h₀, h₁⟩ := disp (anchor x) (List.mem_append_left _
        (List.mem_map.mpr ⟨x, hx, rfl⟩))
      obtain ⟨k, hk⟩ := anchor_cut ht hc (h₀ 0 (by simp [anchor])) (h₀ (lo x) (by simp [anchor]))
        (h₁ (hi x) (by simp [anchor])) (h₁ 1 (by simp [anchor]))
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose σ hσ using getCut
  refine ⟨σ, ?_⟩
  rintro ⟨a, b, c⟩ hm
  have mem (x : ℕ) (hx : x ∈ [a, b, c]) : x ∈ symbols ts := List.mem_flatMap.mpr ⟨_, hm, hx⟩
  obtain ⟨g, hc, h₀, h₁⟩ := disp (exclude (a, b, c))
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
  exact outside_cut ht (hσ a (mem _ (by simp))) (hσ b (mem _ (by simp))) (hσ c (mem _ (by simp)))
    hc (h₀ _ (by simp [exclude])) (h₀ _ (by simp [exclude])) (h₁ _ (by simp [exclude]))
    (h₁ _ (by simp [exclude])) (h₀ _ (by simp [exclude])) (h₀ _ (by simp [exclude]))

/-! ### Four occurrences around a pivot

Symbol 0 is the pivot and 1 marks the false side. The even symbols from 2 on represent
variables. Each clause has four private odd symbols, three for literal values and one false.
On each run of equal values around the cycle, distance from the pivot must strictly decrease.
Thus the cycle can be placed exactly when some literal is true.
-/

open Cslib.Logic.LegacyPL

private abbrev Source := MonotoneThreeSat.MonotoneThreeSatInstance
private abbrev Lit := ℕ × Bool

private def atom (v : ℕ) := 2 * v + 2
private def occ (i k : ℕ) := 8 * i + 2 * k + 3
private def lit (C : CNFClause) (k : ℕ) := C.getD k (0, false)

-- A positive occurrence stays on its variable's side of the pivot. A negative occurrence
-- puts the pivot between the two symbols by excluding both other middle positions.
private def wire (x : ℕ) (l : Lit) : List Test :=
  if l.2 then [(x, 0, atom l.1)] else [(0, x, atom l.1), (0, atom l.1, x)]

private def block (C : CNFClause) (i : ℕ) : List Test :=
  wire (occ i 0) (lit C 0) ++ wire (occ i 1) (lit C 1) ++ wire (occ i 2) (lit C 2) ++
    [(occ i 3, 0, 1), (0, occ i 0, occ i 1), (0, occ i 1, occ i 2),
      (0, occ i 2, occ i 3), (0, occ i 3, occ i 0)]

private def tests (φ : CNF) := φ.zipIdx.flatMap fun q => block q.1 q.2

private def Wired (o x y : ℕ) (b : Bool) :=
  if b then Outside x o y else Outside o x y ∧ Outside o y x

private def Cycle (o a b c d : ℕ) :=
  Outside o a b ∧ Outside o b c ∧ Outside o c d ∧ Outside o d a

private theorem block_iff (σ : ℕ → ℕ) (C : CNFClause) (i : ℕ) :
    (∀ t ∈ block C i, Realizes σ t) ↔
    (∀ k < 3, Wired (σ 0) (σ (occ i k)) (σ (atom (lit C k).1)) (lit C k).2) ∧
    Outside (σ (occ i 3)) (σ 0) (σ 1) ∧
    Cycle (σ 0) (σ (occ i 0)) (σ (occ i 1)) (σ (occ i 2)) (σ (occ i 3)) := by
  have w (x : ℕ) (l : Lit) : (∀ t ∈ wire x l, Realizes σ t) ↔
      Wired (σ 0) (σ x) (σ (atom l.1)) l.2 := by
    cases e : l.2 <;> simp [wire, e, Wired, Realizes]
  simp only [block, List.forall_mem_append, w]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Nat.forall_lt_succ_right, Nat.not_lt_zero, true_and, Realizes, Cycle, and_assoc]

private def value (v : ℕ → Bool) (l : Lit) := decide (v l.1 = l.2)

private theorem clause_iff (v : ℕ → Bool) {C : CNFClause} (h : C.length = 3) :
    C.Satisfies v ↔ value v (lit C 0) = true ∨ value v (lit C 1) = true ∨
      value v (lit C 2) = true := by
  match C with
  | [a, b, c] => simp [CNFClause.Satisfies, lit, value, List.getD_eq_getElem?_getD]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h

-- One possible set of positions for each of the seven satisfying truth patterns.
private def levels (a b c : Bool) : List ℕ :=
  match a, b, c with
  | false, false, true => [2, 3, 5, 1]
  | false, true, false => [3, 5, 1, 2]
  | false, true, true => [3, 6, 5, 2]
  | true, false, false => [5, 1, 2, 3]
  | true, false, true => [5, 3, 5, 3]
  | true, true, false => [6, 5, 2, 3]
  | true, true, true => [7, 6, 5, 3]
  | _, _, _ => []

private def level (v : ℕ → Bool) (C : CNFClause) (k : ℕ) :=
  (levels (value v (lit C 0)) (value v (lit C 1)) (value v (lit C 2))).getD k 0

private theorem levels_spec (a b c : Bool) (h : a = true ∨ b = true ∨ c = true) :
    let f := fun j => (levels a b c).getD j 0
    ((if a then 4 < f 0 else f 0 < 4) ∧ (if b then 4 < f 1 else f 1 < 4) ∧
      (if c then 4 < f 2 else f 2 < 4)) ∧ Outside (f 3) 4 3 ∧ Cycle 4 (f 0) (f 1) (f 2) (f 3) := by
  unfold Cycle Outside
  cases a <;> cases b <;> cases c <;> first | decide | simp at h

private theorem wire_place (x : ℕ) (v b : Bool)
    (h : if decide (v = b) then 4 < x else x < 4) : Wired 4 x (if v then 5 else 3) b := by
  cases v <;> cases b <;> simp [Wired, Outside] at h ⊢ <;> omega

private theorem satisfying_order {i : Source} (hw : MonotoneThreeSat.WellFormed i)
    (h : MonotoneThreeSat.MonotoneThreeSatFeasible i) :
    ∃ σ, (∀ x, σ x < 9) ∧ ∀ t ∈ tests i.2, Realizes σ t := by
  obtain ⟨a, _, ha⟩ := h
  let v := fun x => a.getD x false
  let σ := fun x : ℕ => if x = 0 then 4 else if x = 1 then 3 else
    if x % 2 = 0 then (if v ((x - 2) / 2) then 5 else 3)
    else level v (i.2.getD ((x - 3) / 8) []) ((x - 3) / 2 % 4)
  have hvar (x : ℕ) : σ (atom x) = if v x then 5 else 3 := by
    dsimp only [σ, atom]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * x + 2 - 2) / 2 = x by omega]
  refine ⟨σ, fun x => ?_, fun t ht => ?_⟩
  · have small (A B D : Bool) (j : ℕ) (hj : j < 4) : (levels A B D).getD j 0 < 9 := by
      interval_cases j <;> cases A <;> cases B <;> cases D <;> decide
    dsimp only [σ]
    split_ifs <;> first | decide | exact small _ _ _ _ (Nat.mod_lt _ (by decide))
  · obtain ⟨⟨C, j⟩, hm, ht⟩ := List.mem_flatMap.mp ht
    have he : i.2[j]? = some C := List.mem_zipIdx_iff_getElem?.mp hm
    have hC := List.mem_of_getElem? he
    have ho (k : ℕ) (hk : k < 4) : σ (occ j k) = level v C k := by
      dsimp only [σ, occ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show (8 * j + 2 * k + 3 - 3) / 8 = j by omega,
        show (8 * j + 2 * k + 3 - 3) / 2 % 4 = k by omega, List.getD_eq_getElem?_getD, he]
      rfl
    obtain ⟨⟨h₀, h₁, h₂⟩, flag, cyc⟩ := levels_spec _ _ _
      ((clause_iff v (hw C hC).1).mp (ha C hC))
    refine (block_iff σ C j).mpr ?_ t ht
    rw [ho 3 (by decide), ho 0 (by decide), ho 1 (by decide), ho 2 (by decide)]
    refine ⟨fun k hk => ?_, flag, cyc⟩
    rw [ho k (by omega), hvar]
    apply wire_place
    interval_cases k
    · exact h₀
    · exact h₁
    · exact h₂

private def readValue (o f y : ℕ) := if o < f then decide (y < o) else decide (o < y)

private theorem false_wire {o f x y : ℕ} {b : Bool} (h : Wired o x y b)
    (he : readValue o f y ≠ b) : if o < f then o < x else x < o := by
  cases b <;> by_cases hf : o < f <;> simp [Wired, Outside, readValue, hf] at h he ⊢ <;> omega

private theorem cycle_sound {o f a b c d : ℕ} (h : Cycle o a b c d) (hf : Outside d o f)
    (ha : if o < f then o < a else a < o) (hb : if o < f then o < b else b < o)
    (hc : if o < f then o < c else c < o) : False := by
  unfold Cycle Outside at *
  split_ifs at * <;> omega

private theorem order_satisfying {i : Source} (hw : MonotoneThreeSat.WellFormed i)
    {σ : ℕ → ℕ} (h : ∀ t ∈ tests i.2, Realizes σ t) :
    MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  let v := fun x => readValue (σ 0) (σ 1) (σ (atom x))
  let a := List.ofFn fun j : Fin i.1 => v j
  refine ⟨a, List.length_ofFn, fun C hC => ?_⟩
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hC
  have hm : (C, j) ∈ i.2.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
    ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
  obtain ⟨hwire, hf, hcyc⟩ := (block_iff σ C j).mp fun t ht =>
    h t (List.mem_flatMap.mpr ⟨_, hm, ht⟩)
  by_contra hn
  have bad (k : ℕ) (hk : k < 3) : v (lit C k).1 ≠ (lit C k).2 := by
    intro e
    have hk' : k < C.length := by rw [(hw C hC).1]; exact hk
    have hm : lit C k ∈ C := by rw [lit, List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
    have hl := (hw C hC).2.1 _ hm
    apply hn
    refine ⟨lit C k, hm, ?_⟩
    change a.getD (lit C k).1 false = _
    rw [List.getD_eq_getElem _ _ (by simpa [a] using hl)]
    exact (List.getElem_ofFn _).trans e
  exact cycle_sound hcyc hf (false_wire (hwire 0 (by decide)) (bad 0 (by decide)))
    (false_wire (hwire 1 (by decide)) (bad 1 (by decide)))
    (false_wire (hwire 2 (by decide)) (bad 2 (by decide)))

/-! ### The reduction on bit strings -/

private def sourceOK (i : Source) := i.2.all fun C =>
  decide (C.length = 3) && (C.all fun l => decide (l.1 < i.1)) &&
    ((C.all fun l => l.2) || (C.all fun l => !l.2))

private def cleanOK (C : List Column) :=
  C.all fun d => d.1.all fun r => d.2.all fun s => !decide (r = s)

private def emit (i : Source) : Instance :=
  let C := columns (tests i.2)
  if sourceOK i && cleanOK C then matrix C else (0, [])

private theorem emit_correct (i : Source) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSat.MonotoneThreeSatFeasible i) ↔
      WellFormed (emit i) ∧ PerfectPhylogenyFeasible (emit i) := by
  have hs : sourceOK i = true ↔ MonotoneThreeSat.WellFormed i := by
    simp [sourceOK, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]
  have hc (C : List Column) : cleanOK C = true ↔ Clean C := by
    simp only [cleanOK, Clean, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h d hd r hr hs => h d hd r hr r hs rfl,
      fun h d hd r hr s hs e => h d hd r hr (e.symm ▸ hs)⟩
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨σ, small, ok⟩ := satisfying_order hw h
    obtain ⟨clean, tree⟩ := make_tree small ok
    simp only [emit, hs.mpr hw, (hc _).mpr clean, Bool.and_self, ite_true]
    exact ⟨matrix_wf _, tree⟩
  · simp only [emit]
    split
    · next h =>
        rw [Bool.and_eq_true, hs, hc] at h
        exact fun he => ⟨h.1, (read_tree h.2 he.2).elim fun _ => order_satisfying h.1⟩
    · exact fun he => (he.1.1 rfl).elim

private theorem rawTests : PolyRaw (fun φ : CNF => tests φ) := by
  unfold tests block wire occ lit atom
  raw_list

private theorem rawColumns : PolyRaw (fun ts : List Test => columns ts) := by
  unfold columns anchor exclude symbols lo hi
  raw_list

private theorem rawMatrix : PolyRaw (fun C : List Column => matrix C) := by
  unfold matrix cell names
  raw_list

private theorem rawEmit : PolyRaw emit := by
  have hs : PolyRaw fun i : Source => sourceOK i := by
    unfold sourceOK
    raw_list
  have hc : PolyRaw fun C : List Column => cleanOK C := by
    unfold cleanOK
    raw_list
  have hm := (PolyRaw.snd (α := ℕ)).comp (rawTests.comp rawColumns)
  exact PolyRaw.ite (PolyRaw.boolOp Bool.and hs (hm.comp hc)) (hm.comp rawMatrix)
    (PolyRaw.const (0, []))

private theorem reduction :
    Cslib.CookLevin.PolyManyOneRed MonotoneThreeSat.monotoneThreeSatDec perfectPhylogenyDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := Source) x).elim (0, []) emit),
    (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))) rawEmit (0, [])).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := Source) x with
  | none =>
    simp [MonotoneThreeSat.monotoneThreeSatDec, perfectPhylogenyDec, hx, bitDecode_bitEncode,
      WellFormed]
  | some i =>
    simp only [MonotoneThreeSat.monotoneThreeSatDec, perfectPhylogenyDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (emit_correct i)

/-- **PERFECT PHYLOGENY is NP-complete.** Source: Bodlaender, Fellows and Warnow (1992),
Section 3; Steel (1992). -/
public theorem perfectPhylogeny_npComplete :
    perfectPhylogenyDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L perfectPhylogenyDec :=
  ⟨membership, fun L hL => (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL).trans reduction⟩

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogeny
