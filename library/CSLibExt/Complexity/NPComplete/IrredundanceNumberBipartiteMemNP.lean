/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Order.CompleteLattice.Finset

/-!
# IRREDUNDANCE NUMBER on bipartite graphs belongs to NP

The vertex count `n` is binary. Rather than list a maximal irredundant set, we list its
complement `T` in increasing order. Every omitted vertex lies on an edge, so this takes at most
two entries per edge. A certificate also gives a GRAPH COLORING witness for two colours and the
binary difference `n - K`, which we compare with the number of frames of `T`.

Irredundance passes to subsets, so maximality requires just one failed insertion per entry of
`T`. To check irredundance we scan both orientations of every edge: isolated vertices cannot be
redundant, and all the remaining quantifiers in redundancy range over neighbours.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (Graph GraphColoringInstance)
open MaximumLeafSpanningTree (ascending ascending_iff length_encode_list_le)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

private abbrev Bits := List Bool
private abbrev Certificate := List (ℕ × ℕ) × ℕ × List ℕ

private theorem hereditary {V : Type} {G : SimpleGraph V} ⦃s t : Finset V⦄
    (ht : IsIrredundant G t) (hst : s ⊆ t) : IsIrredundant G s := by
  rintro v hv ⟨⟨w, hw, hne, ha⟩, h⟩
  refine ht v (hst hv) ⟨⟨w, hst hw, hne, ha⟩, fun u hu => ?_⟩
  rcases h u hu with h' | ⟨z, hz, hn, hadj⟩
  · exact .inl (hst h')
  · exact .inr ⟨z, hst hz, hn, hadj⟩

private theorem omitted_adj {V : Type} {G : SimpleGraph V} {s : Finset V}
    (hs : Maximal (IsIrredundant G) s) {x : V} (hx : x ∉ s) : ∃ y, G.Adj x y := by
  classical
  by_contra! hi
  apply (Finset.maximal_iff_forall_insert (hereditary (G := G))).mp hs |>.2 x hx
  rintro v hv ⟨⟨w, hw, hn, ha⟩, h⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hi _ ha
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hi _ ha.symm
  refine hs.1 v hv ⟨⟨w, hw, hn, ha⟩, fun u hu => ?_⟩
  rcases h u hu with h' | ⟨z, hz, hne, hadj⟩
  · exact .inl ((Finset.mem_insert.mp h').resolve_left fun e => hi _ (e ▸ hu.symm))
  · exact .inr ⟨z, (Finset.mem_insert.mp hz).resolve_left fun e => hi _ (e ▸ hadj.symm),
      hne, hadj⟩

/-! ## Scanning edges -/

private theorem not_pass (b : Bool) : (!b) = true ↔ ¬ b = true := by
  rw [Bool.not_eq_true', Bool.not_eq_true]

private def pack (x y : Bits) : Bits := delimit x ++ y

/-- Test `P` with context `c` on both orientations of each edge in `E`. -/
private def arcs (P : Bits → Bits → Bits → Bool) (c E : Bits) : Bool :=
  allF (fun k e => P k (firstFrame e) (afterFrame e) && P k (afterFrame e) (firstFrame e)) c E

/-- The comparison with the semantic predicate need only hold for entries of the decoded list. -/
public theorem allF_iff {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {c X : List Bool} {xs : List α} (hX : bitDecode X = some xs) (Q : α → Prop)
    (h : ∀ b a, a ∈ xs → bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c X = true ↔ ∀ a ∈ xs, Q a := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hX
  simp only [allF, hb, List.all_eq_true]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hm hX
  induction hf with
  | nil => simp
  | @cons b a bs xs hba hr ih =>
    simp only [List.forall_mem_cons]
    exact and_congr (h b a (by simp) hba)
      (ih fun b a ha => h b a (List.mem_cons_of_mem _ ha))

section GraphChecks

variable {i : GraphColoringInstance} {E : Bits}

private theorem arcs_iff {P : Bits → Bits → Bits → Bool} {c : Bits}
    (hw : GraphColoring.WellFormed i) (hE : bitDecode E = some i.2.1)
    (Q : Fin i.1 → Fin i.1 → Prop)
    (h : ∀ a b (v w : Fin i.1), decodeNat a = v.val → decodeNat b = w.val →
      (P c a b = true ↔ Q v w)) :
    arcs P c E = true ↔ ∀ v w, (Graph i).Adj v w → Q v w := by
  let R (e : ℕ × ℕ) := ∀ v w : Fin i.1, e = (v.val, w.val) → Q v w ∧ Q w v
  unfold arcs
  rw [allF_iff hE R]
  · constructor
    · intro hr v w ha
      rcases ha.2 with h' | h'
      · exact (hr _ h' v w rfl).1
      · exact (hr _ h' w v rfl).2
    · rintro h' _ he v w rfl
      have ha : (Graph i).Adj v w :=
        ⟨fun e => (hw.2 _ he).2.2.1 (congrArg Fin.val e), Or.inl he⟩
      exact ⟨h' _ _ ha, h' _ _ ha.symm⟩
  · intro e p hp he
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    let v : Fin i.1 := ⟨p.1, (hw.2 _ hp).1⟩
    let w : Fin i.1 := ⟨p.2, (hw.2 _ hp).2.1⟩
    rw [Bool.and_eq_true, h _ _ v w (Option.some.inj ha) (Option.some.inj hb),
      h _ _ w v (Option.some.inj hb) (Option.some.inj ha)]
    exact ⟨fun h' a b heq => by
      have hv : v = a := Fin.ext (congrArg Prod.fst heq)
      have hw' : w = b := Fin.ext (congrArg Prod.snd heq)
      exact hv ▸ hw' ▸ h', fun h' => h' v w rfl⟩

/-- `d` packs a possible extra vertex and the list of omitted vertices. -/
private def selected (d v : Bits) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame d)) ||
    !anyF (fun a b => decide (decodeNat a = decodeNat b)) v (afterFrame d)

/-- Does `u` have a selected neighbour other than `v`? -/
private def other (E d v u : Bits) : Bool :=
  !arcs (fun c a b => !(decide (decodeNat a = decodeNat (firstFrame c)) &&
    !decide (decodeNat b = decodeNat (firstFrame (afterFrame c))) &&
    selected (afterFrame (afterFrame c)) b)) (pack u (pack v d)) E

/-- In context `(v, E, d)`, arcs from `v` end in the set or next to a member other than `v`. -/
private def covered (c a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat (firstFrame c)) || selected (afterFrame (afterFrame c)) b ||
    other (firstFrame (afterFrame c)) (afterFrame (afterFrame c)) (firstFrame c) b

private def redundant (E d v : Bits) : Bool :=
  other E d v v && arcs covered (pack v (pack E d)) E

private def irred (E d : Bits) : Bool :=
  arcs (fun c a _ => !(selected (afterFrame c) a && redundant (firstFrame c) (afterFrame c) a))
    (pack E d) E

variable {d : Bits} {S : Finset (Fin i.1)}

private theorem other_iff (hw : GraphColoring.WellFormed i) (hE : bitDecode E = some i.2.1)
    (hd : ∀ a (v : Fin i.1), decodeNat a = v.val → (selected d a = true ↔ v ∈ S))
    {v u : Fin i.1} {V U : Bits} (hv : decodeNat V = v.val) (hu : decodeNat U = u.val) :
    other E d V U = true ↔ ∃ w ∈ S, w ≠ v ∧ (Graph i).Adj u w := by
  unfold other
  rw [not_pass, arcs_iff hw hE (fun a b => ¬(a = u ∧ b ≠ v ∧ b ∈ S))]
  · push Not
    exact ⟨by rintro ⟨_, w, ha, rfl, hn, hs⟩; exact ⟨w, hs, hn, ha⟩,
      by rintro ⟨w, hs, hn, ha⟩; exact ⟨u, w, ha, rfl, hn, hs⟩⟩
  · intro a b x y hx hy
    simp only [pack, firstFrame_delimit, afterFrame_delimit, not_pass, Bool.and_eq_true,
      decide_eq_true_eq, hx, hy, hv, hu, hd b y hy, Fin.val_inj, and_assoc, ne_eq]

private theorem redundant_iff (hw : GraphColoring.WellFormed i) (hE : bitDecode E = some i.2.1)
    (hd : ∀ a (v : Fin i.1), decodeNat a = v.val → (selected d a = true ↔ v ∈ S))
    {v : Fin i.1} {V : Bits} (hv : decodeNat V = v.val) :
    redundant E d V = true ↔ IsRedundant (Graph i) S v := by
  unfold redundant IsRedundant
  rw [Bool.and_eq_true, other_iff hw hE hd hv hv, arcs_iff hw hE (fun a b =>
    a = v → b ∈ S ∨ ∃ w ∈ S, w ≠ v ∧ (Graph i).Adj b w)]
  · exact and_congr_right fun _ =>
      ⟨fun h u hu => h v u hu rfl, by rintro h _ b ha rfl; exact h b ha⟩
  · intro a b x y hx hy
    simp only [covered, pack, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      not_pass, decide_eq_true_eq, hx, hv, Fin.val_inj, hd b y hy,
      other_iff hw hE hd hv hy, or_assoc, imp_iff_not_or]

private theorem irred_iff (hw : GraphColoring.WellFormed i) (hE : bitDecode E = some i.2.1)
    (hd : ∀ a (v : Fin i.1), decodeNat a = v.val → (selected d a = true ↔ v ∈ S)) :
    irred E d = true ↔ IsIrredundant (Graph i) S := by
  unfold irred
  rw [arcs_iff hw hE (fun v _ => ¬(v ∈ S ∧ IsRedundant (Graph i) S v))]
  · constructor
    · intro h v hv hr
      obtain ⟨w, -, -, ha⟩ := hr.1
      exact h v w ha ⟨hv, hr⟩
    · exact fun h v _ _ ⟨hv, hr⟩ => h v hv hr
  · intro a b v w hv _
    simp only [pack, firstFrame_delimit, afterFrame_delimit, not_pass, Bool.and_eq_true,
      hd a v hv, redundant_iff hw hE hd hv]

end GraphChecks

/-! ## The certificate and its meaning -/

/-- Compare successive omissions, with the vertex count as a strict upper sentinel. -/
private def ordered (N T : Bits) : Bool :=
  T.isEmpty || all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] T
    (afterFrame T ++ delimit N)

private theorem ordered_iff {T : Bits} {t : List ℕ} (hT : bitDecode T = some t) (N : Bits) :
    ordered N T = true ↔ t.Pairwise (· < ·) ∧ ∀ a ∈ t, a < decodeNat N := by
  rw [decode_list_nat] at hT
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hT
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => simp [ordered]
  | cons b bs =>
    have hs : afterFrame (((b :: bs).map delimit).flatten) ++ delimit N =
        ((bs ++ [N]).map delimit).flatten := by simp [afterFrame_delimit]
    have hn : ((b :: bs).map delimit).flatten ≠ [] := by
      simp [show delimit b ≠ [] from List.ne_nil_of_length_pos (by rw [length_delimit]; omega)]
    rw [ordered, Bool.or_eq_true, List.isEmpty_iff, or_iff_right hn, hs, all2_frames]
    change ascending decodeNat (b :: bs) N = true ↔ _
    simp only [ascending_iff, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and,
      List.forall_mem_map]

/-- Use `N` as an out-of-range extra vertex for the first check, then insert each omission. -/
private def maximalCheck (E N T : Bits) : Bool :=
  irred E (pack N T) && allF (fun c x => !irred (firstFrame c) (pack x (afterFrame c)))
    (pack E T) T

private theorem maximalCheck_iff {i : GraphColoringInstance} {N E T : Bits} {t : List ℕ}
    (hw : GraphColoring.WellFormed i) (hE : bitDecode E = some i.2.1) (hN : decodeNat N = i.1)
    (hT : bitDecode T = some t) (ht : ∀ a ∈ t, a < i.1) {S : Finset (Fin i.1)}
    (hS : ∀ v : Fin i.1, v ∈ S ↔ v.val ∉ t) :
    maximalCheck E N T = true ↔ Maximal (IsIrredundant (Graph i)) S := by
  have sel (x a : Bits) (v : Fin i.1) (ha : decodeNat a = v.val) :
      selected (pack x T) a = true ↔ v.val = decodeNat x ∨ v ∈ S := by
    simp only [selected, pack, firstFrame_delimit, afterFrame_delimit]
    rw [anyF_decode (Q := fun z => decide (decodeNat a = z)) hT
      (fun b z hb => by rw [Option.some.inj hb])]
    simp only [Bool.or_eq_true, not_pass, List.any_eq_true, decide_eq_true_eq, ha, hS]
    simp
  have hbase : irred E (pack N T) = true ↔ IsIrredundant (Graph i) S := by
    apply irred_iff hw hE
    intro a v ha
    rw [sel N a v ha, hN, or_iff_right (ne_of_lt v.isLt)]
  let Q (z : ℕ) := ∀ v : Fin i.1, z = v.val → ¬ IsIrredundant (Graph i) (insert v S)
  rw [maximalCheck, Bool.and_eq_true, hbase, allF_iff hT Q,
    Finset.maximal_iff_forall_insert (hereditary (G := Graph i))]
  · refine and_congr_right fun _ => ⟨fun h v hv => h v.val (by simpa [hS] using hv) v rfl, ?_⟩
    rintro h _ ha v rfl
    exact h v (by simp [hS, ha])
  · intro b a ha hb
    let u : Fin i.1 := ⟨a, ht a ha⟩
    have hi : irred E (pack b T) = true ↔ IsIrredundant (Graph i) (insert u S) := by
      apply irred_iff hw hE
      intro c v hc
      rw [sel b c v hc, Option.some.inj hb, Finset.mem_insert, ← Fin.val_inj]
    simp only [pack, firstFrame_delimit, afterFrame_delimit, not_pass]
    rw [show irred E (delimit b ++ T) = true ↔ _ from hi]
    exact ⟨fun h v hv => (show u = v from Fin.ext hv) ▸ h, fun h => h u rfl⟩

/-- Check a two-colouring, the bound via `K + D = N` and `D ≤ |T|`, and maximal irredundance. -/
private def check (N E K C D T : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (pack N (pack E (bitEncode (2 : ℕ)))) C &&
    decide (0 < decodeNat K) && decide (decodeNat K + decodeNat D = decodeNat N) &&
    (frameLt D T || frameCountEq D T) && ordered N T && maximalCheck E N T

private def raw (x w : Bits) : Bool :=
  check (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

/-- Reject undecodable inputs and certificates before checking their raw fields. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GraphColoringInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem verify_iff {x w : Bits} {i : GraphColoringInstance} {cs : List (ℕ × ℕ)}
    {d : ℕ} {t : List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some (cs, d, t)) :
    verify (x, w) = true ↔ GraphColoring.Verification.ok i.1 2 i.2.1 cs = true ∧
      0 < i.2.2 ∧ i.2.2 + d = i.1 ∧ d ≤ t.length ∧ t.Pairwise (· < ·) ∧
      (∀ a ∈ t, a < i.1) ∧ maximalCheck (firstFrame (afterFrame x)) (firstFrame x)
        (afterFrame (afterFrame w)) = true := by
  obtain ⟨hn, hex⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hex
  obtain ⟨hc, hwt⟩ := decode_pair_fields hw
  obtain ⟨hd, ht⟩ := decode_pair_fields hwt
  have hgc : bitDecode (α := GraphColoringInstance)
      (pack (firstFrame x) (pack (firstFrame (afterFrame x)) (bitEncode (2 : ℕ)))) =
      some (i.1, i.2.1, 2) := by
    simp only [pack, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hn, he, bitDecode_bitEncode, Option.bind_some, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, check,
    GraphColoring.Verification.gcCheck, hgc, hc, Bool.and_eq_true, Bool.or_eq_true,
    frameLt_decode ht, frameCountEq_decode ht, ordered_iff ht, Option.some.inj hn,
    Option.some.inj hk, Option.some.inj hd, decide_eq_true_eq, and_assoc]
  rw [show d < t.length ∨ t.length = d ↔ d ≤ t.length by omega]

/-! ## Polynomial time on arbitrary raw inputs -/

private theorem polyArcs {P : Bits → Bits → Bits → Bool} {c E : Bits → Bits}
    (hc : IsPolyTime c) (hE : IsPolyTime E)
    (hp : ∀ {k a b : Bits → Bits}, IsPolyTime k → IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => P (k s) (a s) (b s)) : IsPolyTime fun s => arcs P (c s) (E s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact polyAllF (combine Bool.and (hp f (a.comp f) (a.comp a)) (hp f (a.comp a) (a.comp f))) hc hE

private theorem polySelected {d v : Bits → Bits} (hd : IsPolyTime d) (hv : IsPolyTime v) :
    IsPolyTime fun s => selected (d s) (v s) :=
  combine Bool.or (polyNatEq hv (hd.comp polyFirstFrame))
    (polyNotB (polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
      (polyNatEq polyFirstFrame polyAfterFrame) hv (hd.comp polyAfterFrame)))

private theorem polyOther {E d v u : Bits → Bits} (hE : IsPolyTime E) (hd : IsPolyTime d)
    (hv : IsPolyTime v) (hu : IsPolyTime u) :
    IsPolyTime fun s => other (E s) (d s) (v s) (u s) := by
  unfold other
  refine polyNotB (polyArcs (polyPack hu (polyPack hv hd)) hE ?_)
  intro k a b hk ha hb
  have hd' := hk.comp polyAfterFrame
  exact polyNotB (combine Bool.and (combine Bool.and (polyNatEq ha (hk.comp polyFirstFrame))
    (polyNotB (polyNatEq hb (hd'.comp polyFirstFrame))))
    (polySelected (hd'.comp polyAfterFrame) hb))

private theorem polyRedundant {E d v : Bits → Bits} (hE : IsPolyTime E) (hd : IsPolyTime d)
    (hv : IsPolyTime v) : IsPolyTime fun s => redundant (E s) (d s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  refine combine Bool.and (polyOther hE hd hv hv) (polyArcs (P := covered)
    (polyPack hv (polyPack hE hd)) hE ?_)
  intro k x y hk hx hy
  have h := hk.comp a
  exact combine Bool.or (combine Bool.or (polyNotB (polyNatEq hx (hk.comp f)))
    (polySelected (h.comp a) hy)) (polyOther (h.comp f) (h.comp a) (hk.comp f) hy)

private theorem polyIrred {E d : Bits → Bits} (hE : IsPolyTime E) (hd : IsPolyTime d) :
    IsPolyTime fun s => irred (E s) (d s) := by
  unfold irred
  refine polyArcs (polyPack hE hd) hE ?_
  intro k x y hk hx _
  have ht := hk.comp polyAfterFrame
  exact polyNotB (combine Bool.and (polySelected ht hx)
    (polyRedundant (hk.comp polyFirstFrame) ht hx))

private theorem polyCheck {N E K C D T : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hc : IsPolyTime C) (hd : IsPolyTime D) (ht : IsPolyTime T) :
    IsPolyTime fun s => check (N s) (E s) (K s) (C s) (D s) (T s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have gc := (StreamScan.polyPair (polyPack hn (polyPack he (const (bitEncode (2 : ℕ))))) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have ho : IsPolyTime fun s => ordered (N s) (T s) :=
    combine Bool.or (ht.comp polyIsEmpty)
      (polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
        (polyNatLt (a.comp f) (a.comp a)) (const []) ht
        (StreamScan.polyAppend (ht.comp a) (hn.comp StreamScan.polyDelimit)))
  have hm : IsPolyTime fun s => maximalCheck (E s) (N s) (T s) :=
    combine Bool.and (polyIrred he (polyPack hn ht))
      (polyAllF (P := fun c x => !irred (firstFrame c) (pack x (afterFrame c)))
        (polyNotB (polyIrred (f.comp f) (polyPack a (f.comp a)))) (polyPack he ht) ht)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and gc (polyNatLt (const []) hk)) (polyNatAdd hk hd hn))
    (combine Bool.or (polyFrameLt hd ht) (polyFrameCountEq hd ht))) ho) hm

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp hbits
  have w := a.comp hbits
  have hraw : IsPolyTime fun s => raw (StreamScan.unframeBits (firstFrame s))
      (StreamScan.unframeBits (afterFrame s)) :=
    polyCheck (x.comp f) ((x.comp a).comp f) ((x.comp a).comp a)
      (w.comp f) ((w.comp a).comp f) ((w.comp a).comp a)
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod pairs
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ x) (hw _ w)) hraw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ## Soundness and the size of a complete certificate -/

private theorem sound {x w : Bits} {i : GraphColoringInstance} (hx : bitDecode x = some i)
    (hv : verify (x, w) = true) : WellFormed i ∧ IrredundanceNumberBipartiteFeasible i := by
  cases hw : bitDecode (α := Certificate) w with
  | none => simp [verify, hw] at hv
  | some cert =>
    obtain ⟨cs, d, t⟩ := cert
    obtain ⟨hg, hk, hd, hl, hp, ht, hm⟩ := (verify_iff hx hw).mp hv
    obtain ⟨hwell, hb⟩ := GraphColoring.Verification.sound hg
    let S := Finset.univ.filter fun v : Fin i.1 => v.val ∉ t
    have hs (v : Fin i.1) : v ∈ S ↔ v.val ∉ t := by simp [S]
    obtain ⟨hn, he⟩ := decode_pair_fields hx
    have hT := (decode_pair_fields (decode_pair_fields hw).2).2
    refine ⟨⟨hwell, hb, hk, by omega⟩, S, ?_, ?_⟩
    · exact (maximalCheck_iff (i := i) hwell (decode_pair_fields he).1
        (Option.some.inj hn) hT ht hs).mp hm
    · have him : t.toFinset ⊆ Sᶜ.image Fin.val := by
        intro a ha
        have hat := List.mem_toFinset.mp ha
        exact Finset.mem_image.mpr ⟨⟨a, ht a hat⟩, by simp [hs, hat], rfl⟩
      have hcard := Finset.card_le_card him
      rw [List.toFinset_card_of_nodup (hp.imp ne_of_lt),
        Finset.card_image_of_injective _ Fin.val_injective] at hcard
      have heq := S.card_add_card_compl
      rw [Fintype.card_fin] at heq
      omega

private theorem omitted_bound {i : GraphColoringInstance} {S : Finset (Fin i.1)}
    (hs : Maximal (IsIrredundant (Graph i)) S) :
    (Sᶜ.image Fin.val).card ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hsub : Sᶜ.image Fin.val ⊆ ends.toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw⟩ := omitted_adj hs (Finset.mem_compl.mp hv)
    rw [List.mem_toFinset, List.mem_append]
    rcases hw.2 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  exact (Finset.card_le_card hsub).trans (ends.toFinset_card_le.trans (by simp [ends, two_mul]))

private theorem short {x : Bits} {i : GraphColoringInstance} (hx : bitDecode x = some i)
    {cs : List (ℕ × ℕ)} (hlen : cs.length = i.2.1.length)
    (hb : ∀ c ∈ cs, c.1 < 2 * i.2.1.length ∧ c.2 < 2 * i.2.1.length)
    {t : List ℕ} (ht : ∀ a ∈ t, a < i.1) (hl : t.length ≤ 2 * i.2.1.length) :
    (bitEncode (cs, i.1 - i.2.2, t)).length ≤ 40 * (x.length + 1) ^ 2 := by
  have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := size_decodeNat_le p
    rw [Option.some.inj hp] at h
    rw [List.length_append, length_delimit]
    omega
  have hcs := GraphColoring.Verification.witness_length_le _ _ hb
  rw [hlen] at hcs
  have ht' := length_encode_list_le t (B := x.length) fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (ht a ha).le).trans hn
  have hd := (Nat.size_le_size (Nat.sub_le i.1 i.2.2)).trans hn
  change (delimit (bitEncode cs) ++ (delimit (bitEncode (i.1 - i.2.2)) ++ bitEncode t)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hc := hcs.trans (Nat.mul_le_mul hE (show 6 * (2 * i.2.1.length) + 3 ≤
    6 * (2 * x.length) + 3 by omega))
  have ht'' := ht'.trans (Nat.mul_le_mul_right _ (show t.length ≤ 2 * x.length by omega))
  nlinarith

private theorem complete {x : Bits} {i : GraphColoringInstance} (hx : bitDecode x = some i)
    (hi : WellFormed i) (hf : IrredundanceNumberBipartiteFeasible i) :
    ∃ w : Bits, w.length ≤ 40 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨S, hs, hc⟩ := hf
  obtain ⟨hw, hb, hk, hkn⟩ := hi
  obtain ⟨cs, hg, hlen, hbnd⟩ := GraphColoring.Verification.complete
    (n := i.1) (K := 2) (es := i.2.1) hw hb
  let t := (Sᶜ.image Fin.val).sort
  have ht (a : ℕ) (ha : a ∈ t) : a < i.1 := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
    exact v.isLt
  have hS (v : Fin i.1) : v ∈ S ↔ v.val ∉ t := by
    simp only [t, Finset.mem_sort, Finset.mem_image, Fin.val_inj, exists_eq_right,
      Finset.mem_compl, not_not]
  have hl : t.length ≤ 2 * i.2.1.length := by
    rw [show t.length = (Sᶜ.image Fin.val).card from Finset.length_sort _]
    exact omitted_bound hs
  let cert : Certificate := (cs, i.1 - i.2.2, t)
  have hwit := bitDecode_bitEncode cert
  refine ⟨bitEncode cert, short hx hlen hbnd ht hl, (verify_iff hx hwit).mpr
    ⟨hg, hk, by omega, ?_, (Finset.sortedLT_sort _).pairwise, ht, ?_⟩⟩
  · have he := S.card_add_card_compl
    rw [Fintype.card_fin] at he
    simp only [t, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
    omega
  · obtain ⟨hn, he⟩ := decode_pair_fields hx
    have hT := (decode_pair_fields (decode_pair_fields hwit).2).2
    exact (maximalCheck_iff hw (decode_pair_fields he).1 (Option.some.inj hn) hT ht hS).mpr hs

/-- **IRREDUNDANCE NUMBER on bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem irredundanceNumberBipartite_mem_NP :
    irredundanceNumberBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [irredundanceNumberBipartiteDec, hx, verify]
  | some i =>
    simp only [irredundanceNumberBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      simpa using complete hx hi hf
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite
