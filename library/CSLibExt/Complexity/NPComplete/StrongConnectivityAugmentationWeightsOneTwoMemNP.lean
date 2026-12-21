/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Logic.Relation.BoundedReachability

/-!
# Strong connectivity augmentation with weights 1 or 2 and no arcs is in NP

The certificate lists the added arcs, each annotated with the cost of the suffix starting
there. The verifier checks consecutive costs by binary addition. A second list labels each
vertex with two ranks. Except at vertex zero, an incoming arc must come from a smaller first
rank and an outgoing arc must go to a smaller second rank. Thus zero reaches every vertex
both in the augmented digraph and in its reverse. The empty graph needs no labels.

For completeness, remove duplicate arcs and use the first rounds in which vertices are
reached, compressing the ranks to at most the vertex count. The matrix supplies a bound on
that count even though the input represents it in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open StrongConnectivityAugmentation (StrongConnectivityAugmentationInstance
  StrongConnectivityAugmentationFeasible arcDigraph weight)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Relation (ReflTransGen)

/-! ### The decoded verifier -/

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Certificate := List Entry × List Entry

-- An arc entry consists of its suffix cost and its two endpoints.
private def cost (A : List Entry) : ℕ := (A.headD (0, 0, 0)).1

private def charges (M : List (List ℕ)) : List Entry → Bool
  | [] => true
  | a :: A => decide (a.2.1 < M.length) && decide (a.2.2 < (M.getD a.2.1 []).length) &&
      decide (weight M a.2.1 a.2.2 + cost A = a.1) && charges M A

private def arc (A : List Entry) (u v : ℕ) : Bool :=
  A.any fun a => decide (a.2.1 = u) && decide (a.2.2 = v)

-- A label consists of a vertex and its two ranks. Every positive index has a predecessor.
private def labelOk (n : ℕ) (A L : List Entry) (e : Entry) : Bool :=
  decide (e.1 < n) && (decide (e.1 = 0) ||
    ((L.any fun p => decide (p.1 + 1 = e.1)) &&
     (L.any fun p => decide (p.2.1 < e.2.1) && arc A p.1 e.1) &&
     (L.any fun p => decide (p.2.2 < e.2.2) && arc A e.1 p.1)))

private def labels (n : ℕ) (A L : List Entry) : Bool :=
  (decide (n = 0) || L.any fun e => decide (e.1 + 1 = n)) && L.all (labelOk n A L)

private def rows (n : ℕ) (M : List (List ℕ)) : Bool :=
  decide (M.length = n) && M.all fun r =>
    decide (r.length = n) && r.all fun b => decide (b = 1) || decide (b = 2)

private def check (i : StrongConnectivityAugmentationInstance) (c : Certificate) : Bool :=
  decide (i.2.1.length = 0) && decide (0 < i.2.2.2) && rows i.1 i.2.2.1 &&
    charges i.2.2.1 c.1 && !decide (i.2.2.2 < cost c.1) && labels i.1 c.1 c.2

private theorem rows_iff {n B : ℕ} {E : List (ℕ × ℕ)} {M : List (List ℕ)} :
    (E.length = 0 ∧ 0 < B) ∧ rows n M = true ↔ WellFormed (n, E, M, B) := by
  simp only [rows, List.length_eq_zero_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, WellFormed, StrongConnectivityAugmentation.WellFormed]
  constructor
  · rintro ⟨⟨rfl, hB⟩, hm, hr⟩
    have h u (hu : u < n) v (hv : v < n) : weight M u v = 1 ∨ weight M u v = 2 := by
      have hi : u < M.length := by omega
      obtain ⟨hlen, hall⟩ := hr _ (List.getElem_mem hi)
      have hj : v < M[u].length := by omega
      rw [weight, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact hall _ (List.getElem_mem hj)
    exact ⟨⟨by simp, hm, fun r hr' => (hr r hr').1, fun u hu v hv => by
      have := h u hu v hv; omega, hB⟩, rfl, h⟩
  · rintro ⟨⟨-, hm, hr, -, hB⟩, hE, h⟩
    refine ⟨⟨hE, hB⟩, hm, fun r hmem => ⟨hr r hmem, ?_⟩⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hmem
    intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hb
    have hlen := hr _ (List.getElem_mem hu)
    simpa only [weight, List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] using
      h u (by omega) v (by omega)

private theorem charges_sound {M : List (List ℕ)} {n : ℕ} (hm : M.length = n)
    (hr : ∀ r ∈ M, r.length = n) {A : List Entry} (ha : charges M A = true) :
    (∀ e ∈ A.map Prod.snd, e.1 < n ∧ e.2 < n) ∧
    ((A.map Prod.snd).map fun e => weight M e.1 e.2).sum = cost A := by
  induction A with
  | nil => simp [cost]
  | cons a A ih =>
    simp only [charges, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨hu, hv⟩, he⟩, ht⟩ := ha
    obtain ⟨hb, hs⟩ := ih ht
    rw [List.getD_eq_getElem _ _ hu, hr _ (List.getElem_mem hu)] at hv
    refine ⟨?_, ?_⟩
    · simpa only [List.map_cons, List.forall_mem_cons] using And.intro (And.intro
        (show a.2.1 < n by omega) hv) hb
    · simp only [List.map_cons, List.sum_cons, hs, he]; rfl

private theorem arc_iff {A : List Entry} {u v : ℕ} :
    arc A u v = true ↔ (u, v) ∈ A.map Prod.snd := by
  simp [arc, List.mem_map, Prod.ext_iff]

private theorem labels_sound {n : ℕ} {A L : List Entry} (h : labels n A L = true) :
    ∀ u v : Fin n, ReflTransGen (arcDigraph n (A.map Prod.snd)).Adj u v := by
  simp only [labels, labelOk, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq, arc_iff] at h
  obtain ⟨hlast, hall⟩ := h
  intro u v
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
  have cover (k : ℕ) (hk : k = n ∨ ∃ e ∈ L, e.1 = k) (j : ℕ) (hj : j < k) :
      ∃ e ∈ L, e.1 = j := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hprev : ∃ e ∈ L, e.1 = k := by
        rcases hk with hkn | ⟨e, he, hval⟩
        · rcases hlast with h0 | ⟨p, hp, hpn⟩
          · omega
          · exact ⟨p, hp, by omega⟩
        · rcases (hall e he).2 with h0 | ⟨⟨⟨p, hp, hpv⟩, -⟩, -⟩
          · omega
          · exact ⟨p, hp, by omega⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact hprev
      · exact ih (Or.inr hprev) hlt
  let G := arcDigraph n (A.map Prod.snd)
  have fromRoot (e : Entry) (he : e ∈ L) (i : Fin n) (hi : e.1 = i.val) :
      ReflTransGen G.Adj z i := by
    induction e using (measure fun e : Entry => e.2.1).wf.induction generalizing i with
    | h e ih =>
      rcases (hall e he).2 with h0 | ⟨⟨-, p, hp, hlt, ha⟩, -⟩
      · rw [show i = z from Fin.ext (hi.symm.trans h0)]
      · exact (ih p hlt hp ⟨p.1, (hall p hp).1⟩ rfl).tail (by
          change (p.1, i.val) ∈ A.map Prod.snd; rwa [← hi])
  have toRoot (e : Entry) (he : e ∈ L) (i : Fin n) (hi : e.1 = i.val) :
      ReflTransGen G.Adj i z := by
    induction e using (measure fun e : Entry => e.2.2).wf.induction generalizing i with
    | h e ih =>
      rcases (hall e he).2 with h0 | ⟨-, p, hp, hlt, ha⟩
      · rw [show i = z from Fin.ext (hi.symm.trans h0)]
      · exact (ih p hlt hp ⟨p.1, (hall p hp).1⟩ rfl).head (by
          change (i.val, p.1) ∈ A.map Prod.snd; rwa [← hi])
  obtain ⟨a, ha, ea⟩ := cover n (.inl rfl) _ u.isLt
  obtain ⟨b, hb, eb⟩ := cover n (.inl rfl) _ v.isLt
  exact (toRoot a ha u ea).trans (fromRoot b hb v eb)

private theorem check_sound {i : StrongConnectivityAugmentationInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ StrongConnectivityAugmentationFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨hw, ha⟩, hb⟩, hl⟩ := h
  have hi : WellFormed i := rows_iff.mp hw
  obtain ⟨he, hs⟩ := charges_sound hi.1.2.1 hi.1.2.2.1 ha
  refine ⟨hi, c.1.map Prod.snd, he, hs.le.trans hb, ?_⟩
  rw [hi.2.1, List.nil_append]
  exact labels_sound hl

/-! ### Short witnesses -/

-- Ranking by the number of strictly earlier arrivals bounds ranks without needing a
-- quantitative bound on the number of rounds in the reachability algorithm.
private theorem ranks {n : ℕ} {r : Fin n → Fin n → Prop} (z : Fin n)
    (h : ∀ v, ReflTransGen r z v) : ∃ d : Fin n → ℕ, (∀ v, d v ≤ n) ∧
    ∀ v, v ≠ z → ∃ u, d u < d v ∧ r u v := by
  classical
  have hex (v) := Relation.exists_mem_reachWithinFin_iff.mpr (h v)
  let t (v) := Nat.find (hex v)
  let S (v) := Finset.univ.filter fun u => t u < t v
  refine ⟨fun v => (S v).card, fun v => by simpa using Finset.card_le_univ (S v), ?_⟩
  intro v hv
  have ht : v ∈ Relation.reachWithinFin r z (t v) := Nat.find_spec (hex v)
  cases he : t v with
  | zero => rw [he] at ht; simp [hv] at ht
  | succ k =>
    rw [he, Relation.mem_reachWithinFin_succ] at ht
    rcases ht with hm | ⟨u, hu, huv⟩
    · have : t v ≤ k := Nat.find_min' (hex v) hm
      omega
    have hlt : t u < t v := he.symm ▸ Nat.lt_succ_of_le (Nat.find_min' (hex u) hu)
    refine ⟨u, Finset.card_lt_card ⟨?_, ?_⟩, huv⟩
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp ha).2 hlt⟩
    · intro hs
      have : u ∈ S v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hs this)).2

private def small (b : ℕ) (e : Entry) : Prop := e.1 ≤ b ∧ e.2.1 ≤ b ∧ e.2.2 ≤ b

private theorem labels_complete {n : ℕ} {A : List Entry}
    (h : ∀ u v : Fin n, ReflTransGen (arcDigraph n (A.map Prod.snd)).Adj u v) :
    ∃ L, labels n A L = true ∧ L.length = n ∧ ∀ e ∈ L, small n e := by
  by_cases hn : n = 0
  · exact ⟨[], by simp [labels, hn], by simp [hn], by simp⟩
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨d, hd, hpred⟩ := ranks z (h z)
  obtain ⟨f, hf, hsucc⟩ := ranks z fun v => Relation.reflTransGen_swap.mpr (h v z)
  let l (v : Fin n) : Entry := (v.val, d v, f v)
  have mem (v) : l v ∈ List.ofFn l := List.mem_ofFn.mpr ⟨v, rfl⟩
  refine ⟨List.ofFn l, ?_, List.length_ofFn, ?_⟩
  · simp only [labels, labelOk, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      List.all_eq_true, decide_eq_true_eq, arc_iff]
    refine ⟨Or.inr ⟨_, mem ⟨n - 1, by omega⟩, by simp [l]; omega⟩, fun e he => ?_⟩
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he
    refine ⟨v.isLt, ?_⟩
    by_cases hv : v = z
    · exact Or.inl (congrArg Fin.val hv)
    have hpos : v.val ≠ 0 := fun he => hv (Fin.ext he)
    obtain ⟨a, ha, hav⟩ := hpred v hv
    obtain ⟨b, hb, hvb⟩ := hsucc v hv
    exact Or.inr ⟨⟨⟨_, mem ⟨v.val - 1, by omega⟩, by simp [l]; omega⟩,
      _, mem a, ha, hav⟩, _, mem b, hb, hvb⟩
  · intro e he
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨v.isLt.le, hd v, hf v⟩

private def annotate (M : List (List ℕ)) : List (ℕ × ℕ) → List Entry
  | [] => []
  | a :: E => let A := annotate M E; (weight M a.1 a.2 + cost A, a) :: A

private theorem annotate_spec {i : StrongConnectivityAugmentationInstance} (hw : WellFormed i)
    {E : List (ℕ × ℕ)} (he : ∀ a ∈ E, a.1 < i.1 ∧ a.2 < i.1) :
    let A := annotate i.2.2.1 E
    A.map Prod.snd = E ∧ charges i.2.2.1 A = true ∧ cost A ≤ 2 * E.length ∧
      ∀ a ∈ A, a.1 ≤ 2 * E.length := by
  induction E with
  | nil => simp [annotate, charges, cost]
  | cons a E ih =>
    obtain ⟨hu, hv⟩ := he a (by simp)
    obtain ⟨hmap, hcheck, hcost, hle⟩ := ih (fun b hb => he b (by simp [hb]))
    have hwt := hw.2.2 a.1 hu a.2 hv
    have hm := hw.1.2.1
    have hu' : a.1 < i.2.2.1.length := by omega
    have hr : (i.2.2.1.getD a.1 []).length = i.1 := by
      rw [List.getD_eq_getElem _ _ hu', hw.1.2.2.1 _ (List.getElem_mem hu')]
    simp only [annotate, List.map_cons, hmap, charges, hu', hr, hv, decide_true, Bool.true_and,
      hcheck, List.length_cons, List.forall_mem_cons]
    change _ ∧ _ ∧ weight _ _ _ + cost _ ≤ _ ∧ _
    exact ⟨trivial, trivial, by omega, by omega, fun b hb => by have := hle b hb; omega⟩

private theorem check_complete {i : StrongConnectivityAugmentationInstance} (hw : WellFormed i)
    (hf : StrongConnectivityAugmentationFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1.length ≤ i.1 * i.1 ∧ c.2.length = i.1 ∧
      (∀ a ∈ c.1, small (2 * (i.1 * i.1) + i.1) a) ∧ ∀ e ∈ c.2, small i.1 e := by
  obtain ⟨E, he, hsum, hreach⟩ := hf
  rw [hw.2.1, List.nil_append] at hreach
  have hd : ∀ a ∈ E.dedup, a.1 < i.1 ∧ a.2 < i.1 := fun a ha => he a (List.mem_dedup.mp ha)
  have hlen : E.dedup.length ≤ i.1 * i.1 := by
    have hsub : E.dedup.toFinset ⊆ Finset.range i.1 ×ˢ Finset.range i.1 := by
      intro a ha
      simpa using hd a (List.mem_toFinset.mp ha)
    simpa only [List.toFinset_card_of_nodup (List.nodup_dedup _), Finset.card_product,
      Finset.card_range] using Finset.card_le_card hsub
  let A := annotate i.2.2.1 E.dedup
  obtain ⟨hmap, ha, -, hcost⟩ := annotate_spec hw hd
  have hconn : ∀ u v : Fin i.1, ReflTransGen (arcDigraph i.1 (A.map Prod.snd)).Adj u v := by
    rw [show A.map Prod.snd = E.dedup from hmap]
    exact fun u v => ReflTransGen.mono (r := (arcDigraph i.1 E).Adj)
      (fun _ _ h => List.mem_dedup.mpr h) u v (hreach u v)
  obtain ⟨L, hl, hlL, hsL⟩ := labels_complete hconn
  have hbudget : cost A ≤ i.2.2.2 := by
    rw [← (charges_sound hw.1.2.1 hw.1.2.2.1 ha).2, hmap]
    exact (((List.dedup_sublist E).map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans hsum
  refine ⟨(A, L), ?_, ?_, hlL, ?_, hsL⟩
  · have hrows := rows_iff.mpr hw
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    exact ⟨⟨⟨hrows, ha⟩, hbudget⟩, hl⟩
  · change A.length ≤ _
    rw [← List.length_map (f := Prod.snd), show A.map Prod.snd = E.dedup from hmap]
    exact hlen
  · intro a hmem
    have hc := hcost a hmem
    have hp := hd a.2 (hmap ▸ List.mem_map_of_mem (f := Prod.snd) hmem)
    unfold small
    omega

/-! ### The verifier on raw frames -/

private abbrev Bits := List Bool

private def left (e : Bits) := firstFrame (afterFrame e)
private def right (e : Bits) := afterFrame (afterFrame e)

private def arcRaw (A u v : Bits) : Bool :=
  anyF (fun c a => decide (decodeNat (left a) = decodeNat (firstFrame c)) &&
    decide (decodeNat (right a) = decodeNat (afterFrame c))) (delimit u ++ v) A

private def prevRaw (n L : Bits) : Bool :=
  anyF (fun k e => decide (decodeNat (firstFrame e) + 1 = decodeNat k)) n L

private def incoming (c p : Bits) : Bool :=
  decide (decodeNat (left p) < decodeNat (left (firstFrame c))) &&
    arcRaw (afterFrame c) (firstFrame p) (firstFrame (firstFrame c))

private def outgoing (c p : Bits) : Bool :=
  decide (decodeNat (right p) < decodeNat (right (firstFrame c))) &&
    arcRaw (afterFrame c) (firstFrame (firstFrame c)) (firstFrame p)

-- Here the context is the vertex count followed by the certificate (arcs, labels).
private def labelRaw (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    (decide (decodeNat (firstFrame e) = 0) ||
      (prevRaw (firstFrame e) (right c) &&
        anyF incoming (delimit e ++ left c) (right c) &&
        anyF outgoing (delimit e ++ left c) (right c)))

private def labelsRaw (n w : Bits) : Bool :=
  (decide (decodeNat n = 0) || prevRaw n (afterFrame w)) &&
    allF labelRaw (delimit n ++ w) (afterFrame w)

private def rowsRaw (n M : Bits) : Bool :=
  frameCountEq n M && allF (fun k r => frameCountEq k r &&
    allF (fun _ b => decide (decodeNat b = 1) || decide (decodeNat b = 2)) [] r) n M

private def chargeRaw (M a b : Bits) : Bool :=
  let r := frameAt (left a) M
  frameLt (left a) M && frameLt (right a) r &&
    decide (decodeNat (frameAt (right a) r) + decodeNat (firstFrame b) = decodeNat (firstFrame a))

-- Shift the arc list by one frame, appending the empty payload for a final cost of zero.
private def chargesRaw (M A : Bits) : Bool :=
  all2 chargeRaw M A (afterFrame (A ++ delimit []))

private def checkRaw (x w : Bits) : Bool :=
  let M := firstFrame (right x)
  let B := afterFrame (right x)
  frameCountEq [] (left x) && decide (0 < decodeNat B) && rowsRaw (firstFrame x) M &&
    chargesRaw M (firstFrame w) &&
    !decide (decodeNat B < decodeNat (firstFrame (firstFrame (firstFrame w)))) &&
    labelsRaw (firstFrame x) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := StrongConnectivityAugmentationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem fields {x : Bits} {e : Entry} (h : bitDecode x = some e) :
    decodeNat (firstFrame x) = e.1 ∧ decodeNat (left x) = e.2.1 ∧ decodeNat (right x) = e.2.2 := by
  obtain ⟨ha, hp⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hp
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hc⟩

private theorem arcRaw_eq {s : Bits} {A : List Entry} (h : bitDecode s = some A) (u v : Bits) :
    arcRaw s u v = arc A (decodeNat u) (decodeNat v) := by
  refine anyF_decode h fun b a hb => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, (fields hb).2.1, (fields hb).2.2]

private theorem prevRaw_eq {s : Bits} {L : List Entry} (h : bitDecode s = some L) (n : Bits) :
    prevRaw n s = L.any fun p => decide (p.1 + 1 = decodeNat n) := by
  refine anyF_decode h fun b a hb => ?_
  rw [(fields hb).1]

private theorem labelsRaw_eq {s : Bits} {c : Certificate} (h : bitDecode s = some c) (n : Bits) :
    labelsRaw n s = labels (decodeNat n) c.1 c.2 := by
  obtain ⟨hA, hL⟩ := decode_pair_fields h
  rw [labelsRaw, labels, prevRaw_eq hL]
  congr 1
  refine allF_decode hL fun b e hb => ?_
  have hleft : left (delimit n ++ s) = firstFrame s := by simp [left]
  have hright : right (delimit n ++ s) = afterFrame s := by simp [right]
  simp only [labelRaw, labelOk, firstFrame_delimit, hleft, hright, prevRaw_eq hL, (fields hb).1]
  congr 2
  congr 1
  · congr 1
    refine anyF_decode hL fun q p hq => ?_
    simp only [incoming, firstFrame_delimit, afterFrame_delimit, arcRaw_eq hA, (fields hb).1,
      (fields hb).2.1, (fields hq).1, (fields hq).2.1]
  · refine anyF_decode hL fun q p hq => ?_
    simp only [outgoing, firstFrame_delimit, afterFrame_delimit, arcRaw_eq hA, (fields hb).1,
      (fields hb).2.2, (fields hq).1, (fields hq).2.2]

private theorem rowsRaw_eq {s : Bits} {M : List (List ℕ)} (h : bitDecode s = some M) (n : Bits) :
    rowsRaw n s = rows (decodeNat n) M := by
  rw [rowsRaw, rows, frameCountEq_decode h]
  congr 1
  refine allF_decode h fun r row hr => ?_
  rw [frameCountEq_decode hr]
  congr 1
  refine allF_decode hr fun b a hb => ?_
  rw [show decodeNat b = a from Option.some.inj hb]

private theorem chargeRaw_eq {s a : Bits} {M : List (List ℕ)} {e : Entry}
    (hm : bitDecode s = some M) (ha : bitDecode a = some e) (b : Bits) :
    chargeRaw s a b = (decide (e.2.1 < M.length) && decide (e.2.2 < (M.getD e.2.1 []).length) &&
      decide (weight M e.2.1 e.2.2 + decodeNat (firstFrame b) = e.1)) := by
  obtain ⟨hc, hu, hv⟩ := fields ha
  simp only [chargeRaw, frameLt_decode hm, weight, ← hu, ← hv, ← hc]
  by_cases hi : decodeNat (left a) < M.length
  · have hr := frameAt_decode hm hi
    rw [frameLt_decode hr, List.getD_eq_getElem _ _ hi]
    by_cases hj : decodeNat (right a) < M[decodeNat (left a)].length
    · rw [List.getD_eq_getElem _ _ hj, Option.some.inj (frameAt_decode hr hj)]
    · simp [hj]
  · simp [hi]

private theorem chargesRaw_eq {s w : Bits} {M : List (List ℕ)} {A : List Entry}
    (hm : bitDecode s = some M) (hw : bitDecode w = some A) :
    chargesRaw s w = charges M A ∧ decodeNat (firstFrame (firstFrame w)) = cost A := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some A at hw
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp he
  rw [blocks_decode_sound hb]
  cases hf with
  | nil => exact ⟨rfl, rfl⟩
  | @cons b a bs A ha ht =>
    have hlen : (b :: bs).length = (bs ++ [[]]).length := by simp
    have hshift : afterFrame (((b :: bs).map delimit).flatten ++ delimit []) =
        ((bs ++ [[]]).map delimit).flatten := by simp
    rw [chargesRaw, hshift, all2_frames, decide_eq_true hlen, Bool.true_and]
    refine ⟨?_, by simpa [cost] using (fields ha).1⟩
    clear hlen hshift he hb hw
    induction ht generalizing a b with
    | nil => simp [charges, chargeRaw_eq hm ha, cost, show decodeNat [] = 0 from rfl]
    | cons hp _ ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, charges, chargeRaw_eq hm ha,
        (fields hp).1, ih hp]
      rfl

private theorem checkRaw_eq {x w : Bits} {i : StrongConnectivityAugmentationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨hE, hx''⟩ := decode_pair_fields hx'
  obtain ⟨hm, hb⟩ := decode_pair_fields hx''
  obtain ⟨ha, hc⟩ := chargesRaw_eq hm (decode_pair_fields hw).1
  simp only [checkRaw, check, left, right, frameCountEq_decode hE, rowsRaw_eq hm, labelsRaw_eq hw,
    Option.some.inj hn, Option.some.inj hb, ha, hc, show decodeNat [] = 0 from rfl]

/-! ### Polynomial time on all bit strings -/

open Cslib.Complexity
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- The public SUBSET SUM checker adds the two selected numbers. Normalize all three
-- payloads: the instance decoder accepts noncanonical binary representations as well.
private theorem polyPlus {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hp : IsPolyTime fun s =>
      Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp only [Karp.encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← FramedCNF.normalizeNat_eq_encode_decode]
    exact polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp StreamScan.polyDelimit))
  convert (StreamScan.polyPair hp (polyConst [true, true])).comp Karp.isPolyTime_ssCheck using 1
  funext s
  rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_iff, Karp.SSVerify.ssCheck_encode]
  simp [Karp.SSVerify.pick]

private theorem polyLeft : IsPolyTime left := polyAfterFrame.comp polyFirstFrame
private theorem polyRight : IsPolyTime right := polyAfterFrame.comp polyAfterFrame

private theorem polyArc {A u v : Bits → Bits} (hA : IsPolyTime A) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => arcRaw (A s) (u s) (v s) := by
  unfold arcRaw
  apply polyAnyF _ (polyPack hu hv) hA
  exact combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyLeft) (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polyRight) (polyFirstFrame.comp polyAfterFrame))

private theorem polyPrev {n L : Bits → Bits} (hn : IsPolyTime n) (hl : IsPolyTime L) :
    IsPolyTime fun s => prevRaw (n s) (L s) := by
  unfold prevRaw
  apply polyAnyF _ hn hl
  exact polyPlus polyLeft (polyConst [true]) polyFirstFrame

private theorem polyLabels {n w : Bits → Bits} (hn : IsPolyTime n) (hw : IsPolyTime w) :
    IsPolyTime fun s => labelsRaw (n s) (w s) := by
  have F := polyFirstFrame
  have R := polyAfterFrame
  have hin : IsPolyTime fun s => incoming (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (R.comp polyLeft) ((F.comp F).comp polyLeft))
      (polyArc (F.comp R) (R.comp F) ((F.comp F).comp F))
  have hout : IsPolyTime fun s => outgoing (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (R.comp polyRight) ((F.comp F).comp polyRight))
      (polyArc (F.comp R) ((F.comp F).comp F) (R.comp F))
  have hL := F.comp polyRight
  have hctx := polyPack R (F.comp polyLeft)
  have he : IsPolyTime fun s => labelRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt polyLeft (F.comp F))
      (combine Bool.or (polyNatEq polyLeft (polyConst []))
        (combine Bool.and (combine Bool.and (polyPrev polyLeft hL) (polyAnyF hin hctx hL))
          (polyAnyF hout hctx hL)))
  exact combine Bool.and
    (combine Bool.or (polyNatEq hn (polyConst [])) (polyPrev hn (hw.comp R)))
    (polyAllF he (polyPack hn hw) (hw.comp R))

private theorem polyRows {n M : Bits → Bits} (hn : IsPolyTime n) (hm : IsPolyTime M) :
    IsPolyTime fun s => rowsRaw (n s) (M s) := by
  unfold rowsRaw
  refine combine Bool.and (polyFrameCountEq hn hm) (polyAllF ?_ hn hm)
  refine combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
    (polyAllF ?_ (polyConst []) polyAfterFrame)
  exact combine Bool.or (polyNatEq polyAfterFrame (polyConst [true]))
    (polyNatEq polyAfterFrame (polyConst [false, true]))

private theorem polyCharges {M A : Bits → Bits} (hm : IsPolyTime M) (ha : IsPolyTime A) :
    IsPolyTime fun s => chargesRaw (M s) (A s) := by
  have hrow := polyFrameAt (polyLeft.comp polyLeft) polyFirstFrame
  have hcol := polyLeft.comp polyRight
  have hstep : IsPolyTime fun s => chargeRaw (firstFrame s) (left s) (right s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (polyLeft.comp polyLeft) polyFirstFrame)
      (polyFrameLt hcol hrow)) (polyPlus (polyFrameAt hcol hrow)
        (polyRight.comp polyFirstFrame) (polyLeft.comp polyFirstFrame))
  exact polyAll2 hstep hm ha
    ((StreamScan.polyAppend ha (polyConst (delimit []))).comp polyAfterFrame)

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have hn := hx.comp polyFirstFrame
  have hm := (hx.comp polyRight).comp polyFirstFrame
  have hb := (hx.comp polyRight).comp polyAfterFrame
  have ha := hw.comp polyFirstFrame
  have hbase := combine Bool.and (polyFrameCountEq (polyConst []) (hx.comp polyLeft))
    (polyNatLt (polyConst []) hb)
  have hcost := polyNotB (polyNatLt hb ((ha.comp polyFirstFrame).comp polyFirstFrame))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hbase (polyRows hn hm)) (polyCharges hm ha)) hcost) (polyLabels hn hw)

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have entries := polyDecodable_list (polyDecodable_prod nat pair)
  have inst : PolyDecodable StrongConnectivityAugmentationInstance :=
    polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list pair)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list nat)) nat))
  have cert : PolyDecodable Certificate := polyDecodable_prod entries entries
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) (polyCheck hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate length and membership -/

private theorem entries_length {b : ℕ} {L : List Entry} (h : ∀ a ∈ L, small b a) :
    (bitEncode L).length ≤ L.length * (10 * b + 5) := by
  have hs {a : ℕ} (ha : a ≤ b) : a.size ≤ b :=
    Nat.size_le.mpr (lt_of_le_of_lt ha Nat.lt_two_pow_self)
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h a (by simp)
    have htail := ih fun x hx => h x (by simp [hx])
    have hentry : (bitEncode a).length ≤ 5 * b + 2 := by
      change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      have := hs h₁
      have := hs h₂
      have := hs h₃
      omega
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul L.length 1]
    omega

private theorem length_bound {x : Bits} {i : StrongConnectivityAugmentationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {c : Certificate}
    (ha : c.1.length ≤ i.1 * i.1) (hl : c.2.length = i.1)
    (sa : ∀ a ∈ c.1, small (2 * (i.1 * i.1) + i.1) a) (sl : ∀ e ∈ c.2, small i.1 e) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 4 := by
  have hn : i.1 ≤ x.length := by
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
    have := decoded_middle_list_length_le hr
    rw [hw.1.2.1] at this
    rw [List.length_append]
    omega
  have hs := Nat.mul_le_mul hn hn
  have h₁ := (entries_length sa).trans (Nat.mul_le_mul (ha.trans hs)
    (show 10 * (2 * (i.1 * i.1) + i.1) + 5 ≤ 10 * (2 * (x.length * x.length) + x.length) + 5 by
      omega))
  have h₂ := (entries_length sl).trans (Nat.mul_le_mul (hl.le.trans hn)
    (show 10 * i.1 + 5 ≤ 10 * x.length + 5 by omega))
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem strongConnectivityAugmentationWeightsOneTwo_mem_NP :
    strongConnectivityAugmentationWeightsOneTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := StrongConnectivityAugmentationInstance) x with
  | none => simp [strongConnectivityAugmentationWeightsOneTwoDec, verify, hx]
  | some i =>
    simp only [strongConnectivityAugmentationWeightsOneTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, ha, hl, sa, sl⟩ := check_complete hw hf
      refine ⟨bitEncode c, by simpa using length_bound hx hw ha hl sa sl, ?_⟩
      simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo
