/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BusRoutingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.WellFoundedSet

/-!
# BUS ROUTING belongs to NP

The weighted pairs themselves give a candidate for the strict transitive closure. Local checks
certify it: it is transitive and irreflexive, contains every arc, and each pair is an arc or
arises by appending an arc to another pair. The last check suffices because a strict order on
the finitely many endpoints is well founded.

A certificate gives the interior of the path and one row per weight. The rows check distinctness
of the pairs and the sum by recording decreasing indices and suffix sums. On a directed path
in an acyclic graph, a weighted pair contributes exactly when both endpoints occur. Nothing in
the verifier enumerates all vertices below the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BusRouting

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Relation (TransGen)

public abbrev Edge := ℕ × ℕ
public abbrev Weight := Edge × ℕ
public abbrev Arc (A : List Edge) (u v : ℕ) := (u, v) ∈ A
public abbrev Key (W : List Weight) := Arc (W.map Prod.fst)

/-! ### Checking the strict closure -/

@[expose] public def Closed (A : List Edge) (W : List Weight) : Prop :=
  (∀ a ∈ A, Key W a.1 a.2) ∧
  ∀ e ∈ W, e.1.1 ≠ e.1.2 ∧
    (Arc A e.1.1 e.1.2 ∨ ∃ a ∈ A, a.2 = e.1.2 ∧ Key W e.1.1 a.1) ∧
    ∀ f ∈ W, e.1.2 = f.1.1 → Key W e.1.1 f.1.2

private theorem closed_iff {A : List Edge} {W : List Weight} : Closed A W ↔
    (∀ v, ¬ TransGen (Arc A) v v) ∧
    (∀ m ∈ W.map Prod.fst, TransGen (Arc A) m.1 m.2) ∧
    ∀ u v, TransGen (Arc A) u v → Key W u v := by
  constructor
  · rintro ⟨ha, hw⟩
    have spec : ∀ u v, Key W u v → u ≠ v ∧
        (Arc A u v ∨ ∃ a ∈ A, a.2 = v ∧ Key W u a.1) ∧
        ∀ z, Key W v z → Key W u z := by
      intro u v huv
      obtain ⟨⟨_, w⟩, he, rfl⟩ := List.mem_map.mp huv
      obtain ⟨hn, hp, ht⟩ := hw _ he
      refine ⟨hn, hp, fun z hz => ?_⟩
      obtain ⟨⟨_, w'⟩, hf, rfl⟩ := List.mem_map.mp hz
      exact ht _ hf rfl
    let : IsStrictOrder ℕ (Key W) := {
      irrefl := fun x h => (spec x x h).1 rfl
      trans := fun x y z h => (spec x y h).2.2 z }
    have cover : ∀ u v, TransGen (Arc A) u v → Key W u v := by
      intro u v h
      induction h with
      | single h => exact ha _ h
      | tail _ h ih => exact (spec _ _ ih).2.2 _ (ha _ h)
    refine ⟨fun v h => (spec _ _ (cover v v h)).1 rfl, ?_, cover⟩
    rintro ⟨u, v⟩ h
    let S := {y | y ∈ (W.map Prod.fst).map Prod.snd}
    have mem : ∀ y, Key W u y → y ∈ S := fun y hy =>
      List.mem_map_of_mem (f := Prod.snd) hy
    have wf : S.WellFoundedOn (Key W) := (List.finite_toSet _).wellFoundedOn
    refine wf.induction (mem v h) (P := fun y => Key W u y → TransGen (Arc A) u y) ?_ h
    intro y _ ih hy
    rcases (spec u y hy).2.1 with a | ⟨⟨z, t⟩, hz, rfl, h'⟩
    · exact .single a
    · exact .tail (ih z (mem z h') (ha _ hz) h') hz
  · rintro ⟨hac, hw, hcov⟩
    refine ⟨fun a ha => hcov _ _ (.single ha), fun e he => ?_⟩
    have h := hw _ (List.mem_map_of_mem he)
    refine ⟨fun eq => hac _ (eq ▸ h : TransGen (Arc A) e.1.2 e.1.2), ?_, ?_⟩
    · cases h with
      | single h => exact Or.inl h
      | tail h a => exact Or.inr ⟨_, a, rfl, hcov _ _ h⟩
    · intro f hf eq
      exact hcov _ _ (h.trans (eq.symm ▸ hw _ (List.mem_map_of_mem hf) :
        TransGen (Arc A) e.1.2 f.1.2))

@[expose] public def Valid (i : BusRoutingInstance) : Prop :=
  (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2 < i.1) ∧ i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧
  (∀ e ∈ i.2.2.2.2.1, e.1.1 < i.1 ∧ e.1.2 < i.1) ∧
  Closed i.2.1 i.2.2.2.2.1 ∧ 0 < i.2.2.2.2.2

public theorem wellFormed_iff (i : BusRoutingInstance) :
    WellFormed i ↔ Valid i ∧ (i.2.2.2.2.1.map Prod.fst).Nodup := by
  simp only [WellFormed, RoutingWithMustPairs.WellFormed, PathWithForbiddenPairs.WellFormed,
    toMustPairs, Valid, closed_iff, List.forall_mem_map, Key, Arc]
  tauto

/-! ### Which pairs contribute -/

@[expose] public def cost (p : List ℕ) (e : Weight) : ℕ :=
  if e.1.1 ∈ p ∧ e.1.2 ∈ p then e.2 else 0

private theorem onPath {A : List Edge} {p : List ℕ} {u v : ℕ}
    (ha : ∀ x, ¬ TransGen (Arc A) x x) (hc : p.IsChain (Arc A))
    (h : TransGen (Arc A) u v) : InPathClosure p u v ↔ u ∈ p ∧ v ∈ p := by
  constructor
  · intro huv
    unfold InPathClosure at huv
    clear h
    induction huv with
    | single he => exact ⟨he.subset (by simp), he.subset (by simp)⟩
    | tail _ he ih => exact ⟨ih.1, he.subset (by simp)⟩
  · rintro ⟨hu, hv⟩
    have hp : p.Pairwise (InPathClosure p) :=
      ((List.isChain_isInfix p).imp fun _ _ he => TransGen.single he).pairwise
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact List.pairwise_iff_getElem.mp hp i j hi hj hij
    · exact (ha _ h).elim
    · have hq : p.Pairwise (TransGen (Arc A)) :=
        (hc.imp fun _ _ he => TransGen.single he).pairwise
      exact (ha _ (h.trans (List.pairwise_iff_getElem.mp hq j i hj hi hji))).elim

public theorem weight_eq {i : BusRoutingInstance} (hw : WellFormed i)
    {p : List ℕ} (hc : p.IsChain (Arc i.2.1)) :
    closureWeight i.2.2.2.2.1 p = (i.2.2.2.2.1.map (cost p)).sum := by
  classical
  have h := hw.1.2.2
  unfold closureWeight
  suffices ∀ L : List Weight, (∀ e ∈ L, TransGen (Arc i.2.1) e.1.1 e.1.2) →
      ((L.filter fun e => decide (InPathClosure p e.1.1 e.1.2)).map Prod.snd).sum =
        (L.map (cost p)).sum by
    exact this _ fun e he => h e.1 (List.mem_map_of_mem (f := Prod.fst) he)
  intro L
  induction L with
  | nil => simp
  | cons e L ih =>
    intro hL
    have ht := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
    have he := onPath hw.1.2.1 hc (hL e List.mem_cons_self)
    by_cases hm : e.1.1 ∈ p ∧ e.1.2 ∈ p <;> simp [he, hm, cost, ht]

/-! ### A row for each weight -/

-- Each row holds a key, a decreasing index, and the sums at this row and after it.
public abbrev Row := Edge × ℕ × ℕ × ℕ
public abbrev Cert := List ℕ × Row × List Row
@[expose] public def marker (k b : ℕ) : Row := ((0, 0), k, 0, b)

@[expose] public def Link (r s : Row) : Prop := s.2.1 < r.2.1 ∧ r.2.2.2 = s.2.2.1

@[expose] public def Match (p : List ℕ) (e : Weight) (r : Row) : Prop :=
  e.1 = r.1 ∧ cost p e + r.2.2.2 = r.2.2.1

@[expose] public def Unique (L : List Row) : Prop :=
  ∀ r ∈ L, ∀ s ∈ L, r.1 = s.1 → r.2.1 = s.2.1

private def Check (i : BusRoutingInstance) (c : Cert) : Prop :=
  Valid i ∧ List.Forall₂ (Arc i.2.1) (i.2.2.1 :: c.1) (c.1 ++ [i.2.2.2.1]) ∧
  List.Forall₂ (Match (i.2.2.1 :: c.1 ++ [i.2.2.2.1])) i.2.2.2.2.1 c.2.2 ∧
  List.Forall₂ Link (c.2.1 :: c.2.2) (c.2.2 ++ [marker 0 0]) ∧ Unique c.2.2 ∧
  ¬ c.2.1.2.2.2 < i.2.2.2.2.2

public theorem matched_keys {p : List ℕ} {W : List Weight} {L : List Row}
    (h : List.Forall₂ (Match p) W L) : W.map Prod.fst = L.map Prod.fst := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ he => he.1

public theorem matched_sum {p : List ℕ} {W : List Weight} {L : List Row} {r : Row}
    (h : List.Forall₂ (Match p) W L)
    (hl : List.Forall₂ Link (r :: L) (L ++ [marker 0 0])) :
    r.2.2.2 = (W.map (cost p)).sum := by
  induction h generalizing r with
  | nil => exact (List.forall₂_cons.mp hl).1.2
  | cons he _ ih =>
    obtain ⟨h₁, h₂⟩ := List.forall₂_cons.mp hl
    rw [h₁.2, ← he.2, ih h₂, List.map_cons, List.sum_cons]

public theorem unique_keys {L : List Row} {r : Row}
    (hl : List.Forall₂ Link (r :: L) (L ++ [marker 0 0])) (hu : Unique L) :
    (L.map Prod.fst).Nodup := by
  have hc : L.IsChain (fun a b => a.2.1 > b.2.1) := by
    have hc := List.isChain_cons_append_singleton_iff_forall₂.mpr hl
    exact (hc.tail.prefix (List.prefix_append _ _)).imp fun _ _ h => h.1
  let : Trans (fun a b : Row => a.2.1 > b.2.1) (fun a b : Row => a.2.1 > b.2.1)
      (fun a b : Row => a.2.1 > b.2.1) := ⟨fun h h' => h'.trans h⟩
  exact (List.Pairwise.and_mem.mp hc.pairwise).map _ fun x y h eq =>
    h.2.2.ne (hu x h.1 y h.2.1 eq).symm

private theorem sound {i : BusRoutingInstance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ BusRoutingFeasible i := by
  obtain ⟨hv, ha, hm, hl, hu, hb⟩ := h
  have hw := (wellFormed_iff i).mpr ⟨hv, (matched_keys hm).symm ▸ unique_keys hl hu⟩
  have hc := List.isChain_cons_append_singleton_iff_forall₂.mpr ha
  have hp := (hc.imp fun _ _ he => TransGen.single he).pairwise
  refine ⟨hw, i.2.2.1 :: c.1 ++ [i.2.2.2.1],
    ⟨rfl, List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩, ?_, hc⟩, ?_⟩
  · apply hp.imp (S := (· ≠ ·))
    rintro a b hab rfl
    exact hw.1.2.1 a hab
  · rw [weight_eq hw hc, ← matched_sum hm hl]
    exact Nat.le_of_not_lt hb

@[expose] public def rows (p : List ℕ) : List Weight → List Row
  | [] => []
  | e :: W => (e.1, W.length + 1, cost p e + (W.map (cost p)).sum,
      (W.map (cost p)).sum) :: rows p W

public theorem rows_spec (p : List ℕ) (W : List Weight) :
    List.Forall₂ (Match p) W (rows p W) ∧
    ∀ r : Row, W.length < r.2.1 → r.2.2.2 = (W.map (cost p)).sum →
      List.Forall₂ Link (r :: rows p W) (rows p W ++ [marker 0 0]) := by
  induction W with
  | nil => exact ⟨.nil, fun r hk hs => .cons ⟨hk, hs⟩ .nil⟩
  | cons e W ih =>
    refine ⟨.cons ⟨rfl, rfl⟩ ih.1, fun r hk hs => ?_⟩
    rw [rows, List.cons_append, List.forall₂_cons]
    exact ⟨⟨hk, by simpa using hs⟩, ih.2 _ (Nat.lt_succ_self _) rfl⟩

@[expose] public def certificate (q : List ℕ) (W : List Weight) (p : List ℕ) : Cert :=
  (q, marker (W.length + 1) (W.map (cost p)).sum, rows p W)

private theorem complete {i : BusRoutingInstance} (hw : WellFormed i)
    (hf : BusRoutingFeasible i) :
    ∃ q : List ℕ, q.length ≤ i.2.1.length ∧ (∀ x ∈ q, x < i.1) ∧
      Check i (certificate q i.2.2.2.2.1 (i.2.2.1 :: q ++ [i.2.2.2.1])) := by
  obtain ⟨p, ⟨hs, ht, hn, hc⟩, hb⟩ := hf
  rw [weight_eq hw hc] at hb
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  have hne : l ≠ [] := by
    rintro rfl
    have hzero : ∀ e ∈ i.2.2.2.2.1, cost [i.2.2.1] e = 0 := by
      intro e he
      have h := hw.1.2.2 e.1 (List.mem_map_of_mem (f := Prod.fst) he)
      unfold cost
      split
      · rename_i hmem
        simp only [List.mem_singleton] at hmem
        change TransGen (Arc i.2.1) e.1.1 e.1.2 at h
        rw [hmem.1, hmem.2] at h
        exact (hw.1.2.1 _ h).elim
      · rfl
    have he := List.map_congr_left hzero
    rw [he] at hb
    simp at hb
    exact hw.2.2.2.ne hb.symm
  rw [List.getLast?_cons_of_ne_nil hne] at ht
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp ht
  have hsub : i.2.2.1 :: (q ++ [i.2.2.2.1]) ⊆ i.2.2.1 :: i.2.1.map Prod.snd := by
    apply hc.induction
    · intro x y hxy _
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) hxy)
    · intro _
      exact List.mem_cons_self
  have hlen := (hn.subperm hsub).length_le
  simp only [List.length_cons, List.length_append, List.length_nil, List.length_map] at hlen
  refine ⟨q, by omega, ?_, (wellFormed_iff i).mp hw |>.1,
    List.isChain_cons_append_singleton_iff_forall₂.mp hc, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp (hsub (by simp [hx] : x ∈ i.2.2.1 :: (q ++ [i.2.2.2.1]))) with
      h | h
    · exact h.symm ▸ hw.1.1.2.1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (hw.1.1.1 a ha).2
  · obtain ⟨hm, hl⟩ := rows_spec (i.2.2.1 :: q ++ [i.2.2.2.1]) i.2.2.2.2.1
    refine ⟨hm, hl _ (Nat.lt_succ_self _) rfl, ?_, Nat.not_lt.mpr hb⟩
    have hd := hw.2.1
    rw [matched_keys hm] at hd
    exact fun _ hr _ hs eq => congrArg (fun r : Row => r.2.1) (List.inj_on_of_nodup_map hd hr hs eq)

/-! ### Reading and testing fields on noncanonical inputs

`Reads` and `Tests` witness polynomial time on *all* strings, with a specification on every
successful decode. Packing the context with a loop variable lets the same rules apply inside
nested loops. A separate decodability check rejects strings outside the specification.
-/

public abbrev Bits := List Bool

section Fields

variable {σ α β : Type} [BitstringEncoding σ] [BitstringEncoding α] [BitstringEncoding β]

@[expose] public def Reads (f : σ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

@[expose] public def Tests (P : σ → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

public theorem input (α : Type) [BitstringEncoding α] : Reads (fun x : α => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

public theorem fixed (a : α) : Reads (fun _ : σ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

public theorem Reads.fst {f : σ → α × β} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x hx => (decode_pair_fields (h s x hx)).1⟩

public theorem Reads.snd {f : σ → α × β} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x hx => (decode_pair_fields (h s x hx)).2⟩

public theorem Reads.up {f : σ → α} (h : Reads f) : Reads (fun x : σ × β => f x.1) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => h _ _ (decode_pair_fields hx).1⟩

public theorem Reads.cons {f : σ → α} {l : σ → List α} (hf : Reads f) (hl : Reads l) :
    Reads (fun x => f x :: l x) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hl
  refine ⟨_, polyPack ha hb, fun s x hx => ?_⟩
  obtain ⟨bs, he, hd⟩ := (KAnonymity.bitDecode_list_iff _ _).mp (h' s x hx)
  exact (KAnonymity.bitDecode_list_iff _ _).mpr ⟨a s :: bs, by simp [he], .cons (h s x hx) hd⟩

public theorem Reads.snoc {l : σ → List α} {f : σ → α} (hl : Reads l) (hf : Reads f) :
    Reads (fun x => l x ++ [f x]) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hl
  refine ⟨_, StreamScan.polyAppend hb (ha.comp StreamScan.polyDelimit), fun s x hx => ?_⟩
  obtain ⟨bs, he, hd⟩ := (KAnonymity.bitDecode_list_iff _ _).mp (h' s x hx)
  exact (KAnonymity.bitDecode_list_iff _ _).mpr ⟨bs ++ [a s], by simp [he],
    List.rel_append hd (.cons (h s x hx) .nil)⟩

public theorem Reads.eq {a b : σ → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x = b x) := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, h', e'⟩ := hb
  exact ⟨_, polyNatEq h h', fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (e s x hx), Option.some.inj (e' s x hx)]⟩

public theorem Reads.lt {a b : σ → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x < b x) := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, h', e'⟩ := hb
  exact ⟨_, polyNatLt h h', fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (e s x hx), Option.some.inj (e' s x hx)]⟩

private theorem Reads.addEq {a b c : σ → ℕ} (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun x => a x + b x = c x) := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, h', e'⟩ := hb
  obtain ⟨_, h'', e''⟩ := hc
  exact ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd h h' h'', fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (e s x hx), Option.some.inj (e' s x hx),
      Option.some.inj (e'' s x hx)]⟩

variable {P Q : σ → Prop}

private theorem Tests.iff (h : Tests P) (e : ∀ x, P x ↔ Q x) : Tests Q := by
  rwa [show Q = P from funext fun x => propext (e x).symm]

public theorem Tests.not (h : Tests P) : Tests (fun x => ¬ P x) := by
  obtain ⟨_, hp, ep⟩ := h
  exact ⟨_, polyNotB hp, fun s x hx => by simp [← ep s x hx]⟩

public theorem Tests.and (h : Tests P) (h' : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, hp, ep⟩ := h
  obtain ⟨_, hq, eq⟩ := h'
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun s x hx => by
    rw [Bool.and_eq_true, ep s x hx, eq s x hx]⟩

public theorem Tests.or (h : Tests P) (h' : Tests Q) : Tests (fun x => P x ∨ Q x) := by
  obtain ⟨_, hp, ep⟩ := h
  obtain ⟨_, hq, eq⟩ := h'
  exact ⟨_, IsPolyTime.combine Bool.or hp hq, fun s x hx => by
    rw [Bool.or_eq_true, ep s x hx, eq s x hx]⟩

public theorem Tests.imp (h : Tests P) (h' : Tests Q) : Tests (fun x => P x → Q x) :=
  (h.not.or h').iff fun _ => by tauto

public theorem Reads.all {l : σ → List α} (hl : Reads l) {p : σ → α → Prop}
    (hp : Tests (fun x : σ × α => p x.1 x.2)) : Tests (fun x => ∀ a ∈ l x, p x a) := by
  classical
  obtain ⟨_, hg, eg⟩ := hl
  obtain ⟨f, hf, ef⟩ := hp
  let F := fun c a => f (delimit c ++ a)
  have ht := polyAllF (P := F) ((polyPack polyFirstFrame polyAfterFrame).comp hf)
    (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime bitEncode⟩) hg
  refine ⟨_, ht, fun s x hx => ?_⟩
  rw [allF_decode (Q := fun a => decide (p x a)) (eg s x hx) ?_]
  · simp
  · intro b a hb
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ef _ (x, a) (by simp [KAnonymity.bitDecode_pair, hx, hb])

private theorem Reads.ex {l : σ → List α} (hl : Reads l) {p : σ → α → Prop}
    (hp : Tests (fun x : σ × α => p x.1 x.2)) : Tests (fun x => ∃ a ∈ l x, p x a) :=
  (hl.all (p := fun x a => ¬ p x a) hp.not).not.iff fun _ => by simp

public theorem Reads.zip {l : σ → List α} {r : σ → List β} (hl : Reads l) (hr : Reads r)
    {p : σ → α → β → Prop} (hp : Tests (fun x : σ × α × β => p x.1 x.2.1 x.2.2)) :
    Tests (fun x => List.Forall₂ (p x) (l x) (r x)) := by
  classical
  obtain ⟨_, hg, eg⟩ := hl
  obtain ⟨_, hj, ej⟩ := hr
  obtain ⟨f, hf, ef⟩ := hp
  let F := fun c a b => f (delimit c ++ (delimit a ++ b))
  have ht := polyAll2 (P := F) ((polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp hf)
    (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime bitEncode⟩) hg hj
  refine ⟨_, ht, fun s x hx => ?_⟩
  rw [all2_decode (Q := fun a b => decide (p x a b)) (eg s x hx) (ej s x hx) ?_]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip,
      Prod.forall]
  · intro u v a b hu hv
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ef _ (x, a, b) (by simp [KAnonymity.bitDecode_pair, hx, hu, hv])

end Fields

/-! ### Applying the tests to BUS ROUTING -/

section Verifier

variable {σ : Type} [BitstringEncoding σ]

private theorem Reads.edgeEq {e f : σ → Edge} (he : Reads e) (hf : Reads f) :
    Tests (fun x => e x = f x) :=
  ((he.fst.eq hf.fst).and (he.snd.eq hf.snd)).iff fun _ => Prod.ext_iff.symm

public theorem Reads.arc {A : σ → List Edge} {a b : σ → ℕ}
    (hA : Reads A) (ha : Reads a) (hb : Reads b) : Tests (fun x => Arc (A x) (a x) (b x)) := by
  have e := (input (σ × Edge)).snd
  refine (hA.ex (p := fun x d => d.1 = a x ∧ d.2 = b x)
    ((e.fst.eq ha.up).and (e.snd.eq hb.up))).iff fun x => ?_
  simp [Arc]

private theorem Reads.key {W : σ → List Weight} {a b : σ → ℕ}
    (hW : Reads W) (ha : Reads a) (hb : Reads b) : Tests (fun x => Key (W x) (a x) (b x)) := by
  have e := (input (σ × Weight)).snd.fst
  refine (hW.ex (p := fun x d => d.1.1 = a x ∧ d.1.2 = b x)
    ((e.fst.eq ha.up).and (e.snd.eq hb.up))).iff fun x => ?_
  simp [Key, Arc, List.mem_map, Prod.ext_iff]

private theorem Reads.closed {A : σ → List Edge} {W : σ → List Weight}
    (hA : Reads A) (hW : Reads W) : Tests (fun x => Closed (A x) (W x)) := by
  have a := (input (σ × Edge)).snd
  have e := (input (σ × Weight)).snd.fst
  have b := (input ((σ × Weight) × Edge)).snd
  have f := (input ((σ × Weight) × Weight)).snd.fst
  unfold Closed
  refine Tests.and (hA.all ?_) (hW.all ?_)
  · exact hW.up.key a.fst a.snd
  · refine (e.fst.eq e.snd).not.and (Tests.and (Tests.or (hA.up.arc e.fst e.snd) ?_) ?_)
    · apply hA.up.ex
      exact (b.snd.eq e.snd.up).and (hW.up.up.key e.fst.up b.fst)
    · apply hW.up.all
      exact (e.snd.up.eq f.fst).imp (hW.up.up.key e.fst.up f.snd)

public theorem Reads.valid {i : σ → BusRoutingInstance} (h : Reads i) :
    Tests (fun x => Valid (i x)) := by
  have a := (input (σ × Edge)).snd
  have e := (input (σ × Weight)).snd.fst
  have w := h.snd.snd.snd.snd.fst
  unfold Valid
  refine Tests.and (h.snd.fst.all ?_) ((h.snd.snd.fst.lt h.fst).and
    ((h.snd.snd.snd.fst.lt h.fst).and (Tests.and (w.all ?_)
      ((h.snd.fst.closed w).and ((fixed 0).lt h.snd.snd.snd.snd.snd)))))
  · exact (a.fst.lt h.fst.up).and (a.snd.lt h.fst.up)
  · exact (e.fst.lt h.fst.up).and (e.snd.lt h.fst.up)

private theorem Reads.mem {p : σ → List ℕ} {v : σ → ℕ} (hp : Reads p) (hv : Reads v) :
    Tests (fun x => v x ∈ p x) :=
  (hp.ex (p := fun x a => a = v x) ((input (σ × ℕ)).snd.eq hv.up)).iff fun _ => by simp

public theorem Reads.matchRow {p : σ → List ℕ} {e : σ → Weight} {r : σ → Row}
    (hp : Reads p) (he : Reads e) (hr : Reads r) : Tests (fun x => Match (p x) (e x) (r x)) := by
  have hm := (hp.mem he.fst.fst).and (hp.mem he.fst.snd)
  have hs := he.snd.addEq hr.snd.snd.snd hr.snd.snd.fst
  have hz := hr.snd.snd.snd.eq hr.snd.snd.fst
  refine (he.fst.edgeEq hr.fst).and (((hm.imp hs).and (hm.not.imp hz)).iff fun x => ?_)
  unfold cost
  split <;> simp_all only [true_implies, not_true_eq_false, false_implies, and_true,
    not_false_eq_true, true_and, zero_add]

public theorem Reads.unique {l : σ → List Row} (hl : Reads l) : Tests (fun x => Unique (l x)) := by
  have a := (input ((σ × Row) × Row)).fst.snd
  have b := (input ((σ × Row) × Row)).snd
  unfold Unique
  apply hl.all
  apply hl.up.all
  exact (a.fst.edgeEq b.fst).imp (a.snd.fst.eq b.snd.fst)

private theorem check_test : Tests (fun x : BusRoutingInstance × Cert => Check x.1 x.2) := by
  have i := (input (BusRoutingInstance × Cert)).fst
  have c := (input (BusRoutingInstance × Cert)).snd
  have p := i.snd.snd.fst.cons c.fst
  have t := i.snd.snd.snd.fst
  have l := c.snd.snd
  unfold Check
  refine i.valid.and (Tests.and (p.zip (c.fst.snoc t) ?_) (Tests.and
    (i.snd.snd.snd.snd.fst.zip l ?_) (Tests.and
      ((c.snd.fst.cons l).zip (l.snoc (fixed (marker 0 0))) ?_)
      (l.unique.and (c.snd.fst.snd.snd.snd.lt i.snd.snd.snd.snd.snd).not))))
  · have a := (input ((BusRoutingInstance × Cert) × ℕ × ℕ)).snd
    exact i.snd.fst.up.arc a.fst a.snd
  · have a := (input ((BusRoutingInstance × Cert) × Weight × Row)).snd
    exact (p.snoc t).up.matchRow a.fst a.snd
  · have a := (input ((BusRoutingInstance × Cert) × Row × Row)).snd
    exact (a.snd.snd.fst.lt a.fst.snd.fst).and (a.fst.snd.snd.snd.eq a.snd.snd.snd.fst)

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨g, hg, eg⟩ := check_test
  have nat := polyDecodable_nat
  have edge := polyDecodable_prod nat nat
  have inst : PolyDecodable BusRoutingInstance := polyDecodable_prod nat (polyDecodable_prod
    (polyDecodable_list edge) (polyDecodable_prod nat (polyDecodable_prod nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod edge nat)) nat))))
  have row := polyDecodable_prod edge (polyDecodable_prod nat edge)
  have cert : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list nat)
    (polyDecodable_prod row (polyDecodable_list row))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hv := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (inst _ hx) (cert _ hw))
    ((polyPack hx hw).comp hg)
  refine ⟨fun q => (bitDecode (α := BusRoutingInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2), polyFromRaw hv ?_, ?_⟩
  · rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    cases h : bitDecode (α := BusRoutingInstance) x with
    | none => simp [h]
    | some i =>
      cases h' : bitDecode (α := Cert) w with
      | none => simp [h']
      | some c =>
        have e := eg (delimit x ++ w) (i, c) (by simp [KAnonymity.bitDecode_pair, h, h'])
        simp [h, h', e]

end Verifier

/-! ### Bounding the certificate in bits -/

open MinimumEquivalentDigraph (size_decodeNat_le length_encode_list_le)

-- The product of (weight + 1) dominates one plus their sum, so adding the bit lengths suffices.
private theorem total_size (p : List ℕ) (W : List Weight) :
    (W.map (cost p)).sum.size ≤ (W.map fun e => e.2.size).sum := by
  induction W with
  | nil => simp
  | cons e W ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.size_le, pow_add]
    have hc : cost p e ≤ e.2 := by unfold cost; split <;> simp
    have ht := Nat.mul_le_mul (Nat.succ_le_of_lt (Nat.size_le.mp (le_refl e.2.size)))
      (Nat.succ_le_of_lt (Nat.size_le.mp ih))
    refine lt_of_lt_of_le ?_ ht
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

private theorem row_bound {N : ℕ} {r : Row} (h₁ : r.1.1.size ≤ N) (h₂ : r.1.2.size ≤ N)
    (h₃ : r.2.1 ≤ N) (h₄ : r.2.2.1.size ≤ N) (h₅ : r.2.2.2.size ≤ N) :
    (bitEncode r).length ≤ 11 * N + 5 := by
  have h := Nat.size_le.mpr (lt_of_le_of_lt h₃ Nat.lt_two_pow_self)
  obtain ⟨⟨a, b⟩, k, x, y⟩ := r
  change (delimit (bitEncode (a, b)) ++ (delimit (bitEncode k) ++ bitEncode (x, y))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
    BinaryNatEncoding.length_bitEncode]
  dsimp only at h₁ h₂ h h₄ h₅
  omega

private theorem rows_bound {N : ℕ} {W : List Weight} {p : List ℕ}
    (hw : ∀ e ∈ W, e.1.1.size ≤ N ∧ e.1.2.size ≤ N) (hl : W.length ≤ N)
    (ht : (W.map (cost p)).sum.size ≤ N) :
    ∀ r ∈ rows p W, (bitEncode r).length ≤ 11 * N + 5 := by
  induction W with
  | nil => simp [rows]
  | cons e W ih =>
    have he := hw _ List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hl ht
    have hs := (Nat.size_le_size (Nat.le_add_left (W.map (cost p)).sum (cost p e))).trans ht
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact row_bound he.1 he.2 hl ht hs
    · exact ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)) (by omega) hs r h

public theorem short {x : Bits} {i : BusRoutingInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {q : List ℕ} (hl : q.length ≤ i.2.1.length)
    (hq : ∀ v ∈ q, v < i.1) (p : List ℕ) :
    (bitEncode (certificate q i.2.2.2.2.1 p)).length ≤ 64 * (x.length + 1) ^ 2 := by
  let N := x.length + 1
  let W := i.2.2.2.2.1
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨ha, hx₂⟩ := decode_pair_fields hx₁
  have hw' := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx₂).2).2).1
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  have h₄ := length_frames (afterFrame (afterFrame (afterFrame x)))
  have h₅ := length_frames (afterFrame (afterFrame (afterFrame (afterFrame x))))
  have hn' : i.1.size ≤ N := by
    have h := size_decodeNat_le (firstFrame x)
    rw [Option.some.inj hn] at h
    omega
  have hlq : q.length ≤ N := (hl.trans (decoded_list_length_le ha)).trans (by omega)
  have hlw : W.length + 1 ≤ N :=
    Nat.add_le_add_right ((decoded_list_length_le hw').trans (show _ ≤ x.length by omega)) 1
  have hs : (W.map (cost p)).sum.size ≤ N := by
    refine (total_size p W).trans ((sum_le_of_decode (fun e : Weight => e.2.size) ?_ hw').trans ?_)
    · intro b e he
      obtain ⟨u, v, rfl, _, hv⟩ := decoded_pair_parts he
      have h := size_decodeNat_le v
      rw [Option.some.inj hv] at h
      rw [List.length_append, length_delimit]
      omega
    · omega
  have hk : ∀ e ∈ W, e.1.1.size ≤ N ∧ e.1.2.size ≤ N := by
    intro e he
    have h := ((wellFormed_iff i).mp hw).1.2.2.2.1 e he
    exact ⟨(Nat.size_le_size h.1.le).trans hn', (Nat.size_le_size h.2.le).trans hn'⟩
  have hq' := (list_nat_encode_length_le q N fun v hv =>
    (Nat.size_le_size (hq v hv).le).trans hn').trans (Nat.mul_le_mul_right _ hlq)
  have hm : (bitEncode (marker (W.length + 1) (W.map (cost p)).sum)).length ≤ 11 * N + 5 :=
    row_bound (by simp [marker]) (by simp [marker]) hlw (by simp [marker]) hs
  have hr := length_encode_list_le (rows p W) _ (rows_bound hk (by omega) hs)
  rw [← (rows_spec p W).1.length_eq] at hr
  have hr' := hr.trans (Nat.mul_le_mul_right _ (show W.length ≤ N by omega))
  change (delimit (bitEncode q) ++ (delimit (bitEncode (marker (W.length + 1)
    (W.map (cost p)).sum)) ++ bitEncode (rows p W))).length ≤ 64 * N ^ 2
  simp only [List.length_append, length_delimit]
  have : 1 ≤ N := Nat.succ_pos _
  nlinarith

/-- **BUS ROUTING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem busRouting_mem_NP :
    busRoutingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  simp only [busRoutingDec, spec]
  cases hx : bitDecode (α := BusRoutingInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hl, hq, hc⟩ := complete hw hf
      refine ⟨_, ?_, i, _, rfl, bitDecode_bitEncode _, hc⟩
      simpa using short hx hw hl hq (i.2.2.1 :: q ++ [i.2.2.2.1])
    · rintro ⟨_, _, _, c, rfl, _, hc⟩
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.BusRouting
