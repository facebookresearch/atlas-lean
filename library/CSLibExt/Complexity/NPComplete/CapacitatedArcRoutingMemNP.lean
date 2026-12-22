/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedArcRoutingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Forall2

/-!
# CAPACITATED ARC ROUTING belongs to NP

An `n`-bit input is a yes-instance exactly when the polynomial-time verifier accepts a
certificate of at most `200 * (n + 1) ^ 4` bits. The certificate records each trip's walk
and services, with separate accounts for cost and demand.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open SimpleGraph Walk
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

namespace CarpProof

-- Vertex labels in the certificate are binary naturals, not an enumeration of `Fin i.1`.
abbrev VertexCode := ℕ
abbrev Road := VertexCode × VertexCode × ℕ × ℕ
abbrev Stop := VertexCode × ℕ
abbrev Service := ℕ × VertexCode × VertexCode
abbrev Account (α : Type) := List (ℕ × α)
abbrev Trip := ℕ × ℕ × Account Service × List Stop
abbrev Manifest := List (VertexCode × VertexCode) × ℕ × Account Trip

def label (e : Road) : Service := (e.2.2.2, e.1, e.2.1)

def Adjacent {α : Type} (R : α → α → Prop) (a : α) (xs : List α) (z : α) : Prop :=
  List.Forall₂ R (a :: xs) (xs ++ [z])

def Balanced {α : Type} [Inhabited α] (w : α → ℕ) (n : ℕ) (xs : Account α) : Prop :=
  Adjacent (fun a b => w b.2 + b.1 = a.1) (n, default) xs (0, default)

def Move (E : List Road) (a b : Stop) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨
    ∃ e ∈ E, s(a.1, b.1) = s(e.1, e.2.1) ∧ e.2.2.1 + b.2 = a.2

def Crosses (r : Sym2 ℕ) (a : Stop) (xs : List Stop) (z : Stop) : Prop :=
  ¬Adjacent (fun p q => ¬(p.1 ≠ q.1 ∧ r = s(p.1, q.1))) a xs z

def ValidTrip (i : CapacitatedArcRoutingInstance) (t : Trip) : Prop :=
  t.2.1 ≤ i.2.2.2.1 ∧ Balanced Prod.fst t.2.1 t.2.2.1 ∧
    Adjacent (Move i.2.1) (i.2.2.1, t.1) t.2.2.2 (i.2.2.1, 0)

def Covers (d : ℕ) (t : Trip) (e : Road) : Prop :=
  (∃ row ∈ t.2.2.1, row.2 = label e) ∧
    (e.2.2.2 = 0 ∨ Crosses s(e.1, e.2.1) (d, t.1) t.2.2.2 (d, 0))

def Accept (i : CapacitatedArcRoutingInstance) (c : Manifest) : Prop :=
  c.1 = endpoints i ∧ WellFormed i ∧ c.2.1 ≤ i.2.2.2.2 ∧ Balanced Prod.fst c.2.1 c.2.2 ∧
    (∀ row ∈ c.2.2, ValidTrip i row.2) ∧ ∀ e ∈ i.2.1, ∃ row ∈ c.2.2, Covers i.2.2.1 row.2 e

/-! ### Accounting -/

variable {α : Type}

theorem adjacent_cons (R : α → α → Prop) (a b : α) (xs : List α) (z : α) :
    Adjacent R a (b :: xs) z ↔ R a b ∧ Adjacent R b xs z := List.forall₂_cons

theorem adjacent_nil (R : α → α → Prop) (a z : α) : Adjacent R a [] z ↔ R a z := by
  simp [Adjacent]

-- Check the sum by comparing the remaining balances on adjacent rows.
theorem balance_sum [Inhabited α] (w : α → ℕ) (hw : w default = 0) (n : ℕ) (xs : Account α)
    (h : Balanced w n xs) : (xs.map fun p => w p.2).sum = n := by
  suffices ∀ a : ℕ × α, Adjacent (fun a b => w b.2 + b.1 = a.1) a xs (0, default) →
      (xs.map fun p => w p.2).sum = a.1 from this _ h
  clear h
  induction xs with
  | nil => simp [adjacent_nil, hw]
  | cons b xs ih =>
    intro a ha
    obtain ⟨hab, ht⟩ := (adjacent_cons ..).mp ha
    rw [List.map_cons, List.sum_cons, ih b ht, hab]

-- Recording suffix sums does not require an arithmetic transducer in the verifier.
theorem make_account [Inhabited α] (w : α → ℕ) (hw : w default = 0) (xs : List α) :
    ∃ rows : Account α, rows.map Prod.snd = xs ∧ Balanced w (xs.map w).sum rows ∧
      ∀ r ∈ rows, r.1 ≤ (xs.map w).sum := by
  suffices ∃ rows : Account α, rows.map Prod.snd = xs ∧
      (∀ a, Adjacent (fun a b => w b.2 + b.1 = a.1) ((xs.map w).sum, a) rows (0, default)) ∧
      ∀ r ∈ rows, r.1 ≤ (xs.map w).sum by
    obtain ⟨rows, he, h, hl⟩ := this
    exact ⟨rows, he, h default, hl⟩
  induction xs with
  | nil => exact ⟨[], rfl, by simp [adjacent_nil, hw], by simp⟩
  | cons x xs ih =>
    obtain ⟨rows, he, h, hl⟩ := ih
    refine ⟨((xs.map w).sum, x) :: rows, by simp [he], fun a => ?_, fun r hr => ?_⟩
    · exact (adjacent_cons ..).mpr ⟨rfl, h x⟩
    · rw [List.map_cons, List.sum_cons]
      apply le_trans _ (Nat.le_add_left _ _)
      rcases List.mem_cons.mp hr with rfl | hm
      · exact le_rfl
      · exact hl _ hm

theorem demand_bound {ι : Type} (f : ι → Service) (hf : Function.Injective f)
    (s : Finset ι) (rows : Account Service) (h : ∀ j ∈ s, ∃ p ∈ rows, p.2 = f j) :
    ∑ j ∈ s, (f j).1 ≤ (rows.map fun p => p.2.1).sum := by
  let A := rows.map Prod.snd
  have sub : s.image f ⊆ A.toFinset := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact List.mem_toFinset.mpr (List.mem_map.mpr (h j hj))
  have dedup : ∀ l : List Service, ∑ y ∈ l.toFinset, y.1 ≤ (l.map Prod.fst).sum := by
    intro l
    have h := ((List.dedup_sublist l).map Prod.fst).sum_le_sum (fun _ _ => Nat.zero_le _)
    rwa [← List.sum_toFinset Prod.fst (List.nodup_dedup l), List.toFinset_dedup] at h
  calc
    _ = ∑ y ∈ s.image f, y.1 := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ y ∈ A.toFinset, y.1 := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ ≤ _ := by simpa [A, Function.comp_def] using dedup A

/-! ### Reconstructing walks -/

variable {i : CapacitatedArcRoutingInstance} {u v : Fin i.1}

def fare (w : (Graph i).Walk u v) := (w.edges.map (edgeCost i)).sum

theorem road_of_adj (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, s(u.val, v.val) = s(e.1, e.2.1) ∧ edgeCost i s(u, v) = e.2.2.1 := by
  let p := fun e : Road => decide (s(u.val, v.val) = s(e.1, e.2.1))
  have hp : (i.2.1.find? p).isSome := by
    apply List.find?_isSome.mpr
    rcases h.2 with he | he <;> obtain ⟨e, he, heq⟩ := List.mem_map.mp he
    · exact ⟨e, he, decide_eq_true (congrArg (fun q => s(q.1, q.2)) heq.symm)⟩
    · refine ⟨e, he, decide_eq_true (Sym2.eq_iff.mpr (.inr ?_))⟩
      exact ⟨(congrArg Prod.snd heq).symm, (congrArg Prod.fst heq).symm⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp
  have hit := List.find?_some he
  refine ⟨e, List.mem_of_find?_eq_some he, of_decide_eq_true hit, ?_⟩
  change ((i.2.1.find? p).map (fun e => e.2.2.1)).getD 0 = _
  rw [he]; rfl

theorem move_realized (hw : WellFormed i) {a b : Stop} (hm : Move i.2.1 a b)
    (w : (Graph i).Walk u v) (hu : u.val = b.1) (hc : fare w = b.2) :
    ∃ x, ∃ t : (Graph i).Walk x v, x.val = a.1 ∧ fare t = a.2 ∧
      ∀ r, (a.1 ≠ b.1 ∧ r = s(a.1, b.1)) ∨ r ∈ w.edges.map (Sym2.map Fin.val) →
        r ∈ t.edges.map (Sym2.map Fin.val) := by
  rcases hm with ⟨h, k⟩ | ⟨e, he, h, k⟩
  · exact ⟨u, w, hu.trans h.symm, hc.trans k.symm, fun _ hr => hr.resolve_left (by simp [h])⟩
  have he' := hw.1.2 e he
  have ha : a.1 < i.1 ∧ a.1 ≠ b.1 := by
    rcases Sym2.eq_iff.mp h with h | h
    · rw [h.1, h.2]
      exact ⟨he'.1, he'.2.2.1⟩
    · rw [h.1, h.2]
      exact ⟨he'.2.1, he'.2.2.1.symm⟩
  let x : Fin i.1 := ⟨a.1, ha.1⟩
  have hadj : (Graph i).Adj x u := by
    refine ⟨fun heq => ha.2 ((congrArg Fin.val heq).trans hu), ?_⟩
    change (a.1, u.val) ∈ endpoints i ∨ (u.val, a.1) ∈ endpoints i
    rw [hu]
    rcases Sym2.eq_iff.mp h with h | h
    · exact .inl (List.mem_map.mpr ⟨e, he, Prod.ext h.1.symm h.2.symm⟩)
    · exact .inr (List.mem_map.mpr ⟨e, he, Prod.ext h.2.symm h.1.symm⟩)
  obtain ⟨g, hg, hg', hcost⟩ := road_of_adj hadj
  have hge : g = e := by
    rw [hu] at hg'
    rcases Sym2.eq_iff.mp (hg'.symm.trans h) with h | h
    · exact List.inj_on_of_nodup_map hw.1.1 hg he (Prod.ext h.1 h.2)
    · exact (he'.2.2.2 (List.mem_map.mpr ⟨g, hg, Prod.ext h.1 h.2⟩)).elim
  refine ⟨x, .cons hadj w, rfl, ?_, fun r hr => ?_⟩
  · change edgeCost i s(x, u) + fare w = a.2
    rw [hcost, hge, hc, k]
  · rw [edges_cons, List.map_cons, List.mem_cons]
    exact hr.imp (fun h => h.2.trans (by rw [← hu]; rfl)) id

theorem realize_trace (hw : WellFormed i) (v : Fin i.1) (a : Stop) (xs : List Stop)
    (h : Adjacent (Move i.2.1) a xs (v.val, 0)) :
    ∃ x, ∃ t : (Graph i).Walk x v, x.val = a.1 ∧ fare t = a.2 ∧
      ∀ r, Crosses r a xs (v.val, 0) → r ∈ t.edges.map (Sym2.map Fin.val) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨x, t, hx, hc, hr⟩ := move_realized hw ((adjacent_nil ..).mp h)
      (.nil : (Graph i).Walk v v) rfl rfl
    exact ⟨x, t, hx, hc, fun r h => hr r (.inl (by simpa [Crosses, adjacent_nil] using h))⟩
  | cons b xs ih =>
    obtain ⟨hm, ht⟩ := (adjacent_cons ..).mp h
    obtain ⟨u, w, hu, hc, hr⟩ := ih b ht
    obtain ⟨x, t, hx, hk, hp⟩ := move_realized hw hm w hu hc
    refine ⟨x, t, hx, hk, fun r h => hp r ?_⟩
    exact or_iff_not_imp_left.mpr fun hn => hr r fun h' => h ((adjacent_cons ..).mpr ⟨hn, h'⟩)

-- Choose one service per edge, on a trip that traverses the edge if its demand is positive.
-- Discarding redundant services can only decrease the load on each trip.
theorem accept_sound {c : Manifest} (h : Accept i c) :
    WellFormed i ∧ CapacitatedArcRoutingFeasible i := by
  obtain ⟨-, hw, hb, hbills, ht, hcov⟩ := h
  let d : Fin i.1 := ⟨i.2.2.1, hw.2⟩
  let trip (k : Fin c.2.2.length) := (c.2.2.get k).2
  have good (k) : ValidTrip i (trip k) := ht _ (List.get_mem _ k)
  have realize (k) : ∃ t : (Graph i).Walk d d, fare t = (trip k).1 ∧
      ∀ r, Crosses r (d.val, (trip k).1) (trip k).2.2.2 (d.val, 0) →
        r ∈ t.edges.map (Sym2.map Fin.val) := by
    obtain ⟨x, t, hx, hc, hr⟩ := realize_trace hw d _ _ (good k).2.2
    have : x = d := Fin.ext hx
    subst x
    exact ⟨t, hc, hr⟩
  choose walks hcost hhits using realize
  have assign (j : Fin i.2.1.length) : ∃ k, Covers d.val (trip k) (i.2.1.get j) := by
    obtain ⟨r, hr, he⟩ := hcov _ (List.get_mem _ j)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨k, he⟩
  choose serve hs using assign
  refine ⟨hw, d, rfl, _, walks, serve, fun j hp => ?_, fun k => ?_, ?_⟩
  · exact hhits _ _ ((hs j).2.resolve_left hp.ne')
  · let f := label ∘ i.2.1.get
    have inj : Function.Injective f := by
      have hn : (List.ofFn fun j => (f j).2).Nodup := by
        change (List.ofFn ((fun e : Road => (e.1, e.2.1)) ∘ i.2.1.get)).Nodup
        rw [← List.map_ofFn, List.ofFn_get]
        exact hw.1.1
      intro j l he
      have h' := hn.get_inj_iff (i := j.cast (List.length_ofFn.symm))
        (j := l.cast (List.length_ofFn.symm))
      simpa using h'.mp (by simpa using congrArg Prod.snd he)
    refine (demand_bound f inj _ (trip k).2.2.1 ?_).trans ?_
    · intro j hj
      rw [← (Finset.mem_filter.mp hj).2]
      exact (hs j).1
    · rw [balance_sum _ rfl _ _ (good k).2.1]
      exact (good k).1
  · change ∑ k, fare (walks k) ≤ _
    simp_rw [hcost]
    have he := balance_sum _ rfl _ _ hbills
    rw [← he] at hb
    rw [← List.sum_ofFn, show (fun k => (trip k).1) = (fun p : ℕ × Trip => p.2.1) ∘
      c.2.2.get from rfl, ← List.map_ofFn, List.ofFn_get]
    exact hb

/-! ### Shortening and recording a route -/

theorem road_count (w : (Graph i).Walk u v) : w.edges.toFinset.card ≤ i.2.1.length := by
  let project := Sym2.map (Fin.val : Fin i.1 → ℕ)
  let roads := i.2.1.map (fun e => s(e.1, e.2.1))
  have sub : w.edges.toFinset.image project ⊆ roads.toFinset := by
    intro r hr
    obtain ⟨⟨x, y⟩, he, rfl⟩ := Finset.mem_image.mp hr
    have ha : (Graph i).Adj x y := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
    obtain ⟨e, h, heq, -⟩ := road_of_adj ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, h, heq.symm⟩)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le roads)
  rw [Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective)] at hc
  simpa [roads] using hc

-- In the right-to-left scan the suffix covers all edges seen. Only the prefix can still
-- change; keep it a path at every step, so finalizing it costs at most one edge per road.
theorem compress_split (w : (Graph i).Walk u v) :
    ∃ x, ∃ p : (Graph i).Walk u x, ∃ q : (Graph i).Walk x v,
      p.IsPath ∧ (p.edges ++ q.edges).Sublist w.edges ∧ w.edges ⊆ q.edges ∧
      q.length ≤ w.edges.toFinset.card * (i.2.1.length + 1) := by
  induction w with
  | nil => exact ⟨_, .nil, .nil, by simp, .refl _, by simp, by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨x, p, q, hp, hs, he, hl⟩ := ih
    rw [edges_cons]
    by_cases hit : s(a, b) ∈ w.edges
    · refine ⟨x, (cons h p).bypass, q, bypass_isPath _, ?_,
        List.cons_subset.mpr ⟨he hit, he⟩, by simpa [hit] using hl⟩
      exact ((cons h p).edges_bypass_sublist_edges.append_right _).trans (hs.cons_cons _)
    · refine ⟨a, .nil, cons h (p.append q), by simp, ?_, ?_, ?_⟩
      · simpa only [edges_nil, List.nil_append, edges_cons, edges_append] using hs.cons_cons s(a, b)
      · rw [edges_cons, edges_append]
        exact List.cons_subset_cons _ (fun _ hm => List.mem_append_right _ (he hm))
      · have hlen := road_count p
        rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, length_edges] at hlen
        rw [length_cons, length_append, List.toFinset_cons,
          Finset.card_insert_of_notMem (by simpa using hit), Nat.add_mul]
        omega

theorem compress (w : (Graph i).Walk u v) :
    ∃ t : (Graph i).Walk u v, fare t ≤ fare w ∧ t.length ≤ (i.2.1.length + 1) ^ 2 ∧
      w.edges.map (Sym2.map Fin.val) ⊆ t.edges.map (Sym2.map Fin.val) := by
  obtain ⟨x, p, q, hp, hs, he, hl⟩ := compress_split w
  refine ⟨p.append q, ?_, ?_, ?_⟩
  · unfold fare
    rw [edges_append]
    exact (hs.map _).sum_le_sum fun _ _ => Nat.zero_le _
  · have hlen := road_count p
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, length_edges] at hlen
    have hq := hl.trans (Nat.mul_le_mul_right _ (road_count w))
    rw [length_append, pow_two, Nat.add_mul]
    omega
  · rw [edges_append]
    exact List.map_subset _ (fun _ hm => List.mem_append_right _ (he hm))

theorem record_walk (w : (Graph i).Walk u v) :
    ∃ xs : List Stop, Adjacent (Move i.2.1) (u.val, fare w) xs (v.val, 0) ∧
      (∀ r ∈ w.edges.map (Sym2.map Fin.val), Crosses r (u.val, fare w) xs (v.val, 0)) ∧
      xs.length = w.length ∧ ∀ a ∈ xs, a.1 < i.1 ∧ a.2 ≤ fare w := by
  induction w with
  | nil => exact ⟨[], (adjacent_nil ..).mpr (.inl ⟨rfl, rfl⟩), by simp, rfl, by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨xs, hs, hr, hn, hb⟩ := ih
    obtain ⟨e, he, heq, hc⟩ := road_of_adj h
    have hadd : fare (cons h w) = edgeCost i s(a, b) + fare w := rfl
    refine ⟨(b.val, fare w) :: xs, (adjacent_cons ..).mpr ⟨?_, hs⟩, ?_, by simp [hn], ?_⟩
    · exact .inr ⟨e, he, heq, by rw [← hc]; rfl⟩
    · intro r hmem hno
      obtain ⟨hn, ht⟩ := (adjacent_cons ..).mp hno
      rw [edges_cons, List.map_cons, List.mem_cons] at hmem
      exact hmem.elim (fun he' => hn ⟨fun hab => h.ne (Fin.ext hab), he'⟩) (fun hm => hr _ hm ht)
    · intro y hy
      rw [hadd]
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨b.isLt, Nat.le_add_left _ _⟩
      · exact ⟨(hb y hm).1, (hb y hm).2.trans (Nat.le_add_left _ _)⟩

/-! ### Building a short manifest -/

def InputBounds (i : CapacitatedArcRoutingInstance) (n : ℕ) : Prop :=
  i.2.1.length ≤ n ∧ i.1.size ≤ n + 1 ∧ i.2.2.2.1.size ≤ n + 1 ∧ i.2.2.2.2.size ≤ n + 1

theorem input_bounds {x : List Bool} (hx : bitDecode x = some i) : InputBounds i x.length := by
  obtain ⟨n, E, d, W, B⟩ := i
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨-, h₂⟩ := decode_pair_fields h₁
  obtain ⟨-, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hW, hB⟩ := decode_pair_fields h₃
  have bound {b : List Bool} {k : ℕ} (h : bitDecode b = some k) : k.size ≤ b.length + 1 :=
    (Option.some.inj (show some (decodeNat b) = some k from h)) ▸ size_decodeNat_le b
  have := length_frames x
  have := length_frames (afterFrame x)
  have := length_frames (afterFrame (afterFrame x))
  have := length_frames (afterFrame (afterFrame (afterFrame x)))
  have := bound hn
  have := bound hW
  have := bound hB
  exact ⟨decoded_middle_list_length_le hx, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

theorem pair_bits {β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

theorem stop_bits {n : ℕ} (a : Stop) (ha : a.1.size ≤ n + 1) (hb : a.2.size ≤ n + 1) :
    (bitEncode a).length ≤ 4 * (n + 1) := by
  change (bitEncode (a.1, a.2)).length ≤ _
  rw [pair_bits, BinaryNatEncoding.bitEncode_nat,
    BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.bitEncode_nat,
    BinaryNatEncoding.length_encodeNat]
  omega

variable {n : ℕ}

theorem trip_bits (hn : InputBounds i n) (hw : WellFormed i) {cost load : ℕ}
    (hc : cost ≤ i.2.2.2.2) (hl : load ≤ i.2.2.2.1)
    {rows : Account Service} (hr : rows.length ≤ n)
    (hs : ∀ r ∈ rows, r.1 ≤ load ∧ r.2.1 ≤ load ∧ ∃ e ∈ i.2.1, r.2 = label e)
    {xs : List Stop} (hx : xs.length ≤ (n + 1) ^ 2)
    (hy : ∀ a ∈ xs, a.1 < i.1 ∧ a.2 ≤ cost) :
    (bitEncode (cost, load, rows, xs)).length ≤ 64 * (n + 1) ^ 3 := by
  have hcost := (Nat.size_le_size hc).trans hn.2.2.2
  have hload := (Nat.size_le_size hl).trans hn.2.2.1
  have hxs := (length_encode_list_le xs (4 * (n + 1)) (by
    intro a ha
    exact stop_bits a ((Nat.size_le_size (hy _ ha).1.le).trans hn.2.1)
      ((Nat.size_le_size (hy _ ha).2).trans hcost))).trans (Nat.mul_le_mul_right _ hx)
  have hrows := (length_encode_list_le rows (10 * (n + 1)) (by
    intro r hm
    obtain ⟨h₁, h₂, e, he, h₃⟩ := hs r hm
    have hu := hw.1.2 e he
    have hb := stop_bits (n := n) (e.1, e.2.1) ((Nat.size_le_size hu.1.le).trans hn.2.1)
      ((Nat.size_le_size hu.2.1.le).trans hn.2.1)
    have h₄ := (Nat.size_le_size h₁).trans hload
    have h₅ := (Nat.size_le_size h₂).trans hload
    rw [h₃] at h₅
    change e.2.2.2.size ≤ n + 1 at h₅
    change (bitEncode (r.1, r.2)).length ≤ _
    rw [h₃, label, pair_bits, pair_bits e.2.2.2]
    simp only [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
    omega)).trans (Nat.mul_le_mul_right _ hr)
  simp only [pair_bits, BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
  nlinarith

theorem make_trip (hn : InputBounds i n) (hw : WellFormed i) (d : Fin i.1)
    (hd : d.val = i.2.2.1) (w : (Graph i).Walk d d) (s : Finset (Fin i.2.1.length))
    (hc : fare w ≤ i.2.2.2.2) (hl : ∑ j ∈ s, (i.2.1.get j).2.2.2 ≤ i.2.2.2.1)
    (hh : ∀ j ∈ s, 0 < (i.2.1.get j).2.2.2 →
      s((i.2.1.get j).1, (i.2.1.get j).2.1) ∈ w.edges.map (Sym2.map Fin.val)) :
    ∃ t : Trip, ValidTrip i t ∧ t.1 ≤ fare w ∧ (bitEncode t).length ≤ 64 * (n + 1) ^ 3 ∧
      ∀ j ∈ s, Covers i.2.2.1 t (i.2.1.get j) := by
  obtain ⟨q, hcost, hlen, hsub⟩ := compress w
  obtain ⟨xs, hx, hr, he, hb⟩ := record_walk q
  let f := label ∘ i.2.1.get
  let jobs := s.toList.map f
  let load := (jobs.map Prod.fst).sum
  have hload : load ≤ i.2.2.2.1 := by
    unfold load jobs
    rw [List.map_map, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset]
    exact hl
  obtain ⟨rows, hrows, hbal, hle⟩ := make_account (α := Service) Prod.fst rfl jobs
  refine ⟨(fare q, load, rows, xs), ⟨hload, hbal, by rw [← hd]; exact hx⟩, hcost, ?_, ?_⟩
  · apply trip_bits hn hw (hcost.trans hc) hload _ _ _ hb
    · have := congrArg List.length hrows
      simp only [jobs, List.length_map, Finset.length_toList] at this
      rw [this]
      exact (Finset.card_le_univ s).trans (by simpa using hn.1)
    · intro r hm
      have hj : r.2 ∈ jobs := hrows ▸ List.mem_map_of_mem (f := Prod.snd) hm
      obtain ⟨j, -, hj'⟩ := List.mem_map.mp hj
      exact ⟨hle _ hm, List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := Prod.fst) hj), _, List.get_mem _ j, hj'.symm⟩
    · exact he.le.trans (hlen.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hn.1) _))
  · intro j hj
    constructor
    · suffices f j ∈ rows.map Prod.snd from List.mem_map.mp this
      rw [hrows]
      exact List.mem_map_of_mem (f := f) (Finset.mem_toList.mpr hj)
    · rw [← hd]
      exact or_iff_not_imp_left.mpr fun h => hr _ (hsub (hh j hj (Nat.pos_of_ne_zero h)))

theorem manifest_bits (hn : InputBounds i n) (hw : WellFormed i) {total : ℕ}
    (hc : total ≤ i.2.2.2.2) {rows : Account Trip} (hr : rows.length ≤ n)
    (hs : ∀ r ∈ rows, r.1 ≤ total ∧ (bitEncode r.2).length ≤ 64 * (n + 1) ^ 3) :
    (bitEncode (endpoints i, total, rows)).length ≤ 200 * (n + 1) ^ 4 := by
  have ht := (Nat.size_le_size hc).trans hn.2.2.2
  have ep := (length_encode_list_le (endpoints i) (4 * (n + 1)) (by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hu := hw.1.2 e he
    exact stop_bits _ ((Nat.size_le_size hu.1.le).trans hn.2.1)
      ((Nat.size_le_size hu.2.1.le).trans hn.2.1))).trans
    (Nat.mul_le_mul_right _ (show (endpoints i).length ≤ n by simpa [endpoints] using hn.1))
  have er := (length_encode_list_le rows (70 * (n + 1) ^ 3) (by
    intro r hm
    have h₁ := (Nat.size_le_size (hs _ hm).1).trans ht
    have h₂ := (hs _ hm).2
    change (bitEncode (r.1, r.2)).length ≤ _
    rw [pair_bits, BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
    nlinarith)).trans (Nat.mul_le_mul_right _ hr)
  simp only [pair_bits, BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
  nlinarith

-- Keep only vehicles in the image of the assignment and shorten each walk between the
-- last traversals of distinct edges. Both the vehicle count and the walk lengths are
-- bounded in terms of the number of listed edges, not the binary vertex count.
theorem accept_complete (hn : InputBounds i n) (hw : WellFormed i)
    (hf : CapacitatedArcRoutingFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ 200 * (n + 1) ^ 4 := by
  obtain ⟨d, hd, m, C, s, hh, hl, hb⟩ := hf
  change ∑ k, fare (C k) ≤ _ at hb
  let group (k : Fin m) := Finset.univ.filter (fun j => s j = k)
  have plan (k) := make_trip hn hw d hd (C k) (group k)
    ((Finset.single_le_sum (f := fun l => fare (C l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans hb) (hl k) (by
        intro j hj hp
        rw [← (Finset.mem_filter.mp hj).2]
        exact hh j hp)
  choose t ht hcost hbits hcov using plan
  let used := Finset.univ.image s
  let trips := used.toList.map t
  let total := (trips.map Prod.fst).sum
  have htotal : total ≤ i.2.2.2.2 := by
    unfold total trips
    rw [List.map_map, ← List.sum_toFinset _ used.nodup_toList, Finset.toList_toFinset]
    exact (Finset.sum_le_sum (fun k _ => hcost k)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)).trans hb)
  obtain ⟨rows, he, hbills, hle⟩ := make_account (α := Trip) Prod.fst rfl trips
  have mem (r) (hr : r ∈ rows) : ∃ k, t k = r.2 := by
    have hm : r.2 ∈ trips := he ▸ List.mem_map_of_mem (f := Prod.snd) hr
    obtain ⟨k, -, hk⟩ := List.mem_map.mp hm
    exact ⟨k, hk⟩
  refine ⟨(endpoints i, total, rows), ⟨rfl, hw, htotal, hbills, ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨k, hk⟩ := mem r hr
    rw [← hk]
    exact ht k
  · intro e hem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hem
    have hm : t (s j) ∈ rows.map Prod.snd := by
      rw [he]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_image_of_mem _
        (Finset.mem_univ j)))
    obtain ⟨r, hr, hr'⟩ := List.mem_map.mp hm
    exact ⟨r, hr, hr' ▸ hcov (s j) j (by simp [group])⟩
  · apply manifest_bits hn hw htotal
    · have h := congrArg List.length he
      simp only [trips, List.length_map, Finset.length_toList] at h
      rw [h]
      exact Finset.card_image_le.trans (by simpa using hn.1)
    · intro r hr
      obtain ⟨k, hk⟩ := mem r hr
      exact ⟨hle _ hr, hk ▸ hbits k⟩

/-! ### Compiling the checks to frame scans

The context of a scan consists of the original data and any rows selected by enclosing
scans. A payload need only decode to the right value; it need not be a canonical encoding.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open KAnonymity (bitDecode_pair bitDecode_list_iff)

variable {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]

structure Payload (f : X → Y) where
  read : Bits → Bits
  fast : IsPolyTime read
  correct : ∀ {b x}, bitDecode b = some x → bitDecode (read b) = some (f x)

structure Scan (P : X → Prop) where
  run : Bits → Bool
  fast : IsPolyTime run
  correct : ∀ {b x}, bitDecode b = some x → (run b = true ↔ P x)

def source (X : Type) [BitstringEncoding X] : Payload (fun x : X => x) :=
  ⟨id, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun h => h⟩

def fixed (y : Y) : Payload (fun _ : X => y) :=
  ⟨_, polyConst (bitEncode y), fun _ => bitDecode_bitEncode y⟩

variable {f : X → Y} {g : X → Z} {p : X → Y × Z} {l : X → List Y} {m : X → List Z}
  {P Q : X → Prop} {a b c : X → ℕ}

def Payload.left (u : Payload p) : Payload fun x => (p x).1 :=
  ⟨_, u.fast.comp polyFirstFrame, fun h => (decode_pair_fields (u.correct h)).1⟩

def Payload.right (u : Payload p) : Payload fun x => (p x).2 :=
  ⟨_, u.fast.comp polyAfterFrame, fun h => (decode_pair_fields (u.correct h)).2⟩

def Payload.outer (u : Payload f) (Z : Type) [BitstringEncoding Z] :
    Payload fun x : X × Z => f x.1 :=
  ⟨_, polyFirstFrame.comp u.fast, fun h => u.correct (decode_pair_fields h).1⟩

def Payload.pair (u : Payload f) (v : Payload g) : Payload fun x => (f x, g x) :=
  ⟨_, polyPack u.fast v.fast, fun h => by
    simp only [bitDecode_pair, u.correct h, v.correct h, Option.bind_some, Option.map_some]⟩

def Payload.prepend (u : Payload l) (v : Payload f) : Payload fun x => f x :: l x :=
  ⟨_, polyPack v.fast u.fast, fun h => by
    simp only [decode_list_delimit, v.correct h, u.correct h, Option.bind_some, Option.map_some]⟩

def Payload.finish (u : Payload l) (v : Payload f) : Payload fun x => l x ++ [f x] := by
  refine ⟨_, polyAppend u.fast (v.fast.comp polyDelimit), ?_⟩
  intro s x h
  obtain ⟨bs, he, hr⟩ := (bitDecode_list_iff ..).mp (u.correct h)
  apply (bitDecode_list_iff ..).mpr
  exact ⟨bs ++ [v.read s], by simp [he], List.rel_append hr (.cons (v.correct h) .nil)⟩

def Scan.replace (u : Scan P) (h : ∀ x, P x ↔ Q x) : Scan Q :=
  ⟨u.run, u.fast, fun hx => (u.correct hx).trans (h _)⟩

def Scan.both (u : Scan P) (v : Scan Q) : Scan fun x => P x ∧ Q x :=
  ⟨_, combine Bool.and u.fast v.fast, fun h => by simp [u.correct h, v.correct h]⟩

def Scan.either (u : Scan P) (v : Scan Q) : Scan fun x => P x ∨ Q x :=
  ⟨_, combine Bool.or u.fast v.fast, fun h => by simp [u.correct h, v.correct h]⟩

def Scan.neg (u : Scan P) : Scan fun x => ¬P x :=
  ⟨_, polyNotB u.fast, fun h => by simp [← u.correct h]⟩

theorem Payload.value (u : Payload a) {s : Bits} {x : X} (h : bitDecode s = some x) :
    decodeNat (u.read s) = a x := Option.some.inj (u.correct h)

def Payload.equal (u : Payload a) (v : Payload b) : Scan fun x => a x = b x :=
  ⟨_, polyNatEq u.fast v.fast, fun h => by simp [u.value h, v.value h]⟩

def Payload.less (u : Payload a) (v : Payload b) : Scan fun x => a x < b x :=
  ⟨_, polyNatLt u.fast v.fast, fun h => by simp [u.value h, v.value h]⟩

def Payload.atMost (u : Payload a) (v : Payload b) : Scan fun x => a x ≤ b x :=
  (v.less u).neg.replace fun _ => not_lt

def Payload.adds (u : Payload a) (v : Payload b) (w : Payload c) :
    Scan fun x => a x + b x = c x :=
  ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd u.fast v.fast w.fast,
    fun h => by simp [u.value h, v.value h, w.value h]⟩

def Payload.each (u : Payload l) {R : X × Y → Prop} (q : Scan R) :
    Scan fun x => ∀ y ∈ l x, R (x, y) := by
  classical
  let test := fun s t => q.run (delimit s ++ t)
  refine ⟨_, polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp q.fast)
    (source X).fast u.fast, ?_⟩
  intro s x hx
  have step (t y) (hy : bitDecode t = some y) : test s t = decide (R (x, y)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact q.correct (by simp [bitDecode_pair, hx, hy])
  change allF test s (u.read s) = true ↔ _
  rw [allF_decode (u.correct hx) step]
  simp

def Payload.someRow (u : Payload l) {R : X × Y → Prop} (q : Scan R) :
    Scan fun x => ∃ y ∈ l x, R (x, y) :=
  (u.each q.neg).neg.replace fun _ => by simp

def Payload.parallel (u : Payload l) (v : Payload m) {R : X × Y × Z → Prop} (q : Scan R) :
    Scan fun x => List.Forall₂ (fun y z => R (x, y, z)) (l x) (m x) := by
  classical
  let test := fun s t r => q.run (delimit s ++ (delimit t ++ r))
  have hpack := polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
  refine ⟨_, polyAll2 (P := test) (hpack.comp q.fast) (source X).fast u.fast v.fast, ?_⟩
  intro s x hx
  have step (t r y z) (hy : bitDecode t = some y) (hz : bitDecode r = some z) :
      test s t r = decide (R (x, y, z)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact q.correct (by simp [bitDecode_pair, hx, hy, hz])
  change all2 test s (u.read s) (v.read s) = true ↔ _
  rw [all2_decode (u.correct hx) (v.correct hx) step, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

def Payload.neighbors {z : X → Y} (u : Payload l) (start : Payload f) (stop : Payload z)
    {R : X × Y × Y → Prop} (q : Scan R) :
    Scan fun x => Adjacent (fun y y' => R (x, y, y')) (f x) (l x) (z x) :=
  (u.prepend start).parallel (u.finish stop) q

def Payload.balances [Inhabited Y] {rows : X → Account (ℕ × Y)} (u : Payload rows)
    (total : Payload a) : Scan fun x => Balanced Prod.fst (a x) (rows x) := by
  let row := ℕ × ℕ × Y
  let t := (source (X × row × row)).right
  exact u.neighbors (total.pair (fixed default)) (fixed (0, default))
    (t.right.right.left.adds t.right.left t.left.left)

/-! ### The scans used by the verifier -/

variable {E : X → List Road} {d : X → ℕ} {t : X → Trip} {e : X → Road}

def sameRoad (u : Payload a) (v : Payload b) (w : Payload c) (z : Payload d) :
    Scan fun x => s(a x, b x) = s(c x, d x) :=
  (((u.equal w).both (v.equal z)).either ((u.equal z).both (v.equal w))).replace
    fun _ => Sym2.eq_iff.symm

def testMoves (roads : Payload E) (depot : Payload d) (trip : Payload t) :
    Scan fun x => Adjacent (Move (E x)) (d x, (t x).1) (t x).2.2.2 (d x, 0) := by
  let pair := (source (X × Stop × Stop)).right
  let u := pair.left
  let v := pair.right
  let edge := (source ((X × Stop × Stop) × Road)).right
  let hit := sameRoad (u.left.outer Road) (v.left.outer Road) edge.left edge.right.left
  let charge := edge.right.right.left.adds (v.right.outer Road) (u.right.outer Road)
  let rest := (u.left.equal v.left).both (u.right.equal v.right)
  exact trip.right.right.right.neighbors (depot.pair trip.left) (depot.pair (fixed 0))
    (rest.either ((roads.outer (Stop × Stop)).someRow (hit.both charge)))

def testCovers (depot : Payload d) (trip : Payload t) (edge : Payload e) :
    Scan fun x => Covers (d x) (t x) (e x) := by
  let job := (source (X × ℕ × Service)).right.right
  let g := edge.outer (ℕ × Service)
  let entry := (job.left.equal g.right.right.right).both <|
    (job.right.left.equal g.left).both (job.right.right.equal g.right.left)
  let has := trip.right.right.left.someRow (entry.replace
    (Q := fun x => x.2.2 = label (e x.1)) (by intro x; simp only [label, Prod.ext_iff]))
  let p := (source (X × Stop × Stop)).right
  let r := edge.outer (Stop × Stop)
  let same := sameRoad r.left r.right.left p.left.left p.right.left
  let miss := ((p.left.left.equal p.right.left).neg.both same).neg
  let crossed := (trip.right.right.right.neighbors (depot.pair trip.left)
    (depot.pair (fixed 0)) miss).neg
  exact has.both ((edge.right.right.right.equal (fixed 0)).either crossed)

abbrev Input := CapacitatedArcRoutingInstance × Manifest

def testSchedules : Scan fun x : Input => x.2.2.1 ≤ x.1.2.2.2.2 ∧
    Balanced Prod.fst x.2.2.1 x.2.2.2 ∧ (∀ r ∈ x.2.2.2, ValidTrip x.1 r.2) ∧
      ∀ e ∈ x.1.2.1, ∃ r ∈ x.2.2.2, Covers x.1.2.2.1 r.2 e := by
  let input := source Input
  let total := input.right.right.left
  let rows := input.right.right.right
  let rest := input.left.right.right
  let ctx := source (Input × ℕ × Trip)
  let trip := ctx.right.right
  let valid := (trip.right.left.atMost (rest.right.left.outer (ℕ × Trip))).both <|
    (trip.right.right.left.balances trip.right.left).both <|
      testMoves ctx.left.left.right.left ctx.left.left.right.right.left trip
  let search := source ((Input × Road) × ℕ × Trip)
  let covers := testCovers search.left.left.left.right.right.left search.right.right
    search.left.right
  exact (total.atMost rest.right.right).both <| (rows.balances total).both <|
    (rows.each valid).both (input.left.right.left.each ((rows.outer Road).someRow covers))

-- The endpoint projection lets us reuse the distinct-pairs test even on noncanonical data.
noncomputable def checkInput : Scan fun x : Input => Accept x.1 x.2 := by
  let sourceData := source Input
  let pairs := sourceData.right.left
  let roads := sourceData.left.right.left
  let row := (source (Input × Road × Stop)).right
  let matching := roads.parallel pairs <| (row.left.left.equal row.right.left).both
    (row.left.right.left.equal row.right.right)
  let projection := matching.replace (Q := fun x => x.2.1 = endpoints x.1) (by
    intro x
    rw [eq_comm, ← List.forall₂_eq_eq_eq, endpoints, List.forall₂_map_left_iff]
    simp only [Prod.ext_iff])
  have distinct := MinimumEquivalentDigraph.exists_polyNodupPairs
  let nodup : Scan fun x : Input => x.2.1.Nodup :=
    ⟨_, pairs.fast.comp distinct.choose_spec.1,
      fun h => distinct.choose_spec.2 _ _ (pairs.correct h)⟩
  let ctx := source (Input × Road)
  let n := ctx.left.left.left
  let u := ctx.right.left
  let v := ctx.right.right.left
  let back := (source ((Input × Road) × Stop)).right
  let reverse := (ctx.left.right.left.someRow ((back.left.equal (v.outer Stop)).both
    (back.right.equal (u.outer Stop)))).neg
  let valid := roads.each <| (u.less n).both <| (v.less n).both <| (u.equal v).neg.both reverse
  let depot := sourceData.left.right.right.left.less sourceData.left.left
  refine (projection.both (((nodup.both valid).both depot).both testSchedules)).replace ?_
  intro x
  unfold Accept WellFormed
  apply and_congr_right
  intro he
  have rev (l : List Stop) (a b : ℕ) : (∃ p ∈ l, p.1 = a ∧ p.2 = b) ↔ (a, b) ∈ l := by
    constructor
    · rintro ⟨p, hp, rfl, rfl⟩
      exact hp
    · exact fun h => ⟨_, h, rfl, rfl⟩
  simp only [he, ne_eq, rev]

-- Reject undecodable strings before using the semantics of the scans.
noncomputable def verifyRoutes (p : Bits × Bits) :=
  let s := delimit p.1 ++ p.2
  (bitDecode (α := Input) s).isSome && checkInput.run s

theorem polyRoutes : IsPolyTime verifyRoutes := by
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have triple := polyDecodable_prod nat pair
  have entries := polyDecodable_list (polyDecodable_prod nat triple)
  have trip := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod entries (polyDecodable_list pair)))
  have dec : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod nat (polyDecodable_prod entries triple))
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_prod nat
      (polyDecodable_list (polyDecodable_prod nat trip))))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (combine Bool.and (dec _ h) (h.comp checkInput.fast)) ?_
  rintro ⟨x, y⟩
  simp only [show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verifyRoutes]

theorem verify_iff (x y : Bits) : verifyRoutes (x, y) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode y = some c ∧ Accept i c := by
  simp only [verifyRoutes, Bool.and_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨i, c⟩, h⟩, hv⟩
    obtain ⟨hx, hy⟩ := decode_pair_fields h
    exact ⟨i, c, by simpa using hx, by simpa using hy, (checkInput.correct h).mp hv⟩
  · rintro ⟨i, c, hx, hy, ha⟩
    have h : bitDecode (delimit x ++ y) = some (i, c) := by simp [bitDecode_pair, hx, hy]
    exact ⟨⟨_, h⟩, (checkInput.correct h).mpr ha⟩

end CarpProof

open CarpProof

/-- **CAPACITATED ARC ROUTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem capacitatedArcRouting_mem_NP :
    capacitatedArcRoutingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 4, verifyRoutes, polyRoutes, fun x => ?_⟩
  cases hx : bitDecode (α := CapacitatedArcRoutingInstance) x with
  | none => simp [capacitatedArcRoutingDec, hx, verify_iff]
  | some i =>
    simp only [capacitatedArcRoutingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, h, hb⟩ := accept_complete (input_bounds hx) hw hf
      exact ⟨bitEncode c, by simpa using hb, (verify_iff ..).mpr
        ⟨i, c, hx, bitDecode_bitEncode c, h⟩⟩
    · rintro ⟨y, -, hy⟩
      obtain ⟨j, c, hj, -, h⟩ := (verify_iff ..).mp hy
      exact Option.some.inj (hj.symm.trans hx) ▸ accept_sound h

end MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting
