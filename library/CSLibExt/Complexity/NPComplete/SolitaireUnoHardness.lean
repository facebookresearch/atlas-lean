/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SolitaireUnoDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to SOLITAIRE UNO

The reduction preserves the answer on all bit strings, including malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SolitaireUno

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

private structure Input where
  s : ℕ
  t : ℕ
  n : ℕ
  arc : ℕ → ℕ → Bool

private def graph (s t n : ℕ) (es : Edges) : Input :=
  ⟨s, t, n, fun i j => decide ((i, j) ∈ es)⟩

private inductive Slot where
  | a (k : ℕ) | b (k : ℕ) | c (k : ℕ)
  | x (k : ℕ) | y (k : ℕ) | z (k : ℕ)
  | cap
  deriving DecidableEq

private inductive Site where
  | tip (d : Bool)
  | center (i : ℕ)
  | wing (d : Bool) (i : ℕ) (u : Slot)
  deriving DecidableEq

open Slot Site

private def cell (k : ℕ) := [a k, b k, c k, x k, y k, z k]

private def slots (n : ℕ) := (List.range (n + 1)).flatMap cell ++ [cap]

private def cluster (n i : ℕ) : List Site :=
  (slots n).map (wing false i) ++ [center i] ++ (slots n).map (wing true i)

private def sites (n : ℕ) : List Site :=
  tip false :: tip true :: (List.range n).flatMap (cluster n)

private def terminal (g : Input) (d : Bool) := if d then g.t else g.s

private def outlet (g : Input) (d : Bool) (i : ℕ) : ℕ → List Site
  | 0 => if i = terminal g d then [tip d] else []
  | j + 1 => if (if d then g.arc i j else g.arc j i) then [wing (!d) j (c (i + 1))] else []

private def adj (g : Input) : Site → List Site
  | tip d => [wing d (terminal g d) (c 0)]
  | center i => [wing false i (a 0), wing true i (a 0)]
  | wing d i u =>
    let w := wing d i
    match u with
    | a k => [w (x k), w (y k), if k = 0 then center i else w (z (k - 1))]
    | b k => [w (x k), w (y k)] ++ if k = 0 then [] else [w (x (k - 1))]
    | c k => [w (y k), w (z k)] ++ outlet g d i k
    | x k => [w (a k), w (b k), w (if k = g.n then cap else b (k + 1))]
    | y k => [w (a k), w (b k), w (c k)]
    | z k => [w (c k), w (if k = g.n then cap else a (k + 1))]
    | cap => [w (x g.n), w (z g.n)]

private def linked (g : Input) (v w : Site) : Prop := w ∈ adj g v ∧ v ∈ adj g w

private def visit (g : Input) : Prop :=
  ∃ p, List.Perm p (sites g.n) ∧ p.IsChain (linked g)

open Nat (pair)

private def tag : Slot → ℕ
  | cap => 0
  | a k => 6 * k + 1
  | b k => 6 * k + 2
  | c k => 6 * k + 3
  | x k => 6 * k + 4
  | y k => 6 * k + 5
  | z k => 6 * k + 6

private def label : Site → ℕ
  | tip d => d.toNat + 1
  | center i => 3 * i + 3
  | wing d i u => 3 * pair i (tag u) + d.toNat + 4

private def number (i j : ℕ) := pair (min i j) (max i j) + 1

private def card (e : Site × Site) := (label e.1, number (label e.1) (label e.2))

private def hand (g : Input) (v : Site) := (adj g v).map (Prod.mk v)

private def deck (g : Input) := (sites g.n).flatMap (hand g)

private def bound (n : ℕ) := 3 * pair n (6 * n + 6) + 5

private def deal (g : Input) : SolitaireUnoInstance :=
  (bound g.n, pair (bound g.n) (bound g.n) + 1, (deck g).map card)

private theorem pair_mono {i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l) : pair i j ≤ pair k l := by
  exact le_trans (show pair i j ≤ pair k j by
    rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left _ h).le) (by
      rcases hj.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (Nat.pair_lt_pair_right _ h).le)

private theorem tag_inj : Function.Injective tag := by
  intro u v h
  cases u <;> cases v <;> simp [tag] at h ⊢ <;> omega

private theorem label_inj : Function.Injective label := by
  intro u v h
  cases u <;> cases v <;> simp only [label, Site.center.injEq] at h ⊢
  case wing.wing d i u e j v =>
    have hd : d.toNat ≤ 1 := by cases d <;> decide
    have he : e.toNat ≤ 1 := by cases e <;> decide
    have hpair : pair i (tag u) = pair j (tag v) := by omega
    obtain ⟨rfl, h'⟩ := Nat.pair_eq_pair.mp hpair
    obtain rfl := tag_inj h'
    cases d <;> cases e <;> simp_all
  case tip.tip d e => cases d <;> cases e <;> simp_all
  case tip.center d i => cases d <;> simp at h
  case center.tip i d => cases d <;> simp at h
  case tip.wing d e i u => cases d <;> simp at h
  case wing.tip d i u e => cases e <;> simp at h
  case center.wing i d j u => cases d <;> simp at h <;> omega
  case wing.center d i u j => cases d <;> simp at h <;> omega
  case center.center => omega

private theorem label_bound {n i : ℕ} (hi : i < n) (d : Bool) {u : Slot}
    (hu : tag u ≤ 6 * n + 6) : label (wing d i u) ≤ bound n := by
  have := pair_mono hi.le hu
  cases d <;> simp only [bound, label, Bool.toNat_true, Bool.toNat_false] <;> omega

private theorem label_pos (v : Site) : 0 < label v := by cases v <;> simp [label]

private theorem cell_labels {g : Input} {i k : ℕ} (hi : i < g.n) (hk : k ≤ g.n) (d : Bool)
    {u : Slot} (hu : u ∈ cell k) :
    label (wing d i u) ≤ bound g.n ∧ ∀ w ∈ adj g (wing d i u), label w ≤ bound g.n := by
  have hc : label (center i) ≤ bound g.n := by
    have := Nat.left_le_pair g.n (6 * g.n + 6)
    simp only [label, bound]
    omega
  have ht (e : Bool) : label (tip e) ≤ bound g.n := by cases e <;> simp [label, bound]
  simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨label_bound hi d (by simp only [tag]; omega), ?_⟩
    simp only [adj, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
  case inr.inr.inl =>
    refine ⟨⟨label_bound hi d (by simp only [tag]; omega),
      label_bound hi d (by simp only [tag]; omega)⟩, ?_⟩
    cases k with
    | zero => simp [outlet, ht]
    | succ j =>
      have h := label_bound (show j < g.n by omega) (!d) (u := c (i + 1)) (by
        simp only [tag]; omega)
      simp [outlet, h]
  all_goals
    try split_ifs
    all_goals
      try simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      repeat' first
        | apply And.intro
        | exact hc
        | exact label_bound hi d (by simp only [tag]; omega)

private theorem site_labels {g : Input} (hs : g.s < g.n) (ht : g.t < g.n)
    {v : Site} (hv : v ∈ sites g.n) :
    label v ≤ bound g.n ∧ ∀ w ∈ adj g v, label w ≤ bound g.n := by
  have hl (d : Bool) : label (tip d) ≤ bound g.n ∧
      ∀ w ∈ adj g (tip d), label w ≤ bound g.n := by
    simp only [adj, List.forall_mem_singleton]
    exact ⟨by cases d <;> simp [label, bound],
      label_bound (by unfold terminal; split <;> assumption) d (by simp [tag])⟩
  simp only [sites, cluster, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨i, hi, hv⟩
  · exact hl _
  · exact hl _
  have hw (d : Bool) (u : Slot) (hu : u ∈ slots g.n) : label (wing d i u) ≤ bound g.n ∧
      ∀ w ∈ adj g (wing d i u), label w ≤ bound g.n := by
    simp only [slots, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hu
    rcases hu with ⟨k, hk, hu⟩ | rfl
    · exact cell_labels hi (by omega) d hu
    · simp only [adj, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨label_bound hi d (by simp [tag]), label_bound hi d (by simp [tag]),
        label_bound hi d (by simp [tag])⟩
  rcases hv with (⟨u, hu, rfl⟩ | rfl) | ⟨u, hu, rfl⟩
  · exact hw _ _ hu
  · simp only [adj, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    have := Nat.left_le_pair g.n (6 * g.n + 6)
    exact ⟨by simp only [label, bound]; omega, label_bound hi false (by simp [tag]),
      label_bound hi true (by simp [tag])⟩
  · exact hw _ _ hu

private theorem deal_wf {s t n : ℕ} {es : Edges} (hs : s < n) (ht : t < n) :
    WellFormed (deal (graph s t n es)) := by
  apply (wellFormed_iff _).mpr
  rintro _ h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
  obtain ⟨h₁, h₂⟩ := site_labels (g := graph s t n es) hs ht hv
  exact ⟨label_pos v, h₁, Nat.succ_pos _, Nat.succ_le_succ
    (pair_mono ((min_le_left _ _).trans h₁) (max_le h₁ (h₂ _ hw)))⟩

/-! ### Incidences as cards -/

private theorem nodup_slots (n : ℕ) : (slots n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨fun k _ => by simp [cell], ?_⟩, by simp, ?_⟩
  · apply List.nodup_range.pairwise_of_forall_ne
    intro i _ j _ h
    change List.Disjoint (cell i) (cell j)
    simp [cell, List.disjoint_left, h]
  · rintro v hv w hw rfl
    obtain rfl := List.mem_singleton.mp hw
    simp [cell] at hv

private theorem nodup_sites (n : ℕ) : (sites n).Nodup := by
  have hw (i : ℕ) (d : Bool) : ((slots n).map (wing d i)).Nodup :=
    (nodup_slots n).map (by intro u v h; simpa using h)
  have hc (i : ℕ) : (cluster n i).Nodup := by
    simp [cluster, List.nodup_append, hw]
  have hg : ((List.range n).flatMap (cluster n)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => hc i, List.nodup_range.pairwise_of_forall_ne ?_⟩
    intro i _ j _ h
    change List.Disjoint (cluster n i) (cluster n j)
    apply List.disjoint_left.mpr
    intro v hi hj
    simp only [cluster, List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
      List.mem_map, List.mem_cons] at hi
    rcases hi with ⟨u, _, rfl⟩ | rfl | ⟨u, _, rfl⟩ <;> simp [cluster, h, Ne.symm h] at hj
  simp only [sites, List.nodup_cons, hg, and_true]
  simp [cluster]

private theorem local_degree (g : Input) (v : Site) :
    (adj g v).Nodup ∧ (adj g v).length ≤ 3 ∧ adj g v ≠ [] := by
  cases v with
  | tip | center => simp [adj]
  | wing d i u =>
    cases u with
    | cap | y => simp [adj]
    | a k | x k | z k => simp only [adj]; split <;> simp_all
    | b k => simp only [adj]; split <;> simp_all; omega
    | c k => cases k <;> simp only [adj, outlet] <;> split_ifs <;> simp

private theorem nodup_deck (g : Input) : (deck g).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => (local_degree g v).1.map (by intro u w h; simpa using h),
    (nodup_sites g.n).pairwise_of_forall_ne ?_⟩
  intro u _ v _ h
  change List.Disjoint (hand g u) (hand g v)
  simp [List.disjoint_left, hand, Ne.symm h]

private theorem mem_deck {g : Input} {v w : Site} :
    (v, w) ∈ deck g ↔ v ∈ sites g.n ∧ w ∈ adj g v := by
  simp [deck, hand]

private theorem color_count (g : Input) (v : Site) :
    ((deck g).map Prod.fst).count v ≤ (adj g v).length := by
  have aux (vs : List Site) : ((vs.flatMap (hand g)).map Prod.fst).count v =
      vs.count v * (adj g v).length := by
    induction vs with
    | nil => simp
    | cons u vs ih =>
      rw [List.flatMap_cons, List.map_append, List.count_append, ih, List.count_cons]
      by_cases h : u = v
      · subst u
        simp [hand, List.map_map, Function.comp_def, List.map_const', Nat.add_mul, Nat.add_comm]
      · simp [hand, List.map_map, Function.comp_def, List.map_const', List.count_replicate, h]
  rw [deck, aux]
  exact (Nat.mul_le_mul_right _ (List.nodup_iff_count_le_one.mp (nodup_sites g.n) v)).trans
    (by simp)

private abbrev Mark := Site × Site

private def touch (e f : Mark) : Prop := e.1 = f.1 ∨ e = f.swap

private theorem touch_iff (e f : Mark) :
    ((card f).1 = (card e).1 ∨ (card f).2 = (card e).2) ↔ touch e f := by
  obtain ⟨u, v⟩ := e
  obtain ⟨w, z⟩ := f
  simp only [card, number, Nat.succ.injEq, Nat.pair_eq_pair, touch, Prod.swap_prod_mk,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · exact .inl (label_inj h.symm)
    by_cases h : label u = label w
    · exact .inl (label_inj h)
    exact .inr ⟨label_inj (by omega), label_inj (by omega)⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨min_comm _ _, max_comm _ _⟩

private def runs {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [u] => [u]
  | u :: v :: l => if u = v then runs (v :: l) else u :: runs (v :: l)

private theorem runs_head {α : Type} [DecidableEq α] (l : List α) :
    (runs l).head? = l.head? := by
  induction l with
  | nil => rfl
  | cons u l ih => cases l <;> simp [runs]; split <;> simp_all

private theorem mem_runs {α : Type} [DecidableEq α] (v : α) (l : List α) :
    v ∈ runs l ↔ v ∈ l := by
  induction l with
  | nil => simp [runs]
  | cons u l ih =>
    cases l with
    | nil => simp [runs]
    | cons w l => rw [runs]; split <;> simp_all

private def crossings : List Site → List Mark
  | [] | [_] => []
  | u :: v :: l => (u, v) :: (v, u) :: crossings (v :: l)

private theorem cross_sublist {p : List Mark} (hd : p.Nodup) (hc : p.IsChain touch) :
    List.Sublist (crossings (runs (p.map Prod.fst))) p := by
  induction p using List.twoStepInduction with
  | nil | singleton => simp [runs, crossings]
  | cons_cons e f p ih₀ ih =>
      obtain ⟨he, hp⟩ := List.isChain_cons_cons.mp hc
      have hi := ih f (List.nodup_cons.mp hd).2 hp
      rw [List.map_cons, List.map_cons, runs]
      split
      · exact hi.cons _
      rename_i h
      obtain rfl := he.resolve_left h
      have ht : List.Sublist (crossings (runs ((f :: p).map Prod.fst))) p := by
        cases p with
        | nil => simp [runs, crossings]
        | cons z p =>
          have hf : f.1 = z.1 := (List.isChain_cons_cons.mp hp).1.resolve_right (by
            intro hz
            have := (List.nodup_cons.mp hd).1
            simp [hz] at this)
          rw [List.map_cons, List.map_cons, runs, ite_eq_left hf]
          exact ih₀ (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
            (List.isChain_cons_cons.mp hp).2
      have hh := runs_head ((f :: p).map Prod.fst)
      obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp (hh.trans (show _ = some f.1 from rfl))
      rw [List.map_cons] at hq
      rw [List.map_cons, hq] at ht
      rw [hq, crossings]
      exact (ht.cons_cons f).cons_cons f.swap

private theorem cross_count (p : List Site) (v : Site) :
    2 * p.count v = ((crossings p).map Prod.fst).count v +
      (if p.head? = some v then 1 else 0) + (if p.getLast? = some v then 1 else 0) := by
  induction p using List.twoStepInduction with
  | nil => simp [crossings]
  | singleton u => by_cases h : u = v <;> simp [h, crossings]
  | cons_cons u w l _ ih =>
    have h := ih w
    rw [crossings, List.count_cons]
    simp only [List.map_cons, List.count_cons, beq_iff_eq, List.head?_cons,
      Option.some.injEq, List.getLast?_cons_cons] at h ⊢
    omega

private theorem chain_cross {g : Input} {p : List Site} (h : crossings p ⊆ deck g) :
    p.IsChain (linked g) := by
  induction p with
  | nil => simp
  | cons u p ih =>
    cases p with
    | nil => simp
    | cons v l =>
      rw [crossings] at h
      refine List.IsChain.cons_cons ⟨(mem_deck.mp (h (by simp : (u, v) ∈ _))).2,
        (mem_deck.mp (h (by simp : (v, u) ∈ _))).2⟩ (ih ?_)
      exact fun a ha => h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))

private theorem visit_of_play {g : Input} {p : List Mark} (hp : p.Perm (deck g))
    (hc : p.IsChain touch) : visit g := by
  let q := runs (p.map Prod.fst)
  have hsub : List.Sublist (crossings q) p := cross_sublist (hp.nodup_iff.mpr (nodup_deck g)) hc
  have hm (v : Site) : v ∈ q ↔ v ∈ sites g.n := by
    unfold q
    rw [mem_runs, List.mem_map]
    constructor
    · rintro ⟨⟨u, w⟩, h, rfl⟩
      exact (mem_deck.mp (hp.mem_iff.mp h)).1
    · intro h
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (local_degree g v).2.2
      exact ⟨(v, w), hp.mem_iff.mpr (mem_deck.mpr ⟨h, hw⟩), rfl⟩
  have bound' (v : Site) : ((crossings q).map Prod.fst).count v ≤ (adj g v).length := by
    refine ((hsub.map Prod.fst).count_le v).trans ?_
    rw [(hp.map Prod.fst).count_eq]
    exact color_count g v
  have tip_end (d : Bool) : q.head? = some (tip d) ∨ q.getLast? = some (tip d) := by
    have h := cross_count q (tip d)
    have h₁ := bound' (tip d)
    have h₂ : 0 < q.count (tip d) :=
      List.count_pos_iff.mpr ((hm _).mpr (by cases d <;> simp [sites]))
    simp only [adj, List.length_singleton] at h₁
    by_contra! he
    simp only [he.1, he.2, ite_false] at h
    omega
  have hd : q.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro v
    have h := cross_count q v
    have h₁ := (bound' v).trans (local_degree g v).2.1
    by_cases hv : v = tip false ∨ v = tip true
    · have h₂ : ((crossings q).map Prod.fst).count v ≤ 1 :=
        (bound' v).trans (by rcases hv with rfl | rfl <;> simp [adj])
      split_ifs at h <;> omega
    · have he : q.head? ≠ some v ∧ q.getLast? ≠ some v := by
        have h₀ := tip_end false
        have h₂ := tip_end true
        grind
      simp only [he.1, he.2, ite_false] at h
      omega
  exact ⟨q, (List.perm_ext_iff_of_nodup hd (nodup_sites g.n)).mpr hm,
    chain_cross (fun _ h => hp.mem_iff.mp (hsub.subset h))⟩

private theorem chain_hand (g : Input) (v : Site) {p : List Mark} (hp : p.Perm (hand g v)) :
    p.IsChain touch := by
  have hh (e : Mark) (he : e ∈ p) : e.1 = v := by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp he)
    rfl
  apply List.isChain_iff_getElem.mpr
  intro i hi
  exact .inl ((hh _ (List.getElem_mem (by omega))).trans (hh _ (List.getElem_mem hi)).symm)

private theorem connect_hands {g : Input} {v w : Site} {p q : List Mark}
    (hp : p.Perm (hand g v)) (hl : p.getLast? = some (v, w)) (hq : q.IsChain touch)
    (hh : q.head? = some (w, v)) : (p ++ q).IsChain touch := by
  apply (chain_hand g v hp).append hq
  simp only [hl, hh, Option.mem_def, Option.some.injEq]
  rintro _ rfl _ rfl
  exact .inr rfl

private theorem play_tail (g : Input) (u v : Site) (l : List Site)
    (hd : (u :: v :: l).Nodup) (hc : (u :: v :: l).IsChain (linked g)) :
    ∃ p : List Mark, p.Perm ((v :: l).flatMap (hand g)) ∧ p.IsChain touch ∧
      p.head? = some (v, u) := by
  induction l generalizing u v with
  | nil =>
    have hm : (v, u) ∈ hand g v := List.mem_map.mpr ⟨_, (List.isChain_pair.mp hc).2, rfl⟩
    have hp := (List.perm_cons_erase hm).symm
    exact ⟨_, by simpa, chain_hand g v hp, rfl⟩
  | cons w l ih =>
    obtain ⟨huv, ht⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hw, hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨q, hq, ha, hh⟩ := ih v w hd' ht
    have huv' : (v, u) ∈ hand g v := List.mem_map.mpr ⟨_, huv.2, rfl⟩
    have hvw : (v, w) ∈ (hand g v).erase (v, u) := by
      rw [List.mem_erase_of_ne (by rintro h; exact hw (by simp [← Prod.mk.inj h |>.2]))]
      exact List.mem_map.mpr ⟨_, (List.isChain_cons_cons.mp ht).1.1, rfl⟩
    let r := ((hand g v).erase (v, u)).erase (v, w)
    have hp : ((v, u) :: (r ++ [(v, w)])).Perm (hand g v) := by
      apply List.Perm.trans _ (List.perm_cons_erase huv').symm
      apply List.Perm.cons
      exact List.perm_append_comm.trans (List.perm_cons_erase hvw).symm
    refine ⟨_, hp.append hq, connect_hands hp ?_ ha hh, rfl⟩
    rw [← List.cons_append, List.getLast?_append]
    rfl

private theorem play_of_visit {g : Input} (h : visit g) :
    ∃ p : List Mark, p.Perm (deck g) ∧ p.IsChain touch := by
  obtain ⟨p, hp, hc⟩ := h
  have hd := hp.nodup_iff.mpr (nodup_sites g.n)
  have hl := hp.length_eq
  cases p with
  | nil => simp [sites] at hl
  | cons v p =>
    cases p with
    | nil => simp [sites] at hl
    | cons w l =>
      obtain ⟨q, hq, ha, hh⟩ := play_tail g v w l hd hc
      have hm : (v, w) ∈ hand g v :=
        List.mem_map.mpr ⟨_, (List.isChain_cons_cons.mp hc).1.1, rfl⟩
      have hr : ((hand g v).erase (v, w) ++ [(v, w)]).Perm (hand g v) :=
        List.perm_append_comm.trans (List.perm_cons_erase hm).symm
      refine ⟨_, (hr.append hq).trans (hp.flatMap_right (hand g)), connect_hands hr ?_ ha hh⟩
      simp

private theorem cards_iff (g : Input) : SolitaireUnoFeasible (deal g) ↔ visit g := by
  rw [solitaireUnoFeasible_iff]
  constructor
  · rintro ⟨l, hp, hc⟩
    have h : Relation.Comp (fun p q => p = List.map card q) List.Perm l (deck g) := by
      rw [List.eq_map_comp_perm]
      exact hp
    obtain ⟨p, rfl, hq⟩ := h
    rw [List.isChain_map] at hc
    exact visit_of_play hq (hc.imp fun e f h => (touch_iff e f).mp h)
  · intro hv
    obtain ⟨p, hp, hc⟩ := play_of_visit hv
    exact ⟨p.map card, hp.map _, (List.isChain_map _).mpr (hc.imp fun e f h =>
      (touch_iff e f).mpr h)⟩

/-! ### Traversing a selector -/

private def Pass (g : Input) (vs : List Site) (u v : Site) : Prop :=
  ∃ p : List Site, p.Perm vs ∧ p.IsChain (linked g) ∧ p.head? = some u ∧ p.getLast? = some v

private theorem Pass.single (g : Input) (v : Site) : Pass g [v] v v :=
  ⟨[v], .rfl, List.isChain_singleton _, rfl, rfl⟩

private theorem Pass.rev {g : Input} {vs : List Site} {u v : Site} (h : Pass g vs u v) :
    Pass g vs v u := by
  obtain ⟨p, hp, hc, hh, hl⟩ := h
  exact ⟨p.reverse, (List.reverse_perm _).trans hp,
    List.isChain_reverse.mpr (hc.imp fun _ _ h => h.symm), by simpa, by simpa⟩

private theorem Pass.perm {g : Input} {vs ws : List Site} {u v : Site} (h : Pass g vs u v)
    (hp : vs.Perm ws) : Pass g ws u v := by
  obtain ⟨p, hq, hr⟩ := h
  exact ⟨p, hq.trans hp, hr⟩

private theorem Pass.join {g : Input} {vs ws : List Site} {u v w r : Site}
    (h : Pass g vs u v) (h' : Pass g ws w r) (hv : linked g v w) : Pass g (vs ++ ws) u r := by
  obtain ⟨p, hp, hc, hh, hl⟩ := h
  obtain ⟨q, hq, ha, hf, he⟩ := h'
  refine ⟨p ++ q, hp.append hq, hc.append ha ?_, by simp [List.head?_append, hh],
    by simp [List.getLast?_append, he]⟩
  simp [hl, hf, hv]

private def front (g : Input) (k : ℕ) (f : ℕ → Slot) := if k ≤ g.n then f k else cap

private def strip (d : Bool) (i k r : ℕ) : List Site :=
  ((List.range' k r).flatMap cell ++ [cap]).map (wing d i)

private theorem strip_pass (g : Input) (d : Bool) (i r k : ℕ) (hk : k + r = g.n + 1) :
    Pass g (strip d i k r) (wing d i (front g k a)) (wing d i (front g k b)) ∧
    ∀ j, k ≤ j → j ≤ g.n → Pass g (strip d i k r) (wing d i (a k)) (wing d i (c j)) := by
  induction r generalizing k with
  | zero =>
    have h : ¬ k ≤ g.n := by omega
    exact ⟨by simpa [strip, front, h] using Pass.single g (wing d i cap),
      fun j hj hj' => by omega⟩
  | succ r ih =>
    let w := wing d i
    have kle : k ≤ g.n := by omega
    obtain ⟨hb, hc⟩ := ih (k + 1) (by omega)
    have hz : linked g (w (z k)) (w (front g (k + 1) a)) := by
      rcases kle.eq_or_lt with rfl | hl
      · simp [linked, adj, w, front]
      · simp [linked, adj, w, front, hl.ne, show k + 1 ≤ g.n by omega]
    have hx : linked g (w (front g (k + 1) b)) (w (x k)) := by
      rcases kle.eq_or_lt with rfl | hl
      · simp [linked, adj, w, front]
      · simp [linked, adj, w, front, hl.ne, show k + 1 ≤ g.n by omega]
    have hs : strip d i k (r + 1) = (cell k).map w ++ strip d i (k + 1) r := by
      simp [strip, List.range'_succ, w]
    rw [hs, front, front, ite_eq_left kle, ite_eq_left kle]
    constructor
    · have h₁ : Pass g [w (a k), w (y k), w (c k), w (z k)] (w (a k)) (w (z k)) := by
        refine ⟨_, .rfl, ?_, rfl, rfl⟩
        simp [List.isChain_cons_cons, linked, adj, w]
      have h₂ : Pass g [w (x k), w (b k)] (w (x k)) (w (b k)) := by
        refine ⟨_, .rfl, ?_, rfl, rfl⟩
        simp [linked, adj, w]
      apply ((h₁.join hb hz).join h₂ hx).perm
      rw [List.perm_iff_count]
      intro v
      simp only [cell, List.map_cons, List.map_nil, List.count_append, List.count_cons,
        List.count_nil]
      ac_rfl
    · intro j hj hj'
      rcases hj.eq_or_lt with rfl | hj
      · have h₁ : Pass g [w (a k), w (y k), w (b k), w (x k)] (w (a k)) (w (x k)) := by
          refine ⟨_, .rfl, ?_, rfl, rfl⟩
          simp [List.isChain_cons_cons, linked, adj, w]
        have h₂ : Pass g [w (z k), w (c k)] (w (z k)) (w (c k)) := by
          refine ⟨_, .rfl, ?_, rfl, rfl⟩
          simp [linked, adj, w]
        apply ((h₁.join hb.rev hx.symm).join h₂ hz.symm).perm
        rw [List.perm_iff_count]
        intro v
        simp only [cell, List.map_cons, List.map_nil, List.count_append, List.count_cons,
          List.count_nil]
        ac_rfl
      · have h₁ : Pass g [w (a k), w (x k), w (b k), w (y k), w (c k), w (z k)]
            (w (a k)) (w (z k)) := by
          refine ⟨_, .rfl, ?_, rfl, rfl⟩
          simp [List.isChain_cons_cons, linked, adj, w]
        have he : front g (k + 1) a = a (k + 1) := ite_eq_left (by omega)
        rw [he] at hz
        apply (h₁.join (hc j hj hj') hz).perm
        rw [List.perm_iff_count]
        intro v
        simp only [cell, List.map_cons, List.map_nil, List.count_append, List.count_cons,
          List.count_nil]
        ac_rfl

private theorem cluster_pass (g : Input) (i u v : ℕ) (hu : u ≤ g.n) (hv : v ≤ g.n) :
    Pass g (cluster g.n i) (wing false i (c u)) (wing true i (c v)) := by
  have hw (d : Bool) (j : ℕ) (hj : j ≤ g.n) :
      Pass g ((slots g.n).map (wing d i)) (wing d i (a 0)) (wing d i (c j)) := by
    rw [slots, List.range_eq_range']
    exact (strip_pass g d i (g.n + 1) 0 (by omega)).2 j (Nat.zero_le _) hj
  exact ((hw false u hu).rev.join (Pass.single g (center i)) (by simp [linked, adj])).join
    (hw true v hv) (by simp [linked, adj])

private theorem expand_tail {s t n : ℕ} {es : Edges} (i u : ℕ) (p : List ℕ) (hu : u ≤ n)
    (hb : ∀ v ∈ i :: p, v < n) (ht : (i :: p).getLast? = some t)
    (ha : (i :: p).IsChain (Path.arc n es)) :
    Pass (graph s t n es) (((i :: p).flatMap (cluster n)) ++ [tip true])
      (wing false i (c u)) (tip true) := by
  induction p generalizing i u with
  | nil =>
    obtain rfl := Option.some.inj ht
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (cluster_pass _ i u 0 hu (Nat.zero_le _)).join (Pass.single _ _)
      (by simp [linked, adj, outlet, terminal, graph])
  | cons j p ih =>
    obtain ⟨hij, htl⟩ := List.isChain_cons_cons.mp ha
    have hi := hb i (by simp)
    have hj := hb j (by simp)
    have hmem := hij.1
    rw [List.flatMap_cons, List.append_assoc]
    exact (cluster_pass (graph s t n es) i u (j + 1) hu hj).join
      (ih j (i + 1) hi (fun v h => hb v (List.mem_cons_of_mem _ h)) ht htl)
      (by simp [linked, adj, outlet, graph, hmem])

private theorem expand {s t n : ℕ} {es : Edges} {p : List ℕ} (hp : IsHamPath n es s t p) :
    visit (graph s t n es) := by
  have hperm : p.Perm (List.range n) := (hp.1.subperm (fun _ h =>
    List.mem_range.mpr (hp.2.2.1 _ h))).perm_of_length_le (by simp [hp.2.1])
  obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hp.2.2.2.1
  have h := expand_tail (s := s) s 0 q (Nat.zero_le _) hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  obtain ⟨l, hl, hc, _⟩ := (Pass.single _ (tip false)).join h
    (by simp [linked, adj, outlet, graph, terminal])
  have hq : ((s :: q).flatMap (cluster n) ++ [tip true]).Perm
      (tip true :: (List.range n).flatMap (cluster n)) :=
    List.perm_append_comm.trans (.cons _ (hperm.flatMap_right (cluster n)))
  exact ⟨l, hl.trans (hq.cons (tip false)), hc⟩

/-! ### Contracting the selectors -/

private inductive Station where
  | start
  | stop
  | entry (i : ℕ)
  | mid (i : ℕ)
  | exitV (i : ℕ)
  deriving DecidableEq

open Station

-- The three labels per vertex are the entry, middle and exit of the split path in
-- CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness.
private inductive Forward (g : Input) : Station → Station → Prop where
  | first : Forward g start (entry g.s)
  | left (i : ℕ) : Forward g (entry i) (mid i)
  | right (i : ℕ) : Forward g (mid i) (exitV i)
  | next {i j : ℕ} (h : g.arc i j = true) : Forward g (exitV i) (entry j)
  | last : Forward g (exitV g.t) stop

private def near (g : Input) (u v : Station) := Forward g u v ∨ Forward g v u

private def group : Site → Station
  | tip false => start
  | tip true => stop
  | center i => mid i
  | wing d i _ => if d then exitV i else entry i

private def black : Site → ℕ
  | wing _ _ (.x _) | wing _ _ (.y _) | wing _ _ (.z _) => 1
  | _ => 0

private def Step (g : Input) (u v : Site) :=
  (group u = group v ∧ black u + black v = 1) ∨
  (near g (group u) (group v) ∧ black u = 0 ∧ black v = 0)

private theorem Step.flip {g : Input} {u v : Site} (h : Step g u v) : Step g v u := by
  rcases h with ⟨he, hb⟩ | ⟨ha, h₁, h₂⟩
  · exact .inl ⟨he.symm, by omega⟩
  · exact .inr ⟨ha.symm, h₂, h₁⟩

private theorem tip_step (g : Input) (d : Bool) :
    Step g (tip d) (wing d (terminal g d) (c 0)) := by
  cases d
  · exact .inr ⟨.inl .first, rfl, rfl⟩
  · exact .inr ⟨.inr .last, rfl, rfl⟩

private theorem center_step (g : Input) (i : ℕ) (d : Bool) :
    Step g (wing d i (a 0)) (center i) := by
  cases d
  · exact .inr ⟨.inl (.left i), rfl, rfl⟩
  · exact .inr ⟨.inr (.right i), rfl, rfl⟩

private theorem outlet_step {g : Input} {i j : ℕ} {d : Bool} {v : Site}
    (hv : v ∈ outlet g d i j) : Step g (wing d i (c j)) v := by
  cases j with
  | zero =>
    simp only [outlet, List.mem_ite_nil_right, List.mem_singleton] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact (tip_step g d).flip
  | succ j =>
    cases d <;> simp only [outlet, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true, List.mem_ite_nil_right, List.mem_singleton] at hv
    · obtain ⟨he, rfl⟩ := hv
      exact .inr ⟨.inr (.next he), rfl, rfl⟩
    · obtain ⟨he, rfl⟩ := hv
      exact .inr ⟨.inl (.next he), rfl, rfl⟩

private theorem wing_step {g : Input} {i : ℕ} (d : Bool) (u : Slot) {v : Site}
    (hv : v ∈ adj g (wing d i u)) : Step g (wing d i u) v := by
  cases u with
  | a k =>
    simp only [adj, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    split
    · next h => subst k; exact center_step g i d
    · exact .inl ⟨rfl, rfl⟩
  | c k =>
    simp only [adj, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | he
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact outlet_step he
  | b k | x k | z k =>
    simp only [adj] at hv
    split at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hv
    all_goals left; grind [group, black]
  | cap | y =>
    left
    simp [adj] at hv
    grind [group, black]

private theorem site_step {g : Input} {u v : Site} (hv : linked g u v) : Step g u v := by
  have h := hv.1
  cases u with
  | tip d =>
    obtain rfl := List.mem_singleton.mp h
    exact tip_step g d
  | center i =>
    simp only [adj, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact (center_step g i _).flip
  | wing d i u => exact wing_step d u h

private theorem tip_at_end {g : Input} {p : List Site} (hd : p.Nodup)
    (hc : p.IsChain (linked g)) {d : Bool} (hm : tip d ∈ p) :
    p.head? = some (tip d) ∨ p.getLast? = some (tip d) := by
  by_contra! he
  obtain ⟨u, hu⟩ := exists_pair_infix_right (List.mem_reverse.mpr hm) (by simpa using he.1)
  obtain ⟨v, hv⟩ := exists_pair_infix_right hm he.2
  have hu' : [u, tip d] <:+: p := by simpa using hu.reverse
  have h₁ := List.mem_singleton.mp (List.isChain_pair.mp (hc.infix hu')).2
  have h₂ := List.mem_singleton.mp (List.isChain_pair.mp (hc.infix hv)).1
  obtain rfl := h₁.trans h₂.symm
  exact not_pair_infix_swap hd hu' hv

private theorem runs_chain {E : Input} {p : List Site} (hc : p.IsChain (Step E)) :
    (runs (p.map group)).IsChain (near E) := by
  induction p with
  | nil => simp [runs]
  | cons u p ih =>
    cases p with
    | nil => simp [runs]
    | cons v l =>
      obtain ⟨ha, ht⟩ := List.isChain_cons_cons.mp hc
      have h := ih ht
      rw [List.map_cons, List.map_cons, runs]
      split
      · exact h
      next hne =>
        have hh := runs_head ((v :: l).map group)
        obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp (hh.trans (show _ = some (group v) from rfl))
        rw [List.map_cons] at hq
        rw [List.map_cons, hq] at h
        rw [hq]
        exact List.IsChain.cons_cons ((ha.resolve_left (fun h => hne h.1)).1) h

private def ink (o : Option Site) := (o.map black).getD 0

private theorem runs_length {E : Input} {p : List Site} (hc : p.IsChain (Step E)) :
    (runs (p.map group)).length + 2 * (p.map black).sum ≤
      p.length + ink p.head? + ink p.getLast? := by
  induction p with
  | nil => simp [runs, ink]
  | cons u p ih =>
    cases p with
    | nil => simp [runs, ink]; omega
    | cons v l =>
      obtain ⟨ha, ht⟩ := List.isChain_cons_cons.mp hc
      have h := ih ht
      rw [List.map_cons, List.map_cons, runs]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.head?_cons,
        List.getLast?_cons_cons, ink, Option.map_some, Option.getD_some] at h ⊢
      rcases ha with ⟨he, hb⟩ | ⟨_, hu, hv⟩
      · rw [ite_eq_left he]
        omega
      · split <;> first | omega | rw [List.length_cons]; omega

private theorem sites_length (n : ℕ) :
    (sites n).length = 3 * n + 2 + 2 * ((sites n).map black).sum := by
  have hw (d : Bool) (i : ℕ) : ((slots n).map (wing d i)).length =
      1 + 2 * (((slots n).map (wing d i)).map black).sum := by
    unfold slots
    generalize List.range (n + 1) = l
    induction l with
    | nil => simp [black]
    | cons k l ih =>
      rw [List.flatMap_cons, List.append_assoc, List.map_append, List.length_append,
        List.map_append (f := black), List.sum_append]
      simp only [cell, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        List.sum_cons, List.sum_nil, black]
      omega
  have h (l : List ℕ) : (l.flatMap (cluster n)).length =
      3 * l.length + 2 * ((l.flatMap (cluster n)).map black).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.map_append, List.sum_append]
      simp only [cluster, List.length_append, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.sum_cons,
        List.sum_nil, black] at ih ⊢
      have h₀ := hw false i
      have h₁ := hw true i
      omega
  have he := h (List.range n)
  rw [List.length_range] at he
  simp only [sites, List.length_cons, List.map_cons, List.sum_cons, black]
  omega

private def triple (i : ℕ) := [entry i, mid i, exitV i]

private def stations (n : ℕ) := start :: stop :: (List.range n).flatMap triple

private theorem stations_nodup (n : ℕ) : (stations n).Nodup := by
  have h : ((List.range n).flatMap triple).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => by simp [triple], List.nodup_range.pairwise_of_forall_ne ?_⟩
    intro i _ j _ hij
    change List.Disjoint (triple i) (triple j)
    simp [triple, List.disjoint_left, hij]
  simp only [stations, List.nodup_cons, h, and_true]
  simp [triple]

private theorem stations_length (n : ℕ) : (stations n).length = 3 * n + 2 := by
  have h (l : List ℕ) : (l.flatMap triple).length = 3 * l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih, triple, Nat.mul_succ]
  simp [stations, h]

private theorem cover_group {p : List Site} {n : ℕ} (hp : p.Perm (sites n)) :
    stations n ⊆ runs (p.map group) := by
  intro v hv
  rw [mem_runs, (hp.map group).mem_iff]
  simp only [stations, List.mem_cons, List.mem_flatMap, triple, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨i, hi, h⟩
  · exact List.mem_map.mpr ⟨tip false, by simp [sites], rfl⟩
  · exact List.mem_map.mpr ⟨tip true, by simp [sites], rfl⟩
  have hm (w : Site) (hw : w ∈ cluster n i) : group w ∈ (sites n).map group :=
    List.mem_map.mpr ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, hi, hw⟩)), rfl⟩
  rcases h with rfl | rfl | rfl
  · exact hm (wing false i cap) (by simp [cluster, slots])
  · exact hm (center i) (by simp [cluster])
  · exact hm (wing true i cap) (by simp [cluster, slots])

private theorem runs_last {α : Type} [DecidableEq α] (l : List α) :
    (runs l).getLast? = l.getLast? := by
  induction l using List.twoStepInduction with
  | nil | singleton => simp [runs]
  | cons_cons u v l _ ih =>
    have h := ih v
    obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp ((runs_head (v :: l)).trans (by rfl))
    rw [hq] at h
    rw [runs, hq]
    split <;> exact h

private theorem compress {g : Input} (hv : visit g) :
    ∃ p : List Station, p.Perm (stations g.n) ∧ p.IsChain (near g) ∧
      p.head? = some start ∧ p.getLast? = some stop := by
  obtain ⟨p, hp, hc⟩ := hv
  have htip (d : Bool) := tip_at_end (d := d) (hp.nodup_iff.mpr (nodup_sites g.n)) hc
    (hp.mem_iff.mpr (by cases d <;> simp [sites]))
  have he : ink p.head? = 0 ∧ ink p.getLast? = 0 := by
    rcases htip false with h | h <;> rcases htip true with h' | h' <;> simp_all [ink, black]
  have ha : p.IsChain (Step g) := hc.imp fun _ _ h => site_step h
  have hl := runs_length ha
  rw [he.1, he.2, hp.length_eq, (hp.map black).sum_nat, sites_length] at hl
  have hq := ((stations_nodup g.n).subperm (cover_group hp)).perm_of_length_le
    (by rw [stations_length]; omega)
  rcases htip false with h | h
  · have h' := (htip true).resolve_left (by simp [h])
    exact ⟨_, hq.symm, runs_chain ha, by simp [runs_head, h, group],
      by simp [runs_last, h', group]⟩
  · have h' := (htip true).resolve_right (by simp [h])
    exact ⟨_, (List.reverse_perm _).trans hq.symm,
      List.isChain_reverse.mpr ((runs_chain ha).imp fun _ _ h => h.symm),
      by simp [runs_last, h, group], by simp [runs_head, h', group]⟩

private theorem middle_neighbours {g : Input} {i : ℕ} {v : Station} (h : near g (mid i) v) :
    v = entry i ∨ v = exitV i := by
  rcases h with h | h <;> cases h <;> simp

private theorem direct {g : Input} {p : List Station} (hp : p.Perm (stations g.n))
    (hc : p.IsChain (near g)) (hs : p.head? = some start) (ht : p.getLast? = some stop) :
    p.IsChain (Forward g) := by
  have hd := hp.nodup_iff.mpr (stations_nodup _)
  have force {i : ℕ} (hi : entry i ∈ p) :
      [entry i, mid i] <:+: p ∨ [mid i, entry i] <:+: p := by
    have hmem : mid i ∈ p := hp.mem_iff.mpr (by
      have h := hp.mem_iff.mp hi
      simpa [stations, triple] using h)
    obtain ⟨u, hu⟩ := exists_pair_infix_right (List.mem_reverse.mpr hmem) (by simp [hs])
    obtain ⟨v, hv⟩ := exists_pair_infix_right hmem (by simp [ht])
    have hu' : [u, mid i] <:+: p := by simpa using hu.reverse
    have h₁ := middle_neighbours (g := g) (i := i) (v := u)
      (List.isChain_pair.mp (hc.infix hu')).symm
    have h₂ := middle_neighbours (List.isChain_pair.mp (hc.infix hv))
    rcases h₁ with rfl | rfl
    · exact .inl hu'
    rcases h₂ with rfl | rfl
    · exact .inr hv
    exact (not_pair_infix_swap hd hu' hv).elim
  have noSink {a b c : Station} (hab : [a, b] <:+: p) (hbc : [b, c] <:+: p)
      (hf : Forward g a b) (hr : Forward g c b) : False := by
    have hne : a ≠ c := fun he => not_pair_infix_swap hd hab (he.symm ▸ hbc)
    have noEntry {i : ℕ} (he : b = entry i) : False := by
      subst b
      have hm : entry i ∈ p := hab.subset (by simp)
      rcases force hm with h | h
      · have h' := pair_infix_right_unique hd hbc h
        subst c
        cases hr
      · have h' := pair_infix_left_unique hd hab h
        subst a
        cases hf
    cases hf <;> first | exact noEntry rfl | cases hr; exact hne rfl
  have walk (a b : Station) (l : List Station) (h : a :: b :: l <:+: p)
      (hf : Forward g a b) : (a :: b :: l).IsChain (Forward g) := by
    induction l generalizing a b with
    | nil => exact List.isChain_pair.mpr hf
    | cons c l ih =>
      have hab := (show [a, b] <:+: a :: b :: c :: l from ⟨[], c :: l, rfl⟩).trans h
      have htail := (show b :: c :: l <:+: a :: b :: c :: l from ⟨[a], [], by simp⟩).trans h
      have hbc := (show [b, c] <:+: b :: c :: l from ⟨[], l, rfl⟩).trans htail
      have ha := List.isChain_pair.mp (hc.infix hbc)
      exact List.IsChain.cons_cons hf (ih b c htail (ha.resolve_right (noSink hab hbc hf)))
  obtain ⟨l, h⟩ := List.head?_eq_some_iff.mp hs
  cases l with
  | nil => simp [h]
  | cons b l =>
    have ha := (List.isChain_cons_cons.mp (h ▸ hc : (start :: b :: l).IsChain (near g))).1
    rw [h]
    exact walk _ _ _ ⟨[], [], by simp [h]⟩ (ha.resolve_right (by intro hf; cases hf))

private def readEntry : Station → Option ℕ
  | entry i => some i
  | _ => none

private theorem decode_walk {g : Input} {i : ℕ} {l : List Station}
    (hc : (entry i :: l).IsChain (Forward g)) (ht : (entry i :: l).getLast? = some stop) :
    let q := (entry i :: l).filterMap readEntry
    q.getLast? = some g.t ∧ q.IsChain fun a b => g.arc a b = true := by
  suffices ∀ k : ℕ, l.length ≤ k →
      let q := (entry i :: l).filterMap readEntry
      q.getLast? = some g.t ∧ q.IsChain fun a b => g.arc a b = true from this l.length le_rfl
  intro k hk
  induction k generalizing i l with
  | zero =>
    have h : l = [] := by simpa using hk
    simp [h] at ht
  | succ k ih =>
    cases l with
    | nil => simp at ht
    | cons r₁ l =>
      obtain ⟨ha, hmid⟩ := List.isChain_cons_cons.mp hc
      cases ha
      cases l with
      | nil => simp at ht
      | cons r₂ l =>
        obtain ⟨hb, hexit⟩ := List.isChain_cons_cons.mp hmid
        cases hb
        cases l with
        | nil => simp at ht
        | cons r₃ l =>
          obtain ⟨hh, hrest⟩ := List.isChain_cons_cons.mp hexit
          cases hh with
          | last =>
            cases l with
            | nil => exact ⟨rfl, List.isChain_singleton _⟩
            | cons d l => cases (List.isChain_cons_cons.mp hrest).1
          | next ha =>
            obtain ⟨hl, hs⟩ := ih hrest ht (by simp only [List.length_cons] at hk; omega)
            exact ⟨hl, List.IsChain.cons_cons ha hs⟩

private theorem collapse {s t n : ℕ} {es : Edges} (hv : visit (graph s t n es)) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨p, hp, hc, hs, ht⟩ := compress hv
  have h := direct hp hc hs ht
  have hall (l : List ℕ) : (l.flatMap triple).filterMap readEntry = l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih]
      rfl
  have hq : (p.filterMap readEntry).Perm (List.range n) := by
    rw [← hall (List.range n)]
    exact hp.filterMap readEntry
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  cases l with
  | nil => simp at ht
  | cons v l =>
    obtain ⟨ha, hb⟩ := List.isChain_cons_cons.mp h
    cases ha
    obtain ⟨hl, hpath⟩ := decode_walk hb ht
    refine ⟨_, hq.nodup_iff.mpr List.nodup_range, hq.length_eq.trans List.length_range,
      fun v hv => List.mem_range.mp (hq.mem_iff.mp hv), rfl, hl, ?_⟩
    rw [List.isChain_iff_getElem]
    change (List.filterMap readEntry (start :: entry s :: l)).IsChain
      (fun a b => decide ((a, b) ∈ es) = true) at hpath
    rw [List.isChain_iff_getElem] at hpath
    exact fun i hi => ⟨of_decide_eq_true (hpath i hi),
      List.mem_range.mp (hq.mem_iff.mp (List.getElem_mem (by omega))),
      List.mem_range.mp (hq.mem_iff.mp (List.getElem_mem hi))⟩

private theorem ham_range (u : Bits) :
    ∃ s t n es, reduceHam u = Path.encodeP s t n es ∧ s < n ∧ t < n := by
  unfold reduceHam
  split
  · rename_i φ _
    exact ⟨_, _, _, _, show toHam φ = _ from rfl,
      Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)), Nat.lt_succ_self _⟩
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide⟩

/-! ### Reading the unary path encoding -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def fieldStep (q : Fin 5) (t : Bool) : Fin 5 × Bits :=
  if t then (q, if q = 3 then [true, true, true, false] else [true, false])
  else match q with
    | 0 => (1, [false])
    | 1 => (2, [false])
    | 2 => (3, [false])
    | 3 => (4, [true, false])
    | 4 => (3, [false])

private def fields (q : Fin 5) := scan fieldStep (fun _ => []) q

private def tally (i : ℕ) := List.replicate i false
private def key (i j : ℕ) := delimit (tally i) ++ tally j
private def keys (es : Edges) := es.map fun e => key e.1 e.2

private theorem fields_header {q q' : Fin 5} (ht : fieldStep q true = (q, [true, false]))
    (hf : fieldStep q false = (q', [false])) (i : ℕ) (w : Bits) :
    fields q (List.replicate i true ++ false :: w) = delimit (tally i) ++ fields q' w := by
  induction i with
  | zero => simp [fields, scan, hf, tally, delimit]
  | succ i ih =>
    unfold fields tally at *
    rw [List.replicate_succ, List.cons_append, scan, ht, List.replicate_succ, delimit]
    exact congrArg (fun r => true :: false :: r) ih

private theorem fields_arcs (es : Edges) :
    fields 3 (edgeBits es) = ((keys es).map delimit).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i, j⟩ := e
    have h : edgeBits ((i, j) :: es) = List.replicate i true ++ false ::
        (List.replicate j true ++ false :: edgeBits es) := by simp [edgeBits, List.append_assoc]
    rw [h]
    change _ = delimit (key i j) ++ ((keys es).map delimit).flatten
    rw [← ih]
    induction i with
    | zero =>
      clear h
      induction j with
      | zero => rfl
      | succ j hj =>
        change true :: false :: fields 4 (List.replicate (j + 1) true ++ false :: edgeBits es) =
          true :: false :: (delimit (tally (j + 1)) ++ fields 3 (edgeBits es))
        change true :: false :: fields 4 (List.replicate j true ++ false :: edgeBits es) =
          true :: false :: (delimit (tally j) ++ fields 3 (edgeBits es)) at hj
        simp only [List.cons.injEq, true_and] at hj
        exact congrArg (fun r => true :: false :: true :: false :: r) hj
    | succ i hi =>
      exact congrArg (fun r => true :: true :: true :: false :: r) (hi (by simp [edgeBits,
        List.append_assoc]))

private def sameKey (s t : Bits) :=
  decide ((firstFrame s).length = (firstFrame t).length) &&
    decide ((afterFrame s).length = (afterFrame t).length)

private theorem polySameKey : IsPolyTime fun s => sameKey (firstFrame s) (afterFrame s) :=
  IsPolyTime.combine Bool.and
    ((PolyCount.length (polyFirstFrame.comp polyFirstFrame)).eq
      (PolyCount.length (polyAfterFrame.comp polyFirstFrame)))
    ((PolyCount.length (polyFirstFrame.comp polyAfterFrame)).eq
      (PolyCount.length (polyAfterFrame.comp polyAfterFrame)))

private def readInput (s : Bits) : Input :=
  let w := fields 0 s
  ⟨(firstFrame w).length, (firstFrame (afterFrame w)).length,
    (firstFrame (afterFrame (afterFrame w))).length,
    fun i j => anyF sameKey (key i j) (afterFrame (afterFrame (afterFrame w)))⟩

private theorem read_encode (s t n : ℕ) (es : Edges) :
    readInput (Path.encodeP s t n es) = graph s t n es := by
  simp only [readInput, Path.encodeP, encodeE_eq,
    fields_header (q := 0) (q' := 1) rfl rfl, fields_header (q := 1) (q' := 2) rfl rfl,
    fields_header (q := 2) (q' := 3) rfl rfl, fields_arcs, firstFrame_delimit, afterFrame_delimit,
    anyF, undelimitBlocks_flatten_delimit, graph]
  simp only [tally, List.length_replicate]
  congr 1
  funext i j
  rw [Bool.eq_iff_iff]
  simp [keys, sameKey, key, tally, Prod.exists]

private theorem polyTerminal {f : Bits → Bits} (hf : IsPolyTime f) (d : Bool) :
    PolyCount (fun s => terminal (readInput (f s)) d) := by
  have hw := hf.comp (show IsPolyTime (fields 0) from polyScan _ _ _)
  cases d
  · exact PolyCount.length (hw.comp polyFirstFrame)
  · exact PolyCount.length ((hw.comp polyAfterFrame).comp polyFirstFrame)

private theorem polySizeInput {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyCount (fun s => (readInput (f s)).n) := by
  have hw := hf.comp (show IsPolyTime (fields 0) from polyScan _ _ _)
  exact PolyCount.length (((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)

private theorem polyArc {f : Bits → Bits} (hf : IsPolyTime f) {i j : Bits → ℕ}
    (hi : PolyCount i) (hj : PolyCount j) :
    IsPolyTime fun s => (readInput (f s)).arc (i s) (j s) := by
  have hw := hf.comp (show IsPolyTime (fields 0) from polyScan _ _ _)
  exact polyAnyF (P := sameKey) polySameKey (polyPack hi hj)
    (((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)

/-! ### Writing the deck with unary loop indices and binary labels -/

private theorem countChoice {p : Bits → Prop} [DecidablePred p] {i j : Bits → ℕ}
    (hp : IsPolyTime fun s => decide (p s)) (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount fun s => if p s then i s else j s := by
  unfold PolyCount at *
  convert polyIte hp hi hj using 2 with s
  split <;> simp_all

private theorem countPred {i : Bits → ℕ} (hi : PolyCount i) : PolyCount fun s => i s - 1 := by
  unfold PolyCount at *
  convert hi.comp polyTail using 2 with s
  simp

private theorem countPair {i j : Bits → ℕ} (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount fun s => pair (i s) (j s) := by
  have h : IsPolyTime fun s => decide (i s < j s) := by
    simpa only [Nat.succ_le_iff] using (hi.add (.const 1)).le hj
  exact countChoice h ((hj.mul hj).add hi) (((hi.mul hi).add hi).add hj)

private theorem countNumber {i j : Bits → ℕ} (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount fun s => number (i s) (j s) := by
  have hm : PolyCount (fun s => min (i s) (j s)) := by
    simpa only [min_def] using countChoice (hi.le hj) hi hj
  have hM : PolyCount (fun s => max (i s) (j s)) := by
    simpa only [max_def] using countChoice (hi.le hj) hj hi
  exact (countPair hm hM).add (.const 1)

private def Labelled (v : Bits → Site) := PolyCount fun s => label (v s)

private theorem centerLabel {i : Bits → ℕ} (hi : PolyCount i) : Labelled fun s => center (i s) :=
  ((PolyCount.const 3).mul hi).add (.const 3)

private theorem wingLabel (d : Bool) {i : Bits → ℕ} (hi : PolyCount i) {u : Bits → Slot}
    (hu : PolyCount fun s => tag (u s)) : Labelled fun s => wing d (i s) (u s) :=
  (((PolyCount.const 3).mul (countPair hi hu)).add (.const d.toNat)).add (.const 4)

private theorem slotLabel (d : Bool) {i k : Bits → ℕ} (hi : PolyCount i) (hk : PolyCount k)
    (f : ℕ → Slot) (m : ℕ) (hf : ∀ j, tag (f j) = 6 * j + m) :
    Labelled fun s => wing d (i s) (f (k s)) := by
  apply wingLabel d hi
  simp only [hf]
  exact ((PolyCount.const 6).mul hk).add (.const _)

private theorem capLabel (d : Bool) {i : Bits → ℕ} (hi : PolyCount i) :
    Labelled fun s => wing d (i s) cap := wingLabel d hi (PolyCount.const 0)

private theorem tipLabel (d : Bool) : Labelled fun _ => tip d := PolyCount.const _

private def Writes (l : Bits → List Mark) := IsPolyTime fun s => bitEncode ((l s).map card)

private theorem Writes.nil : Writes (fun _ => []) := polyConst _

private theorem Writes.cons {v w : Bits → Site} {l : Bits → List Mark}
    (hv : Labelled v) (hw : Labelled w) (hl : Writes l) :
    Writes (fun s => (v s, w s) :: l s) :=
  polyPack (polyPack (PolyCount.binary hv) (countNumber hv hw).binary) hl

private theorem Writes.append {l r : Bits → List Mark} (hl : Writes l) (hr : Writes r) :
    Writes (fun s => l s ++ r s) := by
  simp only [Writes, List.map_append, PolyRaw.encode_append]
  exact polyAppend hl hr

private theorem Writes.tab {n : Bits → ℕ} {f : Bits → ℕ → List Mark} (hn : PolyCount n)
    (hf : Writes fun s => f (afterFrame s) (firstFrame s).length) :
    Writes fun s => (List.range (n s)).flatMap (f s) := by
  simp only [Writes, List.map_flatMap, PolyRaw.encode_flatMap]
  exact Cslib.Complexity.PolynomialEncoding.polyFlatMapRange hn hf

private theorem Writes.branch {p : Bits → Prop} [DecidablePred p] {l r : Bits → List Mark}
    (hp : IsPolyTime fun s => decide (p s)) (hl : Writes l) (hr : Writes r) :
    Writes (fun s => if p s then l s else r s) := by
  unfold Writes at *
  convert polyIte hp hl hr using 2 with s
  by_cases h : p s <;> simp [h]

private theorem Writes.test {p : Bits → Bool} {l : Bits → List Mark} (hp : IsPolyTime p)
    (hl : Writes l) : Writes fun s => if p s then l s else [] := by
  apply Writes.branch _ hl Writes.nil
  simpa using hp

private theorem writeOutlet {f : Bits → Bits} (hf : IsPolyTime f) (d : Bool)
    {i k : Bits → ℕ} (hi : PolyCount i) (hk : PolyCount k) :
    Writes fun s => (outlet (readInput (f s)) d (i s) (k s)).map
      (Prod.mk (wing d (i s) (c (k s)))) := by
  let v (s : Bits) := wing d (i s) (c (k s))
  have hv : Labelled v := slotLabel d hi hk c 3 (fun _ => rfl)
  have hw : Labelled fun s => wing (!d) (k s - 1) (c (i s + 1)) :=
    slotLabel (!d) (countPred hk) (hi.add (.const 1)) c 3 (fun _ => rfl)
  have hc : IsPolyTime fun s => if d then (readInput (f s)).arc (i s) (k s - 1)
      else (readInput (f s)).arc (k s - 1) (i s) := by
    cases d
    · exact polyArc hf (countPred hk) hi
    · exact polyArc hf hi (countPred hk)
  have h := Writes.branch (hk.eq (.const 0))
    (Writes.branch (hi.eq (polyTerminal hf d)) (Writes.cons hv (tipLabel d) .nil) .nil)
    (Writes.test hc (Writes.cons hv hw .nil))
  convert h using 1
  funext s
  cases hks : k s <;> cases d <;> simp [outlet, v, hks, apply_ite]

private theorem labelChoice {p : Bits → Prop} [DecidablePred p] {u v : Bits → Site}
    (hp : IsPolyTime fun s => decide (p s)) (hu : Labelled u) (hv : Labelled v) :
    Labelled fun s => if p s then u s else v s := by
  simp only [Labelled, apply_ite label]
  exact countChoice hp hu hv

private theorem writeCell {f : Bits → Bits} (hf : IsPolyTime f) (d : Bool)
    {i k : Bits → ℕ} (hi : PolyCount i) (hk : PolyCount k) :
    Writes fun s => ((cell (k s)).map (wing d (i s))).flatMap (hand (readInput (f s))) := by
  have ha := slotLabel d hi hk a 1 (fun _ => rfl)
  have hb := slotLabel d hi hk b 2 (fun _ => rfl)
  have hc := slotLabel d hi hk c 3 (fun _ => rfl)
  have hx := slotLabel d hi hk x 4 (fun _ => rfl)
  have hy := slotLabel d hi hk y 5 (fun _ => rfl)
  have hz := slotLabel d hi hk z 6 (fun _ => rfl)
  have h₀ := hk.eq (PolyCount.const 0)
  have hn := hk.eq (polySizeInput hf)
  have hprev := labelChoice h₀ (centerLabel hi) (slotLabel d hi (countPred hk) z 6 (fun _ => rfl))
  have hnext (u : ℕ → Slot) (m : ℕ) (hu : ∀ t, tag (u t) = 6 * t + m) :
      Labelled fun s => wing d (i s)
        (if k s = (readInput (f s)).n then cap else u (k s + 1)) := by
    simp only [apply_ite (wing _ _)]
    exact labelChoice hn (capLabel d hi) (slotLabel d hi (hk.add (.const 1)) u m hu)
  have hb' : Writes fun s => hand (readInput (f s)) (wing d (i s) (b (k s))) := by
    have ht := Writes.branch h₀ Writes.nil
      (Writes.cons hb (slotLabel d hi (countPred hk) x 4 (fun _ => rfl)) .nil)
    convert Writes.cons hb hx (Writes.cons hb hy ht) using 1
    funext s
    simp [hand, adj, apply_ite]
  have hc' : Writes fun s => hand (readInput (f s)) (wing d (i s) (c (k s))) :=
    Writes.cons hc hy (Writes.cons hc hz (writeOutlet hf d hi hk))
  have ha' := Writes.cons ha hx (Writes.cons ha hy (Writes.cons ha hprev .nil))
  have hx' := Writes.cons hx ha
    (Writes.cons hx hb (Writes.cons hx (hnext b 2 (fun _ => rfl)) .nil))
  have hy' := Writes.cons hy ha (Writes.cons hy hb (Writes.cons hy hc .nil))
  have hz' := Writes.cons hz hc (Writes.cons hz (hnext a 1 (fun _ => rfl)) .nil)
  simp only [cell, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact ha'.append (hb'.append (hc'.append (hx'.append (hy'.append hz'))))

private theorem writeWing {f : Bits → Bits} (hf : IsPolyTime f) (d : Bool)
    {i : Bits → ℕ} (hi : PolyCount i) :
    Writes fun s => ((slots (readInput (f s)).n).map (wing d (i s))).flatMap
      (hand (readInput (f s))) := by
  have hn := polySizeInput hf
  have hcap := capLabel d hi
  have ht := Writes.cons hcap (slotLabel d hi hn x 4 (fun _ => rfl))
    (Writes.cons hcap (slotLabel d hi hn z 6 (fun _ => rfl)) .nil)
  have hs := Writes.tab (f := fun s k => ((cell k).map (wing d (i s))).flatMap
    (hand (readInput (f s)))) (hn.add (.const 1))
    (writeCell (polyAfterFrame.comp hf) d (i := fun s => i (afterFrame s))
      (polyAfterFrame.comp hi) (PolyCount.length polyFirstFrame))
  simp only [slots, List.map_append, List.map_flatMap, List.flatMap_append, List.flatMap_assoc,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hs.append ht

private theorem writeCluster {f : Bits → Bits} (hf : IsPolyTime f)
    {i : Bits → ℕ} (hi : PolyCount i) :
    Writes fun s => (cluster (readInput (f s)).n (i s)).flatMap (hand (readInput (f s))) := by
  have hm := centerLabel hi
  have hc := Writes.cons hm (slotLabel false hi (.const 0) a 1 (fun _ => rfl))
    (Writes.cons hm (slotLabel true hi (.const 0) a 1 (fun _ => rfl)) .nil)
  simp only [cluster, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ((writeWing hf false hi).append hc).append (writeWing hf true hi)

private theorem polyDeal : IsPolyTime fun s => bitEncode (deal (readInput s)) := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hn := polySizeInput hid
  have hb : PolyCount fun s => bound (readInput s).n :=
    ((PolyCount.const 3).mul (countPair hn (((PolyCount.const 6).mul hn).add (.const 6)))).add
      (.const 5)
  have ht (d : Bool) : Writes fun s => hand (readInput s) (tip d) :=
    Writes.cons (tipLabel d) (slotLabel d (polyTerminal hid d) (.const 0) c 3 (fun _ => rfl)) .nil
  have he : Writes fun s => deck (readInput s) := by
    have hc := Writes.tab (f := fun s i => (cluster (readInput s).n i).flatMap (hand (readInput s)))
      hn (writeCluster polyAfterFrame (PolyCount.length polyFirstFrame))
    simp only [deck, sites, List.flatMap_cons, List.flatMap_assoc]
    exact (ht false).append ((ht true).append hc)
  exact polyPack hb.binary (polyPack ((countPair hb hb).add (.const 1)).binary he)

private theorem convert_exists : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ s t n es, f (Path.encodeP s t n es) = bitEncode (deal (graph s t n es)) := by
  exact ⟨fun s => bitEncode (deal (readInput s)), polyDeal, fun s t n es => by simp [read_encode]⟩

/-- **SAT reduces to SOLITAIRE UNO.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Demaine, Demaine, Harvey, Uehara, Uno and Uno (2014),
Theorem 3. -/
public theorem satDec_polyManyOneRed_solitaireUno :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec solitaireUnoDec := by
  obtain ⟨f, hf, he⟩ := convert_exists
  refine ⟨f ∘ reduceHam, isPolyTime_reduceHam.comp hf, fun u => ?_⟩
  obtain ⟨s, t, n, es, hu, hs, ht⟩ := ham_range u
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hu, he, Bool.eq_iff_iff,
    hamPathDec_encodeP, solitaireUnoDec_eq_true_iff, bitDecode_bitEncode]
  simp only [Option.some.injEq, exists_eq_left', deal_wf hs ht, true_and, cards_iff]
  exact ⟨fun ⟨_, hp⟩ => expand hp, collapse⟩

end MetaMathlibExt.Complexity.NPComplete.SolitaireUno
