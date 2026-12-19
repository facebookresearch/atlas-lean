/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BusOutDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Enum

/-!
# A polynomial-time reduction from SAT to BUS OUT

We use the SAT-to-3-coloring map and give a different construction from the one in
Ishibashi, Yoshinaka and Shinohara. It uses one spot and unit capacities but a separate
passenger color for each vertex and edge. The first passenger of each color chooses one of
six buses. For an edge, the six buses represent the six ordered pairs of distinct graph
colors. Each is blocked by the two vertex buses representing its proposed endpoint colors.
After the choices, the other five buses of each color leave in vertex-before-edge order.

For a vertex, offsets 0, 1, 2 in its row are the graph colors. Its other three buses pad
the row to the same length as an edge row. A first choice of a padding bus is harmless
for an isolated vertex and cannot support any incident edge.

Source: [T. Ishibashi, R. Yoshinaka and A. Shinohara, *BusOut is NP-complete*
(arXiv:2505.09165v1, 2025, Section 2 and Theorem 2)][ishibashi2025busout], for the game
and hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BusOut

open Cslib.Complexity.Karp

private abbrev Edges := List (ℕ × ℕ)
private abbrev Choice := ℕ → Fin 6

/-! ## One spot and six buses per row -/

private def labels (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => List.replicate 6 (i, 1)

private def rest (rows : List ℕ) := rows.flatMap fun i => List.replicate 5 i

private abbrev game (m : ℕ) (E : Edges) : BusOutInstance :=
  (labels m, E, List.range m ++ rest (List.range m), 1)

private def Down (m : ℕ) (E : Edges) : Prop :=
  ∀ u v, (u, v) ∈ E → u / 6 < m ∧ v / 6 < u / 6

private theorem label_count (m : ℕ) : (labels m).length = 6 * m := by
  simp [labels, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem label_at (m u : ℕ) (hu : u < (labels m).length) :
    (labels m)[u] = (u / 6, 1) := by
  induction m with
  | zero => simp [labels] at hu
  | succ m ih =>
    have eq : labels (m + 1) = labels m ++ List.replicate 6 (m, 1) := by
      simp [labels, List.range_succ]
    simp only [eq] at hu ⊢
    by_cases h : u < (labels m).length
    · rw [List.getElem_append_left h, ih h]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp only [List.length_append, label_count, List.length_replicate] at hu h
      congr 1
      omega

private theorem wellFormed_game {m : ℕ} {E : Edges} (hd : Down m E) :
    WellFormed (game m E) := by
  refine ⟨?_, ?_, ?_, Nat.zero_lt_one, ?_⟩
  · rintro ⟨u, v⟩ h
    have := hd _ _ h
    change u < (labels m).length ∧ v < (labels m).length
    rw [label_count]
    omega
  · intro u h
    suffices ∀ a b, Relation.TransGen (Blocks (game m E)) a b → b.val / 6 < a.val / 6 from
      (lt_irrefl _) (this u u h)
    intro a b h'
    induction h' with
    | single he => exact (hd _ _ he).2
    | tail _ he ih => exact lt_trans (hd _ _ he).2 ih
  · intro b hb
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hb
    rw [(List.mem_replicate.mp hi).2]
    exact Nat.zero_lt_one
  · intro x
    change (((labels m).filter fun b => b.1 = x).map Prod.snd).sum =
      (List.range m ++ rest (List.range m)).count x
    unfold labels rest
    generalize List.range m = rows
    induction rows with
    | nil => rfl
    | cons i rows ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append]
      by_cases h : i = x <;> simp [List.replicate_succ, h] at ih ⊢ <;> omega

open Classical in
private noncomputable def traffic (m : ℕ) (T : ℕ → Prop) : Finset (Fin (labels m).length) :=
  Finset.univ.filter fun u => T u.val

private theorem mem_traffic {m : ℕ} {T : ℕ → Prop} {u : Fin (labels m).length} :
    u ∈ traffic m T ↔ T u.val := by simp [traffic]

private def Win (m : ℕ) (E : Edges) (T : ℕ → Prop) (q : List ℕ) : Prop :=
  Relation.ReflTransGen (Step (game m E)) (traffic m T, q, [none]) (∅, [], [none])

-- With one spot, a successful play must alternate dispatch and boarding. In particular
-- a dispatch of the wrong color cannot be repaired by parking another bus.
private theorem win_cons {m i : ℕ} {E : Edges} (hd : Down m E) (hi : i < m)
    (T : ℕ → Prop) (q : List ℕ) :
    Win m E T (i :: q) ↔ ∃ a : Fin 6, T (6 * i + a.val) ∧
      (∀ v, (6 * i + a.val, v) ∈ E → ¬ T v) ∧
      Win m E (fun v => v ≠ 6 * i + a.val ∧ T v) q := by
  have erase (u : Fin (labels m).length) :
      (traffic m T).erase u = traffic m (fun v => v ≠ u.val ∧ T v) := by
    ext v
    simp only [Finset.mem_erase, mem_traffic, Ne, Fin.val_inj]
  constructor
  · intro h
    rcases h.cases_head with bad | ⟨s, step, h'⟩
    · exact absurd (congrArg (fun s : State (game m E) => s.2.1) bad) (List.cons_ne_nil _ _)
    rcases step with ⟨_, _, j, _, _, hj, -⟩ | ⟨-, u, hu, free, j, hj, rfl⟩
    · simp [List.getElem?_singleton] at hj
    have hj0 : j = 0 := by simpa [List.getElem?_singleton] using hj
    subst j
    change Relation.ReflTransGen _ ((traffic m T).erase u, i :: q,
      [some ((labels m).get u)]) _ at h'
    rw [List.get_eq_getElem, label_at] at h'
    rcases h'.cases_head with bad | ⟨s, step, h''⟩
    · exact absurd (congrArg (fun s : State (game m E) => s.2.1) bad) (List.cons_ne_nil _ _)
    rcases step with ⟨x, xs, j, k, hx, hseat, rfl⟩ | ⟨-, _, _, _, j, hj, -⟩
    · change i :: q = x :: xs at hx
      obtain ⟨hx, hxs⟩ := List.cons.inj hx
      subst x xs
      obtain ⟨rfl, hrow, hk⟩ : j = 0 ∧ u.val / 6 = i ∧ k = 0 := by
        simpa [List.getElem?_singleton, eq_comm (a := 0)] using hseat
      subst k
      let a : Fin 6 := ⟨u.val % 6, by omega⟩
      have e : 6 * i + a.val = u.val := by dsimp [a]; omega
      refine ⟨a, ?_⟩
      rw [e]
      refine ⟨mem_traffic.mp hu, fun v hv ht => ?_, ?_⟩
      · have := hd _ _ hv
        exact free ⟨v, by change v < (labels m).length; rw [label_count]; omega⟩
          (mem_traffic.mpr ht) hv
      · rw [erase] at h''
        exact h''
    · simp [List.getElem?_singleton] at hj
  · rintro ⟨a, hu, free, h⟩
    let u : Fin (labels m).length := ⟨6 * i + a.val, by rw [label_count]; omega⟩
    have e : (labels m).get u = (i, 1) := by
      rw [List.get_eq_getElem, label_at]
      dsimp [u]
      congr 1
      omega
    apply Relation.ReflTransGen.head (b := ((traffic m T).erase u, i :: q, [some (i, 1)]))
    · refine Or.inr ⟨?_, u, mem_traffic.mpr hu, fun v hv he => free _ he (mem_traffic.mp hv),
        0, rfl, ?_⟩
      · simp [CanBoard, List.getElem?_singleton]
      · change (_, _, [some (i, 1)]) = (_, _, [some ((labels m).get u)])
        rw [e]
    · apply Relation.ReflTransGen.head (b := ((traffic m T).erase u, q, [none]))
      · exact Or.inl ⟨i, q, 0, 0, rfl, rfl, rfl⟩
      · rw [erase]
        exact h

-- At the end of the first i rows, exactly one bus in each of those rows is gone.
private def pending (i : ℕ) (f : Choice) (v : ℕ) : Prop :=
  i ≤ v / 6 ∨ v % 6 ≠ (f (v / 6)).val

-- Each blocker of a chosen bus must itself be chosen. Under `Down` this also puts
-- every blocker earlier in the first pass, so this condition suffices for that pass.
private def Good (E : Edges) (i : ℕ) (f : Choice) : Prop :=
  ∀ r < i, ∀ v, (6 * r + (f r).val, v) ∈ E → v % 6 = (f (v / 6)).val

private theorem next_pending (i : ℕ) (f : Choice) (a : Fin 6) :
    (fun v => v ≠ 6 * i + a.val ∧ pending i f v) = pending (i + 1) (Function.update f i a) := by
  funext v
  unfold pending
  by_cases h : v / 6 = i
  · rw [h, Function.update_self]
    apply propext
    omega
  · rw [Function.update_of_ne h]
    apply propext
    omega

private theorem read_choices {m : ℕ} {E : Edges} (hd : Down m E) (i l : ℕ) (hl : i + l = m)
    (f : Choice) (hf : Good E i f) (q : List ℕ)
    (h : Win m E (pending i f) (List.range' i l ++ q)) : ∃ g, Good E m g := by
  induction l generalizing i f with
  | zero => exact ⟨f, by simpa [← hl] using hf⟩
  | succ l ih =>
    rw [List.range'_succ, List.cons_append, win_cons hd (by omega)] at h
    obtain ⟨a, -, free, h⟩ := h
    rw [next_pending] at h
    refine ih (i + 1) (by omega) _ ?_ h
    intro r hr v he
    have hv : v / 6 < r := by have := (hd _ _ he).2; omega
    rw [Function.update_of_ne (show v / 6 ≠ i by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hri | rfl
    · rw [Function.update_of_ne hri.ne] at he
      exact hf r hri v he
    · rw [Function.update_self] at he
      exact of_not_not fun hne => free v he (Or.inr hne)

-- Once every row has contributed a bus, clear the remaining buses in increasing row order.
private def leftover (i : ℕ) (f : Choice) (v : ℕ) : Prop :=
  i ≤ v / 6 ∧ v % 6 ≠ (f (v / 6)).val

private theorem clear_row {m i : ℕ} {E : Edges} (hd : Down m E) (hi : i < m)
    (f : Choice) (q : List ℕ) (h : Win m E (leftover (i + 1) f) q)
    (xs : List ℕ) (hn : xs.Nodup) (hb : ∀ a ∈ xs, a < 6) :
    Win m E (fun v => (v / 6 = i ∧ v % 6 ∈ xs) ∨ leftover (i + 1) f v)
      (List.replicate xs.length i ++ q) := by
  induction xs with
  | nil => simpa using h
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have ha6 := hb a (by simp)
    rw [List.length_cons, List.replicate_succ, List.cons_append, win_cons hd hi]
    refine ⟨⟨a, ha6⟩, Or.inl ⟨by dsimp; omega, ?_⟩, ?_, ?_⟩
    · rw [show (6 * i + (⟨a, ha6⟩ : Fin 6).val) % 6 = a by dsimp; omega]
      exact List.mem_cons_self
    · intro v he
      have := (hd _ _ he).2
      unfold leftover
      omega
    · convert ih hn (fun b h => hb b (List.mem_cons_of_mem _ h)) using 1
      funext v
      apply propext
      dsimp only [leftover]
      simp only [List.mem_cons]
      by_cases he : v % 6 = a
      · simp [he, ha]
        omega
      · have hv : v ≠ 6 * i + a := by omega
        simp [he, hv]

private theorem clear_all {m : ℕ} {E : Edges} (hd : Down m E) (f : Choice)
    (i l : ℕ) (hl : i + l = m) : Win m E (leftover i f) (rest (List.range' i l)) := by
  induction l generalizing i with
  | zero =>
    have e : traffic m (leftover i f) = ∅ := by
      ext u
      have hu := lt_of_lt_of_eq u.isLt (label_count m)
      simp only [mem_traffic, leftover, Finset.notMem_empty, iff_false]
      omega
    unfold Win
    rw [e]
    exact .refl
  | succ l ih =>
    have hx : (f i).val ∈ List.range 6 := List.mem_range.mpr (f i).isLt
    have h := clear_row hd (show i < m by omega) f _ (ih (i + 1) (by omega))
      ((List.range 6).erase (f i).val) (List.nodup_range.erase _) (fun _ ha =>
        List.mem_range.mp (List.mem_of_mem_erase ha))
    rw [List.length_erase_of_mem hx, List.length_range] at h
    rw [List.range'_succ]
    change Win _ _ _ (List.replicate 5 i ++ rest (List.range' (i + 1) l))
    convert h using 1
    funext v
    apply propext
    rw [List.nodup_range.mem_erase_iff, List.mem_range]
    unfold leftover
    by_cases hv : v / 6 = i
    · rw [hv]
      omega
    · omega

private theorem play_choices {m : ℕ} {E : Edges} (hd : Down m E) (f : Choice)
    (hf : Good E m f) (i l : ℕ) (hl : i + l = m) :
    Win m E (pending i f) (List.range' i l ++ rest (List.range m)) := by
  induction l generalizing i with
  | zero =>
    have e : traffic m (pending i f) = traffic m (leftover 0 f) := by
      ext u
      have hu := lt_of_lt_of_eq u.isLt (label_count m)
      simp only [mem_traffic, pending, leftover]
      omega
    unfold Win
    rw [e, List.range'_zero, List.nil_append, List.range_eq_range']
    exact clear_all hd f 0 m (Nat.zero_add m)
  | succ l ih =>
    rw [List.range'_succ, List.cons_append, win_cons hd (by omega)]
    refine ⟨f i, Or.inl (by omega), ?_, ?_⟩
    · intro v he
      have := (hd _ _ he).2
      have hev := hf i (by omega) v he
      unfold pending
      omega
    · rw [next_pending, Function.update_eq_self]
      exact ih (i + 1) (by omega)

private theorem feasible_iff {m : ℕ} {E : Edges} (hd : Down m E) :
    BusOutFeasible (game m E) ↔ ∃ f, Good E m f := by
  have init (f : Choice) : Win m E (pending 0 f) (List.range' 0 m ++ rest (List.range m)) ↔
      BusOutFeasible (game m E) := by
    have e : traffic m (pending 0 f) = Finset.univ := by ext; simp [mem_traffic, pending]
    unfold Win
    rw [e, ← List.range_eq_range']
    rfl
  constructor
  · exact fun h => read_choices hd 0 m (Nat.zero_add m) (fun _ => 0)
      (fun _ hr => (Nat.not_lt_zero _ hr).elim) _ ((init _).mpr h)
  · rintro ⟨f, hf⟩
    exact (init f).mp (play_choices hd f hf 0 m (Nat.zero_add m))

/-! ## The graph gadget -/

private def left (a : Fin 6) : Fin 3 := ⟨a.val % 3, by omega⟩
private def right (a : Fin 6) : Fin 3 := ⟨(a.val + 1 + a.val / 3) % 3, by omega⟩

private def wires (i u v : ℕ) : Edges :=
  (List.finRange 6).flatMap fun a =>
    [(6 * i + a.val, 6 * u + (left a).val), (6 * i + a.val, 6 * v + (right a).val)]

private def links (n : ℕ) (es : Edges) : Edges :=
  (es.zipIdx n).flatMap fun p => wires p.2 p.1.1 p.1.2

private theorem links_down {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Down (n + es.length) (links n es) := by
  intro x y he
  obtain ⟨⟨⟨u, v⟩, i⟩, hi, h⟩ := List.mem_flatMap.mp he
  obtain ⟨hn, hm, hv⟩ := List.mem_zipIdx hi
  have huv := hb (u, v) (hv ▸ List.getElem_mem _)
  dsimp only at huv h
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem good_iff {n : ℕ} {es : Edges} (f : Choice) :
    Good (links n es) (n + es.length) f ↔ ∀ i (h : i < es.length),
      (f es[i].1).val = (left (f (n + i))).val ∧
      (f es[i].2).val = (right (f (n + i))).val := by
  rw [← List.forall_mem_zipIdx (l := es) (n := n) (p := fun p =>
    (f p.1.1).val = (left (f p.2)).val ∧ (f p.1.2).val = (right (f p.2)).val)]
  constructor
  · intro hf p hp
    obtain ⟨⟨u, v⟩, r⟩ := p
    have h := (List.mem_zipIdx hp).2.1
    have wire (z : ℕ) (b : Fin 3) (hz : (z = u ∧ b = left (f r)) ∨ (z = v ∧ b = right (f r))) :
        (f z).val = b.val := by
      have he : (6 * r + (f r).val, 6 * z + b.val) ∈ links n es := by
        refine List.mem_flatMap.mpr ⟨_, hp, List.mem_flatMap.mpr ⟨f r, by simp, ?_⟩⟩
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have := hf _ h _ he
      rw [show (6 * z + b.val) / 6 = z by omega] at this
      omega
    exact ⟨wire u _ (.inl ⟨rfl, rfl⟩), wire v _ (.inr ⟨rfl, rfl⟩)⟩
  · intro hf r _ y he
    obtain ⟨⟨⟨u, v⟩, i⟩, hp, h⟩ := List.mem_flatMap.mp he
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
    have eq : i = r := by omega
    subst i
    have ea : a = f r := Fin.ext (by omega)
    subst a
    have huv := hf _ hp
    dsimp only at huv
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [show (6 * u + (left (f r)).val) / 6 = u by omega]
      omega
    · rw [show (6 * v + (right (f r)).val) / 6 = v by omega]
      omega

private theorem choices_iff {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ f, Good (links n es) (n + es.length) f) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => ⟨(f i).val % 3, by omega⟩, ?_⟩
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨h₁, h₂⟩ := (good_iff f).mp hf i hi
    have hne : ∀ a, (left a).val ≠ (right a).val := by decide
    specialize hne (f (n + i))
    intro h
    have eq := congrArg Fin.val h
    dsimp only at eq
    omega
  · rintro ⟨c, hc⟩
    have all : ∀ x y : Fin 3, x ≠ y → ∃ a, x = left a ∧ y = right a := by decide
    have pick (i : ℕ) (hi : i < es.length) :=
      all _ _ (hc es[i] (List.getElem_mem hi))
    let f : Choice := fun i => if i < n then ⟨(c i).val, by omega⟩
      else if h : i - n < es.length then (pick _ h).choose else 0
    refine ⟨f, (good_iff f).mpr ?_⟩
    intro i hi
    have he : f (n + i) = (pick i hi).choose := by simp [f, hi]
    obtain ⟨hu, hv⟩ := hb es[i] (List.getElem_mem hi)
    rw [he]
    obtain ⟨hl, hr⟩ := (pick i hi).choose_spec
    simp only [f, hu, hv, ↓reduceIte]
    exact ⟨congrArg Fin.val hl, congrArg Fin.val hr⟩

/-! ## Emitting indexed rows in polynomial time

The input to a pass is a sequence of framed rows. The output for a row may depend on its
index. We keep the state in a fixed-size buffer, so the iteration bound applies even on
malformed inputs. On framed inputs the output-length bound for one row ensures no truncation.
-/

open ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private def buffer (n : ℕ) (s : Bits) : Bits :=
  List.zipWith xor (delimit s ++ List.replicate n false) (List.replicate n false)

private theorem buffer_length (n : ℕ) (s : Bits) : (buffer n s).length = n := by
  simp [buffer]

private theorem read_buffer {n : ℕ} {s : Bits} (h : (delimit s).length ≤ n) :
    firstFrame (buffer n s) = s := by
  have front (l : Bits) (k : ℕ) (hk : l.length ≤ k) :
      ∃ r, List.zipWith xor (l ++ List.replicate n false) (List.replicate k false) = l ++ r := by
    induction l generalizing k with
    | nil => exact ⟨_, rfl⟩
    | cons b l ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨r, hr⟩ := ih k (by simpa using hk)
        exact ⟨r, by simp [List.replicate_succ, hr]⟩
  obtain ⟨r, hr⟩ := front _ _ h
  rw [buffer, hr, firstFrame_delimit]

private theorem poly_buffer {p : Polynomial ℕ} {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => buffer (p.eval x.length) (f x) :=
  (polyPair (polyPack hf (polySize p)) (polySize p)).comp ZipXor.isPolyTime_zipWith_xor

private def work (todo : Bits) (i : ℕ) (out : Bits) :=
  delimit todo ++ (delimit (List.replicate i false) ++ out)

private def advance (emit : ℕ → Bits → Bits) (s : Bits) : Bits :=
  let todo := firstFrame s
  let idx := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  if todo.isEmpty then s else
    delimit (afterFrame todo) ++
      (delimit (false :: idx) ++ (out ++ emit idx.length (firstFrame todo)))

private def tick (emit : ℕ → Bits → Bits) (s : Bits) : Bits :=
  buffer s.length (advance emit (firstFrame s))

private def Fast (emit : ℕ → Bits → Bits) : Prop :=
  ∀ {p q : Bits → Bits}, IsPolyTime p → IsPolyTime q →
    IsPolyTime fun x => emit (p x).length (q x)

private theorem poly_tick {emit : ℕ → Bits → Bits} (hf : Fast emit) : IsPolyTime (tick emit) := by
  have idx := polyAfterFrame.comp polyFirstFrame
  have ha : IsPolyTime (advance emit) :=
    polyIte (polyFirstFrame.comp polyIsEmpty) (polyDecode polyEncode)
      (polyPack (polyFirstFrame.comp polyAfterFrame)
        (polyPack (polyAppend (polyConst [false]) idx)
          (polyAppend (polyAfterFrame.comp polyAfterFrame)
            (hf idx (polyFirstFrame.comp polyFirstFrame)))))
  unfold tick
  simpa [Function.comp_def] using poly_buffer (p := Polynomial.X) (polyFirstFrame.comp ha)

-- With t input bits there are at most t rows. Framing the unary index in front of
-- one row takes at most 3t + 1 bits, hence at most p(3t + 1) output bits per row.
-- Reserve space for the two state fields, the growing output and one outer frame.
private noncomputable def capacity (p : Polynomial ℕ) : Polynomial ℕ :=
  open Polynomial in 2 * (4 * X + 2 + X * p.comp (3 * X + 1)) + 1

private theorem work_fits {p : Polynomial ℕ} {t i : ℕ} {todo out : Bits}
    (hi : i + todo.length ≤ t) (ho : out.length ≤ i * p.eval (3 * t + 1)) :
    (delimit (work todo i out)).length ≤ (capacity p).eval t := by
  have hout := ho.trans (Nat.mul_le_mul_right (p.eval (3 * t + 1)) (show i ≤ t by omega))
  simp only [capacity, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, work, length_delimit,
    List.length_append, List.length_replicate]
  omega

private theorem run_rows {emit : ℕ → Bits → Bits} {p : Polynomial ℕ}
    (hp : ∀ (i : ℕ) (x : Bits), (emit i x).length ≤ p.eval (2 * i + 1 + x.length))
    (t k i : ℕ) (xs : List Bits) (out : Bits) (hk : xs.length ≤ k)
    (hi : i + (xs.flatMap delimit).length ≤ t)
    (ho : out.length ≤ i * p.eval (3 * t + 1)) :
    afterFrame (afterFrame (firstFrame ((tick emit)^[k]
      (buffer ((capacity p).eval t) (work (xs.flatMap delimit) i out))))) =
        out ++ (xs.zipIdx i).flatMap fun z => emit z.2 z.1 := by
  induction k generalizing i xs out with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rw [Function.iterate_zero_apply, read_buffer (work_fits hi ho)]
    simp [work]
  | succ k ih =>
    rw [Function.iterate_succ_apply, tick, buffer_length, read_buffer (work_fits hi ho)]
    cases xs with
    | nil =>
      rw [List.flatMap_nil, show advance emit (work [] i out) = work [] i out by
        simp [advance, work]]
      exact ih i [] out (by simp) hi ho
    | cons x xs =>
      have step : advance emit (work ((x :: xs).flatMap delimit) i out) =
          work (xs.flatMap delimit) (i + 1) (out ++ emit i x) := by
        have hn : (delimit x ++ xs.flatMap delimit).isEmpty = false := by cases x <;> rfl
        simp only [advance, work, List.flatMap_cons, firstFrame_delimit, afterFrame_delimit,
          hn, List.length_replicate, Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
      simp only [List.flatMap_cons, List.length_append, length_delimit] at hi
      have hb := (hp i x).trans (TM2Composition.eval_mono p
        (show 2 * i + 1 + x.length ≤ 3 * t + 1 by omega))
      rw [step, ih (i + 1) xs (out ++ emit i x) (by simpa using hk) (by omega)
        (by rw [List.length_append, Nat.succ_mul]; omega)]
      simp [List.zipIdx_cons]

private theorem poly_rows {emit : ℕ → Bits → Bits} (hf : Fast emit) :
    ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ xs : List Bits,
      F (xs.flatMap delimit) = xs.zipIdx.flatMap fun z => emit z.2 z.1 := by
  obtain ⟨p, hp⟩ := (hf polyFirstFrame polyAfterFrame).length_bound
  have bound (i : ℕ) (x : Bits) : (emit i x).length ≤ p.eval (2 * i + 1 + x.length) := by
    simpa using hp (delimit (List.replicate i false) ++ x)
  have init : IsPolyTime (fun s : Bits => work s 0 []) :=
    polyPack (polyDecode polyEncode) (polyConst [false])
  have loop := (poly_tick hf).iterate 0 (by
    intro s
    simp [length_bitEncode_bits, tick, buffer_length])
  refine ⟨_, ((((poly_buffer (p := capacity p) init).comp loop).comp polyFirstFrame).comp
    polyAfterFrame).comp polyAfterFrame, fun xs => ?_⟩
  have h := length_le_length_flatten_delimit xs
  rw [← List.flatMap_def] at h
  have ht : (xs.flatMap delimit).length ≤ (capacity p).eval (xs.flatMap delimit).length := by
    simp only [capacity, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  simpa only [Function.comp_apply, List.nil_append] using run_rows bound
    (xs.flatMap delimit).length ((bitEncode (buffer ((capacity p).eval (xs.flatMap delimit).length)
      (work (xs.flatMap delimit) 0 []))).length + 1) 0 xs []
      (by rw [length_bitEncode_bits, buffer_length]; omega) (by simp) (by simp)

/-! ## From the unary graph to the canonical BUS OUT encoding -/

-- The prepass turns each vertex into an empty frame and each edge into a nonempty frame
-- containing its two unary endpoints. The inner delimiter separates those endpoints.
private def endpoints (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private def rows (n : ℕ) (es : Edges) : List Bits := List.replicate n [] ++ es.map endpoints

private def parse : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [false])
  | 0, false => (1, [])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true])
  | 2, false => (1, [false])

private abbrev readRows := scan parse (fun _ => [])

private theorem parse_edge (u v : ℕ) (r : Bits) :
    readRows 1 (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (endpoints (u, v)) ++ readRows 1 r := by
  have snd : readRows 2 (List.replicate v true ++ false :: r) =
      delimit (List.replicate v true) ++ readRows 1 r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change true :: true :: readRows 2 (List.replicate v true ++ false :: r) = _
      rw [ih]
      rfl
  induction u with
  | zero =>
    change true :: false :: readRows 2 (List.replicate v true ++ false :: r) = _
    rw [snd]
    rfl
  | succ u ih =>
    change true :: true :: true :: true :: readRows 1
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) = _
    rw [ih]
    rfl

private theorem parse_graph (n : ℕ) (es : Edges) :
    readRows 0 (encodeE n es) = (rows n es).flatMap delimit := by
  rw [encodeE_eq]
  induction n with
  | zero =>
    change readRows 1 (edgeBits es) = (es.map endpoints).flatMap delimit
    induction es with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      unfold edgeBits at *
      simp only [List.flatMap_cons, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append, parse_edge, ih]
  | succ n ih =>
    change false :: readRows 0 (List.replicate n true ++ false :: edgeBits es) = _
    rw [ih]
    rfl

/-- Encoding a string's length as a binary natural takes polynomial time. The host
argument adapts the framed-length proof in
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum` to the unframed output of
`UnaryNat.run_raw`. -/
private theorem poly_binary : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv)
    (done := .done) (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  obtain ⟨w, S, run, out, -⟩ := UnaryNat.run_raw x.length [] false
    (Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U))
    (by simp [TM2Program.cnt]) (by simp) (by simp) (by simp) (by simp)
  refine ⟨w, S, ?_, ?_⟩
  · simpa [UnaryNat.component] using run
  · change S .O = List.map id (Computability.encodeNat x.length)
    simpa using out

private theorem poly_position {p : Bits → Bits} (hp : IsPolyTime p) (j : ℕ) :
    IsPolyTime fun x => bitEncode (6 * (p x).length + j) := by
  have e (k : ℕ) : Polynomial.eval k (6 * Polynomial.X + Polynomial.C j) = 6 * k + j := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
      Polynomial.eval_X]
  convert (hp.comp (polySize (6 * Polynomial.X + Polynomial.C j))).comp poly_binary using 1
  funext x
  simp only [Function.comp_apply, List.length_replicate]
  exact congrArg bitEncode (e _).symm

private theorem poly_copies {α : Type} [BitstringEncoding α] {f : Bits → α}
    (hf : IsPolyTime fun s => bitEncode (f s)) (k : ℕ) :
    IsPolyTime fun s => bitEncode (List.replicate k (f s)) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih => exact polyPack hf ih

private theorem by_index {α : Type} [BitstringEncoding α] (g : ℕ → List α)
    (hg : IsPolyTime (fun s : Bits => bitEncode (g s.length))) :
    ∃ G : Bits → Bits, IsPolyTime G ∧ ∀ xs : List Bits,
      G (xs.flatMap delimit) = bitEncode ((List.range xs.length).flatMap g) := by
  obtain ⟨G, hG, eq⟩ := poly_rows (emit := fun i _ => bitEncode (g i)) (fun hp _ => hp.comp hg)
  refine ⟨G, hG, fun xs => ?_⟩
  have e : xs.zipIdx.map Prod.snd = List.range xs.length := by
    rw [List.zipIdx_eq_zip_range', List.map_snd_zip (by simp), List.range_eq_range']
  rw [eq, ← e, List.flatMap_map]
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private def emitWires (i : ℕ) (x : Bits) : Bits :=
  if x.isEmpty then [] else bitEncode (wires i (firstFrame x).length (afterFrame x).length)

private theorem fast_wires : Fast emitWires := by
  intro p q hp hq
  apply polyIte (hq.comp polyIsEmpty) (polyConst [])
  unfold wires
  generalize List.finRange 6 = l
  induction l with
  | nil => exact polyConst []
  | cons a l ih =>
    have pos := poly_position hp a.val
    exact polyPack (polyPack pos (poly_position (hq.comp polyFirstFrame) (left a).val))
      (polyPack (polyPack pos (poly_position (hq.comp polyAfterFrame) (right a).val)) ih)

private theorem wires_eq (n : ℕ) (es : Edges) :
    ((rows n es).zipIdx.flatMap fun z => emitWires z.2 z.1) = bitEncode (links n es) := by
  have skip (k i : ℕ) : (((List.replicate k ([] : Bits)).zipIdx i).flatMap fun z =>
      emitWires z.2 z.1) = [] := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons, ih]
      rfl
  have emit (e : ℕ × ℕ) (i : ℕ) :
      emitWires i (endpoints e) = bitEncode (wires i e.1 e.2) := by
    have hn : (endpoints e).isEmpty = false := by
      unfold endpoints
      cases List.replicate e.1 true <;> rfl
    rw [emitWires, hn]
    simp [endpoints]
  rw [rows, List.zipIdx_append, List.flatMap_append, skip, List.nil_append,
    List.length_replicate, Nat.zero_add, List.zipIdx_map, List.flatMap_map]
  change ((es.zipIdx n).flatMap fun p => emitWires p.2 (endpoints p.1)) = _
  simp only [emit, links, bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem convert_graph : ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ n es,
    F (encodeE n es) = bitEncode (game (n + es.length) (links n es)) := by
  obtain ⟨L, hl, el⟩ := by_index (fun i => List.replicate 6 (i, (1 : ℕ)))
    (poly_copies (f := fun x => (x.length, (1 : ℕ))) (polyPack poly_binary
      (polyConst (bitEncode (1 : ℕ)))) 6)
  obtain ⟨P, hp, ep⟩ := by_index (fun i => [i]) (poly_copies (f := List.length) poly_binary 1)
  obtain ⟨R, hr, er⟩ := by_index (fun i => List.replicate 5 i)
    (poly_copies (f := List.length) poly_binary 5)
  obtain ⟨W, hw, ew⟩ := poly_rows fast_wires
  refine ⟨_, (polyScan parse (fun _ => []) 0).comp (polyPack hl (polyPack hw
    (polyPack (polyAppend hp hr) (polyConst (bitEncode (1 : ℕ)))))), ?_⟩
  intro n es
  simp only [Function.comp_apply, parse_graph, el, ep, er, ew, wires_eq]
  have len : (rows n es).length = n + es.length := by simp [rows]
  rw [len]
  change _ = delimit (bitEncode (labels (n + es.length))) ++
    (delimit (bitEncode (links n es)) ++
      (delimit (bitEncode (List.range (n + es.length) ++ rest (List.range (n + es.length)))) ++
        bitEncode (1 : ℕ)))
  simp only [labels, rest, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **SAT reduces to BUS OUT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Ishibashi, Yoshinaka and Shinohara (2025),
arXiv:2505.09165v1, Theorem 2 (NP-complete already for one parking spot, two colours and capacity
1). The source is a preprint; no published version is listed. -/
public theorem satDec_polyManyOneRed_busOut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec busOutDec := by
  obtain ⟨F, hf, he⟩ := convert_graph
  refine ⟨F ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have h : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hd := links_down h
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, he, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [true_and, busOutDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_game hd, feasible_iff hd, choices_iff h]
  exact and_iff_right h

end MetaMathlibExt.Complexity.NPComplete.BusOut
