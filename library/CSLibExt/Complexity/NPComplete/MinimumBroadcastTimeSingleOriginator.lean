/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorDefs
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MINIMUM BROADCAST TIME with a single originator

Start with the four-round reduction. For `b` originators, add a path of length `b + 6`
from the new source. Its deadline forces each path vertex to call its successor first.
Vertex `i < b` can then start a branch of length `b - i + 1` to originator `i`, so all
originators can receive at round `b + 2`, and none can receive earlier. This leaves four
rounds for the original graph.

A square array keeps the numbering simple: row `i` from column `i` onward forms the branch,
and each cell strictly below the diagonal is a leaf of its transpose. The encoder enumerates
only ranges bounded by the length of the originator list plus a constant, never the binary
vertex count. The fixed-bound reduction always produces a well-formed encoding, so the second
map only needs to preserve the answer on such encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

open MinimumBroadcastTime MinimumBroadcastTimeFixedK
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

private inductive Vertex (n b : ℕ)
  | old (v : Fin n)
  | path (k : Fin (b + 7))
  | cell (i j : Fin b)

open Vertex

variable {n b : ℕ} {seed : Fin b → Fin n} {G : SimpleGraph (Fin n)}

private def tap (i : Fin b) : Fin (b + 7) := ⟨i, by omega⟩

private inductive Wire (seed : Fin b → Fin n) : Vertex n b → Vertex n b → Prop
  | step (k l : Fin (b + 7)) (h : k.val + 1 = l.val) : Wire seed (.path k) (.path l)
  | start (k : Fin (b + 7)) (i : Fin b) (e : k.val = i.val) : Wire seed (.path k) (.cell i i)
  | next (i j k : Fin b) (h : i.val ≤ j.val) (e : j.val + 1 = k.val) :
      Wire seed (.cell i j) (.cell i k)
  | leaf (i j : Fin b) (h : i.val < j.val) : Wire seed (.cell i j) (.cell j i)
  | finish (i j : Fin b) (h : j.val + 1 = b) : Wire seed (.cell i j) (.old (seed i))

private def adj (G : SimpleGraph (Fin n)) (seed : Fin b → Fin n) (u v : Vertex n b) : Prop :=
  Wire seed u v ∨ Wire seed v u ∨ ∃ x y, u = old x ∧ v = old y ∧ G.Adj x y

private abbrev Schedule (G : SimpleGraph (Fin n)) (seed : Fin b → Fin n) :=
  TimedCalls (adj G seed) {path 0} (b + 6)

private def arrival (t : Fin n → ℕ) : Vertex n b → ℕ
  | .old v => b + 2 + t v
  | .path k => k.val
  | .cell i j => if i.val ≤ j.val then j.val + 2 else i.val + 4

private theorem wire_time (t : Fin n → ℕ) {u v : Vertex n b}
    (h : Wire seed u v) : arrival t u < arrival t v := by
  cases h <;> simp only [arrival] <;> (try split_ifs) <;> omega

private theorem wire_unique (s : TimedCalls G.Adj (Set.range seed) 4) {u v w : Vertex n b}
    (hv : Wire seed u v) (hw : Wire seed u w) (he : arrival s.time v = arrival s.time w) :
    v = w := by
  have zero (i : Fin b) : s.time (seed i) = 0 := (s.time_zero _).mpr ⟨i, rfl⟩
  cases hv <;> cases hw <;> simp only [arrival, zero] at he <;>
    (try simp only [path.injEq, cell.injEq, true_and]) <;> (try split_ifs at he) <;> omega

private theorem extend (s : TimedCalls G.Adj (Set.range seed) 4) : Nonempty (Schedule G seed) := by
  classical
  let t := arrival (b := b) s.time
  let calls (u v : Vertex n b) := Wire seed u v ∨
    ∃ x, 0 < s.time x ∧ u = old (s.sender x) ∧ v = old x
  have recv (v) (hv : 0 < t v) : ∃ u, calls u v := by
    cases v with
    | old v =>
      by_cases h : s.time v = 0
      · obtain ⟨i, rfl⟩ := (s.time_zero v).mp h
        have := i.isLt
        exact ⟨_, Or.inl (.finish i ⟨b - 1, by omega⟩ (by simp; omega))⟩
      · exact ⟨_, Or.inr ⟨v, Nat.pos_of_ne_zero h, rfl, rfl⟩⟩
    | path k =>
      change 0 < k.val at hv
      exact ⟨_, Or.inl (.step ⟨k.val - 1, by omega⟩ k (by simp; omega))⟩
    | cell i j =>
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact ⟨_, Or.inl (.next i ⟨j.val - 1, by omega⟩ j (by simp; omega) (by simp; omega))⟩
      · obtain rfl := Fin.ext h
        exact ⟨_, Or.inl (.start (tap i) i rfl)⟩
      · exact ⟨_, Or.inl (.leaf j i h)⟩
  let sender v := if h : 0 < t v then (recv v h).choose else v
  have sent (v) (hv : 0 < t v) : calls (sender v) v := by
    simp only [sender, dite_eq_left hv]
    exact (recv v hv).choose_spec
  refine ⟨⟨t, sender, ?_, ?_, ?_, ?_⟩⟩
  · rintro (x | k | ⟨i, j⟩)
    · exact Nat.add_le_add_left (s.time_le x) _
    · exact Nat.le_of_lt_succ k.isLt
    · simp only [t, arrival]; split <;> omega
  · intro v
    cases v with
    | old x => simp [t, arrival]
    | path k => exact ⟨fun h => congrArg path (Fin.ext h), fun h => congrArg Fin.val (path.inj h)⟩
    | cell i j => simp [t, arrival]; split <;> omega
  · intro v hv
    generalize hu : sender v = u
    have h : calls u v := hu ▸ sent v hv
    rcases h with h | ⟨x, hx, rfl, rfl⟩
    · exact ⟨Or.inl h, wire_time s.time h⟩
    · exact ⟨Or.inr (Or.inr ⟨_, _, rfl, rfl, (s.call x hx).1⟩),
        Nat.add_lt_add_left (s.call x hx).2 _⟩
  · intro v w hv he hs
    have h₁ := sent v hv
    have h₂ := sent w (he ▸ hv)
    rw [← hs] at h₂
    generalize sender v = u at h₁ h₂
    rcases h₁ with h | ⟨x, hx, rfl, rfl⟩ <;> rcases h₂ with h' | ⟨y, hy, hy', rfl⟩
    · exact wire_unique s h h' he
    · subst u; cases h
    · cases h'
    · exact congrArg old (s.unique _ _ hx (Nat.add_left_cancel he) (old.inj hy'))

/-! ## Recovering the four-round schedule -/

-- First use offset zero to force the path. Each branch must then wait an extra round,
-- which allows offset two: one for the call and one for the wait.
private def level (d : ℕ) : Vertex n b → ℕ
  | .path k => k.val
  | .cell i j => max i.val j.val + d
  | .old _ => b + d

private theorem lower (s : Schedule G seed) (d : ℕ)
    (start : ∀ (k : Fin (b + 7)) (i : Fin b), k.val = i.val → s.sender (cell i i) = path k →
      k.val < s.time (cell i i) → k.val + d ≤ s.time (cell i i)) (v) : level d v ≤ s.time v := by
  induction ht : s.time v using Nat.strongRecOn generalizing v with
  | ind t ih =>
    by_cases h : s.time v = 0
    · have hz : v = path 0 := (s.time_zero v).mp h
      subst v
      exact Nat.zero_le _
    obtain ⟨ha, hlt⟩ := s.call v (Nat.pos_of_ne_zero h)
    have hu := ih _ (hlt.trans_eq ht) _ rfl
    generalize hs : s.sender v = u at ha hlt hu
    rcases ha with ha | ha | ⟨x, y, rfl, rfl, _⟩
    · cases ha with
      | start k i e =>
        have h := start k i e hs (lt_of_le_of_lt hu hlt)
        simp only [level, max_self]
        omega
      | _ => simp only [level] at hu ⊢; omega
    · cases ha <;> simp only [level] at hu ⊢ <;> omega
    · simp only [level] at hu ⊢; omega

private theorem forced (s : Schedule G seed) (k l : Fin (b + 7)) (e : k.val + 1 = l.val)
    (hl : s.time (path l) = l.val) :
    s.sender (path l) = path k ∧ s.time (path k) = k.val := by
  obtain ⟨ha, hlt⟩ := s.call (path l) (by omega)
  have hu := lower s 0 (fun _ _ _ _ _ => by omega) (s.sender (path l))
  generalize hs : s.sender (path l) = u at ha hlt hu
  rcases ha with ha | ha | ⟨_, _, _, h, _⟩
  · cases ha with
    | step i _ hi =>
      have hik : i = k := by omega
      subst i
      exact ⟨rfl, by simp only [level] at hu; omega⟩
  · cases ha <;> simp only [level] at hu <;> omega
  · cases h

private theorem path_time (s : Schedule G seed) (l : Fin (b + 7)) : s.time (path l) = l.val := by
  have h (i : ℕ) (hi : i ≤ b + 6) : s.time (path ⟨i, by omega⟩) = i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      exact le_antisymm (s.time_le _) (lower s 0 (fun _ _ _ _ _ => by omega) (path ⟨_, by omega⟩))
    | of_succ k hk ih => exact (forced s ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl ih).2
  exact h l.val (by omega)

private theorem earliest (s : Schedule G seed) (x : Fin n) : b + 2 ≤ s.time (old x) := by
  refine lower s 2 ?_ (old x)
  intro k i e hs hlt
  let l : Fin (b + 7) := ⟨k.val + 1, by omega⟩
  have hl : s.time (path l) = k.val + 1 := path_time s l
  have hp := (forced s k l rfl hl).1
  have hpos : 0 < s.time (cell i i) := by omega
  by_contra h
  have he := s.unique _ _ hpos (by omega : s.time (cell i i) = s.time (path l)) (hs.trans hp.symm)
  cases he

-- Even if an originator received late, the original schedule may start with it informed.
-- Every other original vertex must have received from inside the original graph.
private theorem restrict (s : Schedule G seed) :
    Nonempty (TimedCalls G.Adj (Set.range seed) 4) := by
  classical
  have incoming (x) (hx : x ∉ Set.range seed) : ∃ y,
      s.sender (old x) = old y ∧ G.Adj y x ∧ s.time (old y) < s.time (old x) := by
    obtain ⟨ha, ht⟩ := s.call (old x) (by have := earliest s x; omega)
    generalize s.sender (old x) = u at ha ht
    rcases ha with ha | ha | ⟨y, z, rfl, he, hy⟩
    · cases ha with
      | finish i _ _ => exact (hx ⟨i, rfl⟩).elim
    · cases ha
    · cases he
      exact ⟨_, rfl, hy, ht⟩
  let t x := if x ∈ Set.range seed then 0 else s.time (old x) - (b + 2)
  let p x := if h : x ∈ Set.range seed then x else (incoming x h).choose
  have sent (x) (hx : 0 < t x) : s.sender (old x) = old (p x) ∧ G.Adj (p x) x ∧
      s.time (old (p x)) < s.time (old x) ∧ t x = s.time (old x) - (b + 2) := by
    have hn : x ∉ Set.range seed := fun h => by rw [show t x = 0 from ite_eq_left h] at hx; omega
    simp only [p, t, dite_eq_right hn, ite_eq_right hn, and_true]
    exact (incoming x hn).choose_spec
  refine ⟨⟨t, p, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have := s.time_le (old x)
    unfold t
    split <;> omega
  · intro x
    by_cases h : x ∈ Set.range seed
    · exact iff_of_true (ite_eq_left h) h
    obtain ⟨y, _, _, hy⟩ := incoming x h
    exact iff_of_false (Nat.ne_of_gt (show 0 < t x by
      unfold t
      rw [ite_eq_right h]
      exact Nat.sub_pos_of_lt ((earliest s y).trans_lt hy))) h
  · intro x hx
    obtain ⟨_, ha, hlt, ht⟩ := sent x hx
    refine ⟨ha, ?_⟩
    have hp : t (p x) ≤ s.time (old (p x)) - (b + 2) := by
      unfold t
      split <;> omega
    rw [ht]
    exact hp.trans_lt (Nat.sub_lt_sub_right (earliest s _) hlt)
  · intro x y hx he hp
    obtain ⟨hsx, _, _, htx⟩ := sent x hx
    obtain ⟨hsy, _, _, hty⟩ := sent y (he ▸ hx)
    apply old.inj (b := b)
    exact s.unique _ _ (by omega) (by omega) (by rw [hsx, hsy, hp])

/-! ## Enumerating the new edges -/

private def tip (i : Fin b) : Fin b := ⟨b - 1, by have := i.isLt; omega⟩

private def parent (i j : Fin b) : Vertex n b :=
  if i.val = j.val then path (tap i)
  else if i.val < j.val then cell i ⟨j.val - 1, by omega⟩ else cell j i

private def wires (seed : Fin b → Fin n) : List (Vertex n b × Vertex n b) :=
  (List.finRange (b + 6)).map (fun k => (path k.castSucc, path k.succ)) ++
    ((List.finRange b).product (List.finRange b)).map (fun p => (parent p.1 p.2, cell p.1 p.2)) ++
    (List.finRange b).map (fun i => (cell i (tip i), old (seed i)))

private theorem wires_nodup (seed : Fin b → Fin n) : (wires seed).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (List.nodup_finRange _).map fun _ _ h => Fin.succ_injective _ (path.inj (Prod.mk.inj h).2)
  · apply ((List.nodup_finRange _).product (List.nodup_finRange _)).map
    exact fun _ _ h => Prod.ext (cell.inj (Prod.mk.inj h).2).1 (cell.inj (Prod.mk.inj h).2).2
  · simp; grind
  · exact (List.nodup_finRange _).map fun _ _ h => (cell.inj (Prod.mk.inj h).1).1
  · simp; grind

private theorem mem_wires (u v : Vertex n b) : (u, v) ∈ wires seed ↔ Wire seed u v := by
  have grid (i j : Fin b) : (i, j) ∈ (List.finRange b).product (List.finRange b) := by simp
  simp only [wires, List.mem_append, List.mem_map, Prod.exists, grid, List.mem_finRange, true_and]
  constructor
  · rintro ((⟨k, he⟩ | ⟨i, j, he⟩) | ⟨i, he⟩) <;> cases he
    · exact .step _ _ rfl
    · unfold parent
      split_ifs with e h
      · obtain rfl := Fin.ext e
        exact .start _ _ rfl
      · exact .next _ _ _ (by simp; omega) (by simp; omega)
      · exact .leaf _ _ (by omega)
    · exact .finish _ _ (by have := i.isLt; simp [tip]; omega)
  · intro h
    cases h with
    | step k l e =>
      refine Or.inl (Or.inl ⟨⟨k.val, by omega⟩, ?_⟩)
      exact Prod.ext rfl (congrArg path (Fin.ext e))
    | start k i e =>
      refine Or.inl (Or.inr ⟨i, i, Prod.ext ?_ rfl⟩)
      simpa [parent] using congrArg (path (n := n)) (show tap i = k from Fin.ext e.symm)
    | next i j k h e =>
      refine Or.inl (Or.inr ⟨i, k, Prod.ext ?_ rfl⟩)
      simp only [parent, ite_eq_right (by omega : i.val ≠ k.val),
        ite_eq_left (by omega : i.val < k.val)]
      exact congrArg (cell i) (Fin.ext (by simp; omega))
    | leaf i j h =>
      exact Or.inl (Or.inr ⟨j, i, by simp [parent, h.not_gt, h.ne']⟩)
    | finish i j h =>
      exact Or.inr ⟨i, Prod.ext (congrArg (cell i) (Fin.ext (by simp [tip]; omega))) rfl⟩

private abbrev count (n b : ℕ) := n + (b + 7 + b * b)

private def number : Vertex n b ≃ Fin (count n b) :=
  let shape : Vertex n b ≃ Fin n ⊕ Fin (b + 7) ⊕ (Fin b × Fin b) := {
    toFun := fun v => match v with
      | .old x => .inl x
      | .path k => .inr (.inl k)
      | .cell i j => .inr (.inr (i, j))
    invFun := fun v => match v with
      | .inl x => old x
      | .inr (.inl k) => path k
      | .inr (.inr (i, j)) => cell i j
    left_inv := by intro v; cases v <;> rfl
    right_inv := by rintro (x | k | ⟨i, j⟩) <;> rfl }
  shape.trans ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)

private def code (v : Vertex n b) := (number v).val

private theorem code_inj : Function.Injective (code (n := n) (b := b)) :=
  fun _ _ h => number.injective (Fin.ext h)

private def extra (seed : Fin b → Fin n) := (wires seed).map (Prod.map code code)

private theorem mem_extra {u v : Vertex n b} : (code u, code v) ∈ extra seed ↔ Wire seed u v := by
  rw [← mem_wires]
  change Prod.map code code (u, v) ∈ (wires seed).map (Prod.map code code) ↔ _
  exact List.mem_map_of_injective (code_inj.prodMap code_inj)

private abbrev Edges := List (ℕ × ℕ)

private def augment (es : Edges) (seed : Fin b → Fin n) : MinimumBroadcastTimeInstance :=
  (count n b, es ++ extra seed, [n], b + 6)

private theorem wire_outside {u v : Vertex n b} (h : Wire seed u v) : n ≤ code u := by
  have p (k : Fin (b + 7)) : n ≤ code (path (n := n) k) := Nat.le_add_right n k.val
  have c (i j : Fin b) : n ≤ code (cell (n := n) i j) :=
    Nat.le_add_right n (b + 7 + (j.val + b * i.val))
  cases h <;> first | apply p | apply c

private theorem augment_wellFormed (es : Edges) (seed : Fin b → Fin n) (hnd : es.Nodup)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) :
    WellFormed (augment es seed) := by
  have out (e) (he : e ∈ extra seed) : n ≤ e.1 := by
    obtain ⟨⟨u, v⟩, h, rfl⟩ := List.mem_map.mp he
    exact wire_outside ((mem_wires _ _).mp h)
  refine ⟨⟨⟨List.nodup_append.mpr ⟨hnd, ?_, ?_⟩, ?_⟩, by simp [augment], ?_,
    by simp [augment]⟩, rfl⟩
  · exact (wires_nodup seed).map (code_inj.prodMap code_inj)
  · rintro e he _ hf rfl
    exact (hw e he).1.not_ge (out e hf)
  · intro e he
    change e ∈ es ++ extra seed at he
    change e.1 < count n b ∧ e.2 < count n b ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es ++ extra seed
    rcases List.mem_append.mp he with he | he
    · obtain ⟨ha, hb, hc, hd⟩ := hw e he
      exact ⟨ha.trans_le (Nat.le_add_right _ _), hb.trans_le (Nat.le_add_right _ _), hc,
        fun hr => (List.mem_append.mp hr).elim hd fun h => hb.not_ge (out _ h)⟩
    · obtain ⟨⟨u, v⟩, h, rfl⟩ := List.mem_map.mp he
      have hu := (mem_wires _ _).mp h
      have ht := wire_time (fun _ => 0) hu
      refine ⟨(number u).isLt, (number v).isLt, fun he => ht.ne (congrArg _ (code_inj he)), ?_⟩
      intro hr
      rcases List.mem_append.mp hr with hr | hr
      · exact (hw _ hr).2.1.not_ge (wire_outside hu)
      · exact ht.not_ge (wire_time _ (mem_extra.mp hr)).le
  · simp [augment, count]

private theorem augment_adj (es : Edges) (seed : Fin b → Fin n)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) (u v : Vertex n b) :
    (Graph (augment es seed)).Adj (number u) (number v) ↔
      adj (Cslib.Complexity.Karp.edgeGraph n es) seed u v := by
  change number u ≠ number v ∧ ((code u, code v) ∈ es ++ extra seed ∨
    (code v, code u) ∈ es ++ extra seed) ↔ _
  rw [List.mem_append, List.mem_append, mem_extra, mem_extra]
  have orig (w : Vertex n b) (h : code w < n) : w = old ⟨code w, h⟩ := code_inj rfl
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · obtain ⟨hx, hy, hne', _⟩ := hw _ h
      exact Or.inr (Or.inr ⟨_, _, orig u hx, orig v hy,
        ⟨fun e => hne' (congrArg (@Fin.val n) e), Or.inl h⟩⟩)
    · exact Or.inl h
    · obtain ⟨hx, hy, hne', _⟩ := hw _ h
      exact Or.inr (Or.inr ⟨_, _, orig u hy, orig v hx,
        ⟨fun e => hne' (congrArg (@Fin.val n) e.symm), Or.inr h⟩⟩)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨x, y, rfl, rfl, h⟩)
    · exact ⟨fun he => (wire_time (fun _ => 0) h).ne (congrArg _ (number.injective he)),
        Or.inl (Or.inr h)⟩
    · exact ⟨fun he => (wire_time (fun _ => 0) h).ne (congrArg _ (number.injective he.symm)),
        Or.inr (Or.inr h)⟩
    · exact ⟨fun he => h.ne (old.inj (number.injective he)), h.2.imp Or.inl Or.inl⟩

/-! ## The encoding on lists of natural numbers -/

private def slot (n b i j : ℕ) := n + (b + 7 + (j + b * i))

private def feed (n b i j : ℕ) :=
  if i = j then n + i else if i < j then slot n b i (j - 1) else slot n b j i

private def build (n : ℕ) (a : List ℕ) : Edges :=
  let b := a.length
  (List.range (b + 6)).map (fun k => (n + k, n + (k + 1))) ++
    (List.range b).flatMap (fun i => (List.range b).map fun j => (feed n b i j, slot n b i j)) ++
    a.zipIdx.map (fun p => (slot n b p.2 (b - 1), p.1))

private def reduce (x : MinimumBroadcastTimeFixedKInstance) : MinimumBroadcastTimeInstance :=
  (count x.1 x.2.2.length, x.2.1 ++ build x.1 x.2.2, [x.1], x.2.2.length + 6)

private theorem build_eq (a : List ℕ) (seed : Fin a.length → Fin n)
    (hs : ∀ i, (seed i).val = a.get i) : build n a = extra seed := by
  have hr (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
    apply List.ext_getElem <;> simp
  have hz : a.zipIdx = (List.finRange a.length).map fun i => ((seed i).val, i.val) := by
    apply List.ext_getElem <;> simp [hs]
  have hp (i j : Fin a.length) : code (parent (n := n) i j) = feed n a.length i j := by
    unfold parent feed
    split_ifs <;> rfl
  unfold build extra wires
  simp only [hr, hz, List.product, List.map_append, List.map_map, List.flatMap_map,
    List.map_flatMap, Function.comp_def, Prod.map_apply, hp]
  rfl

private theorem reduce_correct (x : MinimumBroadcastTimeFixedKInstance)
    (hw : MinimumBroadcastTime.WellFormed (withBound 4 x)) :
    WellFormed (reduce x) ∧
      (MinimumBroadcastTimeFeasible (reduce x) ↔ MinimumBroadcastTimeFeasible (withBound 4 x)) := by
  rcases x with ⟨n, es, a⟩
  let seed : Fin a.length → Fin n := fun i => ⟨a.get i, hw.2.2.1 _ (a.get_mem i)⟩
  have he : reduce (n, es, a) = augment es seed := by
    simp only [reduce, augment, build_eq a seed (fun _ => rfl)]
  rw [he]
  refine ⟨augment_wellFormed es seed hw.1.1 hw.1.2, ?_⟩
  have hb (u : Vertex n a.length) :
      number u ∈ baseSet (augment es seed) ↔ u ∈ ({path 0} : Set _) := by
    change code u ∈ [n] ↔ u = path 0
    rw [List.mem_singleton]
    exact ⟨fun h => code_inj h, fun h => congrArg code h⟩
  have ha : baseSet (withBound 4 (n, es, a)) = Set.range seed := by
    ext v
    change v.val ∈ a ↔ ∃ i, seed i = v
    simp only [List.mem_iff_get]
    exact exists_congr fun i => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [feasible_iff_timedCalls, feasible_iff_timedCalls, ha]
  refine (timedCalls_equiv (K := a.length + 6) number (augment_adj es seed hw.1.2) hb).trans ?_
  exact ⟨fun ⟨s⟩ => restrict s, fun ⟨s⟩ => extend s⟩

/-! ## Polynomial time -/

private theorem polySlot {α : Type} [MetaMathlibExt.BitstringEncoding α] {n b i j : α → ℕ}
    (hn : PolyRaw n) (hb : PolyRaw b) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => slot (n x) (b x) (i x) (j x)) :=
  hn.natAdd ((hb.natAdd (.const 7)).natAdd (hj.natAdd (hb.natMul hi)))

private theorem polyFeed {α : Type} [MetaMathlibExt.BitstringEncoding α] {n b i j : α → ℕ}
    (hn : PolyRaw n) (hb : PolyRaw b) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => feed (n x) (b x) (i x) (j x)) := by
  refine (PolyRaw.ite ((hi.pair hj).comp .natEq) (hn.natAdd hi)
    (PolyRaw.ite ((hi.pair hj).comp .natLt) (polySlot hn hb hi (hj.natSub (.const 1)))
      (polySlot hn hb hj hi))).congr fun x => ?_
  simp [feed]

private theorem polyBuild : PolyRaw (fun p : ℕ × List ℕ => build p.1 p.2) := by
  have hr : PolyRaw (fun a : List ℕ => List.range (a.length + 6)) :=
    PolyRaw.range (PolyRaw.length.natAdd (.const 6)) (Polynomial.X + Polynomial.C 6)
      (fun a => by simpa using PolyRaw.length_le_encode_list a)
  have hl : PolyRaw (fun p : ℕ × List ℕ =>
      (List.range (p.2.length + 6)).map fun k => (p.1 + k, p.1 + (k + 1))) := by
    refine PolyRaw.listMap (f := fun p k => (p.1 + k, p.1 + (k + 1))) (PolyRaw.snd.comp hr) ?_
    have hn : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => q.1.1) := PolyRaw.fst.comp .fst
    exact (hn.natAdd .snd).pair (hn.natAdd (PolyRaw.snd.natAdd (.const 1)))
  have hg : PolyRaw (fun p : ℕ × List ℕ => (List.range p.2.length).flatMap fun i =>
      (List.range p.2.length).map fun j => (feed p.1 p.2.length i j, slot p.1 p.2.length i j)) := by
    have hidx : PolyRaw (fun p : ℕ × List ℕ => List.range p.2.length) :=
      PolyRaw.snd.comp PolyRaw.rangeLength
    refine PolyRaw.listFlatMap (f := fun p i => (List.range p.2.length).map fun j =>
      (feed p.1 p.2.length i j, slot p.1 p.2.length i j)) hidx ?_
    refine PolyRaw.listMap (f := fun p j => (feed p.1.1 p.1.2.length p.2 j,
      slot p.1.1 p.1.2.length p.2 j)) (PolyRaw.fst.comp hidx) ?_
    let A := ((ℕ × List ℕ) × ℕ) × ℕ
    have hn : PolyRaw (fun q : A => q.1.1.1) := (PolyRaw.fst.comp .fst).comp .fst
    have hb : PolyRaw (fun q : A => q.1.1.2.length) :=
      ((PolyRaw.fst.comp .fst).comp .snd).comp .length
    have hi : PolyRaw (fun q : A => q.1.2) := PolyRaw.fst.comp .snd
    exact (polyFeed hn hb hi .snd).pair (polySlot hn hb hi .snd)
  have hf : PolyRaw (fun p : ℕ × List ℕ => p.2.zipIdx.map fun q =>
      (slot p.1 p.2.length q.2 (p.2.length - 1), q.1)) := by
    refine PolyRaw.listMapIdx (h := fun p : ℕ × List ℕ => p.2)
      (f := fun p q => (slot p.1 p.2.length q.2 (p.2.length - 1), q.1)) PolyRaw.snd ?_
    have hb : PolyRaw (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.1.2.length) :=
      (PolyRaw.fst.comp .snd).comp .length
    exact (polySlot (PolyRaw.fst.comp .fst) hb (PolyRaw.snd.comp .snd)
      (hb.natSub (.const 1))).pair (PolyRaw.snd.comp .fst)
  exact (hl.append hg).append hf

private theorem polyReduce : PolyRaw reduce := by
  have hn : PolyRaw (fun x : MinimumBroadcastTimeFixedKInstance => x.1) := .fst
  have ha : PolyRaw (fun x : MinimumBroadcastTimeFixedKInstance => x.2.2) := PolyRaw.snd.comp .snd
  have hb := ha.comp PolyRaw.length
  exact (hn.natAdd ((hb.natAdd (.const 7)).natAdd (hb.natMul hb))).pair
    (((PolyRaw.snd.comp .fst).append ((hn.pair ha).comp polyBuild)).pair
      (hn.singleton.pair (hb.natAdd (.const 6))))

/-- **SAT reduces to MINIMUM BROADCAST TIME with a single originator.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND49], comment; Slater, Cockayne
and Hedetniemi (1981). -/
public theorem satDec_polyManyOneRed_minimumBroadcastTimeSingleOriginator :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumBroadcastTimeSingleOriginatorDec := by
  obtain ⟨f, hf, h⟩ := exists_wellFormed_reduction 4 le_rfl
  obtain ⟨g, hg, henc⟩ := polyReduce
  refine ⟨g ∘ f, hf.comp hg, fun x => ?_⟩
  obtain ⟨i, hi, hw, hs⟩ := h x
  obtain ⟨h₁, h₂⟩ := reduce_correct i hw
  rw [hs, Function.comp_apply, hi, henc]
  simp only [minimumBroadcastTimeFixedKDec, minimumBroadcastTimeSingleOriginatorDec,
    bitDecode_bitEncode, decide_eq_decide, hw, h₁, h₂]

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
