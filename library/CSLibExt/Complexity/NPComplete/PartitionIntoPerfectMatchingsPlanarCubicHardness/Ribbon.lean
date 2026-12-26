/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Chain
import Mathlib.Data.Finset.Max

/-!
# Pairing the terminals of signed triples

Each occurrence has two terminals. Choose the input terminal according to the sign, so that
its bit is the unsigned value of the key. Pair the other terminal with the input at the next
occurrence of that key, allowing wraparound and singletons.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
namespace Triples

/-- Read position `j` in the cyclic order of `n` positions starting just after `i`. -/
def rank (n i j : ℕ) : ℕ := if i < j then j else n + j

/-- Among the positions of the same key, `j` is first in cyclic order after `i`.
Bounds on `i` and `j` are supplied separately. -/
def Next (t : Triples) (i j : ℕ) : Prop :=
  (t.entry i).1 = (t.entry j).1 ∧ ∀ k < 3 * t.count, (t.entry i).1 = (t.entry k).1 →
    rank (3 * t.count) i j ≤ rank (3 * t.count) i k

variable {t : Triples} {i j k : ℕ}

private theorem forwards (hi : i < 3 * t.count) : ∃! j, j < 3 * t.count ∧ t.Next i j := by
  let s := (Finset.range (3 * t.count)).filter fun k => (t.entry i).1 = (t.entry k).1
  have mem (k) : k ∈ s ↔ k < 3 * t.count ∧ (t.entry i).1 = (t.entry k).1 := by
    simp [s]
  obtain ⟨j, hj, min⟩ := s.exists_min_image (rank (3 * t.count) i)
    ⟨i, (mem i).mpr ⟨hi, rfl⟩⟩
  obtain ⟨hj', he⟩ := (mem j).mp hj
  refine ⟨j, ⟨hj', he, fun k hk h => min k ((mem k).mpr ⟨hk, h⟩)⟩, ?_⟩
  rintro k ⟨hk, h, hmin⟩
  have e := le_antisymm (hmin j hj' he) (min k ((mem k).mpr ⟨hk, h⟩))
  unfold rank at e
  split_ifs at e <;> omega

private theorem backwards (hj : j < 3 * t.count) : ∃! i, i < 3 * t.count ∧ t.Next i j := by
  let s := (Finset.range (3 * t.count)).filter fun k => (t.entry k).1 = (t.entry j).1
  have mem (k) : k ∈ s ↔ k < 3 * t.count ∧ (t.entry k).1 = (t.entry j).1 := by
    simp [s]
  let weight (k : ℕ) := if k < j then 3 * t.count + k else k
  obtain ⟨i, hi, max⟩ := s.exists_max_image weight ⟨j, (mem j).mpr ⟨hj, rfl⟩⟩
  obtain ⟨hi', he⟩ := (mem i).mp hi
  refine ⟨i, ⟨hi', he, ?_⟩, ?_⟩
  · intro k hk h
    have e := max k ((mem k).mpr ⟨hk, h.symm.trans he⟩)
    unfold weight at e
    unfold rank
    split_ifs at * <;> omega
  · rintro k ⟨hk, h, hmin⟩
    have e := max k ((mem k).mpr ⟨hk, h⟩)
    have d := hmin i hi' (h.trans he.symm)
    unfold weight at e
    unfold rank at d
    split_ifs at * <;> omega

private theorem constant {g : ℕ → Bool}
    (h : ∀ i < 3 * t.count, ∀ j < 3 * t.count, t.Next i j → g i = g j)
    (hi : i < 3 * t.count) (hj : j < 3 * t.count)
    (he : (t.entry i).1 = (t.entry j).1) (hij : i ≤ j) : g i = g j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    obtain ⟨k, ⟨hk, e, hmin⟩, -⟩ := backwards hj
    have hm := hmin i hi (e.trans he.symm)
    have hh : i ≤ k ∧ k < j := by unfold rank at hm; split_ifs at hm <;> omega
    exact (ih k hh.2 hk (he.trans e.symm) hh.1).trans (h k hk j hj ⟨e, hmin⟩)

/-- Number the six terminals of each triple from left to right. The uncomplemented
occurrences are at offsets 0, 3, and 4 and their complements at 2, 1, and 5. -/
def socket (i : ℕ) (flip : Bool) : ℕ :=
  6 * (i / 3) + if i % 3 = 0 then (if flip then 2 else 0)
    else if i % 3 = 1 then (if flip then 1 else 3) else (if flip then 5 else 4)

/-- The occurrence at physical column `c`. -/
def index (c : ℕ) : ℕ :=
  3 * (c / 6) + if c % 6 < 4 then c % 2 else 2

/-- At physical column `c` the complement of the signed bit is displayed. -/
def reversed (c : ℕ) : Bool := decide (c % 6 = 1 ∨ c % 6 = 2 ∨ c % 6 = 5)

private theorem unsocket (i : ℕ) (b : Bool) :
    index (socket i b) = i ∧ reversed (socket i b) = b := by
  cases b <;> simp only [index, reversed, socket, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, decide_eq_false_iff_not] <;> split_ifs <;> omega

private theorem socket_index (c : ℕ) : socket (index c) (reversed c) = c := by
  simp only [socket, index, reversed, decide_eq_true_eq]
  split_ifs <;> omega

/-- The input (`false`) or output (`true`) terminal of occurrence `i`, accounting for its sign. -/
def port (t : Triples) (i : ℕ) (b : Bool) : ℕ := socket i (b ^^ (t.entry i).2)

private theorem port_lt (hi : i < 3 * t.count) (b : Bool) : t.port i b < 6 * t.count := by
  unfold port socket
  split_ifs <;> omega

private theorem port_inj {b d : Bool} (he : t.port i b = t.port j d) : i = j ∧ b = d := by
  have a := unsocket i (b ^^ (t.entry i).2)
  have a' := unsocket j (d ^^ (t.entry j).2)
  unfold port at he
  rw [he] at a
  obtain rfl := a.1.symm.trans a'.1
  have e := a.2.symm.trans a'.2
  exact ⟨rfl, by cases h : (t.entry i).2 <;> simpa [h] using e⟩

/-- A directed link runs from an output to the input at the next occurrence of the key. -/
def Link (t : Triples) (c d : ℕ) : Prop :=
  ∃ i < 3 * t.count, ∃ j < 3 * t.count,
    t.Next i j ∧ t.port i true = c ∧ t.port j false = d

/-- Pair the two ends of a directed link in either order. -/
def Pair (t : Triples) (c d : ℕ) : Prop := t.Link c d ∨ t.Link d c

variable {c d e : ℕ}

private theorem unique {c d e : ℕ} (h : t.Pair c d) (g : t.Pair c e) : d = e := by
  rcases h with ⟨i, hi, j, hj, hn, rfl, rfl⟩ | ⟨i, hi, j, hj, hn, rfl, rfl⟩ <;>
    rcases g with ⟨k, hk, l, hl, hm, h1, h2⟩ | ⟨k, hk, l, hl, hm, h1, h2⟩
  · obtain rfl := (port_inj h1).1.symm
    rw [(forwards hi).unique ⟨hj, hn⟩ ⟨hl, hm⟩, h2]
  · have := (port_inj h2).2; contradiction
  · have := (port_inj h1).2; contradiction
  · obtain rfl := (port_inj h2).1.symm
    rw [(backwards hj).unique ⟨hi, hn⟩ ⟨hk, hm⟩, h1]

/-- Every terminal in range belongs to a link, even for a key occurring just once. -/
theorem has_pair (hc : c < 6 * t.count) : ∃ d, t.Pair c d := by
  have hi : index c < 3 * t.count := by unfold index; split_ifs <;> omega
  have h : t.port (index c) (reversed c ^^ (t.entry (index c)).2) = c := by
    simp [port, socket_index]
  cases hb : reversed c ^^ (t.entry (index c)).2 with
  | false =>
    obtain ⟨j, ⟨hj, hn⟩, -⟩ := backwards hi
    exact ⟨_, .inr ⟨j, hj, _, hi, hn, rfl, hb ▸ h⟩⟩
  | true =>
    obtain ⟨j, ⟨hj, hn⟩, -⟩ := forwards hi
    exact ⟨_, .inl ⟨_, hi, j, hj, hn, hb ▸ h, rfl⟩⟩

/-- Partner of terminal `c`. Out-of-range inputs are fixed. -/
noncomputable def mate (t : Triples) (c : ℕ) : ℕ :=
  if h : c < 6 * t.count then (has_pair h).choose else c

/-- For `c < 6 * t.count`, its partner is `d` exactly when a link connects the two in
either direction. -/
theorem mate_iff (hc : c < 6 * t.count) : t.mate c = d ↔ t.Pair c d := by
  have hp : t.Pair c (t.mate c) := by
    rw [mate, dite_eq_left hc]
    exact (has_pair hc).choose_spec
  exact ⟨fun h => h ▸ hp, unique hp⟩

/-- On the terminal range the partner map is a fixed-point-free involution. -/
theorem mate_spec (hc : c < 6 * t.count) :
    t.mate c < 6 * t.count ∧ t.mate c ≠ c ∧ t.mate (t.mate c) = c := by
  have h := (mate_iff hc).mp (rfl : t.mate c = t.mate c)
  have bound : t.mate c < 6 * t.count := by
    rcases h with ⟨i, hi, j, hj, _, _, hd⟩ | ⟨i, hi, j, hj, _, hd, _⟩
    · rw [← hd]
      exact port_lt hj _
    rw [← hd]
    exact port_lt hi _
  refine ⟨bound, ?_, (mate_iff bound).mpr (Or.symm h)⟩
  intro he
  rw [he] at h
  rcases h with h | h <;> obtain ⟨i, _, j, _, _, a, b⟩ := h <;>
    have := (port_inj (a.trans b.symm)).2 <;> contradiction

/-- Permitted terminal patterns at a single triple. Terminals at offsets 0, 3, and 4
carry signed bits which must be mixed. The other three carry their complements. -/
def pattern (f : ℕ → Bool) : Prop :=
  f 2 = !(f 0) ∧ f 1 = !(f 3) ∧ f 5 = !(f 4) ∧ mixed (f 0) (f 3) (f 4)

/-- The terminal bits obey the triple tests and are opposite across every link. -/
def routed (t : Triples) (f : ℕ → Bool) : Prop :=
  (∀ s < t.count, pattern (fun j => f (6 * s + j))) ∧
    ∀ c < 6 * t.count, f (t.mate c) = !(f c)

private theorem patterns {f : ℕ → Bool} :
    (∀ s < t.count, pattern (fun j => f (6 * s + j))) ↔
      (∀ i < 3 * t.count, f (socket i true) = !(f (socket i false))) ∧
      (∀ s < t.count, mixed (f (socket (3 * s) false))
        (f (socket (3 * s + 1) false)) (f (socket (3 * s + 2) false))) := by
  have eq (s k : ℕ) (hk : k < 3) (b : Bool) :
      socket (3 * s + k) b = 6 * s + if k = 0 then (if b then 2 else 0)
        else if k = 1 then (if b then 1 else 3) else (if b then 5 else 4) := by
    rw [socket, show (3 * s + k) / 3 = s by omega, show (3 * s + k) % 3 = k by omega]
  constructor
  · intro h
    constructor
    · intro i hi
      have hp := h (i / 3) (by omega)
      unfold socket
      rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with h0 | h1 | h2
      · simpa [h0] using hp.1
      · simpa [h1] using hp.2.1
      · simpa [h2] using hp.2.2.1
    · intro s hs
      have e0 := eq s 0 (by decide)
      rw [Nat.add_zero] at e0
      simpa [e0, eq s 1 (by decide), eq s 2 (by decide)] using (h s hs).2.2.2
  · rintro ⟨h, g⟩ s hs
    have e0 := eq s 0 (by decide)
    rw [Nat.add_zero] at e0
    have h0 := h (3 * s) (by omega)
    have h1 := h (3 * s + 1) (by omega)
    have h2 := h (3 * s + 2) (by omega)
    have hm := g s hs
    simp only [e0, eq s 1 (by decide), eq s 2 (by decide)] at h0 h1 h2 hm
    exact ⟨h0, h1, h2, hm⟩

private theorem extract {f : ℕ → Bool} (hf : t.routed f) : ∃ a, t.accepts a := by
  obtain ⟨hopp, hm⟩ := patterns.mp hf.1
  let g (i : ℕ) := f (t.port i false)
  have pair (i : ℕ) (hi : i < 3 * t.count) : f (t.port i true) = !(g i) := by
    unfold g port
    cases he : (t.entry i).2 <;> simp [hopp i hi]
  have h (i : ℕ) (hi : i < 3 * t.count) (j : ℕ) (hj : j < 3 * t.count)
      (hn : t.Next i j) : g i = g j := by
    have e := hf.2 _ (port_lt hi true)
    rw [(mate_iff (port_lt hi true)).mpr (.inl ⟨i, hi, j, hj, hn, rfl, rfl⟩),
      pair i hi, Bool.not_not] at e
    exact e.symm
  classical
  let a (k : ℕ) := decide (∃ j < 3 * t.count, k = (t.entry j).1 ∧ g j = true)
  have val (i : ℕ) (hi : i < 3 * t.count) : a (t.entry i).1 = g i := by
    apply Bool.eq_iff_iff.mpr
    simp only [a, decide_eq_true_eq]
    refine ⟨?_, fun e => ⟨i, hi, rfl, e⟩⟩
    rintro ⟨j, hj, he, gj⟩
    rcases le_total i j with hij | hji
    · exact (constant h hi hj he hij).trans gj
    exact (constant h hj hi he.symm hji).symm.trans gj
  have read_eq (i : ℕ) (hi : i < 3 * t.count) : t.read a i = f (socket i false) := by
    rw [read, val i hi]
    unfold g port
    cases he : (t.entry i).2 <;> simp [hopp i hi]
  refine ⟨a, fun s hs => ?_⟩
  rw [read_eq _ (by omega), read_eq _ (by omega), read_eq _ (by omega)]
  exact hm s hs

/-- For any signed table, terminal bits satisfying each triple pattern and opposite
across every pair exist exactly when a key assignment satisfies the table. This includes
keys with just one occurrence. -/
theorem routed_iff (t : Triples) : (∃ f, t.routed f) ↔ ∃ a, t.accepts a := by
  refine ⟨fun ⟨_, h⟩ => extract h, ?_⟩
  rintro ⟨a, h⟩
  let f (c : ℕ) := t.read a (index c) ^^ reversed c
  have val (i : ℕ) (b : Bool) : f (socket i b) = (t.read a i ^^ b) := by
    simp only [f, (unsocket i b).1, (unsocket i b).2]
  have link {c d} (he : t.Link c d) : f d = !(f c) := by
    obtain ⟨i, _, j, _, hnext, rfl, rfl⟩ := he
    rw [port, port, val, val, read, read, hnext.1]
    cases (t.entry i).2 <;> cases (t.entry j).2 <;> simp
  refine ⟨f, patterns.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i _
    simp [val]
  · intro s hs
    simpa [val] using h s hs
  · intro c hc
    rcases (mate_iff hc).mp (rfl : t.mate c = t.mate c) with e | e
    · exact link e
    rw [link e, Bool.not_not]

end Triples
end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
