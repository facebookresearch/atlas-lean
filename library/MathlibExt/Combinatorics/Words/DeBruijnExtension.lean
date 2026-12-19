/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Vector.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Extending a de Bruijn sequence to a larger alphabet

A de Bruijn sequence of order `n` over a finite alphabet `α` with `k` symbols is a circular word
of length `k ^ n` in which every word of length `n` occurs exactly once as a factor read
cyclically. Becher and Cortés showed that, for `n ≥ 1` and a nonempty alphabet, every such
sequence `v` extends to a de Bruijn sequence `w` of the same order over `α` with one new symbol,
such that `v` is a subsequence of `w` and the new symbol occurs in every `n + 2k - 1` cyclically
consecutive symbols of `w`.

Circular words are lists read cyclically from a chosen start: `cyclicWindow w i m` lists the `m`
symbols of `w` from position `i` on, positions taken modulo the length of `w`. The larger alphabet
is `Option α`: the new symbol is `none`, and an old symbol `a` is `some a`.

## Main definitions

* `cyclicWindow w i m`: the `m` cyclically consecutive symbols of `w` from position `i`.
* `IsDeBruijn n w`: `w` has length `k ^ n` and every word of length `n` is `cyclicWindow w i n`
  for exactly one position `i < w.length`.

## Main results

* `IsDeBruijn.exists_option_extension` (Becher and Cortés, Theorem 1): for `n ≥ 1` and a
  nonempty alphabet, every de Bruijn sequence `v` of order `n` over `α` is, with its symbols
  written in `Option α`, a subsequence of a de Bruijn sequence `w` of order `n` over `Option α`
  in which every `n + 2k - 1` cyclically consecutive symbols contain `none`.
* `IsDeBruijn.exists_bijective_heads` (Becher and Cortés, Lemma 1): in a de Bruijn sequence of
  order `m + 1`, one edge can be chosen in each of the `k ^ m` blocks of `k` consecutive edges so
  that the head words of the chosen edges are all the words of length `m`, each once.
* `IsDeBruijn.exists_option_extension_of_heads`: for any such choice of heads, the extension in
  which the circular sequence of edges is that of `v` with a closed walk through the words with
  `none` inserted right after each chosen edge.

## Implementation notes

The proof follows Becher and Cortés. Write `m = n - 1`. The words of length `n` are the edges of
the de Bruijn graph on the words of length `m`, and `v` is an Eulerian circuit of the edges over
`α`. The edges that contain the new symbol `s` are split into closed walks, one *petal* at each
old vertex `u`: the petal starts as the cycle of rotations of the circular word `u s`, and the
cycle of rotations of each word with at least two new symbols is spliced into a petal at a vertex
it shares with a word that has one new symbol fewer, by increasing number of new symbols. The
`k ^ n` positions of `v` are cut into `k ^ m` sections of `k` consecutive positions. An old vertex
`u` starts the windows `u a` of `v`, at `k` distinct positions, so Hall's marriage theorem chooses
one vertex starting a window in each section, each vertex once, and the petal of each chosen vertex
is spliced into `v` right after that occurrence. Splicing a closed walk keeps the old edges and
the order of the old symbols, so `v` stays a subsequence. Every `n` consecutive symbols of a petal
contain `s`, and petals spliced in consecutive sections are at most `2k - 1` old symbols apart,
which gives the bound `n + 2k - 1`.

Becher and Cortés find the sections' vertices with the Edmonds-Karp maximum-flow algorithm and
count the operations of their construction (their Proposition 1); that count is not stated in this
file.

## References

* V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information
  Processing Letters* 168 (2021), 106085; arXiv:1907.00056, Theorem 1, Proposition 2,
  Definitions 1-6, Lemma 1 and the proof of Theorem 1.
-/

namespace MetaMathlibExt.DeBruijnExtension

variable {α : Type*}

@[expose] public section

/-- **Cyclic window of a circular word.** For a list `w`, read as a circular word, a position `i`
and a length `m`, `cyclicWindow w i m` is the list of the `m` symbols of `w` at the positions
`i, i + 1, …, i + m - 1` taken modulo `w.length`; positions start at `0`. A window wraps around
the end of `w` when it reaches it, and may be longer than `w`; every window of the empty list is
empty.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
*Information Processing Letters* 168 (2021), 106085, Section 1 (consecutive symbols of a
circular sequence); arXiv:1907.00056. -/
def cyclicWindow (w : List α) (i m : ℕ) : List α :=
  (List.range m).filterMap fun j => w[(i + j) % w.length]?

/-- **De Bruijn sequence of order `n`.** A list `w` over a finite alphabet `α` with
`k = Fintype.card α` symbols, read as a circular word, is a de Bruijn sequence of order `n` when
its length is `k ^ n` and every word `u` of length `n` occurs exactly once as a cyclic window:
there is exactly one position `i < w.length` with `cyclicWindow w i n = u`.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
*Information Processing Letters* 168 (2021), 106085, Section 1; arXiv:1907.00056. -/
def IsDeBruijn [Fintype α] (n : ℕ) (w : List α) : Prop :=
  w.length = Fintype.card α ^ n ∧
    ∀ u : List α, u.length = n → ∃! i, i < w.length ∧ cyclicWindow w i n = u

end

/-! ### Windows of a linear word and splicing of closed blocks

A closed block `Q` at the vertex `A.rtake m` (`(A ++ Q).rtake m = A.rtake m`) can be inserted
after `A`: the windows of length `m + 1` of the result are those of `A ++ B` and those of
`A.rtake m ++ Q` (`windows_splice`). -/

-- The contiguous factors of length `m` of a list, by starting position.
private def windows (m : ℕ) (L : List α) : List (List α) :=
  (List.range (L.length + 1 - m)).map fun i => (L.drop i).take m

private theorem length_windows (m : ℕ) (L : List α) : (windows m L).length = L.length + 1 - m := by
  simp [windows]

private theorem mem_windows {m : ℕ} {L x : List α} :
    x ∈ windows m L ↔ ∃ i, i + m ≤ L.length ∧ (L.drop i).take m = x := by
  simp only [windows, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

private theorem length_of_mem_windows {m : ℕ} {L x : List α} (hx : x ∈ windows m L) :
    x.length = m := by
  obtain ⟨i, hi, rfl⟩ := mem_windows.1 hx
  simp only [List.length_take, List.length_drop]
  omega

private theorem length_rtake (m : ℕ) (L : List α) : (L.rtake m).length = min m L.length := by
  simp only [List.rtake, List.length_drop]
  omega

private theorem rtake_of_length_le {m : ℕ} {L : List α} (h : L.length ≤ m) : L.rtake m = L := by
  simp [List.rtake, Nat.sub_eq_zero_of_le h]

private theorem rtake_append (m : ℕ) (A B : List α) :
    (A ++ B).rtake m = (A.rtake m ++ B).rtake m := by
  apply List.ext_getElem
  · simp only [length_rtake, List.length_append]
    omega
  · intro i h1 h2
    simp only [List.rtake, List.getElem_drop, List.getElem_append, List.length_drop,
      List.length_append]
    simp only [List.rtake, List.length_drop, List.length_append] at h1 h2
    split_ifs with ha hb hb <;> first | omega | (congr 1; omega)

private theorem windows_append {m : ℕ} (A B : List α) :
    windows (m + 1) (A ++ B) = windows (m + 1) A ++ windows (m + 1) (A.rtake m ++ B) := by
  by_cases hA : m ≤ A.length
  · have hl : (A.rtake m).length = m := by rw [length_rtake]; omega
    unfold windows
    rw [List.length_append, List.length_append, hl,
      show A.length + B.length + 1 - (m + 1) = (A.length + 1 - (m + 1)) + B.length by omega,
      show m + B.length + 1 - (m + 1) = B.length by omega, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    · apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, List.rtake, List.drop_append, List.drop_drop,
        List.length_drop]
      congr 3 <;> omega
  · have hl : A.rtake m = A := rtake_of_length_le (by omega)
    rw [hl]
    have : windows (m + 1) A = [] := by
      unfold windows
      rw [show A.length + 1 - (m + 1) = 0 by omega]
      rfl
    rw [this, List.nil_append]

private theorem windows_splice {m : ℕ} (A Q B : List α) (hQ : (A ++ Q).rtake m = A.rtake m) :
    (windows (m + 1) (A ++ Q ++ B)).Perm
      (windows (m + 1) (A ++ B) ++ windows (m + 1) (A.rtake m ++ Q)) := by
  rw [windows_append (A ++ Q) B, hQ, windows_append A Q, windows_append A B]
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

private theorem rtake_splice {m : ℕ} (A Q B : List α) (hQ : (A ++ Q).rtake m = A.rtake m) :
    (A ++ Q ++ B).rtake m = (A ++ B).rtake m := by
  rw [rtake_append m (A ++ Q) B, hQ, ← rtake_append]

/-! ### Cyclic windows and de Bruijn sequences -/

private theorem cyclicWindow_eq_map {w : List α} (hw : w ≠ []) (i m : ℕ) :
    cyclicWindow w i m = (List.range m).map fun j =>
      w[(i + j) % w.length]'(Nat.mod_lt _ (List.length_pos_iff.2 hw)) := by
  unfold cyclicWindow
  rw [List.filterMap_eq_map_iff_forall_eq_some.2]
  intro j _
  exact List.getElem?_eq_getElem _

public theorem length_cyclicWindow {w : List α} (hw : w ≠ []) (i m : ℕ) :
    (cyclicWindow w i m).length = m := by
  rw [cyclicWindow_eq_map hw]
  simp

private theorem getElem_cyclicWindow {w : List α} (hw : w ≠ []) (i m j : ℕ)
    (hj : j < (cyclicWindow w i m).length) :
    (cyclicWindow w i m)[j] =
      w[(i + j) % w.length]'(Nat.mod_lt _ (List.length_pos_iff.2 hw)) := by
  simp only [cyclicWindow_eq_map hw, List.getElem_map, List.getElem_range]

public theorem cyclicWindow_mod (w : List α) (i m : ℕ) :
    cyclicWindow w (i % w.length) m = cyclicWindow w i m := by
  unfold cyclicWindow
  congr 1
  funext j
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem getElem_closed {m : ℕ} {c w : List α} (hw : w ≠ []) (hc : c.length = m)
    (hcl : (c ++ w).rtake m = c) (t : ℕ) (ht : t < (c ++ w).length) :
    (c ++ w)[t] =
      w[(t + (w.length * m - m)) % w.length]'(Nat.mod_lt _ (List.length_pos_iff.2 hw)) := by
  have hN : 0 < w.length := List.length_pos_iff.2 hw
  have hNm : m ≤ w.length * m := Nat.le_mul_of_pos_left m hN
  induction h : (c ++ w).length - t using Nat.strong_induction_on generalizing t with
  | _ d ih =>
    rw [List.length_append] at ht h
    by_cases htm : m ≤ t
    · rw [List.getElem_append_right (by omega)]
      congr 1
      rw [show t + (w.length * m - m) = (t - c.length) + w.length * m by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have htc : t < c.length := by omega
      have h1 : (c ++ w)[t] = c[t] := List.getElem_append_left htc
      have h2 : c[t] = (c ++ w)[w.length + t]'(by rw [List.length_append]; omega) := by
        have := congrArg (fun l => l[t]?) hcl
        simp only [List.rtake, List.length_append, hc, List.getElem?_drop] at this
        rw [show m + w.length - m = w.length by omega] at this
        rw [List.getElem?_eq_getElem htc,
          List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at this
        exact (Option.some.inj this).symm
      rw [h1, h2, ih ((c ++ w).length - (w.length + t)) (by rw [List.length_append]; omega)
        (w.length + t) (by rw [List.length_append]; omega) rfl]
      congr 1
      rw [show w.length + t + (w.length * m - m) = (t + (w.length * m - m)) + w.length * 1 by omega,
        Nat.add_mul_mod_self_left]

private theorem windows_closed_eq {m : ℕ} {c w : List α} (hw : w ≠ []) (hc : c.length = m)
    (hcl : (c ++ w).rtake m = c) :
    windows (m + 1) (c ++ w) = (List.range w.length).map fun i =>
      cyclicWindow w (i + (w.length * m - m)) (m + 1) := by
  unfold windows
  rw [List.length_append, hc, show m + w.length + 1 - (m + 1) = w.length by omega]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_append, hc,
      length_cyclicWindow hw]
    omega
  · intro j h1 h2
    rw [getElem_cyclicWindow hw]
    simp only [List.getElem_take, List.getElem_drop]
    rw [getElem_closed hw hc hcl]
    congr 2
    omega

private theorem map_range_add_perm {β : Type*} (N K : ℕ) (g : ℕ → β) (hg : ∀ x, g (x % N) = g x) :
    ((List.range N).map fun i => g (i + K)).Perm ((List.range N).map g) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : ((List.range N).map fun i => g (i + K)) = ((List.range N).map g).rotate (K % N) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range]
      rw [← hg (i + K)]
      congr 1
      rw [Nat.add_mod i (K % N), Nat.mod_mod, ← Nat.add_mod]
  rw [this]
  exact List.rotate_perm _ _

public theorem isDeBruijn_iff_nodup [Fintype α] {n : ℕ} {w : List α} (hw : w ≠ []) :
    IsDeBruijn n w ↔ w.length = Fintype.card α ^ n ∧
      ((List.range w.length).map fun i => cyclicWindow w i n).Nodup ∧
      ∀ u : List α, u.length = n → u ∈ (List.range w.length).map fun i => cyclicWindow w i n := by
  unfold IsDeBruijn
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨?_, fun u hu => ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      obtain ⟨k, -, hk⟩ := h (cyclicWindow w i n) (length_cyclicWindow hw i n)
      exact (hk i ⟨hi, rfl⟩).trans (hk j ⟨hj, hij.symm⟩).symm
    · obtain ⟨i, ⟨hi, hiu⟩, -⟩ := h u hu
      exact List.mem_map.2 ⟨i, List.mem_range.2 hi, hiu⟩
  · rintro ⟨hnd, hall⟩ u hu
    obtain ⟨i, hi, hiu⟩ := List.mem_map.1 (hall u hu)
    rw [List.mem_range] at hi
    refine ⟨i, ⟨hi, hiu⟩, fun j ⟨hj, hju⟩ => ?_⟩
    rw [List.nodup_map_iff_inj_on List.nodup_range] at hnd
    exact hnd j (List.mem_range.2 hj) i (List.mem_range.2 hi) (hju.trans hiu.symm)

private theorem isDeBruijn_iff_windows [Fintype α] {m : ℕ} {c w : List α} (hw : w ≠ [])
    (hc : c.length = m) (hcl : (c ++ w).rtake m = c) :
    IsDeBruijn (m + 1) w ↔ w.length = Fintype.card α ^ (m + 1) ∧
      (windows (m + 1) (c ++ w)).Nodup ∧
      ∀ u : List α, u.length = m + 1 → u ∈ windows (m + 1) (c ++ w) := by
  have hp : (windows (m + 1) (c ++ w)).Perm
      ((List.range w.length).map fun i => cyclicWindow w i (m + 1)) := by
    rw [windows_closed_eq hw hc hcl]
    exact map_range_add_perm w.length _ (fun i => cyclicWindow w i (m + 1))
      (fun x => cyclicWindow_mod w x (m + 1))
  rw [isDeBruijn_iff_nodup hw, hp.nodup_iff]
  simp only [hp.mem_iff]

private theorem rtake_append_of_le {m : ℕ} {A B : List α} (h : m ≤ B.length) :
    (A ++ B).rtake m = B.rtake m := by
  unfold List.rtake
  rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  congr 1
  omega

/-! ### Segments of a sequence and rotations -/

-- The segment of length `L` of a sequence `f`, starting at `a`.
private def seg (f : ℕ → α) (a L : ℕ) : List α := (List.range L).map fun j => f (a + j)

private theorem length_seg (f : ℕ → α) (a L : ℕ) : (seg f a L).length = L := by simp [seg]

private theorem seg_add (f : ℕ → α) (a L L' : ℕ) :
    seg f a (L + L') = seg f a L ++ seg f (a + L) L' := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.add_assoc]

private theorem seg_zero_append (f : ℕ → α) (m L : ℕ) :
    seg f 0 m ++ seg f m L = seg f 0 (m + L) := by
  rw [seg_add, Nat.zero_add]

private theorem drop_seg (f : ℕ → α) (a L i : ℕ) : (seg f a L).drop i = seg f (a + i) (L - i) := by
  apply List.ext_getElem
  · simp [length_seg]
  · intro j h1 h2
    simp only [seg, List.getElem_drop, List.getElem_map, List.getElem_range]
    congr 1
    omega

private theorem take_seg (f : ℕ → α) (a L i : ℕ) : (seg f a L).take i = seg f a (min i L) := by
  apply List.ext_getElem
  · simp [length_seg]
  · intro j h1 h2
    simp [seg]

private theorem windows_seg (f : ℕ → α) (a L m : ℕ) :
    windows (m + 1) (seg f a L) = (List.range (L - m)).map fun i => seg f (a + i) (m + 1) := by
  unfold windows
  rw [length_seg, show L + 1 - (m + 1) = L - m by omega]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [drop_seg, take_seg]
  congr 1
  omega

private theorem rtake_seg (f : ℕ → α) (a L m : ℕ) (h : m ≤ L) :
    (seg f a L).rtake m = seg f (a + (L - m)) m := by
  unfold List.rtake
  rw [length_seg, drop_seg]
  congr 1
  omega

public theorem cyclicWindow_rotate (w : List α) (r i m : ℕ) :
    cyclicWindow (w.rotate r) i m = cyclicWindow w (i + r) m := by
  by_cases hw : w = []
  · subst hw
    simp [cyclicWindow]
  have hw' : w.rotate r ≠ [] := by
    intro h
    exact hw (List.rotate_eq_nil_iff.1 h)
  rw [cyclicWindow_eq_map hw', cyclicWindow_eq_map hw]
  apply List.map_congr_left
  intro j _
  simp only [List.getElem_rotate, List.length_rotate]
  congr 1
  rw [Nat.mod_add_mod]
  congr 1
  omega

public theorem isDeBruijn_rotate_iff [Fintype α] {n : ℕ} {w : List α} (hw : w ≠ []) (r : ℕ) :
    IsDeBruijn n (w.rotate r) ↔ IsDeBruijn n w := by
  have hw' : w.rotate r ≠ [] := by
    intro h
    exact hw (List.rotate_eq_nil_iff.1 h)
  have hp : ((List.range w.length).map fun i => cyclicWindow (w.rotate r) i n).Perm
      ((List.range w.length).map fun i => cyclicWindow w i n) := by
    simp only [cyclicWindow_rotate]
    exact map_range_add_perm w.length r (fun i => cyclicWindow w i n)
      (fun x => cyclicWindow_mod w x n)
  rw [isDeBruijn_iff_nodup hw', isDeBruijn_iff_nodup hw, List.length_rotate, hp.nodup_iff]
  simp only [hp.mem_iff]

-- `w` repeated `m + 1` times.
private def rep (m : ℕ) (w : List α) : List α := (List.replicate (m + 1) w).flatten

private theorem length_rep (m : ℕ) (w : List α) : (rep m w).length = (m + 1) * w.length := by
  simp [rep, List.length_flatten, List.sum_replicate]

private theorem rep_append_comm (m : ℕ) (w : List α) : rep m w ++ w = w ++ rep m w := by
  simp only [rep]
  rw [← List.flatten_concat, ← List.replicate_succ', List.replicate_succ, List.flatten_cons]

private theorem rtake_rep_closed {m : ℕ} {w : List α} (hw : w ≠ []) :
    ((rep m w).rtake m ++ w).rtake m = (rep m w).rtake m := by
  have hlen : m ≤ (rep m w).length := by
    rw [length_rep]
    have := List.length_pos_iff.2 hw
    calc m ≤ (m + 1) * 1 := by omega
      _ ≤ (m + 1) * w.length := Nat.mul_le_mul_left _ this
  rw [← rtake_append, rep_append_comm, rtake_append_of_le hlen]

private theorem length_rtake_rep {m : ℕ} {w : List α} (hw : w ≠ []) :
    ((rep m w).rtake m).length = m := by
  rw [length_rtake, length_rep]
  have := List.length_pos_iff.2 hw
  apply Nat.min_eq_left
  calc m ≤ (m + 1) * 1 := by omega
    _ ≤ (m + 1) * w.length := Nat.mul_le_mul_left _ this

/-! ### Necklaces

The cycle of rotations of a word `x` of length `m + 1` is a closed walk from the vertex
`x.take m` whose windows are the distinct rotations of `x`, each once. -/

section Necklace

variable [DecidableEq α]

omit [DecidableEq α] in
private theorem exists_rotate_period {x : List α} (hx : x ≠ []) : ∃ p, 0 < p ∧ x.rotate p = x :=
  ⟨x.length, List.length_pos_iff.2 hx, List.rotate_length x⟩

-- The least positive `p` with `x.rotate p = x`.
private def period (x : List α) (hx : x ≠ []) : ℕ := Nat.find (exists_rotate_period hx)

private theorem period_pos {x : List α} (hx : x ≠ []) : 0 < period x hx :=
  (Nat.find_spec (exists_rotate_period hx)).1

private theorem rotate_period {x : List α} (hx : x ≠ []) : x.rotate (period x hx) = x :=
  (Nat.find_spec (exists_rotate_period hx)).2

private theorem rotate_ne_of_lt_period {x : List α} (hx : x ≠ []) {q : ℕ} (hq : 0 < q)
    (hqp : q < period x hx) : x.rotate q ≠ x := fun h =>
  Nat.find_min (exists_rotate_period hx) hqp ⟨hq, h⟩

private theorem rotate_period_mul {x : List α} (hx : x ≠ []) (q : ℕ) :
    x.rotate (period x hx * q) = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, rotate_period]

private theorem rotate_mod_period {x : List α} (hx : x ≠ []) (i : ℕ) :
    x.rotate (i % period x hx) = x.rotate i := by
  conv_rhs => rw [← Nat.div_add_mod i (period x hx), ← List.rotate_rotate, rotate_period_mul]

-- The periodic extension of a nonempty list.
private def cyc (x : List α) (hx : x ≠ []) (t : ℕ) : α :=
  x[t % x.length]'(Nat.mod_lt _ (List.length_pos_iff.2 hx))

omit [DecidableEq α] in
private theorem rotate_eq_seg {x : List α} (hx : x ≠ []) (i : ℕ) :
    x.rotate i = seg (cyc x hx) i x.length := by
  apply List.ext_getElem
  · simp [length_seg]
  · intro j h1 h2
    simp only [List.getElem_rotate, seg, cyc, List.getElem_map, List.getElem_range]
    congr 1
    rw [Nat.add_comm]

private theorem cyc_add_period {x : List α} (hx : x ≠ []) (t : ℕ) :
    cyc x hx (t + period x hx) = cyc x hx t := by
  have h := congrArg (fun l => l[t % x.length]?) (rotate_period hx)
  rw [List.getElem?_eq_getElem (by
      rw [List.length_rotate]; exact Nat.mod_lt _ (List.length_pos_iff.2 hx)),
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.2 hx)),
    List.getElem_rotate] at h
  unfold cyc
  rw [← Option.some.inj h]
  congr 1
  rw [Nat.add_mod (t % x.length) (period x hx), Nat.mod_mod, ← Nat.add_mod]

private theorem seg_add_period {x : List α} (hx : x ≠ []) (a L : ℕ) :
    seg (cyc x hx) (a + period x hx) L = seg (cyc x hx) a L := by
  simp only [seg]
  apply List.map_congr_left
  intro j _
  rw [show a + period x hx + j = (a + j) + period x hx by omega, cyc_add_period]

omit [DecidableEq α] in
private theorem take_eq_seg {x : List α} (hx : x ≠ []) {m : ℕ} (hm : m ≤ x.length) :
    x.take m = seg (cyc x hx) 0 m := by
  conv_lhs => rw [← List.rotate_zero x, rotate_eq_seg hx 0]
  rw [take_seg, Nat.min_eq_left hm]

-- The labels of the necklace walk of `x`, from the vertex `x.take m`.
private def neck (m : ℕ) (x : List α) (hx : x ≠ []) : List α := seg (cyc x hx) m (period x hx)

private theorem windows_neck {m : ℕ} {x : List α} (hx : x ≠ []) (hlen : x.length = m + 1) :
    windows (m + 1) (x.take m ++ neck m x hx) =
      (List.range (period x hx)).map fun i => x.rotate i := by
  rw [take_eq_seg hx (by omega), neck, seg_zero_append, windows_seg,
    show m + period x hx - m = period x hx by omega]
  apply List.map_congr_left
  intro i _
  rw [rotate_eq_seg hx, hlen, Nat.zero_add]

private theorem rtake_neck {m : ℕ} {x : List α} (hx : x ≠ []) (hlen : x.length = m + 1) :
    (x.take m ++ neck m x hx).rtake m = x.take m := by
  rw [take_eq_seg hx (by omega), neck, seg_zero_append,
    rtake_seg _ _ _ _ (by omega), show m + period x hx - m = period x hx by omega,
    Nat.zero_add, ← Nat.zero_add (period x hx), seg_add_period]

private theorem nodup_rotations {x : List α} (hx : x ≠ []) :
    ((List.range (period x hx)).map fun i => x.rotate i).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · refine rotate_ne_of_lt_period hx (q := j - i) (by omega) (by omega) ?_
    rw [← List.rotate_eq_rotate (n := i), List.rotate_rotate, show j - i + i = j by omega, hij]
  · refine rotate_ne_of_lt_period hx (q := i - j) (by omega) (by omega) ?_
    rw [← List.rotate_eq_rotate (n := j), List.rotate_rotate, show i - j + j = i by omega, hij]

private theorem mem_rotations {x y : List α} (hx : x ≠ []) :
    y ∈ ((List.range (period x hx)).map fun i => x.rotate i) ↔ ∃ i, x.rotate i = y := by
  constructor
  · rintro h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.2 ⟨i % period x hx, List.mem_range.2 (Nat.mod_lt _ (period_pos hx)),
      rotate_mod_period hx i⟩

private theorem length_neck (m : ℕ) {x : List α} (hx : x ≠ []) :
    (neck m x hx).length = period x hx := length_seg _ _ _

end Necklace

private theorem eq_rotate_of_rotate_eq {l l' : List α} (hlen : l.length = l'.length) {i j : ℕ}
    (h : l.rotate i = l'.rotate j) :
    l = l'.rotate ((j + (l.length - i % l.length)) % l.length) := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have hl : l = [] := List.length_eq_zero_iff.1 h0
    have hl' : l' = [] := List.length_eq_zero_iff.1 (hlen ▸ h0)
    simp [hl, hl']
  have e1 : (l.rotate i).rotate (l.length - i % l.length) = l := by
    rw [List.rotate_rotate,
      show i + (l.length - i % l.length) = l.length * (i / l.length + 1) by
        have := Nat.div_add_mod i l.length
        have := Nat.mod_lt i hpos
        rw [Nat.mul_add, Nat.mul_one]
        omega,
      List.rotate_length_mul]
  conv_lhs => rw [← e1, h, List.rotate_rotate]
  rw [hlen, List.rotate_mod]

private theorem flatMap_update_perm {ι β : Type*} [DecidableEq ι] {l : List ι} (hl : l.Nodup)
    {u : ι} (hu : u ∈ l) (f : ι → List β) {g extra : List β} (h : g.Perm (f u ++ extra)) :
    (l.flatMap (Function.update f u g)).Perm (l.flatMap f ++ extra) := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hau : a = u
    · subst hau
      have hnot : a ∉ l := hl.notMem
      have hrest : l.flatMap (Function.update f a g) = l.flatMap f := by
        apply List.flatMap_congr
        intro b hb
        rw [Function.update_of_ne (by rintro rfl; exact hnot hb)]
      rw [Function.update_self, hrest, List.append_assoc]
      refine (h.append_right _).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · have hu' : u ∈ l := by
        rcases List.mem_cons.1 hu with h' | h'
        · exact absurd h'.symm hau
        · exact h'
      rw [Function.update_of_ne hau, List.append_assoc]
      exact List.Perm.append_left _ (ih hl.of_cons hu')

private theorem rtake_append_take {m : ℕ} {A Q : List α} (hA : A.length = m) {i : ℕ}
    (hi : i ≤ Q.length) :
    (A ++ Q.take i).rtake m = ((A ++ Q).drop i).take m := by
  have h1 : A ++ Q.take i = (A ++ Q).take (m + i) := by
    rw [List.take_append, List.take_of_length_le (l := A) (by omega), hA,
      show m + i - m = i by omega]
  rw [h1, List.rtake, List.length_take, List.length_append, hA, List.drop_take,
    show min (m + i) (m + Q.length) - m = i by omega, show m + i - i = m by omega]

/-! ### Petals

For a nonempty alphabet, a family of closed blocks, one at each old vertex, whose windows are, each
once, the words that contain the new symbol `none`. It starts from the necklaces of the words
`u ++ [none]` and absorbs the necklace of every other word with the new symbol, by increasing
number of new symbols. -/

section Petals

variable [Fintype α] [DecidableEq α]

-- An old vertex as a word over the enlarged alphabet.
private def emb {m : ℕ} (u : List.Vector α m) : List (Option α) := u.toList.map some

omit [Fintype α] [DecidableEq α] in
private theorem length_emb {m : ℕ} (u : List.Vector α m) : (emb u).length = m := by simp [emb]

omit [Fintype α] [DecidableEq α] in
private theorem none_notMem_emb {m : ℕ} (u : List.Vector α m) : none ∉ emb u := by simp [emb]

omit [Fintype α] [DecidableEq α] in
private theorem emb_injective {m : ℕ} : Function.Injective (emb (α := α) (m := m)) := fun _ _ h =>
  List.Vector.toList_injective (List.map_injective_iff.2 (Option.some_injective α) h)

-- The edges of a family of blocks, one block `P u` at each old vertex `u`.
private noncomputable def petalEdges (m : ℕ) (P : List.Vector α m → List (Option α)) :
    List (List (Option α)) :=
  (Finset.univ : Finset (List.Vector α m)).toList.flatMap fun u => windows (m + 1) (emb u ++ P u)

-- The invariant of a family of blocks during the construction of the petals.
private structure PetalInv (m : ℕ) (P : List.Vector α m → List (Option α)) : Prop where
  nonempty : ∀ u, P u ≠ []
  closed : ∀ u, (emb u ++ P u).rtake m = emb u
  nodup : (petalEdges m P).Nodup
  new : ∀ x ∈ petalEdges m P, none ∈ x
  rot : ∀ x ∈ petalEdges m P, ∀ i, x.rotate i ∈ petalEdges m P
  one : ∀ x : List (Option α), x.length = m + 1 → x.count none = 1 → x ∈ petalEdges m P

omit [DecidableEq α] in
private theorem mem_petalEdges {m : ℕ} {P : List.Vector α m → List (Option α)}
    {x : List (Option α)} :
    x ∈ petalEdges m P ↔ ∃ u, x ∈ windows (m + 1) (emb u ++ P u) := by
  simp [petalEdges]

-- The circular word `u s` of an old vertex `u`.
private def baseWord {m : ℕ} (u : List.Vector α m) : List (Option α) := emb u ++ [none]

omit [Fintype α] [DecidableEq α] in
private theorem baseWord_ne_nil {m : ℕ} (u : List.Vector α m) : baseWord u ≠ [] := by
  simp [baseWord]

omit [Fintype α] [DecidableEq α] in
private theorem length_baseWord {m : ℕ} (u : List.Vector α m) : (baseWord u).length = m + 1 := by
  simp [baseWord, length_emb]

omit [Fintype α] [DecidableEq α] in
private theorem take_baseWord {m : ℕ} (u : List.Vector α m) : (baseWord u).take m = emb u := by
  simp [baseWord, length_emb]

-- The first petal of `u`: the necklace walk of `u s`.
private noncomputable def petal0 (m : ℕ) (u : List.Vector α m) : List (Option α) :=
  neck m (baseWord u) (baseWord_ne_nil u)

omit [Fintype α] in
private theorem windows_petal0 {m : ℕ} (u : List.Vector α m) :
    windows (m + 1) (emb u ++ petal0 m u) =
      (List.range (period _ (baseWord_ne_nil u))).map fun i => (baseWord u).rotate i := by
  rw [← take_baseWord u]
  exact windows_neck _ (length_baseWord u)

omit [Fintype α] [DecidableEq α] in
private theorem eq_of_rotate_baseWord {m : ℕ} {u v : List.Vector α m} {i j : ℕ}
    (h : (baseWord u).rotate i = (baseWord v).rotate j) : u = v := by
  have hu := length_baseWord u
  have hv := length_baseWord v
  have key := eq_rotate_of_rotate_eq (by rw [hu, hv]) h
  rw [hu] at key
  set r := (j + (m + 1 - i % (m + 1))) % (m + 1) with hr
  have hrlt : r < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · rw [h0, List.rotate_zero] at key
    have := congrArg (fun l => l.take m) key
    simp only [take_baseWord] at this
    exact emb_injective this
  · exfalso
    have hm : m < (baseWord u).length := by omega
    have h1 : (baseWord u)[m] = none := by
      simp only [baseWord]
      rw [List.getElem_append_right (by simp [length_emb])]
      simp [length_emb]
    have h2 : (baseWord u)[m] ≠ none := by
      have : (baseWord u)[m] = ((baseWord v).rotate r)[m]'(by simp; omega) := by
        congr 1
      rw [this, List.getElem_rotate]
      simp only [baseWord]
      rw [List.getElem_append_left (by
        simp only [length_emb, List.length_append, List.length_singleton]
        rw [show m + r = (r - 1) + (m + 1) * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
        omega)]
      intro hn
      exact none_notMem_emb v (hn ▸ List.getElem_mem _)
    exact h2 h1

omit [Fintype α] [DecidableEq α] in
private theorem map_some_filterMap_id {w : List (Option α)} (hw : none ∉ w) :
    (w.filterMap id).map some = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with _ | b
    · simp at hw
    · simp only [List.mem_cons, not_or] at hw
      have := ih hw.2
      simp only [List.filterMap_cons, id, List.map_cons] at this ⊢
      rw [this]

private theorem mem_petalEdges_petal0_of_count {m : ℕ} {x : List (Option α)} (hx : x.length = m + 1)
    (hc : x.count none = 1) : x ∈ petalEdges m (petal0 m) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < x.count none))
  have hab : none ∉ b ++ a := by
    rw [List.count_append, List.count_cons_self] at hc
    have h1 : a.count none = 0 := by omega
    have h2 : b.count none = 0 := by omega
    rw [List.count_eq_zero] at h1 h2
    simp [h1, h2]
  have hlen : ((b ++ a).filterMap id).length = m := by
    have := congrArg List.length (map_some_filterMap_id hab)
    simp only [List.length_map, List.length_append] at this hx ⊢
    simp only [List.length_cons] at hx
    omega
  let u : List.Vector α m := ⟨(b ++ a).filterMap id, hlen⟩
  have hu : emb u = b ++ a := map_some_filterMap_id hab
  rw [mem_petalEdges]
  refine ⟨u, ?_⟩
  rw [windows_petal0, mem_rotations]
  refine ⟨b.length, ?_⟩
  rw [baseWord, hu, List.append_assoc, List.rotate_append_length_eq]
  simp

private theorem petalInv_petal0 (m : ℕ) : PetalInv m (petal0 (α := α) m) where
  nonempty u := by
    rw [← List.length_pos_iff, petal0, length_neck]
    exact period_pos _
  closed u := by
    rw [← take_baseWord u]
    exact rtake_neck _ (length_baseWord u)
  nodup := by
    rw [petalEdges, List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · rw [windows_petal0]
      exact nodup_rotations _
    · refine (Finset.nodup_toList _).imp fun {u v} huv => ?_
      intro x hxu hxv
      simp only [windows_petal0] at hxu hxv
      obtain ⟨i, hi⟩ := (mem_rotations _).1 hxu
      obtain ⟨j, hj⟩ := (mem_rotations _).1 hxv
      exact huv (eq_of_rotate_baseWord (hi.trans hj.symm))
  new x hx := by
    obtain ⟨u, hu⟩ := mem_petalEdges.1 hx
    rw [windows_petal0, mem_rotations] at hu
    obtain ⟨i, rfl⟩ := hu
    rw [List.mem_rotate]
    simp [baseWord]
  rot x hx j := by
    obtain ⟨u, hu⟩ := mem_petalEdges.1 hx
    rw [windows_petal0, mem_rotations] at hu
    obtain ⟨i, rfl⟩ := hu
    rw [mem_petalEdges]
    exact ⟨u, by rw [windows_petal0, mem_rotations]; exact ⟨i + j, (List.rotate_rotate _ _ _).symm⟩⟩
  one _ hx hc := mem_petalEdges_petal0_of_count hx hc

-- One step of the construction: the necklace of a word `x₀` with at least two new symbols,
-- whose words with fewer new symbols are all edges already, is spliced into a petal at a vertex
-- it shares with such a word.
private theorem absorb {m : ℕ} {P : List.Vector α m → List (Option α)} (hP : PetalInv m P)
    {x₀ : List (Option α)} (hlen : x₀.length = m + 1) (hc2 : 2 ≤ x₀.count none)
    (hx₀ : x₀ ∉ petalEdges m P) (a₀ : α)
    (hmin : ∀ y : List (Option α), y.length = m + 1 → none ∈ y → y.count none < x₀.count none →
      y ∈ petalEdges m P) :
    ∃ P', PetalInv m P' ∧ (∀ x ∈ petalEdges m P, x ∈ petalEdges m P') ∧
      x₀ ∈ petalEdges m P' := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < x₀.count none))
  set x' : List (Option α) := b ++ a ++ [none] with hx'def
  have hx'ne : x' ≠ [] := by simp [x']
  have hlen' : a.length + b.length = m := by simp at hlen; omega
  have hx'len : x'.length = m + 1 := by simp [x']; omega
  have hx₀rot : x'.rotate b.length = a ++ none :: b := by
    rw [hx'def, List.append_assoc, List.rotate_append_length_eq]
    simp
  set z := b ++ a with hz
  have hzlen : z.length = m := by simp [z]; omega
  have hzx : x'.take m = z := by
    rw [hx'def]
    exact List.take_left' hzlen
  have hzc : z.count none + 1 = (a ++ none :: b).count none := by
    simp only [z, List.count_append, List.count_cons_self]
    omega
  set y := z ++ [some a₀] with hy
  have hylen : y.length = m + 1 := by simp [y, hzlen]
  have hyc : y.count none = z.count none := by simp [y]
  have hynone : none ∈ y := by
    have : 0 < z.count none := by omega
    simp only [y, List.mem_append]
    exact Or.inl (List.count_pos_iff.1 this)
  have hyE : y ∈ petalEdges m P := hmin y hylen hynone (by omega)
  obtain ⟨u, hu⟩ := mem_petalEdges.1 hyE
  obtain ⟨i, hi, hiy⟩ := mem_windows.1 hu
  rw [List.length_append, length_emb] at hi
  have hi2 : i < (P u).length := by omega
  have hvert : (emb u ++ (P u).take i).rtake m = z := by
    rw [rtake_append_take (length_emb u) hi2.le]
    have : (((emb u ++ P u).drop i).take (m + 1)).take m = ((emb u ++ P u).drop i).take m := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← this, hiy, hy]
    exact List.take_left' hzlen
  have hi1 : 1 ≤ i := by
    by_contra h0
    have h0 : i = 0 := by omega
    rw [h0, List.take_zero, List.append_nil, rtake_of_length_le (by rw [length_emb])] at hvert
    have : 0 < z.count none := by omega
    exact none_notMem_emb u (hvert ▸ List.count_pos_iff.1 this)
  set N := neck m x' hx'ne with hN
  have hNc : (z ++ N).rtake m = z := by
    rw [← hzx]
    exact rtake_neck hx'ne hx'len
  have hNw : windows (m + 1) (z ++ N) =
      (List.range (period x' hx'ne)).map fun k => x'.rotate k := by
    rw [← hzx]
    exact windows_neck hx'ne hx'len
  set Q := (P u).take i ++ N ++ (P u).drop i with hQdef
  have hcl : ((emb u ++ (P u).take i) ++ N).rtake m = (emb u ++ (P u).take i).rtake m := by
    rw [rtake_append, hvert, hNc]
  have hQ : emb u ++ Q = (emb u ++ (P u).take i) ++ N ++ (P u).drop i := by
    simp only [Q, List.append_assoc]
  have hwin : (windows (m + 1) (emb u ++ Q)).Perm
      (windows (m + 1) (emb u ++ P u) ++ windows (m + 1) (z ++ N)) := by
    rw [hQ]
    have := windows_splice (emb u ++ (P u).take i) N ((P u).drop i) hcl
    rw [hvert] at this
    have e : emb u ++ (P u).take i ++ (P u).drop i = emb u ++ P u := by
      rw [List.append_assoc, List.take_append_drop]
    rwa [e] at this
  set P' := Function.update P u Q with hP'
  have hE : (petalEdges m P').Perm (petalEdges m P ++ windows (m + 1) (z ++ N)) := by
    unfold petalEdges
    have : (fun v => windows (m + 1) (emb v ++ P' v)) =
        Function.update (fun v => windows (m + 1) (emb v ++ P v)) u
          (windows (m + 1) (emb u ++ Q)) := by
      funext v
      by_cases hv : v = u
      · subst hv
        simp [P']
      · simp [P', Function.update_of_ne hv]
    rw [this]
    exact flatMap_update_perm (Finset.nodup_toList _)
      (Finset.mem_toList.2 (Finset.mem_univ u)) _ hwin
  have hsub : ∀ x ∈ petalEdges m P, x ∈ petalEdges m P' := fun x hx =>
    hE.mem_iff.2 (List.mem_append_left _ hx)
  have hrotmem : ∀ k, x'.rotate k ∈ petalEdges m P' := fun k => by
    refine hE.mem_iff.2 (List.mem_append_right _ ?_)
    rw [hNw, mem_rotations]
    exact ⟨k, rfl⟩
  have hdisj : ∀ k, x'.rotate k ∉ petalEdges m P := by
    intro k hk
    have h1 := eq_rotate_of_rotate_eq (l := x') (l' := x'.rotate k) (by simp) (i := k) (j := 0)
      (by simp)
    apply hx₀
    rw [← hx₀rot, h1, List.rotate_rotate]
    exact hP.rot _ hk _
  refine ⟨P', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hsub, ?_⟩
  · intro v
    by_cases hv : v = u
    · subst hv
      rw [hP', Function.update_self]
      intro h
      have h1 := congrArg List.length h
      simp only [Q, List.length_append, List.length_take, List.length_drop,
        List.length_nil] at h1
      have := period_pos hx'ne
      omega
    · rw [hP', Function.update_of_ne hv]
      exact hP.nonempty v
  · intro v
    by_cases hv : v = u
    · subst hv
      rw [hP', Function.update_self, hQ, rtake_splice _ _ _ hcl, List.append_assoc,
        List.take_append_drop, hP.closed]
    · rw [hP', Function.update_of_ne hv, hP.closed]
  · rw [hE.nodup_iff, List.nodup_append]
    refine ⟨hP.nodup, by rw [hNw]; exact nodup_rotations hx'ne, ?_⟩
    intro r hr r' hr' hrr
    subst hrr
    rw [hNw, mem_rotations] at hr'
    obtain ⟨k, rfl⟩ := hr'
    exact hdisj k hr
  · intro x hx
    rcases List.mem_append.1 (hE.mem_iff.1 hx) with h | h
    · exact hP.new x h
    · rw [hNw, mem_rotations] at h
      obtain ⟨k, rfl⟩ := h
      simp [x', List.mem_rotate]
  · intro x hx j
    rcases List.mem_append.1 (hE.mem_iff.1 hx) with h | h
    · exact hsub _ (hP.rot x h j)
    · rw [hNw, mem_rotations] at h
      obtain ⟨k, rfl⟩ := h
      rw [List.rotate_rotate]
      exact hrotmem _
  · intro x hx hc
    exact hsub _ (hP.one x hx hc)
  · rw [← hx₀rot]
    exact hrotmem _

private theorem mem_image_vector_toList {m : ℕ} {x : List α} :
    x ∈ (Finset.univ : Finset (List.Vector α m)).image List.Vector.toList ↔ x.length = m := by
  constructor
  · intro h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
    exact v.toList_length
  · intro h
    exact Finset.mem_image.2 ⟨⟨x, h⟩, Finset.mem_univ _, rfl⟩

-- For a nonempty alphabet: petals at all the old vertices whose edges are the words with a new
-- symbol, each once.
private theorem exists_petals (m : ℕ) [Nonempty α] :
    ∃ P : List.Vector α m → List (Option α), PetalInv m P ∧
      ∀ x : List (Option α), x.length = m + 1 → none ∈ x → x ∈ petalEdges m P := by
  classical
  let a₀ : α := Classical.arbitrary α
  let W : Finset (List (Option α)) :=
    (Finset.univ : Finset (List.Vector (Option α) (m + 1))).image List.Vector.toList
  let μ : (List.Vector α m → List (Option α)) → ℕ := fun P =>
    (W.filter fun x => none ∈ x ∧ x ∉ petalEdges m P).card
  suffices h : ∀ k, ∀ P, PetalInv m P → μ P = k → ∃ P' : List.Vector α m → List (Option α),
      PetalInv m P' ∧ ∀ x : List (Option α), x.length = m + 1 → none ∈ x → x ∈ petalEdges m P' from
    h _ _ (petalInv_petal0 m) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP hk
    by_cases hdone : ∀ x : List (Option α), x.length = m + 1 → none ∈ x → x ∈ petalEdges m P
    · exact ⟨P, hP, hdone⟩
    push Not at hdone
    have hex : ∃ c, ∃ x : List (Option α), x.length = m + 1 ∧ none ∈ x ∧
        x ∉ petalEdges m P ∧ x.count none = c := by
      obtain ⟨x, h1, h2, h3⟩ := hdone
      exact ⟨_, x, h1, h2, h3, rfl⟩
    obtain ⟨x₀, hx₀len, hx₀n, hx₀E, hx₀c⟩ := Nat.find_spec hex
    have hc1 : 1 ≤ x₀.count none := List.count_pos_iff.2 hx₀n
    have hc2 : 2 ≤ x₀.count none := by
      by_contra h
      exact hx₀E (hP.one x₀ hx₀len (by omega))
    have hmin : ∀ y : List (Option α), y.length = m + 1 → none ∈ y →
        y.count none < x₀.count none → y ∈ petalEdges m P := by
      intro y hy hyn hyc
      by_contra hyE
      rw [hx₀c] at hyc
      exact Nat.find_min hex hyc ⟨y, hy, hyn, hyE, rfl⟩
    obtain ⟨P', hP', hsub, hx₀'⟩ := absorb hP hx₀len hc2 hx₀E a₀ hmin
    refine ih (μ P') ?_ P' hP' rfl
    rw [← hk]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨mem_image_vector_toList.2 hx₀len, hx₀n, hx₀E⟩
      · intro h
        exact (Finset.mem_filter.1 h).2.2 hx₀'
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, fun h => hx.2.2 (hsub x h)⟩

end Petals

/-! ### One vertex in each section

For a de Bruijn sequence `v` of order `m + 1` over a nonempty alphabet, Hall's marriage theorem
chooses one vertex of `v` in each of the `k ^ m` sections of `k` consecutive positions, each vertex
in exactly one section (Becher and Cortés, Lemma 1). -/

section Matching

private theorem rtake_closed_take {m : ℕ} {c w : List α} (hw : w ≠ []) (hc : c.length = m)
    (hcl : (c ++ w).rtake m = c) {d : ℕ} (hd : d ≤ w.length) :
    (c ++ w.take d).rtake m = cyclicWindow w (d + (w.length * m - m)) m := by
  rw [rtake_append_take hc hd]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_append, hc,
      length_cyclicWindow hw]
    omega
  · intro j h1 h2
    rw [getElem_cyclicWindow hw]
    simp only [List.getElem_take, List.getElem_drop]
    rw [getElem_closed hw hc hcl]
    congr 2
    omega

private theorem take_cyclicWindow {w : List α} (hw : w ≠ []) (i : ℕ) {m M : ℕ} (h : m ≤ M) :
    (cyclicWindow w i M).take m = cyclicWindow w i m := by
  rw [cyclicWindow_eq_map hw, cyclicWindow_eq_map hw, ← List.map_take, List.take_range,
    Nat.min_eq_left h]

private theorem card_le_card_occ [Fintype α] [DecidableEq α] {m : ℕ} {v : List α}
    (hv : IsDeBruijn (m + 1) v)
    (hvne : v ≠ []) (u : List α) (hu : u.length = m) :
    Fintype.card α ≤ ((Finset.range v.length).filter fun q => cyclicWindow v q m = u).card := by
  have hex : ∀ b : α, ∃ q, q < v.length ∧ cyclicWindow v q (m + 1) = u ++ [b] := fun b =>
    (hv.2 (u ++ [b]) (by simp [hu])).exists
  choose F hF using hex
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn F (fun b _ => ?_) (fun b _ b' _ hbb => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨(hF b).1, ?_⟩
    rw [← take_cyclicWindow hvne _ (Nat.le_succ m), (hF b).2]
    simp [hu]
  · have h := (hF b).2
    rw [hbb, (hF b').2] at h
    simpa using h.symm

private theorem exists_matching [Fintype α] {m : ℕ} {v : List α}
    (hv : IsDeBruijn (m + 1) v) (hk : 0 < Fintype.card α) :
    ∃ g : Fin (Fintype.card α ^ m) → List.Vector α m, Function.Bijective g ∧
      ∀ j : Fin (Fintype.card α ^ m), ∃ q, (j : ℕ) * Fintype.card α ≤ q ∧
        q < (j : ℕ) * Fintype.card α + Fintype.card α ∧ cyclicWindow v q m = (g j).toList := by
  classical
  set k := Fintype.card α with hkdef
  set S := k ^ m with hS
  have hvlen : v.length = S * k := by rw [hv.1, hS, pow_succ]
  have hvne : v ≠ [] := by
    rw [← List.length_pos_iff, hvlen]
    exact Nat.mul_pos (Nat.pow_pos hk) hk
  let t : List.Vector α m → Finset (Fin S) := fun u => Finset.univ.filter fun j =>
    ∃ q, (j : ℕ) * k ≤ q ∧ q < (j : ℕ) * k + k ∧ cyclicWindow v q m = u.toList
  have hall : ∀ s : Finset (List.Vector α m), s.card ≤ (s.biUnion t).card := by
    intro s
    let occ : List.Vector α m → Finset ℕ := fun u =>
      (Finset.range v.length).filter fun q => cyclicWindow v q m = u.toList
    have hlow : k * s.card ≤ (s.biUnion occ).card := by
      rw [Finset.card_biUnion]
      · calc k * s.card = ∑ _u ∈ s, k := by rw [Finset.sum_const]; simp [Nat.mul_comm]
          _ ≤ ∑ u ∈ s, (occ u).card :=
            Finset.sum_le_sum fun u _ => card_le_card_occ hv hvne u.toList u.toList_length
      · intro u _ u' _ huu'
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq hq'
        simp only [occ, Finset.mem_filter] at hq hq'
        exact huu' (List.Vector.toList_injective (hq.2.symm.trans hq'.2))
    have hup : (s.biUnion occ).card ≤ k * (s.biUnion t).card := by
      have hsub : s.biUnion occ ⊆ (s.biUnion t).biUnion fun j =>
          Finset.Ico ((j : ℕ) * k) ((j : ℕ) * k + k) := by
        intro q hq
        simp only [Finset.mem_biUnion, occ, Finset.mem_filter, Finset.mem_range] at hq
        obtain ⟨u, hu, hqN, hqu⟩ := hq
        have hj : q / k < S := by
          rw [Nat.div_lt_iff_lt_mul hk]
          rwa [← hvlen]
        simp only [Finset.mem_biUnion, Finset.mem_Ico]
        refine ⟨⟨q / k, hj⟩, ⟨u, hu, ?_⟩, Nat.div_mul_le_self q k, ?_⟩
        · simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨q, Nat.div_mul_le_self q k, by
            have := Nat.lt_div_mul_add (a := q) hk
            simpa using this, hqu⟩
        · have := Nat.lt_div_mul_add (a := q) hk
          simpa using this
      calc (s.biUnion occ).card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ s.biUnion t, (Finset.Ico ((j : ℕ) * k) ((j : ℕ) * k + k)).card :=
          Finset.card_biUnion_le
        _ = ∑ _j ∈ s.biUnion t, k := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.card_Ico]
          omega
        _ = k * (s.biUnion t).card := by rw [Finset.sum_const]; simp [Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_left (hlow.trans hup) hk
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have hfbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hfinj, by rw [card_vector, Fintype.card_fin]⟩
  let e := Equiv.ofBijective f hfbij
  refine ⟨e.symm, e.symm.bijective, fun j => ?_⟩
  have := hft (e.symm j)
  have he : f (e.symm j) = j := e.apply_symm_apply j
  rw [he] at this
  simpa [t] using this

end Matching

/-! ### Splicing the petals into the old sequence -/

section Assembly

private theorem flatMap_range_succ {β : Type*} (f : ℕ → List β) (t : ℕ) :
    (List.range (t + 1)).flatMap f = (List.range t).flatMap f ++ f t := by
  rw [List.range_succ, List.flatMap_append]
  simp

-- Splicing one block per unit, each closed at the vertex where it is inserted: the windows of
-- the spliced word are those of the old word and those of the blocks.
private theorem units_windows {m : ℕ} (c : List α) (Y B z : ℕ → List α) (S : ℕ)
    (hz : ∀ j < S, (c ++ (List.range j).flatMap Y).rtake m = z j)
    (hB : ∀ j < S, (z j ++ B j).rtake m = z j) :
    ∀ t ≤ S,
      (c ++ (List.range t).flatMap (fun j => B j ++ Y j)).rtake m =
        (c ++ (List.range t).flatMap Y).rtake m ∧
      ∀ T, (windows (m + 1) (c ++ (List.range t).flatMap (fun j => B j ++ Y j) ++ T)).Perm
        (windows (m + 1) (c ++ (List.range t).flatMap Y ++ T) ++
          (List.range t).flatMap fun j => windows (m + 1) (z j ++ B j)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hzt : (c ++ (List.range t).flatMap fun j => B j ++ Y j).rtake m = z t := by
      rw [ih1, hz t (by omega)]
    have hcl : ((c ++ (List.range t).flatMap fun j => B j ++ Y j) ++ B t).rtake m =
        (c ++ (List.range t).flatMap fun j => B j ++ Y j).rtake m := by
      rw [rtake_append, hzt, hB t (by omega)]
    simp only [flatMap_range_succ]
    refine ⟨?_, fun T => ?_⟩
    · rw [← List.append_assoc, ← List.append_assoc, rtake_splice _ _ _ hcl, rtake_append, ih1,
        ← rtake_append, List.append_assoc]
    · have e1 : c ++ ((List.range t).flatMap (fun j => B j ++ Y j) ++ (B t ++ Y t)) ++ T =
          (c ++ (List.range t).flatMap fun j => B j ++ Y j) ++ B t ++ (Y t ++ T) := by
        simp only [List.append_assoc]
      rw [e1]
      refine (windows_splice _ _ _ hcl).trans ?_
      rw [hzt]
      have e2 : (c ++ (List.range t).flatMap fun j => B j ++ Y j) ++ (Y t ++ T) =
          c ++ (List.range t).flatMap (fun j => B j ++ Y j) ++ (Y t ++ T) := rfl
      rw [e2]
      refine ((ih2 (Y t ++ T)).append_right _).trans ?_
      have e3 : c ++ (List.range t).flatMap Y ++ (Y t ++ T) =
          c ++ ((List.range t).flatMap Y ++ Y t) ++ T := by simp only [List.append_assoc]
      rw [e3, List.append_assoc]

-- Every position of `L` is followed, within fewer than `M` steps, by a `none` of `L` or by the
-- end of `L`.
private def NextNone (M : ℕ) (L : List (Option α)) : Prop :=
  ∀ i < L.length, ∃ d < M, i + d = L.length ∨ L[i + d]? = some none

private theorem NextNone.append {M : ℕ} {L₁ L₂ : List (Option α)} (h₁ : NextNone M L₁)
    (h₂ : NextNone M L₂) (h₀ : L₂ = [] ∨ L₂[0]? = some none) : NextNone M (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hi1 : i < L₁.length
  · obtain ⟨d, hd, h⟩ := h₁ i hi1
    refine ⟨d, hd, ?_⟩
    rcases h with h | h
    · rcases h₀ with h₀ | h₀
      · subst h₀
        left
        simp [h]
      · right
        rw [List.getElem?_append_right (by omega), h, Nat.sub_self, h₀]
    · right
      rw [List.getElem?_append_left (by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at h
        cases h)]
      exact h
  · obtain ⟨d, hd, h⟩ := h₂ (i - L₁.length) (by omega)
    refine ⟨d, hd, ?_⟩
    rcases h with h | h
    · left
      rw [List.length_append]
      omega
    · right
      rw [List.getElem?_append_right (by omega), show i + d - L₁.length = i - L₁.length + d by
        omega]
      exact h

private theorem nextNone_flatMap {M : ℕ} (U : ℕ → List (Option α)) (t : ℕ)
    (hU : ∀ j < t, NextNone M (U j)) (h0 : ∀ j < t, (U j)[0]? = some none) :
    NextNone M ((List.range t).flatMap U) := by
  induction t with
  | zero => intro i hi; simp at hi
  | succ t ih =>
    rw [flatMap_range_succ]
    exact (ih (fun j hj => hU j (by omega)) (fun j hj => h0 j (by omega))).append
      (hU t (by omega)) (Or.inr (h0 t (by omega)))

private theorem nextNone_unit {M m : ℕ} {Bk Y : List (Option α)}
    (hspread : ∀ i, i + m < Bk.length → ∃ d ≤ m, Bk[i + d]? = some none)
    (hM : m + Y.length < M) : NextNone M (Bk ++ Y) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i + m < Bk.length
  · obtain ⟨d, hd, hnone⟩ := hspread i h
    refine ⟨d, by omega, Or.inr ?_⟩
    rw [List.getElem?_append_left (by omega)]
    exact hnone
  · refine ⟨Bk.length + Y.length - i, by omega, Or.inl ?_⟩
    rw [List.length_append]
    omega

private theorem none_mem_cyclicWindow_of_nextNone {M : ℕ} {L : List (Option α)} (hL : L ≠ [])
    (h0 : L[0]? = some none) (h : NextNone M L) (i : ℕ) : none ∈ cyclicWindow L i M := by
  have hN : 0 < L.length := List.length_pos_iff.2 hL
  obtain ⟨d, hd, hc⟩ := h (i % L.length) (Nat.mod_lt _ hN)
  have hlen : d < (cyclicWindow L i M).length := by rw [length_cyclicWindow hL]; exact hd
  rw [List.mem_iff_getElem]
  refine ⟨d, hlen, ?_⟩
  rw [getElem_cyclicWindow hL]
  have key : (i + d) % L.length = (i % L.length + d) % L.length := by
    rw [Nat.mod_add_mod]
  rcases hc with hc | hc
  · have : (i + d) % L.length = 0 := by rw [key, hc, Nat.mod_self]
    simp only [this]
    rw [List.getElem?_eq_getElem hN] at h0
    exact Option.some.inj h0
  · have hlt : i % L.length + d < L.length := by
      by_contra hc'
      rw [List.getElem?_eq_none (by omega)] at hc
      cases hc
    have : (i + d) % L.length = i % L.length + d := by rw [key, Nat.mod_eq_of_lt hlt]
    simp only [this]
    rw [List.getElem?_eq_getElem hlt] at hc
    exact Option.some.inj hc

-- The windows of a word spliced at every unit, in their order: each unit contributes the windows
-- of its block and then those of its old piece.
private theorem units_windows_eq {m : ℕ} (c : List α) (Y B z : ℕ → List α) (S : ℕ)
    (hc : c.length = m)
    (hz : ∀ j < S, (c ++ (List.range j).flatMap Y).rtake m = z j)
    (hB : ∀ j < S, (z j ++ B j).rtake m = z j) :
    ∀ t ≤ S, windows (m + 1) (c ++ (List.range t).flatMap (fun j => B j ++ Y j)) =
      (List.range t).flatMap fun j =>
        windows (m + 1) (z j ++ B j) ++ windows (m + 1) (z j ++ Y j) := by
  have hrt := units_windows c Y B z S hz hB
  intro t
  induction t with
  | zero =>
    intro _
    simp [windows, hc]
  | succ t ih =>
    intro ht
    have hzt : (c ++ (List.range t).flatMap fun j => B j ++ Y j).rtake m = z t := by
      rw [(hrt t (by omega)).1, hz t (by omega)]
    rw [flatMap_range_succ, flatMap_range_succ, ← List.append_assoc, windows_append, ih (by omega),
      hzt, ← List.append_assoc, windows_append (z t ++ B t), hB t (by omega)]

-- The symbols of a circular word over two consecutive stretches.
private theorem cyclicWindow_add (w : List α) (i a b : ℕ) :
    cyclicWindow w i (a + b) = cyclicWindow w i a ++ cyclicWindow w (i + a) b := by
  unfold cyclicWindow
  rw [List.range_add, List.filterMap_append, List.filterMap_map]
  congr 2
  funext j
  simp only [Function.comp_apply, Nat.add_assoc]

-- A factor of a word that does not reach its end is a cyclic window.
private theorem drop_take_eq_cyclicWindow {w : List α} {i L : ℕ} (h : i + L ≤ w.length) :
    (w.drop i).take L = cyclicWindow w i L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [cyclicWindow]
  have hw : w ≠ [] := by
    rintro rfl
    simp at h
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, length_cyclicWindow hw]
    omega
  · intro j h1 h2
    rw [getElem_cyclicWindow hw]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    rw [Nat.mod_eq_of_lt]
    simp only [List.length_take, List.length_drop] at h1
    omega

-- Cyclic windows commute with renaming the symbols.
private theorem cyclicWindow_map {β : Type*} (f : α → β) (w : List α) (i m : ℕ) :
    cyclicWindow (w.map f) i m = (cyclicWindow w i m).map f := by
  unfold cyclicWindow
  rw [List.map_filterMap]
  congr 1
  funext j
  simp [List.getElem?_map]

-- The windows of a cyclic window are cyclic windows.
private theorem windows_cyclicWindow {w : List α} (hw : w ≠ []) (i m L : ℕ) :
    windows (m + 1) (cyclicWindow w i L) =
      (List.range (L - m)).map fun t => cyclicWindow w (i + t) (m + 1) := by
  unfold windows
  rw [length_cyclicWindow hw, show L + 1 - (m + 1) = L - m by omega]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, length_cyclicWindow hw]
    omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    rw [getElem_cyclicWindow hw, getElem_cyclicWindow hw]
    congr 2
    omega

-- Shifting the start of a periodic sequence rotates the list of its values.
private theorem isRotated_map_range_add {β : Type*} (N K : ℕ) (g : ℕ → β)
    (hg : ∀ x, g (x % N) = g x) :
    ((List.range N).map fun i => g (i + K)) ~r ((List.range N).map g) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : ((List.range N).map fun i => g (i + K)) = ((List.range N).map g).rotate (K % N) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range]
      rw [← hg (i + K)]
      congr 1
      rw [Nat.add_mod i (K % N), Nat.mod_mod, ← Nat.add_mod]
  rw [this]
  exact List.IsRotated.symm (⟨K % N, rfl⟩ :
    ((List.range N).map g) ~r ((List.range N).map g).rotate (K % N))

-- Rotating a list of lists rotates its concatenation.
private theorem IsRotated.flatten' {β : Type*} {L L' : List (List β)} (h : L ~r L') :
    L.flatten ~r L'.flatten := by
  obtain ⟨r, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatten_append]
  conv_lhs => rw [← List.take_append_drop (r % L.length) L]
  rw [List.flatten_append]
  exact List.isRotated_append

-- Moving the head of each item of a concatenation to the tail of the previous one.
private theorem flatMap_range_append_shift {β : Type*} (f g : ℕ → List β) (N : ℕ) :
    (List.range N).flatMap (fun x => f x ++ g x) ++ f N =
      f 0 ++ (List.range N).flatMap (fun x => g x ++ f (x + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [flatMap_range_succ, flatMap_range_succ]
    calc _ = ((List.range N).flatMap (fun x => f x ++ g x) ++ f N) ++ (g N ++ f (N + 1)) := by
          simp only [List.append_assoc]
      _ = _ := by rw [ih]; simp only [List.append_assoc]

-- Insertions before the items of a circular sequence are insertions after the previous items.
private theorem isRotated_insert_shift {β : Type*} (f g : ℕ → List β) (N : ℕ) (hf : f N = f 0) :
    (List.range N).flatMap (fun x => f x ++ g x) ~r
      (List.range N).flatMap (fun x => g x ++ f (x + 1)) := by
  rcases N with _ | N
  · simp
  have h1 : (List.range (N + 1)).flatMap (fun x => f x ++ g x) =
      f 0 ++ (g 0 ++ (List.range N).flatMap (fun x => f (x + 1) ++ g (x + 1))) := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.append_assoc, Nat.succ_eq_add_one]
  have h2 : (List.range (N + 1)).flatMap (fun x => g x ++ f (x + 1)) =
      (g 0 ++ (List.range N).flatMap (fun x => f (x + 1) ++ g (x + 1))) ++ f (N + 1) := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have := flatMap_range_append_shift (fun x => f (x + 1)) (fun x => g (x + 1)) N
    simp only [List.append_assoc, Nat.succ_eq_add_one, zero_add] at this ⊢
    rw [this]
  rw [h1, h2, hf]
  exact List.isRotated_append

-- Cutting a sequence into consecutive pieces, each preceded by an insertion, is inserting before
-- the first item of each piece.
private theorem flatMap_units_eq {β : Type*} (S : ℕ) (s : ℕ → ℕ) (D : ℕ → List β) (e : ℕ → β)
    (ins : ℕ → List β) (hs : ∀ j < S, s j < s (j + 1)) (hins : ∀ j < S, ins (s j) = D j)
    (hnil : ∀ j < S, ∀ y, s j < y → y < s (j + 1) → ins y = []) :
    ∀ t ≤ S, (List.range t).flatMap (fun j =>
        D j ++ (List.range (s (j + 1) - s j)).map fun x => e (s j + x)) =
      (List.range (s t - s 0)).flatMap fun x => ins (s 0 + x) ++ [e (s 0 + x)] := by
  have hmono : ∀ t ≤ S, s 0 ≤ s t := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih => intro ht; have := hs t (by omega); have := ih (by omega); omega
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h0 := hmono t (by omega)
    have hst := hs t (by omega)
    rw [flatMap_range_succ, ih (by omega),
      show s (t + 1) - s 0 = (s t - s 0) + (s (t + 1) - s t) by omega, List.range_add,
      List.flatMap_append, List.flatMap_map]
    congr 1
    have hR : ((List.range (s (t + 1) - s t)).flatMap fun x =>
          ins (s 0 + (s t - s 0 + x)) ++ [e (s 0 + (s t - s 0 + x))]) =
        (List.range (s (t + 1) - s t)).flatMap fun x => ins (s t + x) ++ [e (s t + x)] := by
      apply List.flatMap_congr
      intro x _
      rw [show s 0 + (s t - s 0 + x) = s t + x by omega]
    rw [hR]
    obtain ⟨b, hb⟩ : ∃ b, s (t + 1) - s t = b + 1 := ⟨s (t + 1) - s t - 1, by omega⟩
    have hrest : ((List.range b).flatMap fun x => ins (s t + (x + 1)) ++ [e (s t + (x + 1))]) =
        (List.range b).map fun x => e (s t + (x + 1)) := by
      rw [List.map_eq_flatMap]
      apply List.flatMap_congr
      intro x hx
      rw [List.mem_range] at hx
      rw [hnil t (by omega) (s t + (x + 1)) (by omega) (by omega), List.nil_append]
    rw [hb, List.range_succ_eq_map, List.flatMap_cons, List.map_cons, List.flatMap_map,
      List.map_map, Nat.add_zero, hins t (by omega)]
    simp only [Function.comp_def, Nat.succ_eq_add_one]
    rw [hrest]
    simp

-- Consecutive windows of a word overlap in all but one symbol.
private theorem windows_isChain (m : ℕ) (L : List α) :
    (windows (m + 1) L).IsChain fun x y => x.tail = y.dropLast := by
  unfold windows
  rw [List.isChain_map, List.isChain_range]
  intro t ht
  apply List.ext_getElem
  · simp only [List.length_tail, List.length_dropLast, List.length_take, List.length_drop]
    omega
  · intro j h1 h2
    simp only [List.getElem_tail, List.getElem_dropLast, List.getElem_take, List.getElem_drop]
    congr 1
    omega

-- Concatenating a family of lists that are empty except at one index.
private theorem flatMap_ite_eq {β γ : Type*} [DecidableEq γ] (X : γ → List β) (j : γ) :
    ∀ l : List γ, l.Nodup → j ∈ l → (l.flatMap fun i => if i = j then X i else []) = X j := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a l ih =>
    intro hnd hj
    rw [List.flatMap_cons]
    by_cases ha : a = j
    · subst ha
      have hrest : (l.flatMap fun i => if i = a then X i else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro i hi
        have : i ≠ a := by
          rintro rfl
          exact (List.nodup_cons.1 hnd).1 hi
        simp [this]
      simp [hrest]
    · simp only [ha, ite_false, List.nil_append]
      exact ih (List.nodup_cons.1 hnd).2 ((List.mem_cons.1 hj).resolve_left (Ne.symm ha))

-- The concatenation of `X i` over the indices `i` satisfying a test that only `j` passes.
private theorem flatten_ofFn_ite_eq {β : Type*} {S : ℕ} (p : Fin S → Prop) [DecidablePred p]
    (X : Fin S → List β) (j : Fin S) (hp : ∀ i, p i ↔ i = j) :
    (List.ofFn fun i => if p i then X i else []).flatten = X j := by
  have : (fun i => if p i then X i else []) = fun i => if i = j then X i else [] := by
    funext i
    by_cases h : i = j
    · simp [h, (hp j).2 rfl]
    · have h' : ¬ p i := (hp i).not.2 h
      simp [h, h']
  rw [this, List.ofFn_eq_map, ← List.flatMap_def]
  exact flatMap_ite_eq X j _ (List.nodup_finRange S) (List.mem_finRange j)

-- The concatenation of `X i` over the indices `i` satisfying a test that none passes.
private theorem flatten_ofFn_ite_nil {β : Type*} {S : ℕ} (p : Fin S → Prop) [DecidablePred p]
    (X : Fin S → List β) (hp : ∀ i, ¬ p i) :
    (List.ofFn fun i => if p i then X i else []).flatten = [] := by
  rw [List.flatten_eq_nil_iff]
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  simp [hp i]

variable [Fintype α] [DecidableEq α]

private theorem petal_spread {m : ℕ} {P : List.Vector α m → List (Option α)} (hP : PetalInv m P)
    (u : List.Vector α m) (i : ℕ) (hi : i + m < (P u).length) :
    ∃ d ≤ m, (P u)[i + d]? = some none := by
  have hw : ((P u).drop i).take (m + 1) ∈ petalEdges m P := by
    rw [mem_petalEdges]
    refine ⟨u, mem_windows.2 ⟨i + m, ?_, ?_⟩⟩
    · simp only [List.length_append, length_emb]
      omega
    · rw [List.drop_append, List.drop_eq_nil_of_le (by simp [length_emb]), List.nil_append,
        length_emb, show i + m - m = i by omega]
  obtain ⟨d, hd, hdn⟩ := List.mem_iff_getElem.1 (hP.new _ hw)
  simp only [List.length_take, List.length_drop] at hd
  refine ⟨d, by omega, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [List.getElem_take, List.getElem_drop] at hdn
  rw [hdn]

private theorem petal_head {m : ℕ} {P : List.Vector α m → List (Option α)} (hP : PetalInv m P)
    (u : List.Vector α m) : (P u)[0]? = some none := by
  have hne := hP.nonempty u
  have hw : (emb u ++ P u).take (m + 1) ∈ petalEdges m P := by
    rw [mem_petalEdges]
    refine ⟨u, mem_windows.2 ⟨0, ?_, by simp⟩⟩
    simp only [List.length_append, length_emb]
    have := List.length_pos_iff.2 hne
    omega
  have h := hP.new _ hw
  rw [List.take_append, List.take_of_length_le (by simp [length_emb]), length_emb,
    show m + 1 - m = 1 by omega, List.mem_append] at h
  rcases h with h | h
  · exact absurd h (none_notMem_emb u)
  · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl] at h ⊢
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at h
    simp [h]

omit [Fintype α] [DecidableEq α] in
private theorem rtake_map {β : Type*} (f : α → β) (m : ℕ) (L : List α) :
    (L.map f).rtake m = (L.rtake m).map f := by
  simp [List.rtake, List.map_drop]

omit [Fintype α] [DecidableEq α] in
private theorem windows_map {β : Type*} (f : α → β) (m : ℕ) (L : List α) :
    windows m (L.map f) = (windows m L).map (List.map f) := by
  simp only [windows, List.length_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [List.map_drop, List.map_take]

omit [Fintype α] [DecidableEq α] in
private theorem flatMap_sublist_flatMap {β : Type*} (B Y : ℕ → List β) (t : ℕ) :
    ((List.range t).flatMap Y).Sublist ((List.range t).flatMap fun j => B j ++ Y j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [flatMap_range_succ, flatMap_range_succ]
    exact ih.append (List.sublist_append_right _ _)

private theorem petal_blocks_disjoint {m : ℕ} {P : List.Vector α m → List (Option α)}
    (hP : PetalInv m P) {u u' : List.Vector α m} (h : u ≠ u') :
    List.Disjoint (windows (m + 1) (emb u ++ P u)) (windows (m + 1) (emb u' ++ P u')) := by
  have hPE := hP.nodup
  rw [petalEdges, List.nodup_flatMap] at hPE
  have : Std.Symm (Function.onFun List.Disjoint
      fun u : List.Vector α m => windows (m + 1) (emb u ++ P u)) := ⟨fun _ _ h => h.symm⟩
  exact hPE.2.forall (Finset.mem_toList.2 (Finset.mem_univ u))
    (Finset.mem_toList.2 (Finset.mem_univ u')) h

private theorem nodup_petal_block {m : ℕ} {P : List.Vector α m → List (Option α)}
    (hP : PetalInv m P) (u : List.Vector α m) : (windows (m + 1) (emb u ++ P u)).Nodup := by
  have hPE := hP.nodup
  rw [petalEdges, List.nodup_flatMap] at hPE
  exact hPE.1 u (Finset.mem_toList.2 (Finset.mem_univ u))

-- The extension with the petal of each chosen vertex spliced into the old sequence, in a section
-- chosen by `q`; its circular sequence of edges is that of the old sequence with the petal of
-- `g j` inserted right before the edge at position `q j`.
private theorem exists_extension_of_matching {m : ℕ} [Nonempty α] {v : List α}
    (hv : IsDeBruijn (m + 1) v) (g : Fin (Fintype.card α ^ m) → List.Vector α m)
    (hg : Function.Bijective g) (q : Fin (Fintype.card α ^ m) → ℕ)
    (hq1 : ∀ j : Fin (Fintype.card α ^ m), (j : ℕ) * Fintype.card α ≤ q j)
    (hq2 : ∀ j : Fin (Fintype.card α ^ m), q j < (j : ℕ) * Fintype.card α + Fintype.card α)
    (hq3 : ∀ j, cyclicWindow v (q j) m = (g j).toList) :
    ∃ (w : List (Option α)) (P : List.Vector α m → List (Option α)), PetalInv m P ∧
      IsDeBruijn (m + 1) w ∧ (v.map some).Sublist w ∧
      (∀ i, none ∈ cyclicWindow w i (m + 2 * Fintype.card α)) ∧
      ((List.range w.length).map fun i => cyclicWindow w i (m + 1)) ~r
        ((List.range v.length).flatMap fun i => cyclicWindow (v.map some) i (m + 1) ::
          (List.ofFn fun j : Fin (Fintype.card α ^ m) => if (i + 1) % v.length = q j then
            windows (m + 1) (emb (g j) ++ P (g j)) else []).flatten) := by
  classical
  have hk : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨P, hP, hcomp⟩ := exists_petals (α := α) m
  have hS : 0 < Fintype.card α ^ m := Nat.pow_pos hk
  have hvlen : v.length = Fintype.card α ^ m * Fintype.card α := by rw [hv.1, pow_succ]
  have hNpos : 0 < v.length := by rw [hvlen]; exact Nat.mul_pos hS hk
  have hvne : v ≠ [] := List.length_pos_iff.1 hNpos
  have hq₀k : q ⟨0, hS⟩ < Fintype.card α := by have := hq2 ⟨0, hS⟩; simpa using this
  have hqge : ∀ j, q ⟨0, hS⟩ ≤ q j := by
    intro j
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
    · have : j = ⟨0, hS⟩ := Fin.ext h0
      rw [this]
    · have := hq1 j
      have : Fintype.card α ≤ (j : ℕ) * Fintype.card α := Nat.le_mul_of_pos_left _ hpos
      omega
  have hVne : v.rotate (q ⟨0, hS⟩ + m) ≠ [] := fun h => hvne (List.rotate_eq_nil_iff.1 h)
  have hVlen : (v.rotate (q ⟨0, hS⟩ + m)).length = v.length := List.length_rotate _ _
  have hVdb : IsDeBruijn (m + 1) (v.rotate (q ⟨0, hS⟩ + m)) :=
    (isDeBruijn_rotate_iff hvne _).2 hv
  generalize hVdef : v.rotate (q ⟨0, hS⟩ + m) = V at hVne hVlen hVdb
  have hclen : ((rep m V).rtake m).length = m := length_rtake_rep hVne
  have hcl : ((rep m V).rtake m ++ V).rtake m = (rep m V).rtake m := rtake_rep_closed hVne
  generalize hcdef : (rep m V).rtake m = c at hclen hcl
  -- unit boundaries
  let d : ℕ → ℕ := fun j =>
    if h : j < Fintype.card α ^ m then q ⟨j, h⟩ - q ⟨0, hS⟩ else v.length
  have hd0 : d 0 = 0 := by simp [d, hS]
  have hdS : d (Fintype.card α ^ m) = v.length := by simp [d]
  have hdj : ∀ j (hj : j < Fintype.card α ^ m), d j = q ⟨j, hj⟩ - q ⟨0, hS⟩ := by
    intro j hj
    simp [d, hj]
  have hdlt : ∀ j < Fintype.card α ^ m, d j < v.length := by
    intro j hj
    rw [hdj j hj]
    have h2 := hq2 ⟨j, hj⟩
    have : j * Fintype.card α + Fintype.card α ≤ v.length := by
      rw [hvlen, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    simp only at h2
    omega
  have hdstep : ∀ j < Fintype.card α ^ m,
      d j ≤ d (j + 1) ∧ d (j + 1) - d j ≤ 2 * Fintype.card α - 1 := by
    intro j hj
    have h1 := hq1 ⟨j, hj⟩
    have h2 := hq2 ⟨j, hj⟩
    have hge := hqge ⟨j, hj⟩
    simp only at h1 h2
    rw [hdj j hj]
    by_cases hj1 : j + 1 < Fintype.card α ^ m
    · have h3 := hq1 ⟨j + 1, hj1⟩
      have h4 := hq2 ⟨j + 1, hj1⟩
      have hge' := hqge ⟨j + 1, hj1⟩
      simp only at h3 h4
      rw [hdj (j + 1) hj1]
      rw [Nat.add_mul, Nat.one_mul] at h3 h4
      omega
    · have hjS : j + 1 = Fintype.card α ^ m := by omega
      rw [hjS, hdS]
      have : v.length = j * Fintype.card α + Fintype.card α := by
        rw [hvlen, ← hjS, Nat.succ_mul]
      omega
  -- the old pieces
  let Y : ℕ → List α := fun j => (V.drop (d j)).take (d (j + 1) - d j)
  have htel : ∀ t ≤ Fintype.card α ^ m, (List.range t).flatMap Y = V.take (d t) := by
    intro t
    induction t with
    | zero => intro _; simp [hd0]
    | succ t ih =>
      intro ht
      rw [flatMap_range_succ, ih (by omega)]
      have := hdstep t (by omega)
      simp only [Y]
      rw [← List.take_add, show d t + (d (t + 1) - d t) = d (t + 1) by omega]
  have hYlen : ∀ j < Fintype.card α ^ m, (Y j).length ≤ 2 * Fintype.card α - 1 := by
    intro j hj
    simp only [Y, List.length_take]
    have := hdstep j hj
    omega
  -- vertices
  have hvert : ∀ j (hj : j < Fintype.card α ^ m),
      (c ++ V.take (d j)).rtake m = (g ⟨j, hj⟩).toList := by
    intro j hj
    rw [rtake_closed_take hVne hclen hcl (by rw [hVlen]; exact (hdlt j hj).le), hVlen, ← hVdef,
      cyclicWindow_rotate, ← hq3 ⟨j, hj⟩]
    have hge := hqge ⟨j, hj⟩
    have hNm : m ≤ v.length * m := Nat.le_mul_of_pos_left m hNpos
    have e : d j + (v.length * m - m) + (q ⟨0, hS⟩ + m) = q ⟨j, hj⟩ + v.length * m := by
      rw [hdj j hj]
      omega
    rw [e, ← cyclicWindow_mod, Nat.add_mul_mod_self_left, cyclicWindow_mod]
  -- blocks and vertices as functions of the unit index
  let B : ℕ → List (Option α) := fun j =>
    if h : j < Fintype.card α ^ m then P (g ⟨j, h⟩) else []
  let z : ℕ → List (Option α) := fun j =>
    if h : j < Fintype.card α ^ m then emb (g ⟨j, h⟩) else []
  let Y' : ℕ → List (Option α) := fun j => (Y j).map some
  have hY'flat : ∀ t, (List.range t).flatMap Y' = ((List.range t).flatMap Y).map some := by
    intro t
    simp [Y', List.map_flatMap]
  have hz : ∀ j < Fintype.card α ^ m,
      (c.map some ++ (List.range j).flatMap Y').rtake m = z j := by
    intro j hj
    rw [hY'flat, ← List.map_append, rtake_map, htel j hj.le, hvert j hj]
    simp [z, hj, emb]
  have hB : ∀ j < Fintype.card α ^ m, (z j ++ B j).rtake m = z j := by
    intro j hj
    simp only [z, B, hj, dite_true]
    exact hP.closed _
  obtain ⟨hcl', hwin⟩ := units_windows (c.map some) Y' B z _ hz hB _ le_rfl
  have hord := units_windows_eq (c.map some) Y' B z _ (by simp [hclen]) hz hB _ le_rfl
  have hVflat : (List.range (Fintype.card α ^ m)).flatMap Y' = V.map some := by
    rw [hY'flat, htel _ le_rfl, hdS, ← hVlen, List.take_length]
  have hwin' := hwin []
  simp only [List.append_nil, hVflat] at hwin'
  rw [hVflat] at hcl'
  generalize hwdef : (List.range (Fintype.card α ^ m)).flatMap (fun j => B j ++ Y' j) = w
    at hwin' hcl'
  have hclw : (c.map some ++ w).rtake m = c.map some := by
    rw [hcl', ← List.map_append, rtake_map, hcl]
  -- the old windows
  obtain ⟨-, hVnd, hVall⟩ := (isDeBruijn_iff_windows hVne hclen hcl).1 hVdb
  rw [← List.map_append, windows_map] at hwin'
  -- the block windows
  have hblk : ∀ j (hj : j < Fintype.card α ^ m), windows (m + 1) (z j ++ B j) =
      windows (m + 1) (emb (g ⟨j, hj⟩) ++ P (g ⟨j, hj⟩)) := by
    intro j hj
    simp [z, B, hj]
  have hBsnd : ((List.range (Fintype.card α ^ m)).flatMap
      fun j => windows (m + 1) (z j ++ B j)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_, List.nodup_range.pairwise_of_forall_ne fun j hj j' hj' hne => ?_⟩
    · rw [List.mem_range] at hj
      rw [hblk j hj]
      exact nodup_petal_block hP _
    · rw [List.mem_range] at hj hj'
      simp only [Function.onFun]
      rw [hblk j hj, hblk j' hj']
      refine petal_blocks_disjoint hP fun he => hne ?_
      have := hg.1 he
      simpa using this
  have hBsnew : ∀ x ∈ (List.range (Fintype.card α ^ m)).flatMap
      (fun j => windows (m + 1) (z j ++ B j)), none ∈ x := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    rw [List.mem_range] at hj
    rw [hblk j hj] at hx
    exact hP.new x (mem_petalEdges.2 ⟨_, hx⟩)
  have hBsall : ∀ x : List (Option α), x.length = m + 1 → none ∈ x →
      x ∈ (List.range (Fintype.card α ^ m)).flatMap
        (fun j => windows (m + 1) (z j ++ B j)) := by
    intro x hx hxn
    obtain ⟨u, hu⟩ := mem_petalEdges.1 (hcomp x hx hxn)
    obtain ⟨j, rfl⟩ := hg.2 u
    refine List.mem_flatMap.2 ⟨j, List.mem_range.2 j.2, ?_⟩
    rw [hblk j j.2]
    exact hu
  -- the windows of the new word
  have hwnd : (windows (m + 1) (c.map some ++ w)).Nodup := by
    rw [hwin'.nodup_iff, List.nodup_append]
    refine ⟨hVnd.map (List.map_injective_iff.2 (Option.some_injective α)), hBsnd, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨x', -, rfl⟩ := List.mem_map.1 hx
    have := hBsnew _ hy
    simp at this
  have hwall : ∀ x : List (Option α), x.length = m + 1 → x ∈ windows (m + 1) (c.map some ++ w) := by
    intro x hx
    rw [hwin'.mem_iff, List.mem_append]
    by_cases hxn : none ∈ x
    · exact Or.inr (hBsall x hx hxn)
    · left
      have hx' := map_some_filterMap_id hxn
      refine List.mem_map.2 ⟨x.filterMap id, hVall _ ?_, hx'⟩
      have := congrArg List.length hx'
      simp only [List.length_map] at this
      omega
  -- the length and the de Bruijn property of the new word
  have hwlen : w.length = Fintype.card (Option α) ^ (m + 1) := by
    have h1 : (windows (m + 1) (c.map some ++ w)).length = w.length := by
      rw [length_windows, List.length_append, List.length_map, hclen]
      omega
    have h2 : (windows (m + 1) (c.map some ++ w)).toFinset =
        (Finset.univ : Finset (List.Vector (Option α) (m + 1))).image List.Vector.toList := by
      ext x
      rw [List.mem_toFinset, mem_image_vector_toList]
      exact ⟨length_of_mem_windows, hwall x⟩
    rw [← h1, ← List.toFinset_card_of_nodup hwnd, h2,
      Finset.card_image_of_injective _ List.Vector.toList_injective, Finset.card_univ, card_vector]
  have hwne : w ≠ [] := by
    rw [← List.length_pos_iff, hwlen]
    exact Nat.pow_pos Fintype.card_pos
  have hwdb : IsDeBruijn (m + 1) w :=
    (isDeBruijn_iff_windows hwne (by simp [hclen]) hclw).2 ⟨hwlen, hwnd, hwall⟩
  -- the old word is a subsequence
  have hsub : (V.map some).Sublist w := by
    rw [← hwdef, ← hVflat]
    exact flatMap_sublist_flatMap B Y' _
  -- the new symbol is spread
  have hnn : NextNone (m + 2 * Fintype.card α) w := by
    rw [← hwdef]
    apply nextNone_flatMap
    · intro j hj
      apply nextNone_unit (m := m)
      · intro i hi
        simp only [B, hj, dite_true] at hi ⊢
        exact petal_spread hP _ i hi
      · simp only [Y', List.length_map]
        have := hYlen j hj
        omega
    · intro j hj
      simp only [B, hj, dite_true]
      rw [List.getElem?_append_left (List.length_pos_iff.2 (hP.nonempty _))]
      exact petal_head hP _
  have hw0 : w[0]? = some none := by
    obtain ⟨S', hS'⟩ : ∃ S', Fintype.card α ^ m = S' + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hS).symm⟩
    have hB0 : B 0 = P (g ⟨0, hS⟩) := by simp [B, hS]
    rw [← hwdef, hS', List.range_succ_eq_map, List.flatMap_cons, List.append_assoc, hB0,
      List.getElem?_append_left (List.length_pos_iff.2 (hP.nonempty _))]
    exact petal_head hP _
  have hspread : ∀ i, none ∈ cyclicWindow w i (m + 2 * Fintype.card α) :=
    none_mem_cyclicWindow_of_nextNone hwne hw0 hnn
  -- the edges of the new word, in their circular order
  have hvsne : v.map some ≠ [] := by simpa using hvne
  have hO : ∀ j (hj : j < Fintype.card α ^ m), windows (m + 1) (z j ++ Y' j) =
      (List.range (d (j + 1) - d j)).map fun x =>
        cyclicWindow (v.map some) (q ⟨j, hj⟩ + x) (m + 1) := by
    intro j hj
    have hdj1 : d (j + 1) ≤ v.length := by
      by_cases h : j + 1 < Fintype.card α ^ m
      · exact (hdlt _ h).le
      · rw [show j + 1 = Fintype.card α ^ m by omega, hdS]
    have hst := (hdstep j hj).1
    have hY : Y j = cyclicWindow v (q ⟨j, hj⟩ + m) (d (j + 1) - d j) := by
      simp only [Y]
      rw [drop_take_eq_cyclicWindow (by rw [hVlen]; omega), ← hVdef, cyclicWindow_rotate,
        show d j + (q ⟨0, hS⟩ + m) = q ⟨j, hj⟩ + m by
          rw [hdj j hj]; have := hqge ⟨j, hj⟩; omega]
    have hzY : z j ++ Y' j = (cyclicWindow v (q ⟨j, hj⟩) (m + (d (j + 1) - d j))).map some := by
      simp only [z, Y', hj, dite_true, emb]
      rw [cyclicWindow_add, List.map_append, hq3, hY]
    rw [hzY, ← cyclicWindow_map, windows_cyclicWindow hvsne,
      show m + (d (j + 1) - d j) - m = d (j + 1) - d j by omega]
  have hmain : windows (m + 1) (c.map some ++ w) = (List.range (Fintype.card α ^ m)).flatMap
      fun j => windows (m + 1) (z j ++ B j) ++ windows (m + 1) (z j ++ Y' j) := by
    rw [← hwdef]
    exact hord
  -- the starts of the old pieces, and the petals inserted before the edges
  have hqlt : ∀ j : Fin (Fintype.card α ^ m), q j < v.length := by
    intro j
    have h2 := hq2 j
    have : (j : ℕ) * Fintype.card α + Fintype.card α ≤ v.length := by
      rw [hvlen, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ j.2
    omega
  have hqinj : ∀ i j : Fin (Fintype.card α ^ m), q i = q j → i = j := by
    intro i j hij
    have h1 := hq1 i
    have h2 := hq2 i
    have h3 := hq1 j
    have h4 := hq2 j
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ((i : ℕ) + 1) * Fintype.card α ≤ (j : ℕ) * Fintype.card α :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have : ((j : ℕ) + 1) * Fintype.card α ≤ (i : ℕ) * Fintype.card α :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  let D : Fin (Fintype.card α ^ m) → List (List (Option α)) := fun j =>
    windows (m + 1) (emb (g j) ++ P (g j))
  let ins : ℕ → List (List (Option α)) := fun y =>
    (List.ofFn fun j => if y % v.length = q j then D j else []).flatten
  let s : ℕ → ℕ := fun j => q ⟨0, hS⟩ + d j
  have hsq : ∀ j (hj : j < Fintype.card α ^ m), s j = q ⟨j, hj⟩ := by
    intro j hj
    simp only [s]
    rw [hdj j hj]
    have := hqge ⟨j, hj⟩
    omega
  have hs : ∀ j < Fintype.card α ^ m, s j < s (j + 1) := by
    intro j hj
    rw [hsq j hj]
    by_cases hj1 : j + 1 < Fintype.card α ^ m
    · rw [hsq (j + 1) hj1]
      have h2 := hq2 ⟨j, hj⟩
      have h3 := hq1 ⟨j + 1, hj1⟩
      simp only at h2 h3
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
    · simp only [s]
      rw [show j + 1 = Fintype.card α ^ m by omega, hdS]
      have := hqlt ⟨j, hj⟩
      omega
  have hins : ∀ j < Fintype.card α ^ m, ins (s j) = windows (m + 1) (z j ++ B j) := by
    intro j hj
    rw [hsq j hj]
    simp only [ins]
    rw [Nat.mod_eq_of_lt (hqlt _), flatten_ofFn_ite_eq _ _ ⟨j, hj⟩ fun i =>
      ⟨fun h => (hqinj _ _ h).symm, fun h => by rw [h]⟩, hblk j hj]
  have hnil : ∀ j < Fintype.card α ^ m, ∀ y, s j < y → y < s (j + 1) → ins y = [] := by
    intro j hj y hy1 hy2
    simp only [ins]
    apply flatten_ofFn_ite_nil
    intro i hi
    have hs0 : s 0 = q ⟨0, hS⟩ := by simp only [s, hd0, Nat.add_zero]
    have hsS : s (j + 1) ≤ q ⟨0, hS⟩ + v.length := by
      by_cases hj1 : j + 1 < Fintype.card α ^ m
      · rw [hsq (j + 1) hj1]
        have := hqlt ⟨j + 1, hj1⟩
        omega
      · simp only [s]
        rw [show j + 1 = Fintype.card α ^ m by omega, hdS]
    have hqi := hqge i
    by_cases hyN : y < v.length
    · rw [Nat.mod_eq_of_lt hyN] at hi
      rw [hsq j hj] at hy1
      -- `q i` would lie strictly between two consecutive starts
      by_cases hij : (i : ℕ) ≤ j
      · have hle : q i ≤ q ⟨j, hj⟩ := by
          rcases Nat.lt_or_eq_of_le hij with hlt | heq
          · have h2 := hq2 i
            have h3 := hq1 ⟨j, hj⟩
            have : ((i : ℕ) + 1) * Fintype.card α ≤ j * Fintype.card α :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at this
            simp only at h3
            omega
          · have : i = ⟨j, hj⟩ := Fin.ext heq
            rw [this]
        omega
      · have hj1 : j + 1 < Fintype.card α ^ m := by omega
        rw [hsq (j + 1) hj1] at hy2
        have hge : q ⟨j + 1, hj1⟩ ≤ q i := by
          rcases Nat.lt_or_eq_of_le (show j + 1 ≤ (i : ℕ) by omega) with hlt | heq
          · have h2 := hq2 ⟨j + 1, hj1⟩
            have h3 := hq1 i
            have : ((j + 1 : ℕ) + 1) * Fintype.card α ≤ i * Fintype.card α :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at this
            simp only at h2
            omega
          · have : (⟨j + 1, hj1⟩ : Fin _) = i := Fin.ext heq
            rw [this]
        omega
    · have hkN : Fintype.card α ≤ v.length := by
        rw [hvlen]
        exact Nat.le_mul_of_pos_left _ hS
      have hq0 := hq₀k
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hi
      omega
  have hreidx := flatMap_units_eq (Fintype.card α ^ m) s (fun j => windows (m + 1) (z j ++ B j))
    (fun y => cyclicWindow (v.map some) y (m + 1)) ins hs hins hnil _ le_rfl
  have hs0 : s 0 = q ⟨0, hS⟩ := by simp only [s, hd0, Nat.add_zero]
  have hsS : s (Fintype.card α ^ m) - s 0 = v.length := by
    rw [hs0]
    simp only [s, hdS]
    omega
  rw [hsS, hs0] at hreidx
  have hmain' : windows (m + 1) (c.map some ++ w) = (List.range v.length).flatMap fun x =>
      ins (q ⟨0, hS⟩ + x) ++ [cyclicWindow (v.map some) (q ⟨0, hS⟩ + x) (m + 1)] := by
    rw [hmain, ← hreidx]
    apply List.flatMap_congr
    intro j hj
    rw [List.mem_range] at hj
    rw [hO j hj, show s (j + 1) - s j = d (j + 1) - d j by simp only [s]; omega, hsq j hj]
  have hper : ins (q ⟨0, hS⟩ + v.length) = ins (q ⟨0, hS⟩ + 0) := by
    simp only [ins, Nat.add_mod_right, Nat.add_zero]
  have hrot1 := isRotated_insert_shift (fun x => ins (q ⟨0, hS⟩ + x))
    (fun x => [cyclicWindow (v.map some) (q ⟨0, hS⟩ + x) (m + 1)]) v.length hper
  let H : ℕ → List (List (Option α)) := fun y => cyclicWindow (v.map some) y (m + 1) :: ins (y + 1)
  have hHper : ∀ x, H (x % v.length) = H x := by
    intro x
    simp only [H, ins]
    rw [show cyclicWindow (v.map some) (x % v.length) (m + 1) =
        cyclicWindow (v.map some) x (m + 1) by
          have := cyclicWindow_mod (v.map some) x (m + 1)
          rwa [List.length_map] at this,
      show (x % v.length + 1) % v.length = (x + 1) % v.length by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
  have hshift : ((List.range v.length).flatMap fun x =>
        [cyclicWindow (v.map some) (q ⟨0, hS⟩ + x) (m + 1)] ++ ins (q ⟨0, hS⟩ + (x + 1))) ~r
      (List.range v.length).flatMap H := by
    have h := IsRotated.flatten' (isRotated_map_range_add v.length (q ⟨0, hS⟩) H hHper)
    rw [← List.flatMap_def, ← List.flatMap_def] at h
    convert h using 2
    funext x
    simp only [H, List.singleton_append]
    rw [show q ⟨0, hS⟩ + x = x + q ⟨0, hS⟩ by omega,
      show q ⟨0, hS⟩ + (x + 1) = x + q ⟨0, hS⟩ + 1 by omega]
  have hwrot : ((List.range w.length).map fun i => cyclicWindow w i (m + 1)) ~r
      windows (m + 1) (c.map some ++ w) := by
    rw [windows_closed_eq hwne (by simp [hclen]) hclw]
    exact (isRotated_map_range_add w.length _ (fun i => cyclicWindow w i (m + 1))
      (fun x => cyclicWindow_mod w x (m + 1))).symm
  have hedges : ((List.range w.length).map fun i => cyclicWindow w i (m + 1)) ~r
      (List.range v.length).flatMap H := by
    refine hwrot.trans ?_
    rw [hmain']
    exact hrot1.trans hshift
  -- back to the given representative of the old circular word
  rw [← hVdef, List.map_rotate, ← List.rotate_mod, List.length_map,
    List.rotate_eq_drop_append_take (by rw [List.length_map]; exact (Nat.mod_lt _ hNpos).le),
    List.append_sublist_iff] at hsub
  obtain ⟨W1, W2, rfl, h1, h2⟩ := hsub
  refine ⟨W2 ++ W1, P, hP, ?_, ?_, ?_, ?_⟩
  · rw [← List.rotate_append_length_eq]
    exact (isDeBruijn_rotate_iff hwne _).2 hwdb
  · rw [← List.take_append_drop ((q ⟨0, hS⟩ + m) % v.length) (v.map some)]
    exact h2.append h1
  · intro i
    rw [← List.rotate_append_length_eq, cyclicWindow_rotate]
    exact hspread _
  · have hr : ((List.range (W2 ++ W1).length).map fun i => cyclicWindow (W2 ++ W1) i (m + 1)) ~r
        ((List.range (W1 ++ W2).length).map fun i => cyclicWindow (W1 ++ W2) i (m + 1)) := by
      rw [← List.rotate_append_length_eq W1 W2, List.length_rotate]
      simp only [cyclicWindow_rotate]
      exact isRotated_map_range_add _ _ (fun i => cyclicWindow (W1 ++ W2) i (m + 1))
        (fun x => cyclicWindow_mod _ x _)
    exact hr.trans hedges

-- The theorem for `n = m + 1`, with the spacing stated at every position.
omit [DecidableEq α] in
private theorem exists_extension {m : ℕ} [Nonempty α] {v : List α} (hv : IsDeBruijn (m + 1) v) :
    ∃ w : List (Option α), IsDeBruijn (m + 1) w ∧ (v.map some).Sublist w ∧
      ∀ i, none ∈ cyclicWindow w i (m + 2 * Fintype.card α) := by
  classical
  obtain ⟨g, hg, hsec⟩ := exists_matching hv Fintype.card_pos
  choose q hq1 hq2 hq3 using hsec
  obtain ⟨w, -, -, h1, h2, h3, -⟩ := exists_extension_of_matching hv g hg q hq1 hq2 hq3
  exact ⟨w, h1, h2, h3⟩

end Assembly

/-! ### The theorem -/

/-- **Becher–Cortés extension of a de Bruijn sequence by one new symbol.** Let `α` be a finite
nonempty alphabet with `k = Fintype.card α` symbols and let `n ≥ 1`. For every de Bruijn sequence
`v` of order `n` over `α` (`IsDeBruijn n v`) there is a de Bruijn sequence `w` of order `n` over
`Option α`, the alphabet `α` enlarged by the new symbol `none`, such that
* `v`, with each symbol `a` written `some a`, is a subsequence of `w`: the list `v.map some` is
  obtained from the list `w` by deleting symbols (`List.Sublist`); and
* every `n + 2k - 1` cyclically consecutive symbols of `w` contain `none`: for every position
  `i < w.length`, `none ∈ cyclicWindow w i (n + 2k - 1)`.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
*Information Processing Letters* 168 (2021), 106085, Theorem 1; arXiv:1907.00056, Theorem 1 and
its proof in Section 2. The proof follows theirs, with Hall's marriage theorem
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`) for their Lemma 1. -/
public theorem IsDeBruijn.exists_option_extension [Fintype α] [Nonempty α] {n : ℕ} (hn : 0 < n)
    {v : List α} (hv : IsDeBruijn n v) :
    ∃ w : List (Option α), IsDeBruijn n w ∧ (v.map some).Sublist w ∧
      ∀ i < w.length, none ∈ cyclicWindow w i (n + 2 * Fintype.card α - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, h1, h2, h3⟩ := exists_extension hv
  refine ⟨w, h1, h2, fun i _ => ?_⟩
  rw [show m + 1 + 2 * Fintype.card α - 1 = m + 2 * Fintype.card α by omega]
  exact h3 i

/-- **One distinct head word in each block of a de Bruijn sequence.** Let `α` be a finite
nonempty alphabet with `k = Fintype.card α` symbols, let `m ≥ 0`, and let `v` be a de Bruijn
sequence of order `m + 1` over `α`, read circularly. Cut the `k ^ (m + 1)` positions of `v` into
the `k ^ m` blocks of `k` consecutive positions `j k, …, j k + k - 1`. Then there are a bijection
`g` from the blocks onto the words of length `m` over `α` and, for each block `j`, a position
`p j` of that block such that `g j` is the head of the edge of `v` at `p j`: the `m` symbols of
`v` at the positions `p j + 1, …, p j + m`, read circularly.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
*Information Processing Letters* 168 (2021), 106085; arXiv:1907.00056v2, Section 2, Lemma 1. The
proof uses Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`). -/
public theorem IsDeBruijn.exists_bijective_heads [Fintype α] [Nonempty α] {m : ℕ} {v : List α}
    (hv : IsDeBruijn (m + 1) v) :
    ∃ (g : Fin (Fintype.card α ^ m) → List.Vector α m) (p : Fin (Fintype.card α ^ m) → ℕ),
      Function.Bijective g ∧ ∀ j : Fin (Fintype.card α ^ m), (j : ℕ) * Fintype.card α ≤ p j ∧
        p j < (j : ℕ) * Fintype.card α + Fintype.card α ∧
        cyclicWindow v (p j + 1) m = (g j).toList := by
  have hvne : v ≠ [] := by
    rw [← List.length_pos_iff, hv.1]
    exact Nat.pow_pos Fintype.card_pos
  have hv' : IsDeBruijn (m + 1) (v.rotate 1) := (isDeBruijn_rotate_iff hvne 1).2 hv
  obtain ⟨g, hg, hsec⟩ := exists_matching hv' Fintype.card_pos
  choose p hp1 hp2 hp3 using hsec
  refine ⟨g, p, hg, fun j => ⟨hp1 j, hp2 j, ?_⟩⟩
  rw [← hp3 j, cyclicWindow_rotate]

/-- **Becher–Cortés extension with the petals spliced at chosen heads.** Let `α` be a finite
nonempty alphabet with `k = Fintype.card α` symbols, let `m ≥ 0`, and let `v` be a de Bruijn
sequence of order `m + 1` over `α`, read circularly, with its `k ^ (m + 1)` positions cut into the
`k ^ m` blocks of `k` consecutive positions `j k, …, j k + k - 1`. Let `g` be a bijection from the
blocks onto the words of length `m` over `α`, and for each block `j` let `p j` be a position of
that block such that `g j` is the head of the edge of `v` at `p j`: the `m` symbols of `v` at the
positions `p j + 1, …, p j + m`, read circularly. Then there are a de Bruijn sequence `w` of order
`m + 1` over `Option α`, the alphabet `α` enlarged by the new symbol `none`, and for each block `j`
a list `D j` of words of length `m + 1` over `Option α`, such that
* `v`, with each symbol `a` written `some a`, is a subsequence of `w`;
* every `m + 2k` cyclically consecutive symbols of `w` contain `none`;
* each `D j` is a nonempty closed walk at the word `g j` in the de Bruijn graph: each of its words
  contains `none`, each word after the first begins with the last `m` symbols of the word before
  it, its first word begins with `g j` and its last word ends with `g j`, symbols written
  `some a`; and
* the circular sequence of the words of length `m + 1` of `w` (its edges, one at each position, read
  circularly) is, up to rotation, the sequence of the edges of `v`, symbols written `some a`, with
  the walk `D j` inserted right after the edge at position `p j`, for each block `j`.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
*Information Processing Letters* 168 (2021), 106085; arXiv:1907.00056v2, Section 2, Definitions
1-6, Lemma 1 and the proof of Theorem 1. -/
public theorem IsDeBruijn.exists_option_extension_of_heads [Fintype α] [Nonempty α] {m : ℕ}
    {v : List α} (hv : IsDeBruijn (m + 1) v)
    (g : Fin (Fintype.card α ^ m) → List.Vector α m) (hg : Function.Bijective g)
    (p : Fin (Fintype.card α ^ m) → ℕ)
    (hp : ∀ j : Fin (Fintype.card α ^ m),
      (j : ℕ) * Fintype.card α ≤ p j ∧ p j < (j : ℕ) * Fintype.card α + Fintype.card α)
    (hpg : ∀ j, cyclicWindow v (p j + 1) m = (g j).toList) :
    ∃ (w : List (Option α)) (D : Fin (Fintype.card α ^ m) → List (List (Option α))),
      IsDeBruijn (m + 1) w ∧ (v.map some).Sublist w ∧
      (∀ i, none ∈ cyclicWindow w i (m + 2 * Fintype.card α)) ∧
      (∀ j : Fin (Fintype.card α ^ m), D j ≠ [] ∧ (∀ x ∈ D j, x.length = m + 1 ∧ none ∈ x) ∧
        (D j).IsChain (fun x y => x.tail = y.dropLast) ∧
        (D j).head?.map (List.take m) = some ((g j).toList.map some) ∧
        (D j).getLast?.map List.tail = some ((g j).toList.map some)) ∧
      ((List.range w.length).map fun i => cyclicWindow w i (m + 1)) ~r
        ((List.range v.length).flatMap fun i => cyclicWindow (v.map some) i (m + 1) ::
          (List.ofFn fun j : Fin (Fintype.card α ^ m) => if i = p j then D j else []).flatten) := by
  classical
  have hvne : v ≠ [] := by
    rw [← List.length_pos_iff, hv.1]
    exact Nat.pow_pos Fintype.card_pos
  have hv' : IsDeBruijn (m + 1) (v.rotate 1) := (isDeBruijn_rotate_iff hvne 1).2 hv
  have hq3 : ∀ j, cyclicWindow (v.rotate 1) (p j) m = (g j).toList := fun j => by
    rw [cyclicWindow_rotate, hpg j]
  obtain ⟨w', P, hP, hdb, hsub, hspread, hedges⟩ :=
    exists_extension_of_matching hv' g hg p (fun j => (hp j).1) (fun j => (hp j).2) hq3
  let D : Fin (Fintype.card α ^ m) → List (List (Option α)) := fun j =>
    windows (m + 1) (emb (g j) ++ P (g j))
  have hw'ne : w' ≠ [] := by
    rw [← List.length_pos_iff, hdb.1]
    exact Nat.pow_pos Fintype.card_pos
  -- the old word is a subsequence of a rotation of the new one
  have hrot1 : (v.rotate 1).map some = (v.map some).drop 1 ++ (v.map some).take 1 := by
    rw [List.map_rotate, List.rotate_eq_drop_append_take]
    rw [List.length_map]
    exact List.length_pos_iff.2 hvne
  rw [hrot1, List.append_sublist_iff] at hsub
  obtain ⟨W1, W2, rfl, h1, h2⟩ := hsub
  have hw : W2 ++ W1 = (W1 ++ W2).rotate W1.length := (List.rotate_append_length_eq W1 W2).symm
  have hwne : W2 ++ W1 ≠ [] := by
    rw [hw]
    exact fun h => hw'ne (List.rotate_eq_nil_iff.1 h)
  have hN : 0 < v.length := List.length_pos_iff.2 hvne
  refine ⟨W2 ++ W1, D, ?_, ?_, ?_, fun j => ?_, ?_⟩
  · rw [hw]
    exact (isDeBruijn_rotate_iff hw'ne _).2 hdb
  · rw [← List.take_append_drop 1 (v.map some)]
    exact h2.append h1
  · intro i
    rw [hw, cyclicWindow_rotate]
    exact hspread _
  · -- the petal of `g j` is a closed walk at `g j` through the words with the new symbol
    have hlen : (emb (g j) ++ P (g j)).length = m + (P (g j)).length := by
      rw [List.length_append, length_emb]
    have hPpos := List.length_pos_iff.2 (hP.nonempty (g j))
    have hDlen : (D j).length = (P (g j)).length := by
      simp only [D, length_windows, hlen]
      omega
    have hDne : D j ≠ [] := by
      rw [← List.length_pos_iff, hDlen]
      exact hPpos
    refine ⟨hDne, fun x hx => ⟨length_of_mem_windows hx, hP.new x (mem_petalEdges.2 ⟨g j, hx⟩)⟩,
      windows_isChain m _, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_iff.2 hDne)]
      simp only [Option.map_some, D, windows, List.getElem_map, List.getElem_range,
        List.drop_zero, List.take_take, Nat.min_eq_left (Nat.le_succ m)]
      rw [List.take_left' (length_emb (g j))]
      rfl
    · have hlast : (D j).getLast? =
          some ((emb (g j) ++ P (g j)).drop ((P (g j)).length - 1)) := by
        rw [List.getLast?_eq_getElem?, hDlen, List.getElem?_eq_getElem (by rw [hDlen]; omega)]
        simp only [D, windows, List.getElem_map, List.getElem_range]
        congr 1
        apply List.take_of_length_le
        rw [List.length_drop, hlen]
        omega
      rw [hlast, Option.map_some]
      congr 1
      rw [List.tail_drop, show (P (g j)).length - 1 + 1 = (P (g j)).length by omega]
      have := hP.closed (g j)
      rw [List.rtake, hlen, show m + (P (g j)).length - m = (P (g j)).length by omega] at this
      exact this
  · -- the edges, in their circular order
    have hr : ((List.range (W2 ++ W1).length).map fun i => cyclicWindow (W2 ++ W1) i (m + 1)) ~r
        ((List.range (W1 ++ W2).length).map fun i => cyclicWindow (W1 ++ W2) i (m + 1)) := by
      rw [hw, List.length_rotate]
      simp only [cyclicWindow_rotate]
      exact isRotated_map_range_add _ _ (fun i => cyclicWindow (W1 ++ W2) i (m + 1))
        (fun x => cyclicWindow_mod _ x _)
    refine hr.trans (hedges.trans ?_)
    let Hh : ℕ → List (List (Option α)) := fun y => cyclicWindow (v.map some) y (m + 1) ::
      (List.ofFn fun j : Fin (Fintype.card α ^ m) =>
        if y % v.length = p j then D j else []).flatten
    have hHh : ∀ x, Hh (x % v.length) = Hh x := by
      intro x
      simp only [Hh, Nat.mod_mod]
      rw [show cyclicWindow (v.map some) (x % v.length) (m + 1) =
          cyclicWindow (v.map some) x (m + 1) by
            have := cyclicWindow_mod (v.map some) x (m + 1)
            rwa [List.length_map] at this]
    have h := IsRotated.flatten' (isRotated_map_range_add v.length 1 Hh hHh)
    rw [← List.flatMap_def, ← List.flatMap_def] at h
    rw [List.length_rotate]
    convert h using 1
    · apply List.flatMap_congr
      intro i _
      simp only [Hh]
      rw [List.map_rotate, cyclicWindow_rotate]
    · apply List.flatMap_congr
      intro i hi
      rw [List.mem_range] at hi
      simp only [Hh, Nat.mod_eq_of_lt hi]

end MetaMathlibExt.DeBruijnExtension
