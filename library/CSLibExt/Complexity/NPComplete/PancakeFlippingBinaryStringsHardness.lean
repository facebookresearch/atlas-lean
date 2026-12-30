/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PREFIX REVERSAL DISTANCE FOR BINARY STRINGS is NP-complete

Source:
C. Hurkens, L. van Iersel, J. Keijsper, S. Kelk, L. Stougie and J. Tromp, "Prefix reversals on
binary and ternary strings", SIAM Journal on Discrete Mathematics 21(3) (2007), 592-611,
doi:10.1137/060664252, Theorem 9 (the decision problem binary-PD is NP-complete, by a reduction
from 3-PARTITION); preprint arXiv:math/0602456.
-/
module

public import CSLibExt.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PancakeFlipping.Breaks
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to PREFIX REVERSAL DISTANCE FOR BINARY STRINGS

INSTANCE (binary-PD in Hurkens et al.): two compatible fully binary strings `s` and `t` of
length `n`, and a bound `B ∈ ℤ⁺`. A string is fully binary if it is a string over `{0, 1}` in
which both symbols occur; two strings are compatible if they have the same symbol frequencies
(and hence the same length).
QUESTION: is the prefix reversal (flip) distance `d(s, t)` at most `B`, that is, can `s` be
transformed into `t` by at most `B` prefix reversals?

The prefix reversal `f⁽ʳ⁾` reverses the first `r` symbols of a string of length at least `r`;
it is `PancakeFlipping.flip r`, the flip of SORTING BY PREFIX REVERSALS. A sequence of flips is
applied from the first to the last. Compatibility is `List.Perm` (equal symbol multisets); since
`t` is a permutation of `s`, `t` is fully binary as soon as `s` is.

Membership in NP: compatible strings `s, t` of length `n` have `d(s, t) ≤ 2n` (Hurkens et al.,
footnote to Theorem 9), so a shortest flip sequence is a certificate of polynomial size.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`CSLibExt.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP` proves membership in
`Cslib.Complexity.NP`. This module proves a polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`) to the binary prefix reversal distance problem. The NP-completeness of
the problem is the published theorem credited above; this formalisation makes no claim of
independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

open PancakeFlipping (flip run_perm)

/-! ### Moving blocks by flips -/

-- Some `k` flips, each of a length from `1` to the length of `s`, turn `s` into `t`.
private def Flips (k : ℕ) (s t : List ℕ) : Prop :=
  ∃ rs : List ℕ, rs.length = k ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) ∧
    rs.foldl (fun x r => flip r x) s = t

private theorem Flips.perm {k : ℕ} {s t : List ℕ} (h : Flips k s t) : t.Perm s := by
  obtain ⟨rs, -, -, rfl⟩ := h
  exact run_perm s rs

private theorem Flips.trans {j k : ℕ} {s t w : List ℕ} (h : Flips j s t) (h' : Flips k t w) :
    Flips (j + k) s w := by
  have hl := h.perm.length_eq
  obtain ⟨rs, rfl, hr, he⟩ := h
  obtain ⟨rs', rfl, hr', he'⟩ := h'
  refine ⟨rs ++ rs', List.length_append, fun r hm => ?_, by rw [List.foldl_append, he, he']⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hr r hm
  · exact hl ▸ hr' r hm

private theorem flips_one {u : List ℕ} (hu : u ≠ []) (v : List ℕ) :
    Flips 1 (u ++ v) (u.reverse ++ v) := by
  have := List.length_pos_of_ne_nil hu
  exact ⟨[u.length], rfl, by simpa, by simp [PancakeFlipping.flip]⟩

-- Two flips move a nonempty block of a concatenation of palindromes to its end, in front of any
-- tail `T`; the other blocks may change their order.
private theorem pick {L : List (List ℕ)} (hL : ∀ w ∈ L, w.reverse = w) {w : List ℕ} (hw : w ∈ L)
    (hne : w ≠ []) (T : List ℕ) :
    ∃ L', (w :: L').Perm L ∧ Flips 2 (L.flatten ++ T) (L'.flatten ++ (w ++ T)) := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hw
  have hr : L₂.flatten.reverse = L₂.reverse.flatten := by
    rw [List.reverse_flatten, List.map_congr_left (g := id) fun v hv => hL v (by simp [hv]),
      List.map_id]
  refine ⟨L₂.reverse ++ L₁, ?_, ?_⟩
  · exact (((L₂.reverse_perm.append_right L₁).trans List.perm_append_comm).cons w).trans
      List.perm_middle.symm
  · have h₁ := flips_one (u := L₁.flatten ++ w) (by simp [hne]) (L₂.flatten ++ T)
    have h₂ := flips_one (u := w.reverse ++ (L₁.flatten.reverse ++ L₂.flatten)) (by simp [hne]) T
    have h := h₁.trans (t := (L₁.flatten ++ w).reverse ++ (L₂.flatten ++ T)) (by simpa using h₂)
    simpa [hr] using h

-- `2 |W|` flips move nonempty blocks `W` of a concatenation of palindromes to its end, in the
-- order of `W`; the other blocks may change their order.
private theorem arrange (W R : List (List ℕ)) (hW : ∀ w ∈ W, w ≠ []) (L : List (List ℕ))
    (hL : ∀ w ∈ L, w.reverse = w) (hp : (W ++ R).Perm L) (T : List ℕ) :
    ∃ L' : List (List ℕ), L'.Perm R ∧
      Flips (2 * W.length) (L.flatten ++ T) (L'.flatten ++ (W.flatten ++ T)) := by
  induction W generalizing R with
  | nil => exact ⟨L, hp.symm, [], rfl, by simp, rfl⟩
  | cons w W ih =>
    obtain ⟨L₁, h₁, hf₁⟩ := ih (w :: R) (fun v hv => hW v (by simp [hv]))
      (List.perm_middle.trans hp)
    have hm : ∀ v ∈ L₁, v ∈ L := fun v hv => hp.subset (List.perm_middle.subset (by
      simpa using Or.inr (h₁.subset hv)))
    obtain ⟨L₂, h₂, hf₂⟩ := pick (fun v hv => hL v (hm v hv)) (h₁.symm.subset (by simp))
      (hW w (by simp)) (W.flatten ++ T)
    refine ⟨L₂, (h₂.trans h₁).cons_inv, ?_⟩
    simpa [Nat.mul_succ] using hf₁.trans hf₂

/-! ### Flips that save a turn -/

-- The number of places where a word changes symbol.
private def turns : List ℕ → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + turns (b :: l)
  | _ => 0

private theorem turns_append (u : List ℕ) (a b : ℕ) (v : List ℕ) :
    turns (u ++ a :: b :: v) = turns (u ++ [a]) + (if a = b then 0 else 1) + turns (b :: v) := by
  induction u with
  | nil => simp [turns]
  | cons c u ih =>
    cases u with
    | nil => simp [turns, Nat.add_assoc]
    | cons d u =>
      simp only [List.cons_append, turns] at ih ⊢
      omega

private theorem turns_reverse (u : List ℕ) : turns u.reverse = turns u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      have h := turns_append u.reverse b a []
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at ih h ⊢
      rw [h, ih]
      simp only [turns, eq_comm]
      omega

-- A flip removes at most one turn, and removes one only by cutting at a turn.
private theorem turns_flip (z : List ℕ) (r : ℕ) :
    turns z ≤ turns (flip r z) + 1 ∧ (turns (flip r z) < turns z →
      ∃ u a b v, a ≠ b ∧ z = u ++ a :: b :: v ∧ flip r z = (u ++ [a]).reverse ++ b :: v) := by
  have hz := List.take_append_drop r z
  unfold PancakeFlipping.flip
  rcases List.eq_nil_or_concat (z.take r) with h | ⟨u, a, h⟩
  · rw [h, List.nil_append] at hz
    simp [h, hz]
  · rw [List.concat_eq_append] at h
    cases hd : z.drop r with
    | nil =>
      rw [hd, List.append_nil] at hz
      rw [List.append_nil, turns_reverse, hz]
      exact ⟨by omega, fun h => by omega⟩
    | cons b v =>
      rw [h, hd] at hz
      obtain ⟨w, c, hw⟩ : ∃ w c, (u ++ [a]).reverse = w ++ [c] := by
        rcases List.eq_nil_or_concat (u ++ [a]).reverse with h | ⟨w, c, h⟩
        · simp at h
        · exact ⟨w, c, by rw [h, List.concat_eq_append]⟩
      have h₁ := turns_append u a b v
      have h₂ := turns_append w c b v
      have h₃ := turns_reverse (u ++ [a])
      have hz' : z = u ++ a :: b :: v := by rw [← hz]; simp
      have hw' : (u ++ [a]).reverse ++ b :: v = w ++ c :: b :: v := by rw [hw]; simp
      rw [hw] at h₃
      rw [h, hw', hz', h₁, h₂, h₃]
      refine ⟨by split_ifs <;> omega, fun h => ⟨u, a, b, v, ?_, rfl, hw'.symm⟩⟩
      rintro rfl
      split_ifs at h <;> omega

private theorem turns_run (z rs : List ℕ) :
    turns z ≤ turns (rs.foldl (fun x r => flip r x) z) + rs.length := by
  induction rs generalizing z with
  | nil => simp
  | cons r rs ih =>
    have h₁ := (turns_flip z r).1
    have h₂ := ih (flip r z)
    rw [List.foldl_cons, List.length_cons]
    omega

section Blocks

variable {β : Type} {f : β → List ℕ} (hf : ∀ x, ∃ k c, f x = List.replicate k c)

include hf

-- A turn of a concatenation of constant blocks lies between two blocks.
private theorem split_blocks {D : List β} {u v : List ℕ} {a b : ℕ} (hab : a ≠ b)
    (h : D.flatMap f = u ++ a :: b :: v) :
    ∃ D₁ D₂, D = D₁ ++ D₂ ∧ D₁.flatMap f = u ++ [a] ∧ D₂.flatMap f = b :: v := by
  induction D generalizing u with
  | nil => simp at h
  | cons x D ih =>
    rw [List.flatMap_cons, show u ++ a :: b :: v = (u ++ [a]) ++ b :: v by simp,
      List.append_eq_append_iff] at h
    rcases h with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩
    · rcases List.eq_nil_or_concat w with rfl | ⟨w, c, rfl⟩
      · exact ⟨[x], D, rfl, by simpa using h₁.symm, by simpa using h₂⟩
      · rw [List.concat_eq_append, ← List.append_assoc] at h₁
        obtain ⟨rfl, hc⟩ := List.append_inj' h₁ rfl
        obtain rfl : a = c := by simpa using hc
        obtain ⟨D₁, D₂, rfl, h₃, h₄⟩ := ih (u := w) (by simpa using h₂)
        exact ⟨x :: D₁, D₂, rfl, by simp [h₃], h₄⟩
    · cases w with
      | nil => exact ⟨[x], D, rfl, by simpa using h₁, by simpa using h₂.symm⟩
      | cons c w =>
        obtain ⟨k, e, he⟩ := hf x
        obtain ⟨rfl, -⟩ := List.cons.inj h₂
        have ha : a ∈ f x := by simp [h₁]
        have hb : b ∈ f x := by simp [h₁]
        rw [he] at ha hb
        exact absurd ((List.eq_of_mem_replicate ha).trans (List.eq_of_mem_replicate hb).symm) hab

-- If a run of flips on a concatenation of constant blocks is no longer than the number of turns it
-- saves, its result is the concatenation of the same blocks in some order.
private theorem tight (rs : List ℕ) (D : List β) {t : List ℕ}
    (he : rs.foldl (fun x r => flip r x) (D.flatMap f) = t)
    (hb : rs.length + turns t ≤ turns (D.flatMap f)) :
    ∃ D' : List β, D'.Perm D ∧ D'.flatMap f = t := by
  induction rs generalizing D with
  | nil => exact ⟨D, .refl _, he⟩
  | cons r rs ih =>
    rw [List.foldl_cons] at he
    rw [List.length_cons] at hb
    have h₁ := turns_run (flip r (D.flatMap f)) rs
    have h₂ := turns_flip (D.flatMap f) r
    rw [he] at h₁
    obtain ⟨u, a, b, v, hab, hz, hz'⟩ := h₂.2 (by omega)
    obtain ⟨D₁, D₂, rfl, h₃, h₄⟩ := split_blocks hf hab hz
    have hrev : (D₁.flatMap f).reverse = D₁.reverse.flatMap f := by
      rw [List.reverse_flatMap]
      refine List.flatMap_congr fun x _ => ?_
      obtain ⟨k, c, hx⟩ := hf x
      simp [hx]
    have h₅ : flip r ((D₁ ++ D₂).flatMap f) = (D₁.reverse ++ D₂).flatMap f := by
      rw [hz', ← h₃, ← h₄, hrev, List.flatMap_append]
    rw [h₅] at he h₂
    obtain ⟨D', hp, hD⟩ := ih _ he (by omega)
    exact ⟨D', hp.trans (D₁.reverse_perm.append_right D₂), hD⟩

end Blocks

/-! ### The gadget -/

-- The source for the target sum `B` and `n` items, item `j` of value `a j`: a one, then a run of
-- `3 (a j + B + 1)` zeros per item and `n / 3` words `010`, each followed by a one, then `01`.
private def source (a : ℕ → ℕ) (B n : ℕ) : List ℕ :=
  1 :: (((List.range n).flatMap fun j => List.replicate (3 * (a j + B + 1)) 0 ++ [1]) ++
    (((List.range (n / 3)).flatMap fun _ => [0, 1, 0, 1]) ++ [0, 1]))

-- The target: a zero, `n + n / 3 + 2` ones, then `n / 3` runs of `12 B + 11` zeros, each followed
-- by a one.
private def target (B n : ℕ) : List ℕ :=
  0 :: 1 :: (List.replicate (n + n / 3 + 1) 1 ++
    (List.range (n / 3)).flatMap fun _ => List.replicate (12 * B + 11) 0 ++ [1])

-- The instance with this source and target and the budget `2 (n + n / 3) + 1`.
private def gadget (a : ℕ → ℕ) (B n : ℕ) : PancakeFlippingBinaryStringsInstance :=
  (source a B n, target B n, 2 * (n + n / 3) + 1)

private theorem turns_replicate (a k : ℕ) (v : List ℕ) :
    turns (a :: (List.replicate k a ++ v)) = turns (a :: v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, turns, ih]; simp

private theorem turns_runs (size : ℕ → ℕ) (hs : ∀ x, 0 < size x) (M v : List ℕ) :
    turns (1 :: ((M.flatMap fun x => List.replicate (size x) 0 ++ [1]) ++ v)) =
      2 * M.length + turns (1 :: v) := by
  induction M with
  | nil => simp
  | cons x M ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hs x).ne'
    simp only [List.flatMap_cons, hk, List.replicate_succ, List.cons_append, List.append_assoc,
      List.nil_append, turns, turns_replicate, ih, List.length_cons]
    simp
    omega

private theorem turns_spares (M v : List ℕ) :
    turns (1 :: ((M.flatMap fun _ => [0, 1, 0, 1]) ++ v)) = 4 * M.length + turns (1 :: v) := by
  induction M with
  | nil => simp
  | cons x M ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, turns, ih, List.length_cons]
    simp
    omega

private theorem turns_source (a : ℕ → ℕ) (B n : ℕ) :
    turns (source a B n) = 2 * n + 4 * (n / 3) + 2 := by
  rw [source, turns_runs _ fun j => by omega, turns_spares, List.length_range, List.length_range]
  simp [turns]
  omega

private theorem turns_target (B n : ℕ) : turns (target B n) = 2 * (n / 3) + 1 := by
  have h := turns_runs (fun _ => 12 * B + 11) (fun _ => by omega) (List.range (n / 3)) []
  rw [List.append_nil] at h
  rw [target, turns, turns_replicate, h]
  simp [turns]
  omega

private theorem count_source (a : ℕ → ℕ) (B n : ℕ) : (source a B n).count 0 =
    3 * ((List.range n).map a).sum + 3 * (B + 1) * n + 2 * (n / 3) + 1 := by
  have h : ((List.range n).map fun j => 3 * (a j + B + 1)).sum =
      3 * ((List.range n).map a).sum + 3 * (B + 1) * n := by
    simp [Nat.add_assoc, List.sum_map_mul_left, List.sum_map_add]
    ring
  simp [source, List.count_flatMap, Function.comp_def, h]
  omega

private theorem count_target (B n : ℕ) : (target B n).count 0 = (12 * B + 11) * (n / 3) + 1 := by
  simp [target, List.count_flatMap, Function.comp_def, List.count_replicate, Nat.mul_comm]

-- A partition of the positions of the `n` items into `n / 3` triples of value `B`.
private def Triples (a : ℕ → ℕ) (B n : ℕ) (G : List (List ℕ)) : Prop :=
  G.length = n / 3 ∧ G.flatten.Perm (List.range n) ∧ ∀ g ∈ G, g.length = 3 ∧ (g.map a).sum = B

/-! ### Soundness -/

-- The constant blocks of the source: the run of item `j`, or a single symbol `c`.
private inductive Block
  | item (j : ℕ)
  | unit (c : ℕ)

namespace Block

private def word (a : ℕ → ℕ) (B : ℕ) : Block → List ℕ
  | item j => List.replicate (3 * (a j + B + 1)) 0
  | unit c => [c]

private theorem word_const (a : ℕ → ℕ) (B : ℕ) (x : Block) :
    ∃ k c, x.word a B = List.replicate k c := by
  cases x with
  | item j => exact ⟨_, _, rfl⟩
  | unit c => exact ⟨1, c, rfl⟩

private def index : Block → Option ℕ
  | item j => some j
  | unit _ => none

variable {a : ℕ → ℕ} {B : ℕ}

private theorem size_le (D : List Block) :
    3 * ((D.filterMap index).map a).sum + 3 * (B + 1) * (D.filterMap index).length ≤
      (D.flatMap (word a B)).count 0 := by
  induction D with
  | nil => simp
  | cons x D ih =>
    rw [List.flatMap_cons, List.count_append]
    cases x with
    | item j =>
      simp only [index, word, List.filterMap_cons, List.map_cons, List.sum_cons, List.length_cons,
        List.count_replicate_self]
      rw [Nat.mul_succ]
      omega
    | unit c =>
      simp only [index, List.filterMap_cons]
      omega

private theorem index_eq_nil {D : List Block} (h : (D.flatMap (word a B)).count 0 < 3) :
    D.filterMap index = [] := by
  have h₁ := size_le (a := a) (B := B) D
  rcases Nat.eq_zero_or_pos (D.filterMap index).length with h₂ | h₂
  · exact List.eq_nil_of_length_eq_zero h₂
  · have := Nat.mul_le_mul_left (3 * (B + 1)) h₂
    omega

-- If blocks spell a run of ones and then runs of `12 B + 11` zeros, each followed by a one, their
-- items fall into one group per run of zeros, and the runs of each group fit in that run.
private theorem groups (M : List ℕ) (D : List Block) (p : ℕ)
    (h : D.flatMap (word a B) = 1 :: (List.replicate p 1 ++
      M.flatMap fun _ => List.replicate (12 * B + 11) 0 ++ [1])) :
    ∃ G : List (List ℕ), G.length = M.length ∧ G.flatten = D.filterMap index ∧
      ∀ g ∈ G, 3 * (g.map a).sum + 3 * (B + 1) * g.length ≤ 12 * B + 11 := by
  induction M generalizing D p with
  | nil =>
    refine ⟨[], rfl, (index_eq_nil (a := a) (B := B) ?_).symm, by simp⟩
    rw [h]
    simp [List.count_replicate]
  | cons x M ih =>
    have e₁ : D.flatMap (word a B) = List.replicate p 1 ++ 1 :: 0 ::
        (List.replicate (12 * B + 10) 0 ++
          1 :: M.flatMap fun _ => List.replicate (12 * B + 11) 0 ++ [1]) := by
      rw [h, ← List.cons_append, ← List.replicate_succ, List.replicate_succ']
      simp [List.replicate_succ]
    obtain ⟨D₁, D₂, rfl, h₁, h₂⟩ := split_blocks (word_const a B) (by simp) e₁
    have e₂ : D₂.flatMap (word a B) = List.replicate (12 * B + 10) 0 ++
        0 :: 1 :: M.flatMap fun _ => List.replicate (12 * B + 11) 0 ++ [1] := by
      rw [h₂, ← List.cons_append, ← List.replicate_succ, List.replicate_succ']
      simp
    obtain ⟨D₃, D₄, rfl, h₃, h₄⟩ := split_blocks (word_const a B) (by simp) e₂
    obtain ⟨G, hn, hG, hs⟩ := ih D₄ 0 h₄
    have hD₁ : D₁.filterMap index = [] := index_eq_nil (a := a) (B := B) (by
      rw [h₁]
      simp [List.count_replicate])
    refine ⟨D₃.filterMap index :: G, by simp [hn], by simp [hG, hD₁],
      List.forall_mem_cons.mpr ⟨(size_le D₃).trans ?_, hs⟩⟩
    rw [h₃]
    simp

end Block

private theorem eq_of_sum {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) (hs : l.length * c ≤ l.sum) :
    ∀ x ∈ l, x = c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := List.sum_le_length_nsmul l c fun x hx => h x (by simp [hx])
    have h₂ := h a (by simp)
    rw [smul_eq_mul] at h₁
    rw [List.length_cons, List.sum_cons, Nat.succ_mul] at hs
    rw [List.forall_mem_cons]
    exact ⟨by omega, ih (fun x hx => h x (by simp [hx])) (by omega)⟩

private theorem sound {a : ℕ → ℕ} {B n : ℕ} {rs : List ℕ}
    (hp : (source a B n).Perm (target B n)) (hr : rs.length ≤ 2 * (n + n / 3) + 1)
    (he : rs.foldl (fun x r => flip r x) (source a B n) = target B n) :
    n % 3 = 0 ∧ ∃ G, Triples a B n G := by
  let D : List Block := .unit 1 :: (((List.range n).flatMap fun j => [.item j, .unit 1]) ++
    (((List.range (n / 3)).flatMap fun _ => [.unit 0, .unit 1, .unit 0, .unit 1]) ++
      [.unit 0, .unit 1]))
  have hD : D.flatMap (Block.word a B) = source a B n := by
    simp [D, source, Block.word, List.flatMap_assoc]
  have hi : D.filterMap Block.index = List.range n := by
    simp [D, Block.index, List.filterMap_cons, List.filterMap_flatMap]
  rw [← hD] at he
  obtain ⟨D', hD', ht⟩ := tight (Block.word_const a B) rs D he (by
    rw [hD, turns_source, turns_target]
    omega)
  obtain ⟨D₁, D₂, rfl, h₁, h₂⟩ := split_blocks (u := []) (Block.word_const a B) (by simp) ht
  obtain ⟨G, hn, hG, hs⟩ := Block.groups _ D₂ _ h₂
  rw [List.length_range] at hn
  have hGn : G.flatten.Perm (List.range n) := by
    have := hD'.filterMap Block.index
    rwa [hi, List.filterMap_append, Block.index_eq_nil (a := a) (B := B) (by rw [h₁]; simp),
      List.nil_append, ← hG] at this
  -- Every group has at most three items, so exactly three.
  have hlen := hGn.length_eq
  rw [List.length_flatten, List.length_range] at hlen
  have h3 : ∀ g ∈ G, g.length = 3 := List.forall_mem_map.mp (eq_of_sum (l := G.map List.length)
    (List.forall_mem_map.mpr fun g hg => by
      by_contra! h
      have := hs g hg
      have := Nat.mul_le_mul_left (3 * (B + 1)) h
      omega) (by rw [hlen, List.length_map]; omega))
  have h3n : n = 3 * (n / 3) := by
    rw [← hlen, List.map_congr_left h3, List.map_const', List.sum_replicate, hn, smul_eq_mul]
    omega
  -- Every group has value at most `B`, so exactly `B`.
  have hsum := (hGn.map a).sum_eq
  rw [List.map_flatten, List.sum_flatten, List.map_map] at hsum
  have hcount := hp.count_eq 0
  rw [count_source, count_target, ← hsum] at hcount
  have hB : ∀ g ∈ G, (g.map a).sum = B := List.forall_mem_map.mp (eq_of_sum
    (l := G.map (List.sum ∘ List.map a)) (List.forall_mem_map.mpr fun g hg => by
      have := hs g hg
      rw [h3 g hg] at this
      simp only [Function.comp_apply]
      omega) (by
        rw [List.length_map, hn]
        generalize n / 3 = m at *
        rw [h3n] at hcount
        nlinarith))
  exact ⟨by omega, G, hn, hGn, fun g hg => ⟨h3 g hg, hB g hg⟩⟩

/-! ### Completeness -/

private theorem flatMap_pair_perm {γ δ : Type} (f : γ → δ) (c : δ) (M : List γ) :
    (M.flatMap fun x => [f x, c]).Perm (M.map f ++ List.replicate M.length c) := by
  have h := (List.flatMap_append_perm M (fun x => [f x]) fun _ => [c]).symm
  rwa [← List.map_eq_flatMap, ← List.map_eq_flatMap, List.map_const'] at h

private theorem spares_eq (k : ℕ) (M : List (List ℕ)) :
    (M.flatMap fun _ => 0 :: 1 :: List.replicate k 0) ++ [0, 1] =
      0 :: 1 :: M.flatMap fun _ => List.replicate (k + 1) 0 ++ [1] := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, List.flatMap_cons, List.replicate_succ']
    simp

private theorem complete {a : ℕ → ℕ} {B n : ℕ} {G : List (List ℕ)} (h : Triples a B n G) :
    Flips (2 * (n + n / 3) + 1) (source a B n) (target B n) := by
  obtain ⟨hn, hp, hG⟩ := h
  generalize hm : n / 3 = m at *
  let z : ℕ → List ℕ := fun j => List.replicate (3 * (a j + B + 1)) 0
  -- The blocks of the source, and the blocks to move, in the order of the target.
  let L : List (List ℕ) := [1] :: (((List.range n).flatMap fun j => [z j, [1]]) ++
    (List.range m).flatMap fun _ => [[0, 1, 0], [1]])
  let W : List (List ℕ) := G.flatMap fun g => [0, 1, 0] :: g.map z
  have hsrc : source a B n = L.flatten ++ [0, 1] := by
    simp [source, hm, L, z, ← List.flatMap_id, List.flatMap_assoc]
  have hWp : W.Perm (List.replicate m [0, 1, 0] ++ (List.range n).map z) := by
    refine (List.flatMap_append_perm G (fun _ => [[0, 1, 0]]) fun g => g.map z).symm.trans ?_
    rw [← List.map_eq_flatMap, List.map_const', hn, List.flatMap_def, ← List.map_flatten]
    exact (hp.map z).append_left _
  have hWl : W.length = n + m := by
    simpa [Nat.add_comm] using hWp.length_eq
  have hLp : (W ++ List.replicate (n + m + 1) [1]).Perm L := by
    have h₁ := flatMap_pair_perm z [1] (List.range n)
    have h₂ := flatMap_pair_perm (fun _ => [0, 1, 0]) [1] (List.range m)
    rw [List.length_range] at h₁
    rw [List.map_const', List.length_range] at h₂
    rw [List.perm_iff_count] at hWp h₁ h₂ ⊢
    intro w
    have := hWp w
    have := h₁ w
    have := h₂ w
    simp only [L, List.count_append, List.count_cons, List.count_replicate] at *
    split_ifs at * <;> omega
  have hW : ∀ w ∈ W, w ≠ [] := by
    simp only [W, List.mem_flatMap, List.mem_cons, List.mem_map]
    rintro w ⟨g, -, rfl | ⟨j, -, rfl⟩⟩ <;> simp [z]
  have hL : ∀ w ∈ L, w.reverse = w := by
    simp only [L, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | ⟨j, -, rfl | rfl⟩ | ⟨j, -, rfl | rfl⟩) <;> simp [z]
  obtain ⟨L', hL', hf⟩ := arrange W _ hW L hL hLp [0, 1]
  obtain rfl := List.perm_replicate.mp hL'
  have hWf : W.flatten = G.flatMap fun _ => 0 :: 1 :: List.replicate (12 * B + 10) 0 := by
    simp only [W, ← List.flatMap_id, List.flatMap_assoc]
    refine List.flatMap_congr fun g hg => ?_
    obtain ⟨h₁, h₂⟩ := hG g hg
    obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.mp h₁
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      id_eq, z, List.replicate_append_replicate, List.cons_append, List.nil_append,
      ← List.replicate_succ]
    congr 3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h₂
    omega
  have hbins : (G.flatMap fun _ => List.replicate (12 * B + 10 + 1) 0 ++ [1]) =
      (List.range m).flatMap fun _ => List.replicate (12 * B + 11) 0 ++ [1] := by
    simp [List.flatMap_def, List.map_const', hn]
  rw [hWl, hWf, spares_eq, hbins, List.flatten_replicate_singleton, ← hsrc] at hf
  -- One more flip moves the first run of ones behind the first zero.
  have hlast := flips_one (u := List.replicate (n + m + 1) 1 ++ [0]) (by simp)
    (1 :: (List.range m).flatMap fun _ => List.replicate (12 * B + 11) 0 ++ [1])
  refine hf.trans ?_
  convert hlast using 1
  · simp
  · rw [target, hm, ← List.cons_append, ← List.replicate_succ, List.replicate_succ']
    simp

/-! ### 3-PARTITION -/

open ThreePartition (ThreePartitionInstance ThreePartitionFeasible threePartitionDec)

private theorem feasible_iff_triples (l : List ℕ) (B : ℕ) :
    ThreePartitionFeasible (l, B) ↔ ∃ G, Triples (l.getD · 0) B l.length G := by
  have hsum (c : ℕ → ℕ) (t : ℕ) :
      (Finset.range l.length).sum (fun j => if c j = t then l.getD j 0 else 0) =
        (((List.range l.length).filter (c · == t)).map (l.getD · 0)).sum := by
    rw [← Finset.sum_filter]
    rfl
  constructor
  · rintro ⟨as, -, hlt, h3⟩
    refine ⟨(List.range (l.length / 3)).map fun t =>
      (List.range l.length).filter (as.getD · 0 == t), by simp, ?_, ?_⟩
    · rw [← List.flatMap_def]
      refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.mpr
        ⟨fun t _ => List.nodup_range.filter _, ?_⟩) List.nodup_range).mpr fun j => ?_
      · refine List.nodup_range.imp fun {t t'} h j hj hj' => h ?_
        simp only [List.mem_filter, beq_iff_eq] at hj hj'
        exact hj.2.symm.trans hj'.2
      · simpa using hlt j
    · refine List.forall_mem_map.mpr fun t ht => ?_
      rw [← hsum]
      exact h3 t (List.mem_range.mp ht)
  · rintro ⟨G, hn, hp, hG⟩
    obtain ⟨hnd, hdis⟩ := List.nodup_flatten.mp (hp.nodup_iff.mpr List.nodup_range)
    let c : ℕ → ℕ := fun j => G.findIdx fun g => decide (j ∈ g)
    have hc (t : ℕ) (ht : t < G.length) (j : ℕ) : j ∈ G[t] ↔ j < l.length ∧ c j = t := by
      rw [List.findIdx_eq ht]
      refine ⟨fun hj => ⟨?_, by simpa, fun i hi => ?_⟩, fun h => by simpa using h.2.1⟩
      · exact List.mem_range.mp (hp.subset (List.mem_flatten_of_mem (List.getElem_mem ht) hj))
      · simpa using fun hj' => List.pairwise_iff_getElem.mp hdis i t _ _ hi hj' hj
    have hget (j : ℕ) (hj : j < l.length) : ((List.range l.length).map c).getD j 0 = c j := by
      rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
    refine ⟨(List.range l.length).map c, by simp, fun j hj => ?_, fun t ht => ?_⟩
    · rw [hget j hj]
      obtain ⟨g, hg, hj⟩ := List.mem_flatten.mp (hp.symm.subset (List.mem_range.mpr hj))
      exact hn ▸ List.findIdx_lt_length_of_exists ⟨g, hg, by simpa⟩
    · have ht' : t < G.length := hn ▸ ht
      have hperm : ((List.range l.length).filter
          (((List.range l.length).map c).getD · 0 == t)).Perm G[t] :=
        (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          (hnd _ (List.getElem_mem ht'))).mpr fun j => by
            rw [hc t ht', List.mem_filter, List.mem_range, beq_iff_eq]
            exact and_congr_right fun hj => by rw [hget j hj]
      rw [hsum, (hperm.map _).sum_eq, hperm.length_eq]
      exact hG _ (List.getElem_mem ht')

private theorem gadget_iff (l : List ℕ) (B : ℕ) :
    ThreePartition.WellFormed (l, B) ∧ ThreePartitionFeasible (l, B) ↔
      WellFormed (gadget (l.getD · 0) B l.length) ∧
        PancakeFlippingBinaryStringsFeasible (gadget (l.getD · 0) B l.length) := by
  rw [feasible_iff_triples]
  constructor
  · rintro ⟨-, G, hG⟩
    have h := complete hG
    refine ⟨⟨fun a ha => ?_, by simp [gadget, source], by simp [gadget, source], h.perm.symm,
      Nat.succ_pos _⟩, ?_⟩
    · simp only [gadget, source, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_replicate, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | ⟨-, -, ⟨-, rfl⟩ | rfl⟩ | ⟨-, -, rfl | rfl | rfl | rfl⟩ | rfl | rfl <;>
        simp
    · obtain ⟨rs, hl, hr, he⟩ := h
      exact ⟨rs, hl.le, hr, he⟩
  · rintro ⟨⟨-, -, -, hp, -⟩, rs, hl, -, he⟩
    exact sound hp hl he

/-! ### Polynomial time -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyEncode)

-- A unary bound on the numbers, and a 3-PARTITION instance.
private abbrev Bounded := List Bool × ThreePartitionInstance

-- The gadget, with the numbers of the instance cut at the bound.
private def build (c : Bounded) : PancakeFlippingBinaryStringsInstance :=
  gadget (fun j => min (c.2.1.getD j 0) c.1.length) (min c.2.2 c.1.length) c.2.1.length

private theorem build_eq {u : List Bool} {l : List ℕ} {B : ℕ} (hl : ∀ a ∈ l, a ≤ u.length)
    (hB : B ≤ u.length) : build (u, l, B) = gadget (l.getD · 0) B l.length := by
  have : ∀ j, min (l.getD j 0) u.length = l.getD j 0 := fun j => min_eq_left (by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge j l.length with h | h
    · simpa [h] using hl _ (List.getElem_mem h)
    · simp [h])
  simp only [build, this, min_eq_left hB]

private theorem polyRaw_build : PolyRaw build := by
  have hU : PolyRaw fun c : Bounded => c.1.length := PolyRaw.fst.comp PolyRaw.length
  have hmin {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => min (f a) (g a) :=
    (hf.natSub (hf.natSub hg)).congr fun _ => Nat.sub_sub_eq_min _ _
  -- Runs of a length linear in the size of the input.
  have hrun {α : Type} [BitstringEncoding α] {k : α → ℕ} (hk : PolyRaw k) (c : ℕ)
      (h : ∀ a, k a ≤ 24 * (bitEncode a).length + 24) :
      PolyRaw fun a => List.replicate (k a) c :=
    (PolyRaw.listMap (f := fun _ _ => c) (PolyRaw.range hk
      (Polynomial.C 24 * Polynomial.X + Polynomial.C 24) fun a => by simpa using h a)
      (PolyRaw.const c)).congr fun a => by simp
  have hle (c : Bounded) : c.1.length ≤ (bitEncode c).length ∧
      c.2.1.length ≤ (bitEncode c).length := by
    have h₁ := PolyRaw.length_le_encode_list c.1
    have h₂ := PolyRaw.length_le_encode_list c.2.1
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hB : PolyRaw fun c : Bounded => min c.2.2 c.1.length := hmin PolyRaw.snd_snd hU
  have hn : PolyRaw fun c : Bounded => c.2.1.length := PolyRaw.snd_fst.comp PolyRaw.length
  have hm : PolyRaw fun c : Bounded => c.2.1.length / 3 := hn.natDiv (.const 3)
  have hrange : PolyRaw fun c : Bounded => List.range (c.2.1.length / 3) :=
    PolyRaw.range hm Polynomial.X fun c => by
      have := hle c
      simp only [Polynomial.eval_X]
      omega
  have hle' (p : Bounded × ℕ) : p.1.1.length ≤ (bitEncode p).length := by
    have := hle p.1
    rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
    omega
  have hU' : PolyRaw fun p : Bounded × ℕ => p.1.1.length := PolyRaw.fst.comp hU
  have hB' : PolyRaw fun p : Bounded × ℕ => min p.1.2.2 p.1.1.length := PolyRaw.fst.comp hB
  have ha : PolyRaw fun p : Bounded × ℕ => p.1.2.1.getD p.2 0 :=
    ((PolyRaw.fst.comp PolyRaw.snd_fst).pair PolyRaw.snd).comp (PolyRaw.getD 0)
  have hitem : PolyRaw fun p : Bounded × ℕ => List.replicate
      (3 * (min (p.1.2.1.getD p.2 0) p.1.1.length + min p.1.2.2 p.1.1.length + 1)) 0 ++ [1] :=
    (hrun ((PolyRaw.const 3).natMul (((hmin ha hU').natAdd hB').natAdd (.const 1))) 0
      fun p => by have := hle' p; omega).append (.const [1])
  have hbin : PolyRaw fun p : Bounded × ℕ => List.replicate
      (12 * min p.1.2.2 p.1.1.length + 11) 0 ++ [1] :=
    (hrun (((PolyRaw.const 12).natMul hB').natAdd (.const 11)) 0
      fun p => by have := hle' p; omega).append (.const [1])
  have hsource := PolyRaw.cons (PolyRaw.const 1) ((PolyRaw.listFlatMap (f := fun c j =>
    List.replicate (3 * (min (c.2.1.getD j 0) c.1.length + min c.2.2 c.1.length + 1)) 0 ++ [1])
      (PolyRaw.snd_fst.comp PolyRaw.rangeLength) hitem).append ((PolyRaw.listFlatMap
        (f := fun _ _ => [0, 1, 0, 1]) hrange (.const _)).append (.const [0, 1])))
  have htarget := PolyRaw.cons (PolyRaw.const 0) (PolyRaw.cons (PolyRaw.const 1)
    ((hrun ((hn.natAdd hm).natAdd (.const 1)) 1 fun c => by have := hle c; omega).append
      (PolyRaw.listFlatMap (f := fun c _ =>
        List.replicate (12 * min c.2.2 c.1.length + 11) 0 ++ [1]) hrange hbin)))
  exact hsource.pair (htarget.pair (((PolyRaw.const 2).natMul (hn.natAdd hm)).natAdd (.const 1)))

/-! ### The reduction -/

/-- **SAT reduces to PREFIX REVERSAL DISTANCE FOR BINARY STRINGS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hurkens, van Iersel, Keijsper, Kelk, Stougie and Tromp
(2007), Theorem 9. -/
public theorem satDec_polyManyOneRed_pancakeFlippingBinaryStrings :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pancakeFlippingBinaryStringsDec := by
  obtain ⟨f, hf, hsat, p, hp⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  let U : List Bool → List Bool := fun x => List.replicate (p.eval x.length) true
  have hbuild := PolyRaw.decodeElim (α := Bounded)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    polyRaw_build ([], [], 0)
  refine ⟨fun x => bitEncode ((bitDecode (α := Bounded) (delimit (bitEncode (U x)) ++ f x)).elim
    ([], [], 0) build),
    ((polyPack ((polyReplicate p).comp polyEncode) hf).comp hbuild).comp polyEncode, fun x => ?_⟩
  have hdec : bitDecode (α := Bounded) (delimit (bitEncode (U x)) ++ f x) =
      (bitDecode (α := ThreePartitionInstance) (f x)).map fun i => (U x, i) := by
    cases h : bitDecode (α := Bounded) (delimit (bitEncode (U x)) ++ f x) with
    | none =>
      have h' := decode_pair_isSome (α := List Bool) (β := ThreePartitionInstance)
        (delimit (bitEncode (U x)) ++ f x)
      rw [h] at h'
      cases hx : bitDecode (α := ThreePartitionInstance) (f x) <;> simp_all
    | some i =>
      obtain ⟨h₁, h₂⟩ := decode_pair_fields h
      simp_all
  rw [hsat, Bool.eq_iff_iff]
  simp only [pancakeFlippingBinaryStringsDec, bitDecode_bitEncode, decide_eq_true_eq, hdec,
    threePartitionDec]
  cases hx : bitDecode (α := ThreePartitionInstance) (f x) with
  | none => simp [WellFormed]
  | some i =>
    obtain ⟨hl, hB⟩ := hp x i hx
    simp only [Option.map_some, Option.elim_some, decide_eq_true_eq]
    rw [build_eq (by simpa [U] using hl) (by simpa [U] using hB)]
    exact gadget_iff i.1 i.2

end MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings
