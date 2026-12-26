/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.IntervalCases

/-!
# Morphic coding of the level-three Wythoff mex pairs

The theorem `wythoffTerminal_three_morphic` constructs the limit of the 22-letter
substitution `f₃` and identifies its coded letters at both mex coordinates of `K^3`.

The coded limit `x` (with `a` written as true) satisfies `x = aaaa · τ(x)`, where `τ` sends
`a` to `ba` and `b` to `a`. This is checked on a 25-letter refinement of `f₃` whose letters
also record the pending part of `aaaa · τ(x)` at each block boundary. Conversely, in any
binary word with `x = aaaa · τ(x)`, the `(n + 1)`-st letter `b` sits `n + 4` places after the
`(n + 1)`-st letter `a`, so the positions of the letters `a` and `b`, shifted by `4`, are the mex
sequences `a_n` and `b_n = a_n + n + 4`.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or
  Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
  Proposition 24.
-/

namespace MetaMathlibExt
namespace wythoffTerminal_three_morphic

private def subst : Fin 22 → List (Fin 22) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9], [10],
  [11, 12], [13, 12], [14], [15, 16], [14, 17], [18], [14, 17], [19, 12], [18, 20], [21],
  [18], [13, 12], [19, 12], [14], [15, 16]]

private def code : Fin 22 → Bool := fun c =>
  decide (c ∉ ({4, 6, 8, 10, 13, 15, 17, 19, 20} : Finset (Fin 22)))

private def word (k : ℕ) : List (Fin 22) := morphIterate subst k [0]

-- Since `[0]` is a prefix of `f₃(0) = 01`, the iterates `f₃^k(0)` form a prefix chain.
private theorem word_mono {k l : ℕ} (h : k ≤ l) : word k <+: word l := by
  induction l, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ l _ ih =>
    refine ih.trans ?_
    have h01 : [(0 : Fin 22)] <+: subst 0 := ⟨[1], rfl⟩
    simpa only [word, morphIterate_succ_right, morphExtend_singleton] using
      morphIterate_prefix h01 subst l

private theorem word_head (k : ℕ) : ∃ v, word k = 0 :: v := by
  obtain ⟨v, hv⟩ := word_mono (Nat.zero_le k)
  exact ⟨v, hv.symm⟩

private theorem length_image (v : List (Fin 22)) : v.length ≤ (morphExtend subst v).length := by
  induction v with
  | nil => exact le_rfl
  | cons c v ih =>
    have hc : ∀ c : Fin 22, 1 ≤ (subst c).length := by decide
    change (c :: v).length ≤ (subst c ++ morphExtend subst v).length
    rw [List.length_append, List.length_cons]
    have := hc c
    omega

private theorem word_length (k : ℕ) : k + 1 ≤ (word k).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨v, hv⟩ := word_head k
    change k + 1 + 1 ≤ (morphExtend subst (word k)).length
    rw [hv]
    change k + 1 + 1 ≤ ([0, 1] ++ morphExtend subst v).length
    rw [hv, List.length_cons] at ih
    rw [List.length_append]
    have := length_image v
    simp only [List.length_cons, List.length_nil]
    omega

private theorem omegaLimit : ∃ w : ℕ → Fin 22, IsOmegaLimit subst 0 w := by
  refine ⟨fun i => (word i)[i]'(word_length i), ⟨fun M => ⟨M, (Nat.le_succ M).trans
    (word_length M)⟩, ?_⟩⟩
  intro k i hi
  obtain h | h := le_total k i
  · exact (word_mono h).getElem hi
  · exact ((word_mono h).getElem (word_length i)).symm

/-! The coding `τ`, sending `a` (true) to `ba` and `b` (false) to `a`. -/

private def tau : Bool → List Bool
  | true => [false, true]
  | false => [true]

/-! A refinement of `f₃` on 25 letters: `proj` forgets the refinement, `before` is the pending
part of `aaaa · τ(x)` at the start of the block of a letter, and `succs` lists the letters that
follow a letter in the refined limit. -/

private def rsubst : Fin 25 → List (Fin 25) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9], [10],
  [11, 12], [13, 14], [15], [16, 17], [15, 18], [19], [15, 18], [19], [20, 21], [22, 23], [24],
  [22], [13, 14], [20, 21], [22], [13, 14], [15], [16, 17]]

private def proj : Fin 25 → Fin 22 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14, 15, 16, 17, 18, 19, 12, 18, 20, 21]

private def before : Fin 25 → List Bool := ![[true, true, true, true], [true, true, false, true],
  [true, false, true, false, true], [true, false, true, false, true],
  [true, false, true, false, true], [false, true, false, true, true],
  [false, true, true, false, true], [true, true, false, true, true],
  [false, true, true, false, true], [true, false, true, true], [false, true, true, false, true],
  [true, false, true, true], [true, true, false, true], [true, false, true, false, true],
  [true, false, true, true], [false, true, true, false, true], [true, false, true, false, true],
  [true, false, true, true], [true, false, true, false, true], [false, true, false, true, true],
  [false, true, true, false, true], [true, false, true, true], [false, true, true, false, true],
  [true, false, true, false, true], [false, true, false, true, true]]

private def after : Fin 25 → List Bool := ![[true, true, false, true],
  [true, false, true, false, true], [true, false, true, false, true],
  [true, false, true, false, true], [false, true, false, true, true],
  [false, true, true, false, true], [true, true, false, true, true],
  [false, true, true, false, true], [true, false, true, true], [false, true, true, false, true],
  [true, false, true, true], [true, true, false, true], [true, false, true, false, true],
  [true, false, true, true], [false, true, true, false, true], [true, false, true, false, true],
  [true, false, true, true], [false, true, true, false, true], [false, true, false, true, true],
  [false, true, true, false, true], [true, false, true, true], [false, true, true, false, true],
  [true, false, true, false, true], [false, true, false, true, true],
  [false, true, true, false, true]]

private def succs : Fin 25 → List (Fin 25) := ![[1], [2], [3], [4], [5], [6], [7], [8], [9],
  [10], [11], [12], [13], [14], [15, 20], [16, 18], [17], [15, 20], [19], [15, 20], [21], [22],
  [13, 23], [24], [20]]

private abbrev Adj (a b : Fin 25) : Prop := b ∈ succs a

private def rcode (c : Fin 25) : Bool := code (proj c)

private def rword (k : ℕ) : List (Fin 25) := morphIterate rsubst k [0]

private theorem proj_subst : ∀ c : Fin 25, (rsubst c).map proj = subst (proj c) := by decide

private theorem proj_image (v : List (Fin 25)) :
    (morphExtend rsubst v).map proj = morphExtend subst (v.map proj) := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    change (rsubst c ++ morphExtend rsubst v).map proj = subst (proj c) ++ _
    rw [List.map_append, proj_subst, ih]
    rfl

private theorem proj_word (k : ℕ) : (rword k).map proj = word k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (morphExtend rsubst (rword k)).map proj = morphExtend subst (word k)
    rw [proj_image, ih]

private theorem boundary : ∀ c : Fin 25,
    before c ++ tau (rcode c) = (rsubst c).map rcode ++ after c := by decide

private theorem adj_joins : ∀ a b : Fin 25, Adj a b → after a = before b := by decide

private theorem chain_subst (c : Fin 25) : (rsubst c).IsChain Adj := by
  fin_cases c <;> decide

private theorem adj_subst : ∀ a b : Fin 25, Adj a b →
    ∀ x : Fin 25, x ∈ (rsubst a).getLast? → ∀ y : Fin 25, y ∈ (rsubst b).head? → Adj x y := by
  decide

private theorem head_image (c : Fin 25) (v : List (Fin 25)) :
    (morphExtend rsubst (c :: v)).head? = (rsubst c).head? := by
  change (rsubst c ++ morphExtend rsubst v).head? = _
  rw [List.head?_append]
  fin_cases c <;> rfl

private theorem chain_image : ∀ {v : List (Fin 25)}, v.IsChain Adj →
    (morphExtend rsubst v).IsChain Adj
  | [], _ => List.isChain_nil
  | [a], _ => by simpa [morphExtend] using chain_subst a
  | a :: b :: v, h => by
    obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp h
    change (rsubst a ++ morphExtend rsubst (b :: v)).IsChain Adj
    apply (chain_subst a).append (chain_image hb)
    rw [head_image]
    exact adj_subst a b hab

private theorem rword_chain (k : ℕ) : (rword k).IsChain Adj := by
  induction k with
  | zero => exact List.IsChain.singleton _
  | succ k ih => exact chain_image ih

private theorem code_image (a : Fin 25) (v : List (Fin 25)) (h : (a :: v).IsChain Adj) :
    ∃ tail, (morphExtend rsubst (a :: v)).map rcode ++ tail =
      before a ++ ((a :: v).map rcode).flatMap tau := by
  induction v generalizing a with
  | nil => exact ⟨after a, by simpa only [morphExtend, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil] using (boundary a).symm⟩
  | cons b v ih =>
    obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp h
    obtain ⟨tail, ht⟩ := ih b hb
    refine ⟨tail, ?_⟩
    change ((rsubst a ++ morphExtend rsubst (b :: v)).map rcode) ++ tail =
      before a ++ (tau (rcode a) ++ ((b :: v).map rcode).flatMap tau)
    rw [List.map_append, List.append_assoc, ht, ← List.append_assoc, ← adj_joins a b hab,
      ← List.append_assoc, ← boundary, List.append_assoc]

private theorem rcode_word (k : ℕ) : (rword k).map rcode = (word k).map code := by
  rw [← proj_word, List.map_map]
  rfl

private theorem code_prefix (k : ℕ) :
    (word (k + 1)).map code <+: [true, true, true, true] ++ ((word k).map code).flatMap tau := by
  obtain ⟨v, hv⟩ := word_head k
  obtain ⟨c, u, hcu⟩ : ∃ c u, rword k = c :: u := by
    have h := proj_word k
    rw [hv] at h
    cases hr : rword k with
    | nil => rw [hr] at h; simp at h
    | cons c u => exact ⟨c, u, rfl⟩
  have hc : c = 0 := by
    have h := proj_word k
    rw [hv, hcu, List.map_cons, List.cons.injEq] at h
    have key : ∀ d : Fin 25, proj d = 0 → d = 0 := by decide
    exact key c h.1
  subst hc
  obtain ⟨tail, ht⟩ := code_image 0 u (hcu ▸ rword_chain k)
  rw [← hcu] at ht
  change (rword (k + 1)).map rcode ++ tail = _ at ht
  rw [rcode_word, rcode_word] at ht
  exact ⟨tail, ht⟩

/-! Blocks of `aaaa · τ(x)`: the block of the letter at index `k` starts at `blockStart x k`. -/

private def blockStart (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 4
  | k + 1 => blockStart x k + (tau (x k)).length

private theorem blockStart_eq_length {x : ℕ → Bool} {u : List Bool}
    (hu : ∀ j (hj : j < u.length), u[j] = x j) {k : ℕ} (hk : k ≤ u.length) :
    blockStart x k = 4 + ((u.take k).flatMap tau).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < u.length := hk
    rw [blockStart, ih hk'.le, List.take_succ_eq_append_getElem hk', List.flatMap_append,
      List.length_append, hu k hk']
    simp [Nat.add_assoc]

private theorem flatMap_tau_getElem? (p s : List Bool) (b : Bool) {r : ℕ}
    (hr : r < (tau b).length) :
    ((p ++ b :: s).flatMap tau)[(p.flatMap tau).length + r]? = some (tau b)[r] := by
  rw [List.flatMap_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [List.flatMap_cons]
  rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]

private structure SelfSimilar (x : ℕ → Bool) : Prop where
  init : ∀ i < 4, x i = true
  block : ∀ k r (hr : r < (tau (x k)).length), x (blockStart x k + r) = (tau (x k))[r]

private theorem blockStart_le (x : ℕ → Bool) (k : ℕ) : blockStart x k ≤ 2 * k + 4 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have : (tau (x k)).length ≤ 2 := by cases x k <;> decide
    rw [blockStart]
    omega

private theorem selfSimilar_of_prefix {x : ℕ → Bool}
    (agree : ∀ K j (hj : j < (word K).length), x j = code (word K)[j])
    (hlim : ∀ K i, i < (word (K + 1)).length →
      some (x i) = ([true, true, true, true] ++ ((word K).map code).flatMap tau)[i]?) :
    SelfSimilar x := by
  constructor
  · intro i hi
    have h := hlim 4 i (by have := word_length (4 + 1); omega)
    rw [List.getElem?_append_left (by simpa using hi)] at h
    interval_cases i <;> simpa using h
  · intro k r hr
    have hr2 : r ≤ 1 := by
      have : (tau (x k)).length ≤ 2 := by cases x k <;> decide
      omega
    let K := 2 * k + 6
    let u := (word K).map code
    have hlen := word_length K
    have hu : ∀ j (hj : j < u.length), u[j] = x j := fun j hj => by
      simp only [u, List.getElem_map]
      exact (agree K j (by simpa [u] using hj)).symm
    have hk : k < u.length := by simp only [u, List.length_map]; omega
    have hb := blockStart_eq_length hu hk.le
    have hi : blockStart x k + r < (word (K + 1)).length := by
      have := blockStart_le x k
      have := word_length (K + 1)
      omega
    have h := hlim K _ hi
    have hs : u.take k ++ u[k] :: u.drop (k + 1) = u := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    have h2 := flatMap_tau_getElem? (u.take k) (u.drop (k + 1)) u[k] (r := r)
      (by rwa [hu k hk])
    rw [hs] at h2
    rw [hb, Nat.add_assoc, List.getElem?_append_right (by simp)] at h
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left] at h
    rw [h2, Option.some.injEq] at h
    rw [hb, Nat.add_assoc, h]
    simp only [hu k hk]

private theorem selfSimilar_of_limit {w : ℕ → Fin 22} (hw : IsOmegaLimit subst 0 w) :
    SelfSimilar fun i => code (w i) := by
  refine selfSimilar_of_prefix (fun K j hj => congrArg code (hw.2 K j hj).symm) ?_
  intro K i hi
  obtain ⟨t, ht⟩ := code_prefix K
  rw [← ht, List.getElem?_append_left (by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  exact congrArg (fun c => some (code c)) (hw.2 (K + 1) i hi).symm

/-! In a word with `x = aaaa · τ(x)`, the `(n + 1)`-st letter `b` lies `n + 4` places after the
`(n + 1)`-st letter `a`, which identifies the positions of both letters with the mex pairs. -/

private theorem tau_zero (b : Bool) (h : 0 < (tau b).length) : (tau b)[0] = !b := by
  cases b <;> rfl

private theorem blockStart_succ (x : ℕ → Bool) (k : ℕ) :
    blockStart x (k + 1) = blockStart x k + if x k then 2 else 1 := by
  cases h : x k <;> simp [blockStart, h, tau]

private theorem blockStart_eq (x : ℕ → Bool) (k : ℕ) :
    blockStart x k = k + 4 + Nat.count (fun j => x j = true) k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    rw [blockStart_succ, ih, Nat.count_succ]
    cases h : x k <;> simp <;> omega

private theorem block_cover (x : ℕ → Bool) {m : ℕ} (hm : 4 ≤ m) :
    ∃ k, blockStart x k ≤ m ∧ m < blockStart x (k + 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨0, le_rfl, by rw [blockStart_succ]; split <;> simp [blockStart]⟩
  | succ m hm ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt | heq
    · exact ⟨k, by omega, hlt⟩
    · refine ⟨k + 1, heq.ge, ?_⟩
      have h := blockStart_succ x (k + 1)
      split at h <;> omega

namespace SelfSimilar

private theorem start {x : ℕ → Bool} (hx : SelfSimilar x) (k : ℕ) :
    x (blockStart x k) = !x k := by
  have h := hx.block k 0 (by cases x k <;> decide)
  rwa [Nat.add_zero, tau_zero] at h

private theorem next {x : ℕ → Bool} (hx : SelfSimilar x) {k : ℕ} (hk : x k = true) :
    x (blockStart x k + 1) = true := by
  have h := hx.block k 1 (by rw [hk]; decide)
  rw [h]
  simp [hk, tau]

private theorem b_position {x : ℕ → Bool} (hx : SelfSimilar x) {m : ℕ}
    (hm : 4 ≤ m) (hmf : x m = false) :
    ∃ k, x k = true ∧ m = blockStart x k := by
  obtain ⟨k, hlo, hhi⟩ := block_cover x hm
  rw [blockStart_succ] at hhi
  by_cases he : m = blockStart x k
  · refine ⟨k, ?_, he⟩
    have h := hx.start k
    rw [← he, hmf] at h
    cases hk : x k
    · rw [hk] at h
      exact absurd h (by decide)
    · rfl
  · cases hk : x k
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hhi
      omega
    · have hm1 : m = blockStart x k + 1 := by
        simp only [hk, ↓reduceIte] at hhi
        omega
      have h := hx.next hk
      rw [← hm1, hmf] at h
      contradiction

private theorem infinite {x : ℕ → Bool} (hx : SelfSimilar x) :
    (Set.ofPred fun j => x j = true).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  have hb := blockStart_eq x a
  cases ha : x a
  · refine ⟨blockStart x a, ?_, by omega⟩
    change x (blockStart x a) = true
    rw [hx.start, ha]
    rfl
  · exact ⟨blockStart x a + 1, hx.next ha, by omega⟩

private theorem blockStart_nth {x : ℕ → Bool} (hx : SelfSimilar x) (i : ℕ) :
    blockStart x (Nat.nth (fun j => x j = true) i) = Nat.nth (fun j => x j = true) i + i + 4 := by
  rw [blockStart_eq, Nat.count_nth_of_infinite hx.infinite]
  omega

private theorem mex_eq {x : ℕ → Bool} (hx : SelfSimilar x) (n : ℕ) :
    wythoffMexA 3 n = Nat.nth (fun j => x j = true) n + 4 := by
  have hinf := hx.infinite
  have hmono := Nat.nth_strictMono hinf
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [wythoffMexA]
    let s : Set ℕ := {m | 3 < m ∧ ∀ i : Fin n,
      m ≠ wythoffMexA 3 i ∧ m ≠ wythoffMexA 3 i + i + 3 + 1}
    change sInf s = _
    have hmem : Nat.nth (fun j => x j = true) n + 4 ∈ s := by
      refine ⟨by omega, fun i => ?_⟩
      rw [ih i i.isLt]
      refine ⟨ne_of_gt (by have := hmono i.isLt; omega), fun heq => ?_⟩
      have h1 : x (Nat.nth (fun j => x j = true) n) = true := Nat.nth_mem_of_infinite hinf n
      have h2 := hx.start (Nat.nth (fun j => x j = true) i)
      have h3 : x (Nat.nth (fun j => x j = true) i) = true := Nat.nth_mem_of_infinite hinf i
      rw [hx.blockStart_nth, h3] at h2
      have h4 : Nat.nth (fun j => x j = true) n = Nat.nth (fun j => x j = true) i + i + 4 := by
        omega
      rw [h4, h2] at h1
      contradiction
    have hmin : ∀ m ∈ s, Nat.nth (fun j => x j = true) n + 4 ≤ m := by
      rintro m ⟨hm3, hm⟩
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 4 := ⟨m - 4, by omega⟩
      cases hq : x q
      · have hq4 : 4 ≤ q := by
          by_contra hlt
          have h := hx.init q (by omega)
          rw [hq] at h
          contradiction
        obtain ⟨k, hk, rfl⟩ := hx.b_position hq4 hq
        have hkn : Nat.nth (fun j => x j = true) (Nat.count (fun j => x j = true) k) = k :=
          Nat.nth_count hk
        have hbk := blockStart_eq x k
        by_contra! hlt
        have hi : Nat.count (fun j => x j = true) k < n := hmono.lt_iff_lt.mp (by omega)
        exact (hm ⟨_, hi⟩).2 (by dsimp only; rw [ih _ hi]; omega)
      · have hkn : Nat.nth (fun j => x j = true) (Nat.count (fun j => x j = true) q) = q :=
          Nat.nth_count hq
        by_contra! hlt
        have hi : Nat.count (fun j => x j = true) q < n := hmono.lt_iff_lt.mp (by omega)
        exact (hm ⟨_, hi⟩).1 (by dsimp only; rw [ih _ hi]; omega)
    exact le_antisymm (Nat.sInf_le hmem) (hmin _ (Nat.sInf_mem ⟨_, hmem⟩))

end SelfSimilar

end wythoffTerminal_three_morphic

open wythoffTerminal_three_morphic in
/-- **Morphic coding of the Wythoff mex pairs at level three.** Let $a_n$ be the least integer
$m > 3$ that differs from $a_i$ and $b_i$ for every $i < n$, and let $b_n = a_n + n + 4$, so that
$(a_0, b_0) = (4, 8)$. Let $f_3$ be the morphism on the alphabet $\{0, 1, \dots, 21\}$ given by
$0 \mapsto 0\,1$, $1 \mapsto 2$, $2 \mapsto 3\,4$, $3 \mapsto 5\,6$, $4 \mapsto 7$,
$5 \mapsto 8\,9$, $6 \mapsto 10$, $7 \mapsto 11\,12$, $8 \mapsto 13\,12$, $9 \mapsto 14$,
$10 \mapsto 15\,16$, $11 \mapsto 14\,17$, $12 \mapsto 18$, $13 \mapsto 14\,17$,
$14 \mapsto 19\,12$, $15 \mapsto 18\,20$, $16 \mapsto 21$, $17 \mapsto 18$, $18 \mapsto 13\,12$,
$19 \mapsto 19\,12$, $20 \mapsto 14$, $21 \mapsto 15\,16$ and extended to finite words by
concatenation, and let $g_3$ send the letters $4, 6, 8, 10, 13, 15, 17, 19, 20$ to $b$ and every
other letter to $a$. Then there is an infinite word $w = w(0)\,w(1)\,w(2) \cdots$ over this
alphabet that is the limit of the iterates $f_3^k(0)$ (each $f_3^k(0)$ is a prefix of $w$, and
their lengths are unbounded), and for every such $w$ and every $n \ge 0$,
$g_3(w(a_n - 4)) = a$ and $g_3(w(b_n - 4)) = b$.

By Theorem 17 of the source, the pairs $(a_n, b_n)$ and $(b_n, a_n)$ are the non-terminal
P-positions of $K^3$, Wythoff's game in which no move is allowed from a position $(x, y)$ with
$x + y \le 3$; indexing the letters of $w$ from $4$, the letter at $a_n$ is coded $a$ and the
letter at $b_n$ is coded $b$.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Proposition 24 (`jis-2026-26.1.6-prop-24`). -/
public theorem wythoffTerminal_three_morphic (n : ℕ) :
    let f₃ : Fin 22 → List (Fin 22) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9], [10],
      [11, 12], [13, 12], [14], [15, 16], [14, 17], [18], [14, 17], [19, 12], [18, 20], [21],
      [18], [13, 12], [19, 12], [14], [15, 16]]
    let g₃ : Fin 22 → Bool := fun c =>
      decide (c ∉ ({4, 6, 8, 10, 13, 15, 17, 19, 20} : Finset (Fin 22)))
    (∃ w : ℕ → Fin 22, IsOmegaLimit f₃ 0 w) ∧
      ∀ w : ℕ → Fin 22, IsOmegaLimit f₃ 0 w →
        g₃ (w (wythoffMexA 3 n - 4)) = true ∧ g₃ (w (wythoffMexB 3 n - 4)) = false := by
  change (∃ w : ℕ → Fin 22, IsOmegaLimit subst 0 w) ∧
    ∀ w : ℕ → Fin 22, IsOmegaLimit subst 0 w →
      code (w (wythoffMexA 3 n - 4)) = true ∧ code (w (wythoffMexB 3 n - 4)) = false
  refine ⟨omegaLimit, fun w hw => ?_⟩
  have hx := selfSimilar_of_limit hw
  have ha := hx.mex_eq n
  have hmem := Nat.nth_mem_of_infinite hx.infinite n
  have hb : wythoffMexB 3 n - 4 =
      blockStart (fun i => code (w i)) (Nat.nth (fun j => code (w j) = true) n) := by
    rw [hx.blockStart_nth, wythoffMexB, ha]
    omega
  refine ⟨?_, ?_⟩
  · rw [ha, Nat.add_sub_cancel]
    exact hmem
  · rw [hb]
    have h := hx.start (Nat.nth (fun j => code (w j) = true) n)
    rw [h, hmem]
    rfl

end MetaMathlibExt
