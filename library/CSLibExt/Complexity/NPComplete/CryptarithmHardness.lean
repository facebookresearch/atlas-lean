/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CryptarithmDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Nat.Digits.Lemmas

/-! # CRYPTARITHM is NP-hard -/

namespace MetaMathlibExt.Complexity.NPComplete.Cryptarithm

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Column := ℕ × ℕ × ℕ
-- Low column, then middle column. The high column is always (0, 0, 0).
private abbrev Block := Column × Column
private abbrev Edge := ℕ × ℕ

private def exactAdd (a b c : ℕ) : Block := ((a, b, c), (0, 0, 0))

private def blockWord (proj : Column → ℕ) (p : Block) : List ℕ :=
  [0, proj p.2, proj p.1]

private def word (proj : Column → ℕ) (ps : List Block) : List ℕ :=
  ps.flatMap (blockWord proj)

private def puzzle (b : ℕ) (ps : List Block) : CryptarithmInstance :=
  (b, word Prod.fst ps ++ [0], word (fun p => p.2.1) ps ++ [0],
    word (fun p => p.2.2) ps ++ [0])

private def blockLetters (p : Block) : List ℕ :=
  [p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2]

private theorem mem_letters {b x : ℕ} {ps : List Block} :
    x ∈ letters (puzzle b ps) ↔ x = 0 ∨ ∃ p ∈ ps, x ∈ blockLetters p := by
  by_cases hz : x = 0
  · simp [letters, puzzle, hz]
  simp only [letters, puzzle, word, List.mem_append, List.mem_flatMap,
    blockWord, blockLetters, List.mem_cons, List.not_mem_nil, hz, or_false, false_or]
  constructor
  · rintro ((⟨p, hp, he⟩ | ⟨p, hp, he⟩) | ⟨p, hp, he⟩) <;> exact ⟨p, hp, by tauto⟩
  · rintro ⟨p, hp, he⟩
    rcases he with he | he | he | he | he | he
    · exact Or.inl (Or.inl ⟨p, hp, Or.inr he⟩)
    · exact Or.inl (Or.inr ⟨p, hp, Or.inr he⟩)
    · exact Or.inr ⟨p, hp, Or.inr he⟩
    · exact Or.inl (Or.inl ⟨p, hp, Or.inl he⟩)
    · exact Or.inl (Or.inr ⟨p, hp, Or.inl he⟩)
    · exact Or.inr ⟨p, hp, Or.inl he⟩

private def blockEq (b : ℕ) (f : ℕ → ℕ) (p : Block) : Prop :=
  f p.1.1 + f p.1.2.1 + b * (f p.2.1 + f p.2.2.1) = f p.1.2.2 + b * f p.2.2.2

private theorem wordValue_append (b : ℕ) (f : ℕ → ℕ) (u v : List ℕ) :
    wordValue b f (u ++ v) = wordValue b f v + b ^ v.length * wordValue b f u := by
  simp [wordValue, List.reverse_append, Nat.ofDigits_append]

private theorem wordBlock (b : ℕ) {f : ℕ → ℕ} (hz : f 0 = 0) (p : Block) (g : Column → ℕ) :
    wordValue b f (blockWord g p) = f (g p.1) + b * f (g p.2) := by
  simp [blockWord, wordValue, Nat.ofDigits_cons, Nat.ofDigits_nil, hz]

-- The last block can be read independently modulo b³: with zero guard digits, the
-- sum of the two three-digit blocks is still less than b³.
private theorem split_eq {q u v x y : ℕ} (hu : u < q) (hv : v < q) :
    u + q * x = v + q * y ↔ u = v ∧ x = y := by
  constructor
  · intro h
    have e : u = v := by
      have := congrArg (· % q) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using this
    rw [e, Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff (by omega : 0 < q)] at h
    exact ⟨e, h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem below_square {b u v : ℕ} (hu : u < b) (hv : v < b) : u + b * v < b ^ 2 := by
  have hm := Nat.mul_le_mul_left b (show v + 1 ≤ b by omega)
  rw [Nat.mul_add, Nat.mul_one, ← pow_two] at hm
  omega

private theorem blocks_iff {b : ℕ} {f : ℕ → ℕ} (hb : 2 ≤ b) (hz : f 0 = 0)
    (ps : List Block) (hf : ∀ p ∈ ps, ∀ x ∈ blockLetters p, f x < b) :
    wordValue b f (word Prod.fst ps) + wordValue b f (word (fun p => p.2.1) ps) =
      wordValue b f (word (fun p => p.2.2) ps) ↔ ∀ p ∈ ps, blockEq b f p := by
  induction ps using List.reverseRecOn with
  | nil => simp [word, wordValue, Nat.ofDigits_nil]
  | append_singleton ps p ih =>
    have hf' := hf p (by simp)
    have small (g : Column → ℕ) (hg : ∀ c, g c = c.1 ∨ g c = c.2.1 ∨ g c = c.2.2) :
        wordValue b f (blockWord g p) < b ^ 2 := by
      rw [wordBlock b hz]
      apply below_square <;> apply hf' <;> simp [blockLetters] <;> grind only
    have h₁ := small Prod.fst (by simp)
    have h₂ := small (fun p => p.2.1) (by simp)
    have h₃ := small (fun p => p.2.2) (by simp)
    have hq : 2 * b ^ 2 ≤ b ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hb
    simp only [word, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      wordValue_append, blockWord, List.length_cons, List.length_nil] at *
    -- Fold the single-block values back to keep the modular split independent of their digits.
    rw [show b ^ (0 + 1 + 1 + 1) = b ^ 3 by rfl]
    rw [show ∀ a c d e : ℕ, a + b ^ 3 * c + (d + b ^ 3 * e) =
        (a + d) + b ^ 3 * (c + e) by intros; ring]
    rw [split_eq (by omega) (by omega), ih (fun q hq => hf q (by simp [hq]))]
    simp only [List.mem_append, List.mem_singleton, forall_eq, or_imp, forall_and]
    change (_ + _ = _ ∧ _) ↔ _
    have hp : wordValue b f (blockWord Prod.fst p) + wordValue b f (blockWord (fun p => p.2.1) p) =
        wordValue b f (blockWord (fun p => p.2.2) p) ↔ blockEq b f p := by
      simp only [wordBlock b hz, blockEq]
      constructor <;> intro e <;> linarith
    change ((_ = _) ∧ _) ↔ _
    exact (and_congr_left' hp).trans and_comm

private theorem puzzle_eq_iff {b : ℕ} {f : ℕ → ℕ} (hb : 2 ≤ b) (ps : List Block)
    (hf : ∀ x ∈ letters (puzzle b ps), f x < b) :
    wordValue b f (puzzle b ps).2.1 + wordValue b f (puzzle b ps).2.2.1 =
      wordValue b f (puzzle b ps).2.2.2 ↔ f 0 = 0 ∧ ∀ p ∈ ps, blockEq b f p := by
  have hzero : f 0 < b := hf 0 (mem_letters.mpr (Or.inl rfl))
  simp only [puzzle, wordValue_append, List.length_singleton, pow_one]
  have val_zero : wordValue b f [0] = f 0 := by simp [wordValue, Nat.ofDigits_cons]
  simp only [val_zero]
  constructor
  · intro h
    have hm := congrArg (· % b) (show f 0 + f 0 + b *
        (wordValue b f (word Prod.fst ps) + wordValue b f (word (fun p => p.2.1) ps)) =
        f 0 + b * wordValue b f (word (fun p => p.2.2) ps) by linarith)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzero] at hm
    have hz : f 0 = 0 := by
      have hdv := Nat.mod_add_div (f 0 + f 0) b
      rw [hm] at hdv
      by_contra hn
      have hc : 0 < (f 0 + f 0) / b := Nat.pos_of_ne_zero fun he => by
        rw [he, Nat.mul_zero, Nat.add_zero] at hdv
        omega
      have hmb := Nat.mul_le_mul_left b hc
      rw [Nat.mul_one] at hmb
      omega
    refine ⟨hz, (blocks_iff hb hz ps (fun p hp x hx => hf x (mem_letters.mpr
      (Or.inr ⟨p, hp, hx⟩)))).mp ?_⟩
    simp only [hz, Nat.zero_add, ← Nat.mul_add] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · rintro ⟨hz, he⟩
    have h := (blocks_iff hb hz ps (fun p hp x hx => hf x (mem_letters.mpr
      (Or.inr ⟨p, hp, hx⟩)))).mpr he
    simp only [hz, Nat.zero_add, ← Nat.mul_add, h]

private theorem exactAdd_iff {b : ℕ} {f : ℕ → ℕ} (hz : f 0 = 0) {x y z : ℕ} :
    blockEq b f (exactAdd x y z) ↔ f x + f y = f z := by
  simp [blockEq, exactAdd, hz]

private theorem low_column {b a c d u v w : ℕ} (hd : d < b) (ha : a < b) (hc : c < b)
    (h : a + c + b * (u + v) = d + b * w) : ∃ k < 2, a + c = d + b * k := by
  have hm := congrArg (· % b) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd] at hm
  have he := Nat.mod_add_div (a + c) b
  rw [hm] at he
  refine ⟨(a + c) / b, ?_, he.symm⟩
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

private def stride (n m : ℕ) : ℕ := 8 * (3 * n + m + 3)
private def radix (n m : ℕ) : ℕ := 3 * stride n m
private def palette (i : ℕ) : ℕ := 8 * i + 3
private def dbl (i : ℕ) : ℕ := 8 * i + 6
private def sink (s : ℕ) : ℕ := 8 * s + 4
private def edgeLetter (j t : ℕ) : ℕ := 8 * (2 * j + t) + 5

private def fixedBlocks (b : ℕ) : List Block :=
  [((b - 1, 1, 0), (0, 0, 1)), exactAdd 1 1 2, exactAdd 2 2 4, exactAdd 4 4 8]

private def vertexBlocks (i : ℕ) : List Block :=
  [exactAdd (24 * i + 8) 1 (24 * i + 9),
    ((palette i, palette i, dbl i), (8 * (2 * i + 1), 4, sink (2 * i + 1))),
    ((dbl i, palette i, 24 * i + 9), (8 * (2 * i + 2), 4, sink (2 * i + 2)))]

private def edgeBlocks (n : ℕ) (ej : Edge × ℕ) : List Block :=
  [exactAdd (palette ej.1.1) (8 * (n + ej.2 - ej.1.1)) (edgeLetter ej.2 0),
    exactAdd (palette ej.1.2) (8 * (n + ej.2 - ej.1.2)) (edgeLetter ej.2 1)]

private def blocks (n : ℕ) (es : List Edge) : List Block :=
  fixedBlocks (radix n es.length) ++
    ((List.range (3 * n + es.length + 2)).map fun i => exactAdd (8 * i) 8 (8 * (i + 1))) ++
    (List.range n).flatMap vertexBlocks ++ es.zipIdx.flatMap (edgeBlocks n)

private def instanceOf (n : ℕ) (es : List Edge) : CryptarithmInstance :=
  puzzle (radix n es.length) (blocks n es)

/-! ### Recovering a coloring -/

private theorem indexed_edge {es : List Edge} {e : Edge} {j : ℕ} (h : (e, j) ∈ es.zipIdx) :
    ∃ hj : j < es.length, es[j] = e :=
  List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)

private theorem fixed_mem (n : ℕ) (es : List Edge) {p : Block}
    (h : p ∈ fixedBlocks (radix n es.length)) : p ∈ blocks n es := by
  simp [blocks, h]

private theorem vertex_mem {n : ℕ} (es : List Edge) {i : ℕ} (hi : i < n) {p : Block}
    (h : p ∈ vertexBlocks i) : p ∈ blocks n es := by
  simp only [blocks, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨i, List.mem_range.mpr hi, h⟩)

private theorem edge_mem (n : ℕ) {es : List Edge} {ej : Edge × ℕ} (h : ej ∈ es.zipIdx)
    {p : Block} (hp : p ∈ edgeBlocks n ej) : p ∈ blocks n es := by
  simp only [blocks, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨ej, h, hp⟩

private theorem sound {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hf : CryptarithmFeasible (instanceOf n es)) : ∃ c, ColProper c es := by
  obtain ⟨f, hd, hinj, hsum⟩ := hf
  let b := radix n es.length
  have hb' : 2 ≤ b := by simp only [b, radix, stride]; omega
  change ∀ x ∈ letters (puzzle b (blocks n es)), f x < b at hd
  obtain ⟨hz, h⟩ := (puzzle_eq_iff hb' (blocks n es) hd).mp hsum
  have hd' {p : Block} (hp : p ∈ blocks n es) {x : ℕ} (hx : x ∈ blockLetters p) :
      f x < b := hd x (mem_letters.mpr (Or.inr ⟨p, hp, hx⟩))
  have fne {p q : Block} (hp : p ∈ blocks n es) (hq : q ∈ blocks n es) {x y : ℕ}
      (hx : x ∈ blockLetters p) (hy : y ∈ blockLetters q) (hne : x ≠ y) : f x ≠ f y := by
    intro he
    exact hne (hinj (mem_letters.mpr (Or.inr ⟨p, hp, hx⟩))
      (mem_letters.mpr (Or.inr ⟨q, hq, hy⟩)) he)
  have hp : (((b - 1, 1, 0), (0, 0, 1)) : Block) ∈ blocks n es :=
    fixed_mem n es (by simp [fixedBlocks, b])
  have h1lt : f 1 < b := hd' hp (by simp [blockLetters])
  have hpos : 0 < f 1 := by
    have := fne hp hp (x := 1) (y := 0)
      (by simp [blockLetters]) (by simp [blockLetters]) (by decide)
    omega
  have h1 : f 1 = 1 := by
    have hh := h _ hp
    simp only [blockEq, hz, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hh
    have hm := hd' hp (x := b - 1) (by simp [blockLetters])
    by_contra hn
    have ht := Nat.mul_le_mul_right (b - 1) (show 2 ≤ f 1 by omega)
    have he : b * f 1 = f 1 + f 1 * (b - 1) := calc
      b * f 1 = f 1 * (1 + (b - 1)) := by rw [show 1 + (b - 1) = b by omega, Nat.mul_comm]
      _ = f 1 + f 1 * (b - 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfixed {x y z : ℕ} (hp : exactAdd x y z ∈ fixedBlocks b) : f x + f y = f z :=
    (exactAdd_iff hz).mp (h _ (fixed_mem n es hp))
  have h2 := hfixed (x := 1) (y := 1) (z := 2) (by simp [fixedBlocks])
  have h4 := hfixed (x := 2) (y := 2) (z := 4) (by simp [fixedBlocks])
  have h8 := hfixed (x := 4) (y := 4) (z := 8) (by simp [fixedBlocks])
  have mult : ∀ j ≤ 3 * n + es.length + 2, f (8 * j) = 8 * j := by
    intro j hj
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      have hp : exactAdd (8 * j) 8 (8 * (j + 1)) ∈ blocks n es := by
        simp only [blocks, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨j, List.mem_range.mpr (by omega), rfl⟩))
      have he := (exactAdd_iff hz).mp (h _ hp)
      rw [ih (by omega)] at he
      omega
  have vert (i : ℕ) (hi : i < n) : ∃ t : Fin 3,
      f (palette i) = palette i + stride n es.length * (t : ℕ) := by
    have hs : f (24 * i + 8) = 24 * i + 8 := by
      have := mult (3 * i + 1) (by omega)
      rwa [show 8 * (3 * i + 1) = 24 * i + 8 by omega] at this
    have hk := (exactAdd_iff hz).mp (h _ (vertex_mem es hi (by simp [vertexBlocks] :
      exactAdd (24 * i + 8) 1 (24 * i + 9) ∈ vertexBlocks i)))
    let p : Block := ((palette i, palette i, dbl i), (8 * (2 * i + 1), 4, sink (2 * i + 1)))
    let q : Block := ((dbl i, palette i, 24 * i + 9), (8 * (2 * i + 2), 4, sink (2 * i + 2)))
    have hp := vertex_mem es hi (show p ∈ vertexBlocks i by simp [p, vertexBlocks])
    have hq := vertex_mem es hi (show q ∈ vertexBlocks i by simp [q, vertexBlocks])
    have hx := hd' hp (x := palette i) (by simp [p, blockLetters])
    have hy := hd' hp (x := dbl i) (by simp [p, blockLetters])
    have ht := hd' hq (x := 24 * i + 9) (by simp [q, blockLetters])
    obtain ⟨r, hr, he⟩ := low_column hy hx hx (h p hp)
    obtain ⟨s, hs', he'⟩ := low_column ht hy hx (h q hq)
    refine ⟨⟨r + s, by omega⟩, ?_⟩
    change f (palette i) = palette i + stride n es.length * (r + s)
    have hh : b * r + b * s = 3 * (stride n es.length * (r + s)) := by
      simp only [b, radix, Nat.mul_add]; ring
    simp only [palette] at he he' ⊢
    omega
  classical
  let c (i : ℕ) : Fin 3 := if hi : i < n then (vert i hi).choose else 0
  have cv {i : ℕ} (hi : i < n) : f (palette i) = palette i + stride n es.length * (c i : ℕ) := by
    simpa [c, hi] using (vert i hi).choose_spec
  refine ⟨c, fun e he hc => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp he
  have hjm : (e, j) ∈ es.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr hj)
  obtain ⟨hu, hv⟩ := hb e he
  let p := exactAdd (palette e.1) (8 * (n + j - e.1)) (edgeLetter j 0)
  let q := exactAdd (palette e.2) (8 * (n + j - e.2)) (edgeLetter j 1)
  have hp := edge_mem n hjm (show p ∈ edgeBlocks n (e, j) by simp [p, edgeBlocks])
  have hq := edge_mem n hjm (show q ∈ edgeBlocks n (e, j) by simp [q, edgeBlocks])
  have hd₁ := (exactAdd_iff hz).mp (h p hp)
  have hd₂ := (exactAdd_iff hz).mp (h q hq)
  change f (palette e.1) + f (8 * (n + j - e.1)) = f (edgeLetter j 0) at hd₁
  change f (palette e.2) + f (8 * (n + j - e.2)) = f (edgeLetter j 1) at hd₂
  rw [cv hu, mult _ (by have := hj.1; omega), hc] at hd₁
  rw [cv hv, mult _ (by have := hj.1; omega)] at hd₂
  have hne := fne hp hq (x := edgeLetter j 0) (y := edgeLetter j 1)
    (by simp [p, exactAdd, blockLetters]) (by simp [q, exactAdd, blockLetters])
    (by simp only [edgeLetter]; omega)
  unfold palette at hd₁ hd₂
  omega

/-! ### Extending a coloring to digits -/

private inductive Label (n m : ℕ) : ℕ → Prop
  | fixed {x} : x < stride n m → (x % 8 = 0 ∨ x % 8 = 1 ∨ x = 2 ∨ x = 4) → Label n m x
  | top : Label n m (radix n m - 1)
  | vertex {i} : i < n → Label n m (palette i)
  | double {i} : i < n → Label n m (dbl i)
  | carry {s} : 0 < s → s ≤ 2 * n → Label n m (sink s)
  | edge {j t} : j < m → t < 2 → Label n m (edgeLetter j t)

private theorem labels {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {x : ℕ} (hx : x ∈ letters (instanceOf n es)) : Label n es.length x := by
  have const {x : ℕ} (hx : x < stride n es.length)
      (ht : x % 8 = 0 ∨ x % 8 = 1 ∨ x = 2 ∨ x = 4) : Label n es.length x := .fixed hx ht
  have zero : Label n es.length 0 := const (by simp [stride]) (by decide)
  rcases mem_letters.mp hx with rfl | ⟨p, hp, hx⟩
  · exact zero
  simp only [blocks, List.mem_append, List.mem_map, List.mem_flatMap] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · simp only [fixedBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [blockLetters, exactAdd, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      (rcases hx with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact zero | exact Label.top | exact const (by simp only [stride]; omega) (by decide)
  · obtain ⟨i, hi, rfl⟩ := hp
    simp only [List.mem_range] at hi
    simp only [exactAdd, blockLetters, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact zero | exact const (by simp only [stride]; omega) (by omega)
  · obtain ⟨i, hi, hp⟩ := hp
    simp only [List.mem_range] at hi
    simp only [vertexBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [exactAdd, blockLetters, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      (rcases hx with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact zero | exact Label.vertex hi | exact Label.double hi |
        exact Label.carry (by omega) (by omega) |
        exact const (by simp only [stride]; omega) (by omega)
  · obtain ⟨⟨e, j⟩, hj, hp⟩ := hp
    obtain ⟨hj', hget⟩ := indexed_edge hj
    have he := hb e (hget ▸ List.getElem_mem hj')
    simp only [edgeBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp only [exactAdd, blockLetters, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      (rcases hx with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact zero | exact Label.vertex he.1 | exact Label.vertex he.2 |
        exact Label.edge hj' (by decide) |
        exact const (by simp only [stride]; omega) (by omega)

private def endpoint (es : List Edge) (j t : ℕ) : ℕ :=
  let e := es.getD j (0, 0)
  if t = 0 then e.1 else e.2

private def carryBit (c : ℕ → Fin 3) (s : ℕ) : ℕ :=
  ((c ((s - 1) / 2) : ℕ) + (1 - s % 2)) / 2

-- A digit is given by its offset below the stride and its band (0, 1 or 2).
private def digitData (n : ℕ) (es : List Edge) (c : ℕ → Fin 3) (x : ℕ) : ℕ × ℕ :=
  if x = radix n es.length - 1 then (stride n es.length - 1, 2)
  else if x % 8 = 3 then (x, c (x / 8))
  else if x % 8 = 6 then (2 * palette (x / 8), (2 * (c (x / 8) : ℕ)) % 3)
  else if x % 8 = 5 then (palette (n + (x / 8) / 2), c (endpoint es ((x / 8) / 2) ((x / 8) % 2)))
  else if x % 8 = 4 ∧ 8 ≤ x then (x + carryBit c (x / 8), 0)
  else (x, 0)

private theorem data_fixed {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} {x : ℕ}
    (hx : x < stride n es.length) (ht : x % 8 = 0 ∨ x % 8 = 1 ∨ x = 2 ∨ x = 4) :
    digitData n es c x = (x, 0) := by
  unfold digitData
  have hn : x ≠ radix n es.length - 1 := by simp only [radix, stride] at *; omega
  rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem data_vertex {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} {i : ℕ} :
    digitData n es c (palette i) = (palette i, (c i : ℕ)) := by
  unfold digitData
  rw [ite_eq_right (by simp only [radix, stride, palette]; omega),
    ite_eq_left (by unfold palette; omega),
    show palette i / 8 = i by unfold palette; omega]

private theorem data_double {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} {i : ℕ} :
    digitData n es c (dbl i) = (2 * palette i, (2 * (c i : ℕ)) % 3) := by
  unfold digitData
  rw [ite_eq_right (by simp only [radix, stride, dbl]; omega), ite_eq_right (by unfold dbl; omega),
    ite_eq_left (by unfold dbl; omega), show dbl i / 8 = i by unfold dbl; omega]

private theorem data_carry {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} {s : ℕ}
    (hs : 0 < s) : digitData n es c (sink s) = (sink s + carryBit c s, 0) := by
  unfold digitData
  rw [ite_eq_right (by simp only [radix, stride, sink]; omega),
    ite_eq_right (by unfold sink; omega),
    ite_eq_right (by unfold sink; omega), ite_eq_right (by unfold sink; omega),
    ite_eq_left (by unfold sink; omega), show sink s / 8 = s by unfold sink; omega]

private theorem data_edge {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} {j t : ℕ}
    (ht : t < 2) :
    digitData n es c (edgeLetter j t) = (palette (n + j), (c (endpoint es j t) : ℕ)) := by
  unfold digitData
  rw [ite_eq_right (by simp only [radix, stride, edgeLetter]; omega),
    ite_eq_right (by unfold edgeLetter; omega),
    ite_eq_right (by unfold edgeLetter; omega), ite_eq_left (by unfold edgeLetter; omega),
    show edgeLetter j t / 8 = 2 * j + t by unfold edgeLetter; omega,
    show (2 * j + t) / 2 = j by omega, show (2 * j + t) % 2 = t by omega]

private theorem carryBit_le (c : ℕ → Fin 3) (s : ℕ) : carryBit c s ≤ 1 := by
  have := (c ((s - 1) / 2)).isLt
  unfold carryBit
  omega

private theorem data_bounds {n : ℕ} {es : List Edge} (c : ℕ → Fin 3) {x : ℕ}
    (hx : Label n es.length x) :
    (digitData n es c x).1 < stride n es.length ∧ (digitData n es c x).2 < 3 := by
  cases hx with
  | fixed hx ht => rw [data_fixed hx ht]; exact ⟨hx, by omega⟩
  | top => simp [digitData, stride]
  | vertex hi => rw [data_vertex]; exact ⟨by simp only [palette, stride]; omega, (c _).isLt⟩
  | double hi => rw [data_double]; exact ⟨by simp only [palette, stride]; omega, by omega⟩
  | @carry s hs ht =>
    rw [data_carry hs]
    have := carryBit_le c s
    exact ⟨by simp only [sink, stride]; omega, by omega⟩
  | edge hj ht => rw [data_edge ht]; exact ⟨by simp only [palette, stride]; omega, (c _).isLt⟩

private theorem data_inj {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} (hc : ColProper c es)
    {x y : ℕ} (hx : Label n es.length x) (hy : Label n es.length y)
    (h : digitData n es c x = digitData n es c y) : x = y := by
  have first := congrArg Prod.fst h
  have second := congrArg Prod.snd h
  cases hx <;> cases hy <;>
    simp (disch := assumption) only [data_fixed, data_vertex, data_double, data_carry, data_edge,
      show digitData n es c (radix n es.length - 1) = (stride n es.length - 1, 2) by
        simp [digitData]]
      at first second
  all_goals
    try (simp only [stride, radix, palette, dbl, sink, edgeLetter] at first ⊢)
    try omega
  case fixed.carry | vertex.carry | double.carry | edge.carry =>
    rename_i s _ _
    have := carryBit_le c s
    omega
  case carry.fixed | carry.vertex | carry.double =>
    rename_i s _ _ _ _
    have := carryBit_le c s
    omega
  case carry.edge =>
    rename_i s _ _ _ _ _ _
    have := carryBit_le c s
    omega
  case carry.carry =>
    rename_i s _ _ t _ _
    have := carryBit_le c s
    have := carryBit_le c t
    omega
  case edge.edge =>
    rename_i j t hj ht k u hk hu
    have hjk : j = k := by omega
    subst k
    suffices t = u by omega
    have hp := hc es[j] (List.getElem_mem hj)
    simp only [List.getD_eq_getElem _ _ hj, endpoint] at second
    by_contra htu
    have htu' : (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by omega
    rcases htu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [↓reduceIte, Nat.one_ne_zero] at second
    · exact hp (Fin.ext second)
    · exact hp (Fin.ext second.symm)

private def assigned (n : ℕ) (es : List Edge) (c : ℕ → Fin 3) (x : ℕ) : ℕ :=
  (digitData n es c x).1 + stride n es.length * (digitData n es c x).2

private theorem assign_fixed {n : ℕ} {es : List Edge} {c : ℕ → Fin 3} {x : ℕ}
    (hx : x < stride n es.length) (ht : x % 8 = 0 ∨ x % 8 = 1 ∨ x = 2 ∨ x = 4) :
    assigned n es c x = x := by simp [assigned, data_fixed hx ht]

private theorem assign_top (n : ℕ) (es : List Edge) (c : ℕ → Fin 3) :
    assigned n es c (radix n es.length - 1) = radix n es.length - 1 := by
  simp [assigned, digitData, radix, stride]
  omega

private theorem digit_lt {n : ℕ} {es : List Edge} (c : ℕ → Fin 3) {x : ℕ}
    (hx : Label n es.length x) : assigned n es c x < radix n es.length := by
  obtain ⟨h₁, h₂⟩ := data_bounds c hx
  have h₃ := Nat.mul_le_mul_left (stride n es.length)
    (show (digitData n es c x).2 + 1 ≤ 3 by omega)
  simp only [Nat.mul_add, Nat.mul_one] at h₃
  unfold assigned radix
  omega

private theorem wellFormed_instance {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (instanceOf n es) := by
  refine ⟨by simp only [instanceOf, puzzle, radix, stride]; omega, by simp [instanceOf, puzzle],
    by simp [instanceOf, puzzle], by simp [instanceOf, puzzle], ?_⟩
  have hsub : (letters (instanceOf n es)).dedup.toFinset ⊆ Finset.range (radix n es.length) := by
    intro x hx
    rw [Finset.mem_range]
    simp only [List.mem_toFinset, List.mem_dedup] at hx
    cases labels hb hx <;> simp only [radix, stride, palette, dbl, sink, edgeLetter] at * <;> omega
  change (letters (instanceOf n es)).dedup.length ≤ radix n es.length
  simpa only [List.toFinset_card_of_nodup (List.nodup_dedup _), Finset.card_range] using
    Finset.card_le_card hsub

private theorem complete {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {c : ℕ → Fin 3} (hc : ColProper c es) : CryptarithmFeasible (instanceOf n es) := by
  let f := assigned n es c
  have hd : ∀ x ∈ letters (instanceOf n es), f x < radix n es.length :=
    fun _ hx => digit_lt c (labels hb hx)
  refine ⟨f, hd, ?_, ?_⟩
  · intro x hx y hy h
    have hx' := labels hb hx
    have hy' := labels hb hy
    obtain ⟨hx₀, _⟩ := data_bounds c hx'
    obtain ⟨hy₀, _⟩ := data_bounds c hy'
    exact data_inj hc hx' hy' (Prod.ext ((split_eq hx₀ hy₀).mp h).1
      ((split_eq hx₀ hy₀).mp h).2)
  have b : 2 ≤ radix n es.length := by simp only [radix, stride]; omega
  have hfix {x : ℕ} (hx : x < stride n es.length)
      (ht : x % 8 = 0 ∨ x % 8 = 1 ∨ x = 2 ∨ x = 4) : f x = x := assign_fixed hx ht
  have h0 : f 0 = 0 := hfix (by simp [stride]) (by decide)
  refine (puzzle_eq_iff b (blocks n es) hd).mpr ⟨h0, fun p hp => ?_⟩
  simp only [blocks, List.mem_append, List.mem_map, List.mem_flatMap] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · have h1 : f 1 = 1 := hfix (by simp [stride]; omega) (by decide)
    have h2 : f 2 = 2 := hfix (by simp [stride]; omega) (by decide)
    have h4 : f 4 = 4 := hfix (by simp [stride]; omega) (by decide)
    have h8 : f 8 = 8 := hfix (by simp [stride]; omega) (by decide)
    have ht : f (radix n es.length - 1) = radix n es.length - 1 := assign_top n es c
    simp only [fixedBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp [blockEq, h0, h1, ht]
      omega
    · simp [blockEq, exactAdd, h0, h1, h2]
    · simp [blockEq, exactAdd, h0, h2, h4]
    · simp [blockEq, exactAdd, h0, h4, h8]
  · obtain ⟨i, hi, rfl⟩ := hp
    rw [List.mem_range] at hi
    have h₁ : f (8 * i) = 8 * i := hfix (by simp only [stride]; omega) (by omega)
    have h₂ : f (8 * (i + 1)) = 8 * (i + 1) := hfix (by simp only [stride]; omega) (by omega)
    rw [exactAdd_iff h0, h₁, h₂, hfix (by simp [stride]; omega) (by decide)]
    omega
  · obtain ⟨i, hi, hp⟩ := hp
    rw [List.mem_range] at hi
    have h₁ : f (24 * i + 8) = 24 * i + 8 := hfix (by simp only [stride]; omega) (by omega)
    have hk : f (24 * i + 9) = 24 * i + 9 := hfix (by simp only [stride]; omega) (by omega)
    have h1 : f 1 = 1 := hfix (by simp [stride]; omega) (by decide)
    have h4 : f 4 = 4 := hfix (by simp [stride]; omega) (by decide)
    have hv : f (palette i) = palette i + stride n es.length * (c i : ℕ) := by
      simp [f, assigned, data_vertex (es := es) (c := c)]
    have hdouble : f (dbl i) = 2 * palette i + stride n es.length * ((2 * (c i : ℕ)) % 3) := by
      simp [f, assigned, data_double (es := es) (c := c)]
    have hmid (s : ℕ) (hs : s ≤ 2 * n) : f (8 * s) = 8 * s :=
      hfix (by simp only [stride]; omega) (by omega)
    have hsink (s : ℕ) (hs : 0 < s) : f (sink s) = sink s + carryBit c s := by
      simp [f, assigned, data_carry (es := es) (c := c) hs]
    simp only [vertexBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [exactAdd_iff h0, h₁, h1, hk]
    · simp only [blockEq, hv, hdouble, hmid (2 * i + 1) (by omega), h4,
        hsink (2 * i + 1) (by omega)]
      simp only [carryBit, show (2 * i + 1 - 1) / 2 = i by omega,
        show 1 - (2 * i + 1) % 2 = 0 by omega, Nat.add_zero, sink, radix]
      generalize c i = t
      fin_cases t <;> norm_num <;> ring
    · simp only [blockEq, hv, hdouble, hk, hmid (2 * i + 2) (by omega), h4,
        hsink (2 * i + 2) (by omega)]
      simp only [carryBit, show (2 * i + 2 - 1) / 2 = i by omega,
        show 1 - (2 * i + 2) % 2 = 1 by omega, sink, radix, palette]
      generalize c i = t
      fin_cases t <;> norm_num <;> ring
  · obtain ⟨⟨e, j⟩, hj, hp⟩ := hp
    obtain ⟨hj', hget⟩ := indexed_edge hj
    have he := hb e (hget ▸ List.getElem_mem hj')
    have shift {i : ℕ} (hi : i < n) : f (8 * (n + j - i)) = 8 * (n + j - i) :=
      hfix (by simp only [stride]; omega) (by omega)
    have hpal (i : ℕ) : f (palette i) = palette i + stride n es.length * (c i : ℕ) := by
      simp [f, assigned, data_vertex (es := es) (c := c)]
    have copies (t : ℕ) (ht : t < 2) : f (edgeLetter j t) =
        palette (n + j) + stride n es.length * (c (if t = 0 then e.1 else e.2) : ℕ) := by
      unfold f assigned
      rw [data_edge ht, endpoint, List.getD_eq_getElem _ _ hj', hget]
    simp only [edgeBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [exactAdd_iff h0, hpal e.1, shift he.1, copies 0 (by decide)]
      simp only [↓reduceIte, palette]; omega
    · rw [exactAdd_iff h0, hpal e.2, shift he.2, copies 1 (by decide)]
      simp only [Nat.one_ne_zero, ↓reduceIte, palette]; omega

/-! ### The polynomial-time map -/

open GraphColoring.Hardness (gad gad_good colorable_target_iff convF_encodeE reduceCol_range)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyPack firstFrame afterFrame polyFirstFrame polyAfterFrame
    firstFrame_delimit afterFrame_delimit)

private abbrev Input := List Bool × List Edge

private def order (p : Input) : ℕ := 3 * p.1.length

private theorem polyOrder : PolyRaw order :=
  PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.fst.comp PolyRaw.length)

open PolyRaw in
private theorem polyRadix : PolyRaw (fun p : Input => radix (order p) p.2.length) :=
  natMul (const 3) (natMul (const 8) (natAdd (natAdd (natMul (const 3) polyOrder)
    (snd.comp length)) (const 3)))

open PolyRaw in
private theorem polyExactAdd {α : Type} [BitstringEncoding α] {f g h : α → ℕ}
    (pf : PolyRaw f) (pg : PolyRaw g) (ph : PolyRaw h) :
    PolyRaw (fun p => exactAdd (f p) (g p) (h p)) :=
  (pf.pair (pg.pair ph)).pair (const _)

open PolyRaw in
private theorem polyFixed : PolyRaw fixedBlocks :=
  cons ((natSub PolyRaw.id (const 1)).pair (const (1, 0)) |>.pair (const (0, 0, 1))) (const _)

open PolyRaw in
private theorem polyVertex : PolyRaw vertexBlocks := by
  have a : PolyRaw palette := natAdd (natMul (const 8) PolyRaw.id) (const 3)
  have d : PolyRaw dbl := natAdd (natMul (const 8) PolyRaw.id) (const 6)
  have k : PolyRaw (fun i : ℕ => 24 * i + 9) := natAdd (natMul (const 24) PolyRaw.id) (const 9)
  have mid (s : ℕ) : PolyRaw (fun i : ℕ => (8 * (2 * i + s), 4, sink (2 * i + s))) := by
    have h : PolyRaw (fun i : ℕ => 2 * i + s) := natAdd (natMul (const 2) PolyRaw.id) (const s)
    have h₁ := natMul (const 8) h
    exact h₁.pair ((const 4).pair (natAdd h₁ (const 4)))
  exact cons (polyExactAdd (natAdd (natMul (const 24) PolyRaw.id) (const 8)) (const 1) k)
    (cons ((a.pair (a.pair d)).pair (mid 1)) (singleton ((d.pair (a.pair k)).pair (mid 2))))

open PolyRaw in
private theorem polyEdge :
    PolyRaw (fun q : Input × (Edge × ℕ) => edgeBlocks (order q.1) q.2) := by
  have pn := (fst (β := Edge × ℕ)).comp polyOrder
  have pj : PolyRaw (fun q : Input × (Edge × ℕ) => q.2.2) := snd.comp snd
  have pcopy (t : ℕ) {f : Input × (Edge × ℕ) → ℕ} (pf : PolyRaw f) :
      PolyRaw (fun q => exactAdd (palette (f q)) (8 * (order q.1 + q.2.2 - f q))
        (edgeLetter q.2.2 t)) :=
    polyExactAdd (natAdd (natMul (const 8) pf) (const 3))
      (natMul (const 8) (natSub (natAdd pn pj) pf))
      (natAdd (natMul (const 8) (natAdd (natMul (const 2) pj) (const t))) (const 5))
  exact cons (pcopy 0 (snd.comp (fst.comp fst))) (singleton (pcopy 1 (snd.comp (fst.comp snd))))

private theorem input_length_le (p : Input) :
    p.1.length + p.2.length ≤ (bitEncode p).length := by
  have h₁ := PolyRaw.length_le_encode_list p.1
  have h₂ := PolyRaw.length_le_encode_list p.2
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

open PolyRaw in
private theorem polyVertexRange : PolyRaw (fun p : Input => List.range (order p)) :=
  range polyOrder (3 * Polynomial.X) (fun p => by
    have := input_length_le p
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, order]
    omega)

open PolyRaw in
private theorem polyFixedRange :
    PolyRaw (fun p : Input => List.range (3 * order p + p.2.length + 2)) := by
  have pm : PolyRaw (fun p : Input => p.2.length) := snd.comp length
  have pc : PolyRaw (fun p : Input => 3 * order p + p.2.length + 2) :=
    natAdd (natAdd (natMul (const 3) polyOrder) pm) (const 2)
  refine range pc (10 * Polynomial.X + 2) (fun p => ?_)
  have := input_length_le p
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, order]
  omega

open PolyRaw in
private theorem polyBlocks : PolyRaw (fun p : Input => blocks (order p) p.2) := by
  have progression : PolyRaw (fun p : Input × ℕ => exactAdd (8 * p.2) 8 (8 * (p.2 + 1))) :=
    polyExactAdd (natMul (const 8) snd) (const 8) (natMul (const 8) (snd.comp succ))
  have hc : PolyRaw (fun p : Input => (List.range (3 * order p + p.2.length + 2)).map
      fun i => exactAdd (8 * i) 8 (8 * (i + 1))) := listMap polyFixedRange progression
  have hv : PolyRaw (fun p : Input => (List.range (order p)).flatMap vertexBlocks) :=
    listFlatMap polyVertexRange (snd.comp polyVertex)
  have he : PolyRaw (fun p : Input => p.2.zipIdx.flatMap (edgeBlocks (order p))) :=
    listFlatMapIdx snd polyEdge
  exact (((polyRadix.comp polyFixed).append hc).append hv).append he

open PolyRaw in
private theorem raw_target : PolyRaw (fun p : Input => instanceOf (order p) p.2) := by
  have pb : PolyRaw (fun p : Input => radix (order p) p.2.length) :=
    natMul (const 3) (natMul (const 8) (natAdd (natAdd (natMul (const 3) polyOrder)
      (snd.comp length)) (const 3)))
  have pw (g : Column → ℕ) (pg : PolyRaw g) :
      PolyRaw (fun p : Input => word g (blocks (order p) p.2)) :=
    listFlatMap polyBlocks
      (cons (const 0) (cons (snd.comp (snd.comp pg)) (singleton (snd.comp (fst.comp pg)))))
  exact polyRadix.pair (((pw _ fst).append (const [0])).pair
    (((pw _ (snd.comp fst)).append (const [0])).pair ((pw _ (snd.comp snd)).append (const [0]))))

private def prepare (x : List Bool) : List Bool :=
  delimit (bitEncode x) ++ firstFrame (afterFrame (convF x))

private theorem poly_prepare : IsPolyTime prepare := by
  let step (_ : Unit) (b : Bool) := ((), delimit [b])
  have hb (x : List Bool) : scan step (fun _ => []) () x = bitEncode x := by
    induction x with
    | nil => rfl
    | cons b bs ih =>
      rw [show scan step (fun _ => []) () (b :: bs) =
        delimit [b] ++ scan step (fun _ => []) () bs from rfl, ih, PolyRaw.encode_cons]
      rfl
  have h : IsPolyTime (fun x : List Bool => bitEncode x) := by
    simp_rw [← hb]
    exact polyScan step (fun _ => []) ()
  exact polyPack h ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)

private theorem prepare_encode (n : ℕ) (es : List Edge) :
    prepare (encodeE n es) = bitEncode (encodeE n es, gad n es) := by
  rw [prepare, convF_encodeE, PolyRaw.encode_pair, GraphColoring.Hardness.target]
  simp only [PolyRaw.encode_pair, afterFrame_delimit, firstFrame_delimit]

private theorem reduce_correct {F : List Bool → List Bool}
    (hF : ∀ p : Input, F (bitEncode p) = bitEncode (instanceOf (order p) p.2))
    {n : ℕ} {es : List Edge} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = cryptarithmDec (F (prepare (encodeE n es))) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  obtain ⟨-, hg⟩ := gad_good n es n le_rfl hb
  have hpad : n + 3 * es.length ≤ 3 * (encodeE n es).length := by
    have hlen : es.length ≤ (es.flatMap (fun e : Edge => List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false]))).length := by
      induction es with
      | nil => simp
      | cons e es ih => simp [List.flatMap_cons]; omega
    simp [encodeE]
    omega
  have hgood : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have he : ∀ e ∈ gad n es, e.1 < order (encodeE n es, gad n es) ∧
      e.2 < order (encodeE n es, gad n es) := fun e he =>
    ⟨lt_of_lt_of_le (hgood e he).1 hpad, lt_of_lt_of_le (hgood e he).2.1 hpad⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb, ← colorable_target_iff h]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hgood, prepare_encode, hF]
  simp only [cryptarithmDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (wellFormed_instance he)]
  exact ⟨fun ⟨c, hc⟩ => complete he hc, sound he⟩

/-- **SAT reduces to CRYPTARITHM.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Eppstein (1987). -/
public theorem satDec_polyManyOneRed_cryptarithm :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cryptarithmDec := by
  obtain ⟨F, hF, hFe⟩ := raw_target
  refine ⟨F ∘ prepare ∘ reduceCol, (isPolyTime_reduceCol.comp poly_prepare).comp hF, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, h,
    reduce_correct hFe hb]

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
