/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Prefixes and suffixes of grammar-compressed strings
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Weigh
import Mathlib.Order.Monotone.Basic

/-!
# Prefixes and suffixes of grammar-compressed strings

In a binary straight-line grammar every rule is empty, a single letter, or the concatenation of two
earlier rules. `addCut pre G x ℓ` appends to such a grammar rules describing the prefix (for `pre`
true) or the suffix (for `pre` false) of length `ℓ` of the string of rule `x`. The new rules form a
chain along one path of the derivation tree of `x`: there are at most as many of them as the height
of `x`, and none of them is higher than `x`. `addJoin` appends rules describing a prefix of the
string of one rule followed by a suffix of the string of another.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine

/-! ### Binary grammars -/

/-- **Binary grammars.** Every rule is empty, a single letter, or the concatenation of two earlier
rules. -/
def Binary (G : Grammar) : Prop :=
  ∀ i < G.length, G.getD i [] = [] ∨ (∃ a, G.getD i [] = [(a, 1)]) ∨
    ∃ y z, y < i ∧ z < i ∧ G.getD i [] = [(y, 0), (z, 0)]

theorem Binary.append {G H : Grammar} (hG : Binary G) (hH : ∀ i < H.length,
    H.getD i [] = [] ∨ (∃ a, H.getD i [] = [(a, 1)]) ∨
      ∃ y z, y < G.length + i ∧ z < G.length + i ∧ H.getD i [] = [(y, 0), (z, 0)]) :
    Binary (G ++ H) := by
  intro i hi
  by_cases hiG : i < G.length
  · rw [List.getD_append _ _ _ _ hiG]
    exact hG i hiG
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have := hH (i - G.length) (by simp at hi; omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

theorem eval_letter (G : Grammar) {i a : ℕ} (hi : i < G.length) (h : G.getD i [] = [(a, 1)]) :
    eval G i = [a] := by
  rw [eval_eq_bodyEval G hi, h]
  simp [bodyEval, symEval]

theorem eval_of_isPrefix {G G' : Grammar} (h : G <+: G') {i : ℕ} (hi : i < G.length) :
    eval G' i = eval G i := by
  obtain ⟨rs, rfl⟩ := h
  exact eval_append_left _ _ hi

/-- The height of a rule body, given the heights `hs` of the earlier rules: one more than the larger
height of its nonterminals for a body of two nonterminals, and `0` otherwise. -/
def bodyHeight (hs : List ℕ) : List Sym → ℕ
  | [(y, 0), (z, 0)] => max (hs.getD y 0) (hs.getD z 0) + 1
  | _ => 0

/-- **The height of a rule** of a binary grammar: `0` for a rule that is empty or a letter, and one
more than the larger height of its two parts for a concatenation. -/
def height (G : Grammar) (x : ℕ) : ℕ := (ruleRec bodyHeight G).getD x 0

theorem height_of_isPrefix {G G' : Grammar} (h : G <+: G') {i : ℕ} (hi : i < G.length) :
    height G' i = height G i := by
  obtain ⟨rs, rfl⟩ := h
  exact getD_ruleRec_append bodyHeight G rs 0 hi

private theorem height_take (G : Grammar) {x y : ℕ} (hy : y < x) (hx : x ≤ G.length) :
    (ruleRec bodyHeight (G.take x)).getD y 0 = height G y :=
  (height_of_isPrefix (List.take_prefix x G) (by simp; omega)).symm

theorem height_letter (G : Grammar) {x a : ℕ} (hx : x < G.length) (h : G.getD x [] = [(a, 1)]) :
    height G x = 0 := by
  rw [height, getD_ruleRec bodyHeight G [] 0 hx, h, bodyHeight]
  simp

/-- **Binary grammars of height at most `H`** whose rule `0` is empty. -/
structure Shape (G : Grammar) (H : ℕ) : Prop where
  binary : Binary G
  length_pos : 0 < G.length
  rule_zero : G.getD 0 [] = []
  height_le : ∀ x < G.length, height G x ≤ H

theorem Shape.mono {G : Grammar} {H H' : ℕ} (h : Shape G H) (hH : H ≤ H') : Shape G H' :=
  ⟨h.1, h.2, h.3, fun x hx => (h.4 x hx).trans hH⟩

theorem Shape.eval_zero {G : Grammar} {H : ℕ} (h : Shape G H) : eval G 0 = [] := by
  rw [eval_eq_bodyEval G h.length_pos, h.rule_zero]
  rfl

private theorem Shape.height_zero {G : Grammar} {H : ℕ} (h : Shape G H) : height G 0 = 0 := by
  rw [height, getD_ruleRec bodyHeight G [] 0 h.length_pos, h.rule_zero]
  rfl

/-- `G'` is `G` followed by rules of two symbols each. -/
def PairExt (G G' : Grammar) : Prop := ∃ rs, G' = G ++ rs ∧ ∀ b ∈ rs, b.length = 2

theorem PairExt.isPrefix {G G' : Grammar} (h : PairExt G G') : G <+: G' :=
  let ⟨rs, h₁, _⟩ := h
  ⟨rs, h₁.symm⟩

theorem PairExt.trans {G₁ G₂ G₃ : Grammar} (h₁ : PairExt G₁ G₂) (h₂ : PairExt G₂ G₃) :
    PairExt G₁ G₃ := by
  obtain ⟨r₁, rfl, k₁⟩ := h₁
  obtain ⟨r₂, rfl, k₂⟩ := h₂
  exact ⟨r₁ ++ r₂, by simp, fun b hb => (List.mem_append.mp hb).elim (k₁ b) (k₂ b)⟩

/-! ### Reading strings from either end -/

/-- **The prefix or the suffix of length `ℓ`** of a string, for `pre` true and for `pre` false; the
whole string when it has at most `ℓ` letters. -/
def cut (pre : Bool) (ℓ : ℕ) (w : List ℕ) : List ℕ :=
  if pre then w.take ℓ else w.drop (w.length - ℓ)

-- `u` before `v` when strings are read from the left, and after it when they are read from the
-- right.
private def glue (pre : Bool) (u v : List ℕ) : List ℕ := if pre then u ++ v else v ++ u

private theorem glue_assoc (pre : Bool) (u v w : List ℕ) :
    glue pre (glue pre u v) w = glue pre u (glue pre v w) := by
  cases pre <;> simp [glue]

private theorem cut_of_length_le (pre : Bool) {ℓ : ℕ} {w : List ℕ} (h : w.length ≤ ℓ) :
    cut pre ℓ w = w := by
  cases pre
  · simp [cut, Nat.sub_eq_zero_of_le h]
  · simp [cut, List.take_of_length_le h]

private theorem cut_glue_of_le (pre : Bool) {ℓ : ℕ} {u : List ℕ} (v : List ℕ) (h : ℓ ≤ u.length) :
    cut pre ℓ (glue pre u v) = cut pre ℓ u := by
  cases pre
  · simp only [cut, glue, Bool.false_eq_true, ↓reduceIte, List.length_append]
    rw [Nat.add_sub_assoc h, List.drop_length_add_append]
  · simp [cut, glue, List.take_append_of_le_length h]

private theorem cut_glue_of_lt (pre : Bool) {ℓ : ℕ} {u : List ℕ} (v : List ℕ) (h : u.length < ℓ) :
    cut pre ℓ (glue pre u v) = glue pre u (cut pre (ℓ - u.length) v) := by
  cases pre
  · simp only [cut, glue, Bool.false_eq_true, ↓reduceIte, List.length_append]
    rw [List.drop_append_of_le_length (by omega)]
    congr 2
    omega
  · simp [cut, glue, List.take_append, List.take_of_length_le h.le]

-- The string of a list of rules, the last one of them first (read from the left or from the right).
private def spell (pre : Bool) (G : Grammar) : List ℕ → List ℕ
  | [] => []
  | x :: L => glue pre (spell pre G L) (eval G x)

private theorem spell_append_singleton (pre : Bool) (G : Grammar) (x : ℕ) : ∀ L : List ℕ,
    spell pre G (L ++ [x]) = glue pre (eval G x) (spell pre G L)
  | [] => by cases pre <;> simp [spell, glue]
  | y :: L => by
    rw [List.cons_append, spell, spell_append_singleton pre G x L, glue_assoc, spell]

/-! ### Descending to a prefix or a suffix -/

/-- The first nonterminal (for `pre` true) or the second one (for `pre` false) of a body of two
nonterminals. -/
def child (pre : Bool) (b : List Sym) : ℕ := (b.getD (cond pre 0 1) (0, 0)).1

/-- **One step of the descent to a prefix or a suffix.** A state `(x, ℓ, acc)` asks for the prefix
(for `pre` true) or the suffix (for `pre` false) of length `ℓ` of the string of rule `x`, to be
described by a list of rules put in front of the list `acc` of the rules already taken. The step
takes the rule `x` when its string is not longer than `ℓ`; otherwise it goes to the part of `x` in
which the prefix or suffix ends, taking the other part of `x` when that lies inside it. -/
def cutStep (pre : Bool) (G : Grammar) (ls : List ℕ) (s : ℕ × ℕ × List ℕ) : ℕ × ℕ × List ℕ :=
  if s.2.1 = 0 then s
  else if ls.getD s.1 0 ≤ s.2.1 then (s.1, 0, s.1 :: s.2.2)
  else if s.2.1 ≤ ls.getD (child pre (G.getD s.1 [])) 0 then (child pre (G.getD s.1 []), s.2)
  else (child (!pre) (G.getD s.1 []), s.2.1 - ls.getD (child pre (G.getD s.1 [])) 0,
    child pre (G.getD s.1 []) :: s.2.2)

/-- **A prefix or a suffix as a list of rules.** The strings of the rules in the list make up the
prefix (for `pre` true) or the suffix (for `pre` false) of length `ℓ` of the string of rule `x`; the
last rule of the list comes first in the prefix and last in the suffix. -/
def cutList (pre : Bool) (G : Grammar) (x ℓ : ℕ) : List ℕ :=
  ((cutStep pre G (lens G))^[G.length] (x, ℓ, [])).2.2

-- The height of the chain of concatenations built from a list of rules.
private def chainHeight (G : Grammar) : List ℕ → ℕ
  | [] => 0
  | z :: rest => rest.foldl (fun c x => max (height G x) c + 1) (height G z)

private theorem foldl_height_mono (G : Grammar) (L : List ℕ) {c c' : ℕ} (h : c ≤ c') :
    L.foldl (fun c x => max (height G x) c + 1) c ≤
      L.foldl (fun c x => max (height G x) c + 1) c' :=
  List.foldl_monotone (f := fun c x => max (height G x) c + 1)
    (fun _ _ _ h => Nat.succ_le_succ (max_le_max le_rfl h)) L h

private theorem Binary.exists_children {G : Grammar} (hG : Binary G) (pre : Bool) {x ℓ : ℕ}
    (hx : x < G.length) (h0 : ℓ ≠ 0) (hℓ : ℓ < (eval G x).length) :
    ∃ a b, a < x ∧ b < x ∧ child pre (G.getD x []) = a ∧ child (!pre) (G.getD x []) = b ∧
      eval G x = glue pre (eval G a) (eval G b) ∧
      height G x = max (height G a) (height G b) + 1 := by
  rcases hG x hx with h | ⟨a, h⟩ | ⟨y, z, hy, hz, h⟩
  · rw [eval_eq_bodyEval G hx, h] at hℓ
    simp [bodyEval] at hℓ
  · rw [eval_letter G hx h] at hℓ
    simp at hℓ
    omega
  have he : eval G x = eval G y ++ eval G z := by
    rw [eval_eq_bodyEval G hx, h, bodyEval, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, symEval_take G hy, symEval_take G hz]
  have hh : height G x = max (height G y) (height G z) + 1 := by
    rw [height, getD_ruleRec bodyHeight G [] 0 hx, h, bodyHeight, height_take G hy hx.le,
      height_take G hz hx.le]
  rw [h]
  cases pre
  · exact ⟨z, y, hz, hy, rfl, rfl, by simp [glue, he], by rw [hh, max_comm]⟩
  · exact ⟨y, z, hy, hz, rfl, rfl, by simp [glue, he], hh⟩

private theorem iterate_cutStep (pre : Bool) {G : Grammar} (hG : Binary G) :
    ∀ (f x ℓ : ℕ) (acc : List ℕ), x < f → x < G.length → (∀ y ∈ acc, y < G.length) →
      (∀ y ∈ ((cutStep pre G (lens G))^[f] (x, ℓ, acc)).2.2, y < G.length) ∧
        ((cutStep pre G (lens G))^[f] (x, ℓ, acc)).2.2.length ≤ acc.length + height G x + 1 ∧
        chainHeight G ((cutStep pre G (lens G))^[f] (x, ℓ, acc)).2.2 ≤
          acc.foldl (fun c y => max (height G y) c + 1) (height G x) ∧
        spell pre G ((cutStep pre G (lens G))^[f] (x, ℓ, acc)).2.2 =
          glue pre (spell pre G acc) (cut pre ℓ (eval G x))
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, x, ℓ, acc, hf, hx, hacc => by
    rw [Function.iterate_succ_apply]
    by_cases h0 : ℓ = 0
    · have e : cutStep pre G (lens G) (x, ℓ, acc) = (x, ℓ, acc) := by simp [cutStep, h0]
      rw [e, Function.iterate_fixed e]
      refine ⟨hacc, Nat.le_succ_of_le (Nat.le_add_right _ _), ?_,
        by cases pre <;> simp [glue, cut, h0]⟩
      rcases acc with _ | ⟨z, rest⟩
      · exact Nat.zero_le _
      · exact foldl_height_mono G rest ((le_max_left _ _).trans (Nat.le_succ _))
    by_cases hl : (eval G x).length ≤ ℓ
    · have e : cutStep pre G (lens G) (x, ℓ, acc) = (x, 0, x :: acc) := by
        simp only [cutStep, h0, getD_lens, hl, ↓reduceIte]
      rw [e, Function.iterate_fixed (by simp [cutStep])]
      refine ⟨by simpa using ⟨hx, hacc⟩, by simp only [List.length_cons]; omega, le_rfl, ?_⟩
      rw [spell, cut_of_length_le pre hl]
    obtain ⟨a, b, ha, hb, ca, cb, he, hh⟩ := hG.exists_children pre hx h0 (Nat.lt_of_not_le hl)
    by_cases hla : ℓ ≤ (eval G a).length
    · have e : cutStep pre G (lens G) (x, ℓ, acc) = (a, ℓ, acc) := by
        simp only [cutStep, h0, getD_lens, hl, ca, hla, ↓reduceIte]
      obtain ⟨i₁, i₂, i₃, i₄⟩ := iterate_cutStep pre hG f a ℓ acc (by omega) (by omega) hacc
      rw [e]
      exact ⟨i₁, by omega, i₃.trans (foldl_height_mono G acc (by omega)),
        by rw [i₄, he, cut_glue_of_le pre _ hla]⟩
    · have e : cutStep pre G (lens G) (x, ℓ, acc) = (b, ℓ - (eval G a).length, a :: acc) := by
        simp only [cutStep, h0, getD_lens, hl, ca, cb, hla, ↓reduceIte]
      obtain ⟨i₁, i₂, i₃, i₄⟩ := iterate_cutStep pre hG f b (ℓ - (eval G a).length) (a :: acc)
        (by omega) (by omega) (by simpa using ⟨by omega, hacc⟩)
      rw [e]
      refine ⟨i₁, by simp only [List.length_cons] at i₂; omega, ?_, ?_⟩
      · rw [hh]
        exact i₃
      · rw [i₄, spell, glue_assoc, he, cut_glue_of_lt pre _ (Nat.lt_of_not_le hla)]

/-! ### Chains of concatenations -/

/-- The body of two nonterminals: `x` before `y` for `pre` true, and `y` before `x` otherwise. -/
def pairBody (pre : Bool) (x y : ℕ) : List Sym := if pre then [(x, 0), (y, 0)] else [(y, 0), (x, 0)]

/-- The rule describing the first `k + 1` rules of `L` in the chain that `chain` appends to a
grammar of `N` rules: the first rule of `L` for `k = 0`, and the `k`-th new rule otherwise. -/
def chainIdx (N : ℕ) (L : List ℕ) (k : ℕ) : ℕ := if k = 0 then L.headD 0 else N + k - 1

/-- **A chain of concatenations.** Rules to append to a grammar of `N` rules: the first of them
concatenates the first two rules of `L`, and every later one the new rule before it and the next
rule of `L`, which goes to the left for `pre` true and to the right otherwise. The second component
is the index of the last rule of the chain, which is the rule in `L` when `L` has only one. -/
def chain (pre : Bool) (N : ℕ) (L : List ℕ) : Grammar × ℕ :=
  (L.tail.zipIdx.map fun p => pairBody pre p.1 (chainIdx N L p.2), chainIdx N L L.tail.length)

private theorem chain_append_singleton (pre : Bool) (N x : ℕ) {L : List ℕ} (hL : L ≠ []) :
    chain pre N (L ++ [x]) = ((chain pre N L).1 ++ [pairBody pre x (chain pre N L).2],
      N + (chain pre N L).1.length) := by
  obtain ⟨z, rest, rfl⟩ := List.exists_cons_of_ne_nil hL
  simp [chain, chainIdx, List.zipIdx_append]

private theorem eval_append_pairBody (pre : Bool) (G : Grammar) (x y : ℕ) :
    eval (G ++ [pairBody pre x y]) G.length = glue pre (eval G x) (eval G y) := by
  rw [eval_snoc_self]
  cases pre <;> simp [pairBody, glue, bodyEval, symEval_nt]

private theorem height_append_pairBody (pre : Bool) (G : Grammar) (x y : ℕ) :
    height (G ++ [pairBody pre x y]) G.length = max (height G x) (height G y) + 1 := by
  rw [height, getD_ruleRec_snoc]
  cases pre
  · rw [max_comm]; rfl
  · rfl

private theorem Binary.append_pairBody {G : Grammar} (hG : Binary G) (pre : Bool) {x y : ℕ}
    (hx : x < G.length) (hy : y < G.length) : Binary (G ++ [pairBody pre x y]) :=
  hG.append fun i hi => by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    cases pre
    · exact Or.inr (Or.inr ⟨y, x, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, y, by omega, by omega, rfl⟩)

private theorem chain_spec (pre : Bool) {G : Grammar} (hG : Binary G) {z : ℕ} (hz : z < G.length) :
    ∀ rest : List ℕ, (∀ x ∈ rest, x < G.length) →
      Binary (G ++ (chain pre G.length (z :: rest)).1) ∧
        (chain pre G.length (z :: rest)).1.length = rest.length ∧
        (∀ b ∈ (chain pre G.length (z :: rest)).1, b.length = 2) ∧
        (chain pre G.length (z :: rest)).2 < G.length + rest.length ∧
        eval (G ++ (chain pre G.length (z :: rest)).1) (chain pre G.length (z :: rest)).2 =
          spell pre G (z :: rest) ∧
        height (G ++ (chain pre G.length (z :: rest)).1) (chain pre G.length (z :: rest)).2 =
          chainHeight G (z :: rest) ∧
        ∀ i < G.length + rest.length, G.length ≤ i →
          height (G ++ (chain pre G.length (z :: rest)).1) i ≤ chainHeight G (z :: rest) := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨by simpa [chain] using hG, rfl, by simp [chain], by simpa [chain, chainIdx] using hz,
      ?_, ?_, fun i h₁ h₂ => absurd h₁ (by simpa using h₂)⟩
    · cases pre <;> simp [chain, chainIdx, spell, glue]
    · simp [chain, chainIdx, chainHeight]
  | append_singleton rest x ih =>
    intro h
    obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇⟩ := ih fun y hy => h y (by simp [hy])
    have hx : x < G.length := h x (by simp)
    rw [← List.cons_append, chain_append_singleton pre _ _ (List.cons_ne_nil z rest)]
    set rr := chain pre G.length (z :: rest)
    have hlen : (G ++ rr.1).length = G.length + rr.1.length := List.length_append
    have hx' : x < (G ++ rr.1).length := by omega
    have hch : chainHeight G (z :: rest ++ [x]) =
        max (height G x) (chainHeight G (z :: rest)) + 1 := by
      simp [chainHeight, List.foldl_append]
    have hhx : height (G ++ rr.1) x = height G x := height_of_isPrefix (List.prefix_append _ _) hx
    have hnew := height_append_pairBody pre (G ++ rr.1) x rr.2
    rw [hhx, i₆, ← hch, hlen] at hnew
    refine ⟨?_, by simp [i₂], fun b hb => ?_, by simp [i₂], ?_, ?_, fun i h₁ h₂ => ?_⟩
    · rw [← List.append_assoc]
      exact i₁.append_pairBody pre hx' (by omega)
    · rcases List.mem_append.mp hb with hb | hb
      · exact i₃ b hb
      · rw [List.mem_singleton.mp hb]
        cases pre <;> rfl
    · rw [← List.append_assoc, ← hlen, eval_append_pairBody, i₅,
        eval_append_left _ _ hx, ← spell_append_singleton, List.cons_append]
    · rw [← List.append_assoc, hnew]
    · rw [← List.append_assoc]
      simp only [List.length_append, List.length_singleton] at h₁
      by_cases hi : i < G.length + rest.length
      · rw [height_of_isPrefix (List.prefix_append _ _) (by omega)]
        have := i₇ i hi h₂
        omega
      · obtain rfl : i = G.length + rr.1.length := by omega
        exact hnew.le

/-- **Appending a prefix or a suffix.** The grammar `G` followed by rules for the prefix (for `pre`
true) or the suffix (for `pre` false) of length `ℓ` of the string of rule `x`, with the index of the
rule describing it. Rule `0` of `G` is to be empty. -/
def addCut (pre : Bool) (G : Grammar) (x ℓ : ℕ) : Grammar × ℕ :=
  (G ++ (chain pre G.length (cutList pre G x ℓ)).1, (chain pre G.length (cutList pre G x ℓ)).2)

theorem addCut_spec (pre : Bool) {G : Grammar} {H : ℕ} (hG : Shape G H) {x : ℕ} (hx : x < G.length)
    (ℓ : ℕ) :
    Shape (addCut pre G x ℓ).1 H ∧ PairExt G (addCut pre G x ℓ).1 ∧
      (addCut pre G x ℓ).2 < (addCut pre G x ℓ).1.length ∧
      height (addCut pre G x ℓ).1 (addCut pre G x ℓ).2 ≤ height G x ∧
      (addCut pre G x ℓ).1.length ≤ G.length + height G x ∧
      eval (addCut pre G x ℓ).1 (addCut pre G x ℓ).2 = cut pre ℓ (eval G x) := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := iterate_cutStep pre hG.binary G.length x ℓ [] hx hx (by simp)
  rw [← cutList] at l₁ l₂ l₃ l₄
  have hsp : glue pre (spell pre G []) (cut pre ℓ (eval G x)) = cut pre ℓ (eval G x) := by
    cases pre <;> simp [spell, glue]
  rw [hsp] at l₄
  unfold addCut
  rcases hL : cutList pre G x ℓ with _ | ⟨z, rest⟩
  · rw [hL] at l₄
    have e : chain pre G.length [] = ([], 0) := rfl
    rw [e]
    simp only [List.append_nil]
    exact ⟨hG, ⟨[], by simp, by simp⟩, hG.length_pos, by rw [hG.height_zero]; exact Nat.zero_le _,
      Nat.le_add_right _ _, by rw [hG.eval_zero, ← l₄]; rfl⟩
  · rw [hL] at l₁ l₂ l₃ l₄
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := chain_spec pre hG.binary (l₁ z (by simp)) rest
      fun y hy => l₁ y (by simp [hy])
    have hh : chainHeight G (z :: rest) ≤ height G x := l₃
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at l₂
    refine ⟨⟨c₁, by simp; have := hG.length_pos; omega, ?_, fun i hi => ?_⟩, ⟨_, rfl, c₃⟩, ?_,
      c₆.le.trans hh, ?_, c₅.trans l₄⟩
    · rw [List.getD_append _ _ _ _ hG.length_pos, hG.rule_zero]
    · rw [List.length_append, c₂] at hi
      by_cases hiG : i < G.length
      · rw [height_of_isPrefix (List.prefix_append _ _) hiG]
        exact hG.height_le i hiG
      · exact (c₇ i hi (Nat.le_of_not_lt hiG)).trans (hh.trans (hG.height_le x hx))
    · rw [List.length_append, c₂]
      exact c₄
    · rw [List.length_append, c₂]
      omega

/-- **Appending a prefix followed by a suffix.** The grammar `G` followed by rules for the
concatenation of the prefix of length `i` of the string of rule `x` and the suffix of length `j` of
the string of rule `y`, with the index of the rule describing it. Rule `0` of `G` is to be empty. -/
def addJoin (G : Grammar) (x i y j : ℕ) : Grammar × ℕ :=
  let p := addCut true G x i
  let s := addCut false p.1 y j
  (s.1 ++ [[(p.2, 0), (s.2, 0)]], s.1.length)

theorem addJoin_spec {G : Grammar} {H : ℕ} (hG : Shape G (H + 1)) {x y : ℕ} (hx : x < G.length)
    (hy : y < G.length) (hhx : height G x ≤ H) (hhy : height G y ≤ H) (i j : ℕ) :
    Shape (addJoin G x i y j).1 (H + 1) ∧ PairExt G (addJoin G x i y j).1 ∧
      (addJoin G x i y j).2 < (addJoin G x i y j).1.length ∧
      (addJoin G x i y j).1.length ≤ G.length + 2 * H + 1 ∧
      eval (addJoin G x i y j).1 (addJoin G x i y j).2 =
        (eval G x).take i ++ (eval G y).drop ((eval G y).length - j) := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := addCut_spec true hG hx i
  have hy' : y < (addCut true G x i).1.length := lt_of_lt_of_le hy p₂.isPrefix.length_le
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := addCut_spec false p₁ hy' j
  rw [height_of_isPrefix p₂.isPrefix hy] at s₄ s₅
  rw [eval_of_isPrefix p₂.isPrefix hy] at s₆
  rw [← height_of_isPrefix s₂.isPrefix p₃] at p₄
  rw [← eval_of_isPrefix s₂.isPrefix p₃] at p₆
  have hp : (addCut true G x i).2 < (addCut false (addCut true G x i).1 y j).1.length :=
    lt_of_lt_of_le p₃ s₂.isPrefix.length_le
  have e : addJoin G x i y j = ((addCut false (addCut true G x i).1 y j).1 ++
      [pairBody true (addCut true G x i).2 (addCut false (addCut true G x i).1 y j).2],
      (addCut false (addCut true G x i).1 y j).1.length) := rfl
  rw [e]
  refine ⟨⟨s₁.binary.append_pairBody true hp s₃, by simp, ?_, fun k hk => ?_⟩,
    (p₂.trans s₂).trans ⟨_, rfl, by simp [pairBody]⟩, by simp, ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ s₁.length_pos, s₁.rule_zero]
  · by_cases hk' : k < (addCut false (addCut true G x i).1 y j).1.length
    · rw [height_of_isPrefix (List.prefix_append _ _) hk']
      exact s₁.height_le k hk'
    · obtain rfl : k = (addCut false (addCut true G x i).1 y j).1.length := by
        simp at hk; omega
      rw [height_append_pairBody]
      omega
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [eval_append_pairBody, p₆, s₆]
    simp [glue, cut]

end Cslib.Complexity.StraightLine
