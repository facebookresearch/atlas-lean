/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Moving letters out of rules
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Join

/-!
# Moving letters out of rules

Recompression moves letters from the ends of the strings of rules to the places where the rules are
used. `popGrammar S R G` processes the rules of `G` in order. Each nonterminal of an earlier rule is
replaced by the letters taken from the start of that rule, the rule itself (when its new body is not
empty) and the letters taken from its end. The scheme `S` then joins symbols of the new body and,
for the rules below `R`, says which letters are taken from its start and its end. The rules from `R`
on keep their strings (`eval_popGrammar`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-! ### Taking letters from the ends of a body -/

/-- The first symbol of a body when it is a letter symbol whose letter satisfies `p`, as a list, and
the rest of the body. -/
def popFirst (p : ℕ → Bool) : List Sym → List Sym × List Sym
  | [] => ([], [])
  | s :: b => if s.2 ≠ 0 ∧ p s.1 = true then ([s], b) else ([], s :: b)

/-- The data of a processed rule: its new body and the letter symbols taken from its start and its
end. -/
abbrev PopData := List Sym × List Sym × List Sym

/-- **Taking letters from both ends of a body**: its first symbol, when it is a letter symbol whose
letter satisfies `p`, and then its last symbol, when it is a letter symbol whose letter satisfies
`q`. -/
def trim (p q : ℕ → Bool) (b : List Sym) : PopData :=
  ((popFirst q (popFirst p b).2.reverse).2.reverse, (popFirst p b).1,
    (popFirst q (popFirst p b).2.reverse).1)

/-- All symbols of the data of a processed rule, in order. -/
def allSyms (x : PopData) : List Sym := x.2.1 ++ x.1 ++ x.2.2

/-- What is taken from an end of a body whose symbol at this end is `o`: a letter symbol whose
letter satisfies `p`, or nothing when `o` is no such symbol. -/
def Taken (p : ℕ → Bool) (l : List Sym) (o : Option Sym) : Prop :=
  (∃ s, l = [s] ∧ s.2 ≠ 0 ∧ p s.1 = true) ∨ l = [] ∧ ∀ s ∈ o, s.2 ≠ 0 → p s.1 = false

private theorem popFirst_cons (p : ℕ → Bool) (s : Sym) (b : List Sym) :
    popFirst p (s :: b) = if s.2 ≠ 0 ∧ p s.1 = true then ([s], b) else ([], s :: b) := rfl

private theorem popFirst_spec (p : ℕ → Bool) (b : List Sym) :
    (popFirst p b).1 ++ (popFirst p b).2 = b ∧ Taken p (popFirst p b).1 b.head? := by
  rcases b with _ | ⟨s, b⟩
  · exact ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩
  · rw [popFirst_cons]
    split_ifs with h
    · exact ⟨rfl, Or.inl ⟨s, rfl, h⟩⟩
    · refine ⟨rfl, Or.inr ⟨rfl, fun t ht h0 => ?_⟩⟩
      obtain rfl : s = t := by simpa using ht
      simpa [h0] using h

theorem trim_spec (p q : ℕ → Bool) (b : List Sym) :
    allSyms (trim p q b) = b ∧ Taken p (trim p q b).2.1 b.head? ∧
      Taken q (trim p q b).2.2 ((trim p q b).1 ++ (trim p q b).2.2).getLast? := by
  obtain ⟨h₁, h₂⟩ := popFirst_spec p b
  obtain ⟨h₃, h₄⟩ := popFirst_spec q (popFirst p b).2.reverse
  have h₅ : (trim p q b).1 ++ (trim p q b).2.2 = (popFirst p b).2 := by
    have h : (trim p q b).2.2.reverse = (trim p q b).2.2 := by
      rcases h₄ with ⟨s, hs, -⟩ | ⟨hs, -⟩ <;> simp [trim, hs]
    rw [← List.reverse_reverse (popFirst p b).2, ← h₃, List.reverse_append]
    exact congrArg _ h.symm
  refine ⟨?_, h₂, ?_⟩
  · rw [allSyms, List.append_assoc, h₅]
    exact h₁
  · rw [h₅, ← List.head?_reverse]
    exact h₄

/-! ### Processing the rules of a grammar -/

/-- **Schemes of a phase of recompression**: `pre` joins the symbols of a body before letters are
taken from its ends, `first` and `last` say which letters are taken from the start and from the end
of a body, and `join` joins the symbols of the bodies that remain. -/
structure Scheme where
  /-- The joiner used before letters are taken from the ends of a body. -/
  pre : Joiner
  /-- The letters taken from the start of a body. -/
  first : ℕ → Bool
  /-- The letters taken from the end of a body. -/
  last : ℕ → Bool
  /-- The joiner used on the bodies that remain. -/
  join : Joiner

/-- **Expanding a symbol**, given the data `acc` of the earlier rules: a nonterminal of an earlier
rule becomes the letters taken from its start, itself when its new body is not empty, and the
letters taken from its end; a nonterminal of a later rule disappears; a letter symbol stays. -/
def expandSym (acc : List PopData) (s : Sym) : List Sym :=
  if s.2 = 0 then
    if s.1 < acc.length then
      (acc.getD s.1 ([], [], [])).2.1 ++
        (if (acc.getD s.1 ([], [], [])).1 = [] then [] else [s]) ++
        (acc.getD s.1 ([], [], [])).2.2
    else []
  else [s]

/-- **Processing one rule** with body `b`, given the data `acc` of the earlier rules: expand the
body, join its symbols and, for a rule below `R`, take letters from its ends. -/
def popRule (S : Scheme) (R : ℕ) (acc : List PopData) (b : List Sym) : PopData :=
  if acc.length < R then trim S.first S.last (joinAll S.pre (b.flatMap (expandSym acc)))
  else (joinAll S.pre (b.flatMap (expandSym acc)), [], [])

/-- **Moving letters out of the rules of a grammar**: the data of all rules, processed in order. -/
def popData (S : Scheme) (R : ℕ) (G : Grammar) : List PopData := ruleRec (popRule S R) G

/-- **The grammar left after moving letters out of rules**: the new bodies of all rules. -/
def popGrammar (S : Scheme) (R : ℕ) (G : Grammar) : Grammar := (popData S R G).map (·.1)

theorem popData_snoc (S : Scheme) (R : ℕ) (G : Grammar) (b : List Sym) :
    popData S R (G ++ [b]) = popData S R G ++ [popRule S R (popData S R G) b] :=
  ruleRec_snoc _ G b

theorem length_popData (S : Scheme) (R : ℕ) (G : Grammar) : (popData S R G).length = G.length :=
  length_ruleRec _ G

theorem length_popGrammar (S : Scheme) (R : ℕ) (G : Grammar) :
    (popGrammar S R G).length = G.length := by
  simp [popGrammar, length_popData]

theorem allSyms_popRule (S : Scheme) (R : ℕ) (acc : List PopData) (b : List Sym) :
    allSyms (popRule S R acc b) = joinAll S.pre (b.flatMap (expandSym acc)) := by
  unfold popRule
  split_ifs
  · exact (trim_spec _ _ _).1
  · simp [allSyms]

/-- Data with at most one symbol taken from each end, all of them letter symbols. -/
def SmallEnds (x : PopData) : Prop :=
  x.2.1.length ≤ 1 ∧ x.2.2.length ≤ 1 ∧ ∀ s ∈ x.2.1 ++ x.2.2, s.2 ≠ 0

private theorem Taken.small {p : ℕ → Bool} {l : List Sym} {o : Option Sym} (h : Taken p l o) :
    l.length ≤ 1 ∧ ∀ s ∈ l, s.2 ≠ 0 := by
  rcases h with ⟨s, rfl, h, -⟩ | ⟨rfl, -⟩
  · exact ⟨le_rfl, by simpa using h⟩
  · exact ⟨Nat.zero_le _, by simp⟩

private theorem smallEnds_popRule (S : Scheme) (R : ℕ) (acc : List PopData) (b : List Sym) :
    SmallEnds (popRule S R acc b) := by
  unfold popRule
  split_ifs
  · obtain ⟨-, h₁, h₂⟩ := trim_spec S.first S.last (joinAll S.pre (b.flatMap (expandSym acc)))
    exact ⟨h₁.small.1, h₂.small.1, fun s hs =>
      (List.mem_append.mp hs).elim (h₁.small.2 s) (h₂.small.2 s)⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩

theorem smallEnds_popData (S : Scheme) (R : ℕ) (G : Grammar) :
    ∀ x ∈ popData S R G, SmallEnds x := by
  induction G using List.reverseRecOn with
  | nil => simp [popData, ruleRec]
  | append_singleton G b ih =>
    rw [popData_snoc]
    exact fun x hx => (List.mem_append.mp hx).elim (ih x) fun h =>
      List.mem_singleton.mp h ▸ smallEnds_popRule S R _ b

private theorem mem_expandSym {acc : List PopData} {s t : Sym} (h : t ∈ expandSym acc s) :
    t = s ∨ ∃ x ∈ acc, t ∈ x.2.1 ++ x.2.2 := by
  unfold expandSym at h
  split_ifs at h with h0 hx hb
  · exact Or.inr ⟨_, List.getD_eq_getElem acc _ hx ▸ List.getElem_mem hx, by simpa using h⟩
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr ⟨_, List.getD_eq_getElem acc _ hx ▸ List.getElem_mem hx,
          List.mem_append_left _ h⟩
      · exact Or.inl (List.mem_singleton.mp h)
    · exact Or.inr ⟨_, List.getD_eq_getElem acc _ hx ▸ List.getElem_mem hx,
        List.mem_append_right _ h⟩
  · simp at h
  · exact Or.inl (List.mem_singleton.mp h)

/-- **Every property of symbols kept by joining** passes from the symbols of a grammar to the
symbols of the processed rules. -/
theorem forall_mem_popData {S : Scheme} {R : ℕ} {P : Sym → Prop}
    (hP : ∀ s t, S.pre.test s t = true → P s → P t → P (S.pre.glue s t)) {G : Grammar}
    (hG : ∀ b ∈ G, ∀ s ∈ b, P s) : ∀ x ∈ popData S R G, ∀ s ∈ allSyms x, P s := by
  induction G using List.reverseRecOn with
  | nil => simp [popData, ruleRec]
  | append_singleton G b ih =>
    rw [popData_snoc]
    have ih := ih fun b' hb' => hG b' (by simp [hb'])
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.mp hx, allSyms_popRule]
      refine forall_mem_joinAll hP fun s hs => ?_
      obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
      rcases mem_expandSym hs with rfl | ⟨y, hy, hs⟩
      · exact hG b (by simp) s ht
      · refine ih y hy s ?_
        rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hs)
        · exact List.mem_append_right _ hs

/-! ### The strings of the new rules -/

/-- **Exact joiners** join letter powers into the letter power of the whole string. -/
structure Joiner.Exact (j : Joiner) : Prop extends j.Proper where
  replicate : ∀ {s t}, j.test s t = true →
    List.replicate (j.glue s t).2 (j.glue s t).1 =
      List.replicate s.2 s.1 ++ List.replicate t.2 t.1

private theorem flatMap_symStr_joinAll {j : Joiner} (hj : j.Exact) (G : Grammar) : ∀ b : List Sym,
    (joinAll j b).flatMap (symStr G) = b.flatMap (symStr G)
  | [] => rfl
  | s :: b => by
    have ih := flatMap_symStr_joinAll hj G b
    rw [joinAll_cons, List.flatMap_cons, ← ih]
    rcases joinAll j b with _ | ⟨t, m⟩
    · simp [joinCons]
    · rw [joinCons_cons]
      split_ifs with h
      · rw [List.flatMap_cons, List.flatMap_cons, symStr_letter _ (hj.glue_ne h), hj.replicate h,
          symStr_letter _ (hj.fst_ne h), symStr_letter _ (hj.snd_ne h), List.append_assoc]
      · rw [List.flatMap_cons]

private theorem flatMap_symStr_append {G : Grammar} (H : Grammar) {l : List Sym}
    (hl : ∀ s ∈ l, s.2 = 0 → s.1 < G.length) :
    l.flatMap (symStr (G ++ H)) = l.flatMap (symStr G) :=
  List.flatMap_congr fun s hs => symStr_append H (hl s hs)

theorem expandSym_append {acc : List PopData} (x : PopData) {k : ℕ} (hk : k < acc.length) :
    expandSym (acc ++ [x]) (k, 0) = expandSym acc (k, 0) := by
  simp only [expandSym, List.length_append, List.length_singleton, hk, Nat.lt_succ_of_lt hk,
    ↓reduceIte, List.getD_append _ _ _ _ hk]

private theorem flatMap_expandSym {acc : List PopData} {k : ℕ} (hk : k < acc.length) :
    (expandSym acc (k, 0)).flatMap (symStr (acc.map (·.1))) =
      (acc.getD k ([], [], [])).2.1.flatMap (symStr (acc.map (·.1))) ++ eval (acc.map (·.1)) k ++
        (acc.getD k ([], [], [])).2.2.flatMap (symStr (acc.map (·.1))) := by
  simp only [expandSym, hk, ↓reduceIte, List.flatMap_append]
  congr 2
  split_ifs with h
  · rw [eval_eq_bodyEval _ (by simpa using hk)]
    have : (acc.map (·.1)).getD k [] = [] := by
      rw [← h]
      simp [List.getD_eq_getElem?_getD, hk]
    rw [this]
    rfl
  · rw [List.flatMap_singleton, symStr_nt]

theorem expandSym_lt {acc : List PopData} (hacc : ∀ x ∈ acc, SmallEnds x) {s t : Sym}
    (hs : t ∈ expandSym acc s) (h0 : t.2 = 0) : t = s ∧ s.1 < acc.length := by
  rcases mem_expandSym hs with rfl | ⟨x, hx, ht⟩
  · refine ⟨rfl, ?_⟩
    by_contra hlt
    simp [expandSym, h0, hlt] at hs
  · exact absurd h0 ((hacc x hx).2.2 t ht)

private theorem flatMap_allSyms {S : Scheme} (hS : S.pre.Exact) {R : ℕ} {G : Grammar}
    (h : ∀ k < G.length, (expandSym (popData S R G) (k, 0)).flatMap (symStr (popGrammar S R G)) =
      eval G k) (b : List Sym) :
    (allSyms (popRule S R (popData S R G) b)).flatMap (symStr (popGrammar S R G)) =
      bodyEval (evals G) b := by
  rw [allSyms_popRule, flatMap_symStr_joinAll hS, List.flatMap_assoc]
  refine List.flatMap_congr fun s _ => ?_
  by_cases h0 : s.2 = 0
  · obtain ⟨y, ℓ⟩ := s
    obtain rfl : ℓ = 0 := h0
    rw [symEval_nt]
    by_cases hy : y < G.length
    · exact h y hy
    · rw [eval_of_length_le (Nat.le_of_not_lt hy)]
      simp [expandSym, length_popData, hy]
  · simp [expandSym, h0, symStr, symEval]

-- The expansion of a nonterminal keeps its string.
private theorem flatMap_expandSym_popData {S : Scheme} (hS : S.pre.Exact) (R : ℕ) (G : Grammar) :
    ∀ k < G.length, (expandSym (popData S R G) (k, 0)).flatMap (symStr (popGrammar S R G)) =
      eval G k := by
  induction G using List.reverseRecOn with
  | nil => exact fun k hk => absurd hk (Nat.not_lt_zero _)
  | append_singleton G b ih =>
    have hb := flatMap_allSyms hS ih b
    unfold popGrammar at ih hb ⊢
    have hsmall := smallEnds_popData S R G
    have hlen := length_popData S R G
    rw [popData_snoc]
    set acc := popData S R G
    set x := popRule S R acc b
    have hmap : (acc ++ [x]).map (·.1) = acc.map (·.1) ++ [x.1] := by simp
    intro k hk
    by_cases hkG : k < G.length
    · rw [expandSym_append x (by omega), hmap, flatMap_symStr_append _ fun s hs h0 => by
        obtain ⟨rfl, h⟩ := expandSym_lt hsmall hs h0
        simpa using h, ih k hkG, eval_append_left _ _ hkG]
    · obtain rfl : k = G.length := by simp at hk; omega
      have hx : (acc ++ [x]).getD G.length ([], [], []) = x := by simp [← hlen]
      have hend : ∀ l : List Sym, (∀ s ∈ l, s ∈ x.2.1 ++ x.2.2) →
          l.flatMap (symStr (acc.map (·.1) ++ [x.1])) = l.flatMap (symStr (acc.map (·.1))) :=
        fun l hl => flatMap_symStr_append _ fun s hs h0 =>
          absurd h0 ((smallEnds_popRule S R acc b).2.2 s (hl s hs))
      have he : eval (acc.map (·.1) ++ [x.1]) G.length = x.1.flatMap (symStr (acc.map (·.1))) := by
        have := eval_snoc_self (acc.map (·.1)) x.1
        rwa [List.length_map, hlen] at this
      rw [flatMap_expandSym (by simp [hlen]), hx, hmap, hend _ (fun s => List.mem_append_left _),
        hend _ (fun s => List.mem_append_right _), he, ← List.flatMap_append,
        ← List.flatMap_append, ← allSyms, hb, eval_snoc_self]

/-- **The exponents in the data of a processed rule** are at most the length of the string of the
rule. -/
theorem snd_le_length_eval {S : Scheme} (hS : S.pre.Exact) {R : ℕ} {G : Grammar} {k : ℕ}
    (hk : k < G.length) {s : Sym} (hs : s ∈ allSyms ((popData S R G).getD k ([], [], []))) :
    s.2 ≤ (eval G k).length := by
  have h : (popData S R G).getD k ([], [], []) =
      popRule S R (popData S R (G.take k)) (G.getD k []) := getD_ruleRec _ G [] _ hk
  rw [h] at hs
  rw [eval_eq_bodyEval G hk,
    ← flatMap_allSyms hS (flatMap_expandSym_popData hS R (G.take k)) (G.getD k [])]
  by_cases h0 : s.2 = 0
  · omega
  · have := (List.sublist_flatten_of_mem (List.mem_map_of_mem
      (f := symStr (popGrammar S R (G.take k))) hs)).length_le
    rwa [symStr_letter _ h0, List.length_replicate] at this

/-- **The rules from `R` on keep their strings.** -/
theorem eval_popGrammar {S : Scheme} (hS : S.pre.Exact) {R k : ℕ} (G : Grammar) (hk : R ≤ k) :
    eval (popGrammar S R G) k = eval G k := by
  by_cases hkG : k < G.length
  · have hkl : k < (popData S R G).length := by rwa [length_popData]
    rw [← flatMap_expandSym_popData hS R G k hkG, popGrammar, flatMap_expandSym hkl]
    have h : (popData S R G).getD k ([], [], []) =
        popRule S R (popData S R (G.take k)) (G.getD k []) := getD_ruleRec _ G [] _ hkG
    have hR : ¬(popData S R (G.take k)).length < R := by
      rw [length_popData, List.length_take]
      omega
    rw [h, popRule, ite_eq_right hR]
    simp
  · rw [eval_of_length_le (G := G) (by omega),
      eval_of_length_le (by rw [length_popGrammar]; omega)]

end Cslib.Complexity.StraightLine.Recompression
