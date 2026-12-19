/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Ambiguity
public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Basic

/-! # Three ordered blocks with an additive final exponent -/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Three blocks with an additive exponent.** For terminals $a,b,c$, take the words
$a^i b^j c^{i+j}$ for natural numbers $i,j$. The terminal choices may coincide.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5,
Exercise 1(l), p. 19 of Lecture 5 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question asks for a grammar over the three distinct symbols 0, 1 and 2. The language with
arbitrary letters, possibly equal, is defined here. -/
def threeRunSumLanguage (a b c : α) : Language α :=
  {w | ∃ i j : ℕ, w = List.replicate i a ++ List.replicate j b ++ List.replicate (i + j) c}

/-- **Two phases of terminal pairing.** In this CFG the start symbol $S$ has the alternatives
$aSc$ and $T$; the other nonterminal $T$ has alternatives $bTc$ and $\varepsilon$.

Source: Grammar chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
28 December 2018, Lecture 5, Exercise 1(l), p. 19 of Lecture 5 (PDF p. 100). -/
abbrev threeRunSumGrammar [DecidableEq α] (a b c : α) : ContextFreeGrammar α where
  NT := Bool
  initial := false
  rules := {⟨false, [.terminal a, .nonterminal false, .terminal c]⟩, ⟨false, [.nonterminal true]⟩,
    ⟨true, [.terminal b, .nonterminal true, .terminal c]⟩, ⟨true, []⟩}

private abbrev pairRule (q : Bool) (a c : α) : ContextFreeRule α Bool :=
  ⟨q, [.terminal a, .nonterminal q, .terminal c]⟩

private abbrev changePhase : ContextFreeRule α Bool := ⟨false, [.nonterminal true]⟩
private abbrev finish : ContextFreeRule α Bool := ⟨true, []⟩

private def phase (a b c : α) : Bool → Language α
  | false => threeRunSumLanguage a b c
  | true => {w | ∃ j, w = List.replicate j b ++ List.replicate j c}

private theorem pair_eval (V : Bool → Language α) (q : Bool) (a c : α)
    (hw : ∀ w ∈ V q, a :: w ++ [c] ∈ V q) : evalForm V (pairRule q a c).output ≤ V q := by
  intro w h
  change w ∈ ({[a]} : Language α) * (V q * ({[c]} * 1)) at h
  rw [mul_one] at h
  obtain ⟨_, rfl, _, ht, rfl⟩ := Language.mem_mul.mp h
  obtain ⟨u, hu, _, rfl, rfl⟩ := Language.mem_mul.mp ht
  exact hw u hu

private theorem phase_sound [DecidableEq α] (a b c : α) :
    IsValuation (threeRunSumGrammar a b c) (phase a b c) := by
  intro r hr
  simp only [threeRunSumGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · apply pair_eval
    rintro _ ⟨i, j, rfl⟩
    refine ⟨i + 1, j, ?_⟩
    rw [show i + 1 + j = (i + j) + 1 by omega, List.replicate_succ (a := a),
      List.replicate_succ' (a := c)]
    simp [List.append_assoc]
  · simp only [evalForm_cons, evalSymbol_nonterminal, evalForm_nil, mul_one]
    rintro _ ⟨j, rfl⟩
    exact ⟨0, j, by simp⟩
  · apply pair_eval
    rintro _ ⟨j, rfl⟩
    refine ⟨j + 1, ?_⟩
    rw [List.replicate_succ (a := b), List.replicate_succ' (a := c)]
    simp [List.append_assoc]
  · rintro w (rfl : w = [])
    exact ⟨0, rfl⟩

private theorem repeat_pair {g : ContextFreeGrammar α} {q : g.NT} {a c : α} {w : List α}
    (hr : ⟨q, [.terminal a, .nonterminal q, .terminal c]⟩ ∈ g.rules)
    (h : Yields g [.nonterminal q] w) (n : ℕ) :
    Yields g [.nonterminal q] (List.replicate n a ++ w ++ List.replicate n c) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hs := yields_of_rule hr (.terminal a (ih.append (.terminal c .nil)))
    rw [List.replicate_succ (a := a), List.replicate_succ' (a := c)]
    simpa [List.append_assoc] using hs

/-- **Exact language of the additive-block grammar.** The terminal language is precisely
$\{a^i b^j c^{i+j}:i,j\in\mathbb N\}$, without distinctness assumptions on the letters.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5,
Exercise 1(l), p. 19 of Lecture 5 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise requests a ternary grammar, not a particular set of productions. Soundness and
completeness of the two-phase grammar for arbitrary letters are proved here. -/
theorem threeRunSumGrammar_language [DecidableEq α] (a b c : α) :
    (threeRunSumGrammar a b c).language = threeRunSumLanguage a b c := by
  apply le_antisymm (language_le_of_valuation (phase_sound a b c))
  rintro _ ⟨i, j, rfl⟩
  let g := threeRunSumGrammar a b c
  have he : Yields g [.nonterminal true] [] :=
    yields_of_rule (g := g) (r := finish) (by simp [g, threeRunSumGrammar, finish]) .nil
  have ht := repeat_pair (a := b) (c := c) (by simp [g, threeRunSumGrammar]) he j
  have hs := yields_of_rule (g := g) (r := changePhase)
    (by simp [g, threeRunSumGrammar, changePhase]) ht
  have ho := repeat_pair (a := a) (c := c) (by simp [g, threeRunSumGrammar]) hs i
  apply mem_language_iff_yields.mpr
  simpa only [List.append_nil, Nat.add_comm i j, List.replicate_add j i, List.append_assoc] using ho

private theorem middle_suffix_iff {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (n k : ℕ) :
    List.replicate (n + 1) b ++ List.replicate k c ∈ threeRunSumLanguage a b c ↔ k = n + 1 := by
  classical
  constructor
  · rintro ⟨i, j, he⟩
    cases i with
    | succ i =>
      rw [List.replicate_succ (a := a), List.replicate_succ (a := b)] at he
      exact (hab (List.cons.inj he).1.symm).elim
    | zero =>
      have hb := congrArg (List.count b) he
      have hl := congrArg List.length he
      simp [List.count_append, List.count_replicate, hbc.symm] at hb
      simp only [List.length_append, List.length_replicate, Nat.zero_add] at hl
      omega
  · rintro rfl
    exact ⟨0, n + 1, by simp⟩

/-- **Nonregularity with a distinct middle letter.** If $a\ne b$ and $b\ne c$, the language
of the blocks $a^i b^j c^{i+j}$ is not regular. The outer letters may be identical.

Source: Generalization of Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
28 December 2018, Lecture 3, Exercise 3(s), p. 22 of that lecture (PDF p. 57), and Lecture 5,
Exercise 1(l), p. 19 of that lecture (PDF p. 100). Lecture 3 asks for
nonregularity in the binary case; Lecture 5 asks for a ternary grammar. -/
theorem threeRunSumLanguage_not_isRegular {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ¬ (threeRunSumLanguage a b c).IsRegular := by
  let L := threeRunSumLanguage a b c
  let pre (n : ℕ) := List.replicate (n + 1) b
  have inj : Function.Injective (L.leftQuotient ∘ pre) := by
    intro n k he
    have hn := (middle_suffix_iff hab hbc n (n + 1)).mpr rfl
    change List.replicate (n + 1) c ∈ L.leftQuotient (pre n) at hn
    change L.leftQuotient (pre n) = L.leftQuotient (pre k) at he
    rw [he] at hn
    exact Nat.succ.inj ((middle_suffix_iff hab hbc k (n + 1)).mp hn)
  intro hreg
  exact hreg.finite_range_leftQuotient.not_infinite
    ((Set.infinite_range_of_injective inj).mono (Set.range_comp_subset_range ..))

/-- **Ternary additive blocks are context-free but not regular.** On the alphabet $\{0,1,2\}$
allow the words $0^i1^j2^{i+j}$ for arbitrary natural numbers $i,j$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5,
Exercise 1(l), p. 19 of Lecture 5 (PDF p. 100),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar for the three ordered runs. Context-freeness and the separate
nonregularity conclusion for the ternary language are proved here. -/
theorem ternaryThreeRunSum_classification :
    (threeRunSumLanguage (0 : Fin 3) 1 2).IsContextFree ∧
      ¬ (threeRunSumLanguage (0 : Fin 3) 1 2).IsRegular :=
  ⟨⟨_, threeRunSumGrammar_language ..⟩, threeRunSumLanguage_not_isRegular (by decide) (by decide)⟩

/-- **Binary additive blocks are context-free but not regular.** Here the first and last blocks
both use zero: the permitted words are $0^i1^j0^{i+j}$ for $i,j\ge0$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 3(s), p. 22 of Lecture 3 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a proof of nonregularity when the first and last runs use zero. Both that
proof and the additional context-freeness assertion are given here, with `false` for zero and
`true` for one. -/
theorem binaryThreeRunSum_classification :
    (threeRunSumLanguage false true false).IsContextFree ∧
      ¬ (threeRunSumLanguage false true false).IsRegular :=
  ⟨⟨_, threeRunSumGrammar_language ..⟩, threeRunSumLanguage_not_isRegular (by decide) (by decide)⟩

private def nonterm : Symbol α Bool → Option Bool
  | .terminal _ => none
  | .nonterminal q => some q

private theorem skipTerminals (p : List α) : (p.map Symbol.terminal).filterMap nonterm = [] := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

-- Describe all remaining rule choices and keep a property of the two wrapping counts.
private def schedule (a b c : α) (P : ℕ → ℕ → Prop) :
    List Bool → List (ContextFreeRule α Bool) → Prop
  | [], rs => rs = [] ∧ P 0 0
  | [true], rs => ∃ j, rs = List.replicate j (pairRule true b c) ++ [finish] ∧ P 0 j
  | [false], rs => ∃ i j, rs = List.replicate i (pairRule false a c) ++ changePhase ::
      (List.replicate j (pairRule true b c) ++ [finish]) ∧ P i j
  | _ :: _ :: _, _ => True

private theorem readSchedule [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    {u w rs} (h : LeftDerivation (threeRunSumGrammar a b c) u w rs) :
    schedule a b c (fun i j => w.length + (u.filterMap nonterm).length = u.length + 2 * (i + j) ∧
      w.count b = u.count (.terminal b) + j) (u.filterMap nonterm) rs := by
  induction h with
  | done w =>
    rw [skipTerminals]
    simp [schedule, List.count_map_of_injective _ _ (fun _ _ he => Symbol.terminal.inj he)]
  | @step p v w r rs hr _ ih =>
    simp only [List.filterMap_append, skipTerminals, List.nil_append] at ih ⊢
    rw [show ((Symbol.nonterminal r.input :: v).filterMap nonterm) =
      r.input :: v.filterMap nonterm from rfl]
    cases hv : v.filterMap nonterm with
    | cons q tail => cases r.input <;> trivial
    | nil =>
      rw [hv, List.append_nil] at ih
      have hr' : r = pairRule false a c ∨ r = changePhase ∨ r = pairRule true b c ∨ r = finish := by
        change r ∈ ({pairRule false a c, changePhase, pairRule true b c, finish} : Finset _) at hr
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
      rcases hr' with rfl | rfl | rfl | rfl <;>
        simp only [schedule, nonterm, pairRule, finish, changePhase, List.append_assoc,
          List.cons_append, List.nil_append, List.append_nil, List.length_append, List.length_map,
          List.length_cons, List.length_nil, add_zero, zero_add, mul_zero, List.count_append,
          List.count_cons_self, ne_eq, Symbol.terminal.injEq, hab, hbc.symm, not_false_eq_true,
          List.count_cons_of_ne, reduceCtorEq, Option.some.injEq, Bool.true_eq,
          List.filterMap_cons_some, List.filterMap_nil] at ih ⊢
      · obtain ⟨i, j, rfl, hl, hb⟩ := ih
        rw [show ([Symbol.terminal a, .nonterminal false, .terminal c].filterMap nonterm).length =
          1 from rfl] at hl
        exact ⟨i + 1, j, rfl, by omega, by omega⟩
      · obtain ⟨j, rfl, hl, hb⟩ := ih
        exact ⟨0, j, rfl, by omega, by omega⟩
      · obtain ⟨j, rfl, hl, hb⟩ := ih
        rw [show ([Symbol.terminal b, .nonterminal true, .terminal c].filterMap nonterm).length =
          1 from rfl] at hl
        exact ⟨j + 1, rfl, by omega, by omega⟩
      · obtain ⟨rfl, hl, hb⟩ := ih
        exact ⟨0, rfl, by omega, by omega⟩

/-- **Unique leftmost derivations when the middle letter is distinct.** For $a\ne b$ and
$b\ne c$, no terminal word admits two different leftmost rule sequences from the start of
the additive-block grammar. Equality of $a$ and $c$ is allowed.

Source: Additional property of the grammar chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
28 December 2018, Lecture 5, Exercise 1(l), p. 19 of Lecture 5 (PDF p. 100). -/
theorem threeRunSumGrammar_not_isAmbiguous [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hbc : b ≠ c) : ¬ IsAmbiguous (threeRunSumGrammar a b c) := by
  rintro ⟨w, rs, ss, hne, h, g⟩
  obtain ⟨i, j, rfl, hl, hb⟩ := readSchedule hab hbc h
  obtain ⟨k, l, rfl, gl, gb⟩ := readSchedule hab hbc g
  obtain rfl : j = l := by omega
  obtain rfl : i = k := by omega
  exact hne rfl

end Cslib.Language
