/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Closure
public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Data.Fintype.Prod

/-!
# Unequal halves and nonsquares over the binary alphabet

A square is a word of the form $xx$, including the empty word. Odd-length words
are nonsquares but do not have two equal-length halves.
-/

@[expose] public section

namespace Cslib.Language

/-- **Grammar for a prescribed middle bit.** For a bit $b$, this grammar has one
nonterminal $T$, its start symbol, with rules $T\to b$ and $T\to aTc$ for all bits $a,c$.

Source: The grammar is chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(q,t), p. 19
(PDF p. 100). -/
abbrev binaryCenterGrammar (b : Bool) : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := insert ⟨(), [.terminal b]⟩ (Finset.univ.image fun p : Bool × Bool =>
    ⟨(), [.terminal p.1, .nonterminal (), .terminal p.2]⟩)

private abbrev centered (b : Bool) : Language Bool :=
  {w | ∃ p q : List Bool, p.length = q.length ∧ w = p ++ b :: q}

private theorem centered_yields (b : Bool) (p q : List Bool) (h : p.length = q.length) :
    Yields (binaryCenterGrammar b) [.nonterminal ()] (p ++ b :: q) := by
  induction p generalizing q with
  | nil =>
    have : q = [] := by simpa using h.symm
    subst q
    apply yields_of_rule (g := binaryCenterGrammar b) (r := ⟨(), [.terminal b]⟩)
      (Finset.mem_insert_self ..)
    exact Yields.terminal _ Yields.nil
  | cons a p ih =>
    cases q using List.reverseRecOn with
    | nil => simp at h
    | append_singleton q c =>
      have hlen : p.length = q.length := by simpa using h
      have hr : ⟨(), [.terminal a, .nonterminal (), .terminal c]⟩ ∈ (binaryCenterGrammar b).rules :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, c), Finset.mem_univ _, rfl⟩)
      have hy := yields_of_rule hr (Yields.terminal a ((ih q hlen).append (Yields.terminal c .nil)))
      simpa [List.append_assoc] using hy

/-- **Language of the middle-bit grammar.** The grammar for $b$ generates exactly the binary
words $pbq$ with $|p|=|q|$.

Source: The grammar is chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(q,t), p. 19
(PDF p. 100). -/
theorem binaryCenterGrammar_language (b : Bool) :
    (binaryCenterGrammar b).language = {w | ∃ p q : List Bool, p.length = q.length ∧
      w = p ++ b :: q} := by
  apply le_antisymm
  · apply language_le_of_valuation (V := fun _ => centered b)
    intro r hr
    simp only [binaryCenterGrammar, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hr
    rcases hr with rfl | ⟨⟨a, c⟩, rfl⟩
    · simpa [evalForm, evalSymbol] using
        (show ({[b]} : Language Bool) ≤ centered b from fun _ h => ⟨[], [], rfl, h⟩)
    · intro w hw
      change w ∈ ({[a]} : Language Bool) * (centered b * ({[c]} * 1)) at hw
      rw [mul_one] at hw
      obtain ⟨_, rfl, _, htail, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨_, ⟨p, q, hpq, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp htail
      exact ⟨a :: p, q ++ [c], by simp [hpq], by simp [List.append_assoc]⟩
  · rintro w ⟨p, q, hpq, rfl⟩
    exact mem_language_iff_yields.mpr (centered_yields b p q hpq)

private theorem centered_cf (b : Bool) : (centered b).IsContextFree :=
  ⟨binaryCenterGrammar b, binaryCenterGrammar_language b⟩

/-- **Binary words with unequal halves.** These are the words $xy$ with $|x|=|y|$ and $x\ne y$.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(q), p. 19 (PDF p. 100). -/
def binaryUnequalHalves : Language Bool :=
  {w | ∃ x y : List Bool, x.length = y.length ∧ x ≠ y ∧ w = x ++ y}

-- Move the cut in the intervening word so the two pieces exchange lengths, not letters.
private theorem recut (x y : List Bool) : ∃ u v : List Bool,
    x ++ y = u ++ v ∧ u.length = y.length ∧ v.length = x.length := by
  refine ⟨(x ++ y).take y.length, (x ++ y).drop y.length, (List.take_append_drop ..).symm, ?_, ?_⟩
  · simp
  · simp

private theorem recut_between {x y u v : List Bool} (p q : List Bool) (a b : Bool)
    (h : x ++ y = u ++ v) :
    (p ++ a :: x) ++ (y ++ b :: q) = (p ++ a :: u) ++ (v ++ b :: q) := by
  simpa only [List.append_assoc, List.cons_append] using
    congrArg (fun z => p ++ a :: (z ++ b :: q)) h

private theorem splitAtBit (w : List Bool) (i : ℕ) (hi : i < w.length) :
    w = w.take i ++ w[i] :: w.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- **Unequal halves correspond to different middle bits.** A binary word has unequal
halves of equal length exactly when it splits into two odd-length words whose middle bits differ.

Source: Characterization for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(q), p. 19 (PDF p. 100). -/
theorem mem_binaryUnequalHalves_iff_centers (w : List Bool) :
    w ∈ binaryUnequalHalves ↔ ∃ a b : Bool, a ≠ b ∧
      w ∈ (binaryCenterGrammar a).language * (binaryCenterGrammar b).language := by
  simp only [binaryCenterGrammar_language]
  constructor
  · rintro ⟨x, y, hlen, hne, rfl⟩
    obtain ⟨i, hx, hy, hbit⟩ : ∃ i, ∃ hx : i < x.length, ∃ hy : i < y.length, x[i] ≠ y[i] := by
      by_contra! hall
      exact hne (List.ext_getElem hlen hall)
    obtain ⟨u, v, hcut, hu, hv⟩ := recut (x.drop (i + 1)) (y.take i)
    refine ⟨x[i], y[i], hbit, Language.mem_mul.mpr ⟨_, ⟨x.take i, u, ?_, rfl⟩,
      _, ⟨v, y.drop (i + 1), ?_, rfl⟩, ?_⟩⟩
    · simp [hu, hlen]
    · simp [hv, hlen]
    · exact (recut_between _ _ _ _ hcut).symm.trans
        (congrArg₂ (· ++ ·) (splitAtBit x i hx).symm (splitAtBit y i hy).symm)
  · rintro ⟨a, b, hab, hw⟩
    obtain ⟨_, ⟨p, u, hp, rfl⟩, _, ⟨v, q, hq, rfl⟩, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨x, y, hcut, hx, hy⟩ := recut u v
    refine ⟨p ++ a :: x, y ++ b :: q, ?_, ?_, recut_between p q a b hcut⟩
    · simp only [List.length_append, List.length_cons]; omega
    · intro h
      exact hab (List.cons.inj (List.append_inj_right h (hp.trans hy.symm))).1

/-- **Binary words with unequal halves form a context-free language.** The two halves must
have the same length and differ as words.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(q), p. 19 (PDF p. 100),
which asks for a context-free grammar for this language; the grammar and its correctness are
proved here. -/
theorem binaryUnequalHalves_isContextFree : binaryUnequalHalves.IsContextFree := by
  have heq : binaryUnequalHalves =
      centered false * centered true + centered true * centered false := by
    ext w
    rw [mem_binaryUnequalHalves_iff_centers, Language.mem_add]
    simp only [binaryCenterGrammar_language]
    constructor
    · rintro ⟨a, b, hab, hw⟩
      cases a <;> cases b <;> simp_all [centered]
    · rintro (hw | hw)
      · exact ⟨false, true, Bool.false_ne_true, hw⟩
      · exact ⟨true, false, Ne.symm Bool.false_ne_true, hw⟩
  rw [heq]
  exact IsContextFree.add (IsContextFree.mul (centered_cf false) (centered_cf true))
    (IsContextFree.mul (centered_cf true) (centered_cf false))

private theorem mem_center_union_iff (w : List Bool) :
    w ∈ centered false + centered true ↔ w.length % 2 = 1 := by
  rw [Language.mem_add]
  constructor
  · rintro (⟨p, q, hpq, rfl⟩ | ⟨p, q, hpq, rfl⟩) <;>
      simp only [List.length_append, List.length_cons] <;> omega
  · intro h
    let i := w.length / 2
    have hi : i < w.length := by dsimp [i]; omega
    have hw : w ∈ centered w[i] := by
      refine ⟨w.take i, w.drop (i + 1), ?_, splitAtBit w i hi⟩
      simp only [List.length_take, List.length_drop, Nat.min_eq_left hi.le]; dsimp [i]; omega
    cases hb : w[i]
    · exact Or.inl (hb ▸ hw)
    · exact Or.inr (hb ▸ hw)

/-- **A binary nonsquare has odd length or unequal halves.** A binary word is not a doubled word
exactly when its length is odd or its equal-length halves differ.

Source: Comparison of the languages in Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(q,t), p. 19
(PDF p. 100). -/
theorem binaryNonsquare_iff_odd_or_unequalHalves (w : List Bool) :
    (¬ ∃ x, w = x ++ x) ↔ w.length % 2 = 1 ∨ w ∈ binaryUnequalHalves := by
  constructor
  · intro hw
    by_cases ho : w.length % 2 = 1
    · exact Or.inl ho
    let n := w.length / 2
    have hn : w.length = n + n := by dsimp [n]; omega
    have hxy := List.take_append_drop n w
    refine Or.inr ⟨w.take n, w.drop n, ?_, ?_, hxy.symm⟩
    · simp only [List.length_take, List.length_drop]; omega
    · intro he
      exact hw ⟨w.drop n, by simpa only [he] using hxy.symm⟩
  · rintro (ho | ⟨x, y, hlen, hne, rfl⟩) ⟨z, hz⟩
    · rw [hz, List.length_append] at ho; omega
    · have htotal := congrArg List.length hz
      simp only [List.length_append] at htotal
      obtain ⟨hx, hy⟩ := List.append_inj hz (by omega)
      exact hne (hx.trans hy.symm)

/-- **Binary nonsquares form a context-free language.** This is the complement, among all
binary words, of the language of doubled words $xx$.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(t), p. 19 (PDF p. 100),
which asks for a context-free grammar for this language; the grammar and its correctness are
proved here. -/
theorem binaryNonsquares_isContextFree :
    (({w | ∃ x : List Bool, w = x ++ x} : Language Bool)ᶜ : Language Bool).IsContextFree := by
  have heq : (({w | ∃ x : List Bool, w = x ++ x} : Language Bool)ᶜ : Language Bool) =
      centered false + centered true + binaryUnequalHalves := by
    ext w
    rw [Language.mem_add, mem_center_union_iff]
    exact binaryNonsquare_iff_odd_or_unequalHalves w
  rw [heq]
  exact IsContextFree.add (IsContextFree.add (centered_cf false) (centered_cf true))
    binaryUnequalHalves_isContextFree

end Cslib.Language
