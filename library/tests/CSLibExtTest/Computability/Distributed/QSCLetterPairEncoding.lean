/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Computability.Distributed.QSCLetterPairEncoding

namespace Cslib.Distributed.QuiescentConsistency.QSCLetterPairEncodingTest

open Cslib.Distributed.QuiescentConsistency

-- The empty word is sent to the empty word.
example (p : Fin 2) : letterPairEncoding (Γ := ℕ) p [] = [] := rfl

-- Each letter becomes its invocation followed by its response, in order, for process `2`
-- (`p = 1`).
example : letterPairEncoding 1 ['a', 'b'] =
    [(1, 'a', true), (1, 'a', false), (1, 'b', true), (1, 'b', false)] := rfl

-- The encoding of a concatenation is the concatenation of the encodings.
example {Γ : Type} (p : Fin 2) (u v : List Γ) :
    letterPairEncoding p (u ++ v) = letterPairEncoding p u ++ letterPairEncoding p v := by
  simp [letterPairEncoding, List.flatMap_append]

-- The two processes encode a word with disjoint symbols: no symbol of `E₁ w` (`p = 0`) occurs
-- in `E₂ w` (`p = 1`).
example {Γ : Type} (w : List Γ) (x : Fin 2 × Γ × Bool) (h₀ : x ∈ letterPairEncoding 0 w) :
    x ∉ letterPairEncoding 1 w := by
  simp only [letterPairEncoding, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h₀ ⊢
  rintro ⟨b, -, hb | hb⟩ <;> obtain ⟨a, -, ha | ha⟩ := h₀ <;> simp_all

-- The encoding is injective in the word: equal encodings come from equal words.
example {Γ : Type} (p : Fin 2) (u v : List Γ)
    (h : letterPairEncoding p u = letterPairEncoding p v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp [letterPairEncoding] at h
  | cons a u ih =>
    cases v with
    | nil => simp [letterPairEncoding] at h
    | cons b v =>
      simp only [letterPairEncoding, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, Prod.mk.injEq, true_and] at h
      obtain ⟨⟨rfl, -⟩, -, h⟩ := h
      exact congrArg (a :: ·) (ih v h)

end Cslib.Distributed.QuiescentConsistency.QSCLetterPairEncodingTest
