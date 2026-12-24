/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.TermListCollection
public import Mathlib.Data.List.Infix

/-!
# Phrase queries on term-list collections
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.InformationRetrieval.TermListCollection

variable {N : ℕ} {α : Type*}

/-- A document `d` in a term-list collection `D` matches the phrase `q` if `q` is nonempty
and occurs as a consecutive block of `D d`, in order and with all repetitions.

Source: [C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(§2.4.2)][manning2008ir] (not read; unverified). -/
def matchesPhrase (D : TermListCollection N α) (q : List α) (d : Fin N) : Prop :=
  q ≠ [] ∧ q <:+: D d

/-- With decidable equality of terms, phrase matching is decidable for each document. -/
instance decidableMatchesPhrase [DecidableEq α] (D : TermListCollection N α) (q : List α) :
    DecidablePred (D.matchesPhrase q) :=
  fun d => inferInstanceAs (Decidable (q ≠ [] ∧ q <:+: D d))

/-- For document $d = (w_1, \ldots, w_L)$ in a term-list collection and query
$q = (t_1, \ldots, t_k)$, a match holds exactly when $k \ge 1$ and some position $p \ge 1$
satisfies $p + k - 1 \le L$ and $w_{p+i-1} = t_i$ for every $1 \le i \le k$.
Both positions are one-based: position $j$ has list index $j - 1$. -/
theorem matchesPhrase_iff_exists_position (D : TermListCollection N α) (q : List α) (d : Fin N) :
    D.matchesPhrase q d ↔ q ≠ [] ∧
      ∃ p : ℕ, 1 ≤ p ∧ p + q.length - 1 ≤ (D d).length ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ q.length → (D d)[p + i - 2]? = q[i - 1]? := by
  rw [matchesPhrase, List.infix_iff_getElem?]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s + 1, by omega, by omega, fun i hi hi' => ?_⟩
    rw [show s + 1 + i - 2 = i - 1 + s by omega, h (i - 1) (by omega),
      List.getElem?_eq_getElem (by omega)]
  · rintro ⟨p, hp, hlen, h⟩
    refine ⟨p - 1, by omega, fun i hi => ?_⟩
    simpa only [show p + (i + 1) - 2 = i + (p - 1) by omega, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hi] using h (i + 1) (by omega) hi

end Cslib.InformationRetrieval.TermListCollection
