/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.NonAdjacentForm

/-!
# Uniqueness of the non-adjacent form

Every positive integer has exactly one non-adjacent form whose last digit is nonzero: two such
forms are equal, and the right-to-left algorithm computes one.

## Main results

* `Cslib.Crypto.PublicKey.NonAdjacentForm.existsUnique_isNAF`: for a positive integer, two
  non-adjacent forms with nonzero last digits are equal, and exactly one exists.

## Implementation notes

* The uniqueness is `Cslib.Crypto.PublicKey.NonAdjacentForm.eq_of_isNAF`, which holds for every
  integer, for non-adjacent forms that are empty or end in a nonzero digit; the existence is
  `isNAF_naf`. A non-adjacent form of a positive integer is nonempty, so its last digit exists.

## References

* S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's
  version 2.0, as posted by the author: Definition 11.1.1 and Exercise 11.1.2 (p. 238), and
  Lemma 11.1.8 (p. 239).
* S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012)
  (not read).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.NonAdjacentForm

/-- **Uniqueness of the non-adjacent form.** A non-adjacent form (NAF) of an integer $a$ is a
sequence of digits $a_0, \ldots, a_l \in \{-1, 0, 1\}$, least significant first, with
$a = \sum_{i=0}^{l} a_i 2^i$ and $a_i a_{i+1} = 0$ for $0 \le i < l$. Let $a \ge 1$ be an integer.
If $(a_0, \ldots, a_l)$ and $(a'_0, \ldots, a'_{l'})$ are NAFs of $a$ with $a_l \ne 0$ and
$a'_{l'} \ne 0$, then $l = l'$ and $a_i = a'_i$ for all $i$. Moreover, $a$ has exactly one NAF
whose last digit is nonzero.

Source: derived here, for Lemma 11.1.8 of S. D. Galbraith, *Mathematics of Public Key
Cryptography*, Chapter 11 in the author's version 2.0, as posted by the author (the version read;
the Cambridge University Press edition of 2012 was not read): Lemma 11.1.8 (p. 239), with
non-adjacent forms as in Definition 11.1.1 (p. 238), which is stated there as the uniqueness of
the NAF representation of every integer, the existence of a NAF being the subject of
Exercise 11.1.2 (p. 238), on the right-to-left algorithm. -/
theorem existsUnique_isNAF {a : ℤ} (ha : 1 ≤ a) :
    (∀ ds es : List ℤ, IsNAF a ds → IsNAF a es → (∃ h : ds ≠ [], ds.getLast h ≠ 0) →
      (∃ h : es ≠ [], es.getLast h ≠ 0) → ds = es) ∧
    ∃! ds : List ℤ, IsNAF a ds ∧ ∃ h : ds ≠ [], ds.getLast h ≠ 0 := by
  have hlast : ∀ ds : List ℤ, (∃ h : ds ≠ [], ds.getLast h ≠ 0) →
      ∀ h : ds ≠ [], ds.getLast h ≠ 0 := fun _ ⟨_, h⟩ _ => h
  refine ⟨fun ds es hd he hdl hel => eq_of_isNAF hd he (hlast ds hdl) (hlast es hel), ?_⟩
  have hne : naf a ≠ [] := by
    rw [naf_of_ne_zero (by omega)]
    exact List.cons_ne_nil _ _
  refine ⟨naf a, ⟨(isNAF_naf a).1, hne, (isNAF_naf a).2 hne⟩, fun ds hds => ?_⟩
  exact eq_of_isNAF hds.1 (isNAF_naf a).1 (hlast ds hds.2) (isNAF_naf a).2

end Cslib.Crypto.PublicKey.NonAdjacentForm
