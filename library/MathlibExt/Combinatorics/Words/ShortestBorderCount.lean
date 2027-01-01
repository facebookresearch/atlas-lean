/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.UnborderedRotations
public import Mathlib.Data.Fintype.Vector

import MathlibExt.Data.List.BorderOverlap

/-!
# Counting words by shortest border

The number of words with a given shortest border length is determined by the number of
unbordered words of that length and the size of the alphabet.
-/

public section

namespace MetaMathlibExt

open Classical in
/-- **Counting words by shortest border.** Let $q,n,k$ be natural numbers with $1 ≤ k < n$.
On the alphabet of $q$ letters numbered from $0$ to $q-1$ (empty if $q=0$), a border is a
nonempty proper prefix that is also a suffix. Write $U_q(k)$ for the number of words of
length $k$ without a border. The number of words of length $n$ whose shortest border has
length $k$ is $U_q(k) q^{n-2k}$ if $2k ≤ n$, and zero otherwise. The power with exponent
zero is $1$ even for $q=0$.

Source: P. T. Nielsen, *A note on bifix-free sequences*, IEEE Transactions on Information
Theory 19 (1973), 704–706 (not read; unverified). -/
theorem card_shortestBorder (q : ℕ) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    Fintype.card {w : List.Vector (Fin q) n //
      IsLeast {i | ∃ b, IsWordBorder b w.toList ∧ b.length = i} k} =
    if 2 * k ≤ n then
      Fintype.card {b : List.Vector (Fin q) k // ∀ c, ¬ IsWordBorder c b.toList} * q ^ (n - 2 * k)
    else 0 := by
  let W := {w : List.Vector (Fin q) n //
    IsLeast {i | ∃ b, IsWordBorder b w.toList ∧ b.length = i} k}
  let B := {b : List.Vector (Fin q) k // ∀ c, ¬ IsWordBorder c b.toList}
  split
  · rename_i hfit
    -- An unbordered word b and any middle m give a word bmb with shortest border b.
    let join : B × List.Vector (Fin q) (n - 2 * k) → W := fun p => by
      let b := p.1.val.toList
      let m := p.2.toList
      have hb : b.length = k := p.1.val.toList_length
      have hm : m.length = n - 2 * k := p.2.toList_length
      have hn : (b ++ (m ++ b)).length = n := by simp only [List.length_append]; omega
      have pref := List.prefix_append b (m ++ b)
      have suff := (List.suffix_append m b).trans (List.suffix_append b (m ++ b))
      refine ⟨⟨b ++ (m ++ b), hn⟩, ⟨b, ⟨hk.trans_eq hb.symm,
        hb.trans_lt (hkn.trans_eq hn.symm), pref, suff⟩, hb⟩, ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      by_contra! hlt
      have hcb : c.length < b.length := hlt.trans_eq hb.symm
      exact p.1.property c ⟨hc.pos, hcb, List.prefix_of_prefix_length_le hc.pref pref hcb.le,
        List.suffix_of_suffix_length_le hc.suff suff hcb.le⟩
    have bij : Function.Bijective join := by
      constructor
      · rintro ⟨b, m⟩ ⟨c, l⟩ heq
        have he : b.val.toList ++ (m.toList ++ b.val.toList) =
            c.val.toList ++ (l.toList ++ c.val.toList) := congrArg (fun w : W => w.val.toList) heq
        obtain ⟨hbc, hml⟩ := List.append_inj he (by simp)
        exact Prod.ext (Subtype.ext (List.Vector.eq _ _ hbc))
          (List.Vector.eq _ _ (List.append_inj_left hml (by simp)))
      · intro w
        obtain ⟨b, hb, hbk⟩ := w.property.1
        have hu : ∀ c, ¬ IsWordBorder c b := by
          intro c hc
          have hle : k ≤ c.length := w.property.2
            ⟨c, ⟨hc.pos, hc.proper.trans hb.proper, hc.pref.trans hb.pref, hc.suff.trans hb.suff⟩,
              rfl⟩
          exact hc.proper.not_ge (hbk.trans_le hle)
        -- After removing the first copy of b, the remaining suffix still ends in b.
        obtain ⟨x, hx⟩ := hb.pref
        have hlen := congrArg List.length hx
        rw [List.length_append, List.Vector.toList_length] at hlen
        obtain ⟨m, hm⟩ := List.suffix_of_suffix_length_le hb.suff
          (show x <:+ w.val.toList from ⟨b, hx⟩) (by omega)
        have hml := congrArg List.length hm
        rw [List.length_append] at hml
        refine ⟨(⟨⟨b, hbk⟩, hu⟩, ⟨m, by omega⟩), Subtype.ext (List.Vector.eq _ _ ?_)⟩
        change b ++ (m ++ b) = w.val.toList
        rw [hm, hx]
    rw [← Fintype.card_congr (Equiv.ofBijective join bij), Fintype.card_prod, card_vector,
      Fintype.card_fin]
  · rename_i hoverlap
    -- The overlapping part would itself be a shorter positive border.
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    intro w
    obtain ⟨b, hb, hbk⟩ := w.property.1
    have hn := w.val.toList_length
    have h := (List.prefix_iff_eq_take.mp hb.pref).symm.trans (List.suffix_iff_eq_drop.mp hb.suff)
    rw [hbk] at h
    have he := List.take_eq_drop_of_take_eq_drop_of_half_lt w.val.toList k (by omega) (by omega) h
    let c := w.val.toList.take (2 * k - w.val.toList.length)
    have hc : c.length = 2 * k - n := by
      dsimp [c]
      rw [List.length_take, hn, min_eq_left (by omega)]
    have hs : c <:+ w.val.toList := by
      rw [show c = _ from he]
      exact List.drop_suffix _ _
    have hle : k ≤ c.length := w.property.2
      ⟨c, ⟨by omega, by omega, List.take_prefix _ _, hs⟩, rfl⟩
    omega

end MetaMathlibExt
