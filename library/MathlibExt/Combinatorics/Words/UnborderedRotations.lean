/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.LyndonWord
public import Mathlib.Data.List.Lex

/-!
# Unbordered rotations

The least and greatest rotations of a primitive word of length at least two are distinct
and unbordered.
-/

public section

namespace MetaMathlibExt

/-- **Border of a word.** For finite words $b$ and $w$ over the same alphabet, $b$ is a border
of $w$ if it is both a prefix and a suffix of $w$ and $0 < |b| < |w|$. The two occurrences
may overlap. -/
structure IsWordBorder {α : Type*} (b w : List α) : Prop where
  pos : 0 < b.length
  proper : b.length < w.length
  pref : b <+: w
  suff : b <:+ w

/-- **Two unbordered rotations.** Let $w$ be a primitive word of length at least two over a
linearly ordered alphabet. This means that $w$ is not a concatenation of two or more copies
of a shorter word. Among the rotations of $w$, obtained by moving a prefix to the end, the
lexicographically least and greatest are distinct. Neither has a nonempty proper prefix
that is also a suffix.

Source: T. Harju and D. Nowotka, *On the number of unbordered conjugates of a word*,
Theoretical Computer Science 299 (2003), 349–354 (not read; unverified). -/
theorem two_unbordered_rotations {α : Type*} [LinearOrder α] {w : List α}
    (hw : IsPrimitiveWord w) (hn : 2 ≤ w.length) :
    ∃ u v : List α, IsLeast {t | t ~r w} u ∧ IsGreatest {t | t ~r w} v ∧ u ≠ v ∧
      (∀ b, ¬ IsWordBorder b u) ∧ ∀ b, ¬ IsWordBorder b v := by
  have unbordered {t : List α} (he : IsLeast {s | s ~r w} t ∨ IsGreatest {s | s ~r w} t) :
      ∀ b, ¬ IsWordBorder b t := by
    intro b hb
    have ht : t ~r w := he.elim (·.1) (·.1)
    have hp : IsPrimitiveWord t := isPrimitiveWord_iff_nodup_cyclicPermutations.mpr
      ⟨List.length_pos_iff.mp (hb.pos.trans hb.proper),
        ht.cyclicPermutations.nodup_iff.mpr (isPrimitiveWord_iff_nodup_cyclicPermutations.mp hw).2⟩
    obtain ⟨x, hx⟩ := hb.pref
    obtain ⟨y, hy⟩ := hb.suff
    have hlen : x.length = y.length := by
      have h := congrArg List.length (hx.trans hy.symm)
      simp only [List.length_append] at h
      omega
    -- The cuts of t = bx = yb give two rotations xb and by.
    have hxb : x ++ b ~r w := List.isRotated_append.trans (hx.symm ▸ ht)
    have hby : b ++ y ~r w := List.isRotated_append.trans (hy.symm ▸ ht)
    have hxy : x = y := by
      rcases he with h | h <;>
        have h₁ := h.2 hby <;> have h₂ := h.2 hxb <;>
        rw [← hx, ← not_lt, List.append_left_lt_iff, not_lt] at h₁
      · rw [← hy, ← not_lt, List.append_right_lt_iff_of_length_eq _ hlen, not_lt] at h₂
        exact le_antisymm h₁ h₂
      · rw [← hy, ← not_lt, List.append_right_lt_iff_of_length_eq _ hlen.symm, not_lt] at h₂
        exact le_antisymm h₂ h₁
    apply rotate_ne_of_isPrimitiveWord hp hb.pos hb.proper
    rw [← hx, List.rotate_append_length_eq, hx, hxy, hy]
  let u := w.cyclicPermutations.min (List.cyclicPermutations_ne_nil w)
  let v := w.cyclicPermutations.max (List.cyclicPermutations_ne_nil w)
  have hu : IsLeast {t | t ~r w} u :=
    ⟨List.mem_cyclicPermutations_iff.mp (List.min_mem _),
      fun _ ht => List.min_le_of_mem (List.mem_cyclicPermutations_iff.mpr ht)⟩
  have hv : IsGreatest {t | t ~r w} v :=
    ⟨List.mem_cyclicPermutations_iff.mp (List.max_mem _),
      fun _ ht => List.le_max_of_mem (List.mem_cyclicPermutations_iff.mpr ht)⟩
  refine ⟨u, v, hu, hv, ?_, unbordered (.inl hu), unbordered (.inr hv)⟩
  intro huv
  have eq (t : List α) (ht : t ~r w) : t = u := le_antisymm (huv ▸ hv.2 ht : t ≤ u) (hu.2 ht)
  exact rotate_ne_of_isPrimitiveWord hw (by decide : 0 < 1) hn
    ((eq _ (List.IsRotated.forall w 1)).trans (eq _ (.refl w)).symm)

end MetaMathlibExt
