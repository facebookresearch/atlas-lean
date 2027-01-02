/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Hex
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Sausage

/-!
# Pieces of paths

The part of a path between two positions, run from the first to the second in either direction, and
the steps of two pieces joined at their common end.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- The part of `P` between indices `s` and `t`, run from `P[s]` to `P[t]`. -/
def between (P : List (ℕ × ℕ)) (s t : ℕ) : List (ℕ × ℕ) :=
  if s ≤ t then sub P s t else (sub P t s).reverse

private theorem length_sub {P : List (ℕ × ℕ)} {s t : ℕ} (ht : t < P.length) :
    (sub P s t).length = t + 1 - s := by
  unfold sub; simp; omega

theorem length_between {P : List (ℕ × ℕ)} {s t : ℕ} (hs : s < P.length) (ht : t < P.length) :
    (between P s t).length = (max s t - min s t) + 1 := by
  unfold between
  split_ifs with h
  · rw [length_sub ht]; omega
  · rw [List.length_reverse, length_sub hs]; omega

theorem head?_between {P : List (ℕ × ℕ)} {s t : ℕ} (hs : s < P.length) :
    (between P s t).head? = P[s]? := by
  unfold between
  split_ifs with h
  · exact head?_sub P h
  · rw [List.head?_reverse, getLast?_sub P (by omega) hs]

theorem getLast?_between {P : List (ℕ × ℕ)} {s t : ℕ} (ht : t < P.length) :
    (between P s t).getLast? = P[t]? := by
  unfold between
  split_ifs with h
  · exact getLast?_sub P h ht
  · rw [List.getLast?_reverse, head?_sub P (by omega)]

theorem mem_between {P : List (ℕ × ℕ)} {s t : ℕ} {c : ℕ × ℕ} (hc : c ∈ between P s t) :
    ∃ k, min s t ≤ k ∧ k ≤ max s t ∧ ∃ hk : k < P.length, P[k] = c := by
  unfold between at hc
  split_ifs at hc with h
  · unfold sub at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [List.length_take, List.length_drop] at hj
    refine ⟨s + j, by omega, by omega, by omega, ?_⟩
    simp
  · rw [List.mem_reverse] at hc
    unfold sub at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [List.length_take, List.length_drop] at hj
    refine ⟨t + j, by omega, by omega, by omega, ?_⟩
    simp

theorem isChain_between {P : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) (s t : ℕ) :
    (between P s t).IsChain GridAdj := by
  unfold between
  split_ifs
  · exact hP.infix (sub_infix P s t)
  · exact List.isChain_reverse.mpr ((hP.infix (sub_infix P t s)).imp fun a b h =>
      (by simp only [GridAdj] at h ⊢; omega : GridAdj b a))

theorem nodup_between {P : List (ℕ × ℕ)} (hP : P.Nodup) (s t : ℕ) : (between P s t).Nodup := by
  unfold between
  split_ifs
  · exact hP.sublist (sub_infix P s t).sublist
  · exact List.nodup_reverse.mpr (hP.sublist (sub_infix P t s).sublist)

theorem steps_dropLast_append {X Y : List (ℕ × ℕ)} (hX : X ≠ []) (hY : Y.head? = X.getLast?) :
    steps (X.dropLast ++ Y) = steps X ++ steps Y := by
  obtain ⟨X', x, rfl⟩ := List.eq_nil_or_concat X |>.resolve_left hX
  simp only [List.concat_eq_append] at *
  rw [List.dropLast_concat]
  rw [List.getLast?_concat] at hY
  have hYne : Y ≠ [] := by rintro rfl; simp at hY
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hYne
  simp only [List.head?_cons, Option.some.injEq] at hY
  subst hY
  rcases Y' with _ | ⟨z, Y''⟩
  · simp [steps]
  · have := steps_append X' y z Y''
    rw [show X' ++ y :: z :: Y'' = X' ++ [y] ++ z :: Y'' by simp, this]
    simp [steps]

theorem between_sub {P : List (ℕ × ℕ)} {s t : ℕ} {c : ℕ × ℕ} (hc : c ∈ between P s t) : c ∈ P := by
  obtain ⟨k, -, -, hk, rfl⟩ := mem_between hc
  exact List.getElem_mem hk

theorem not_mem_dropLast_of_last {L : List (ℕ × ℕ)} (hL : L.Nodup) {c : ℕ × ℕ}
    (hc : L.getLast? = some c) : c ∉ L.dropLast := by
  have hne : L ≠ [] := by rintro rfl; simp at hc
  obtain ⟨L', x, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
  simp only [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hc hL ⊢
  subst hc
  rw [List.dropLast_concat]
  intro h
  exact (List.nodup_append.mp hL).2.2 x h x (by simp) rfl

private theorem dropLast_ne {L : List (ℕ × ℕ)} (h : 2 ≤ L.length) : L.dropLast ≠ [] := by
  intro e; have := congrArg List.length e; simp at this; omega

theorem head?_dropLast_append {X Y : List (ℕ × ℕ)} (h : 2 ≤ X.length) :
    (X.dropLast ++ Y).head? = X.head? := by
  rw [List.head?_append_of_ne_nil _ (dropLast_ne h)]
  rcases X with _ | ⟨x, _ | ⟨y, X⟩⟩ <;> simp at h ⊢

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
