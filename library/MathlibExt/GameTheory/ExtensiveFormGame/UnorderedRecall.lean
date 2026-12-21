/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecall

public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

private theorem first_split {X : Type*} {x : X} {l : List X} (hx : x ∈ l) :
    ∃ a b : List X, l = a ++ x :: b ∧ x ∉ a := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    by_cases he : x = y
    · subst y; exact ⟨[], l, rfl, by simp⟩
    · obtain ⟨a, b, eq, hn⟩ := ih ((List.mem_cons.mp hx).resolve_left he)
      exact ⟨y :: a, b, by simp [eq], by simp [he, hn]⟩

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [DecidableEq ι]
variable {t : ExtensiveFormGame ι I A} {i : ι}

/-- **Perfect recall from unordered personal histories.** Suppose that, at every information
set of player $i$, the set of past moves of $i$ is the same at any two visits. Then the
ordered personal histories also agree: the player has perfect recall. A move is tagged with
its information set, so identical action names at different sets are not identified.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §4.9, Proposition 4.3, p. 122. -/
theorem perfectRecall_of_same_past_sets
    (same : ∀ (l l' : t.Leaf) (p q p' q' : List (OwnMove A i)) (h : I i) (a a' : A i h),
      t.trace i l = p ++ ⟨h, a⟩ :: q → t.trace i l' = p' ++ ⟨h, a'⟩ :: q' →
      ∀ x, x ∈ p ↔ x ∈ p') : t.PerfectRecall i := by
  -- A repeated tagged move would be in the past at its second occurrence but not its first.
  have fresh (l : t.Leaf) (p : List (OwnMove A i)) (x : OwnMove A i) (q : List (OwnMove A i))
      (e : t.trace i l = p ++ x :: q) : x ∉ p := by
    intro hx
    obtain ⟨u, v, ep, hn⟩ := first_split hx
    have e' : t.trace i l = u ++ x :: (v ++ x :: q) := by simp [e, ep]
    exact hn ((same l l _ _ _ _ x.1 x.2 x.2 e e' x).mp hx)
  intro l l' p q p' q' h a a' e e'
  have sets := same l l' _ _ _ _ _ _ _ e e'
  -- Read the two histories in parallel. If x is first on the left and later on the right,
  -- the first right-hand move is in x's past only on the right.
  suffices step : ∀ (u v w : List (OwnMove A i)),
      p = w ++ u → p' = w ++ v → u = v by
    exact step p p' [] rfl rfl
  intro u
  induction u with
  | nil =>
    intro v w ep ep'
    cases v with
    | nil => rfl
    | cons y v =>
      have ey : t.trace i l' = w ++ y :: (v ++ ⟨h, a'⟩ :: q') := by simp [e', ep']
      have hy := (sets y).mpr (by simp [ep'])
      exact (fresh l' w y _ ey (by simpa [ep] using hy)).elim
  | cons x u ih =>
    intro v w ep ep'
    have ex : t.trace i l = w ++ x :: (u ++ ⟨h, a⟩ :: q) := by simp [e, ep]
    have hxw := fresh l w x _ ex
    have hxv : x ∈ v := by
      have hmem := (sets x).mp (by simp [ep]); simpa [ep', hxw] using hmem
    cases v with
    | nil => simp at hxv
    | cons y v =>
      have ey : t.trace i l' = w ++ y :: (v ++ ⟨h, a'⟩ :: q') := by simp [e', ep']
      have hxy : x = y := by
        by_contra ne
        obtain ⟨b, c, ev⟩ := List.mem_iff_append.mp ((List.mem_cons.mp hxv).resolve_left ne)
        have ex' : t.trace i l' = (w ++ y :: b) ++ x :: (c ++ ⟨h, a'⟩ :: q') := by
          simp [ey, ev]
        exact fresh l' w y _ ey ((same l l' _ _ _ _ x.1 x.2 x.2 ex ex' y).mpr (by simp))
      subst y
      exact congrArg (List.cons x) (ih v (w ++ [x]) (by simpa using ep) (by simpa using ep'))

end MathlibExt.GameTheory.ExtensiveFormGame
