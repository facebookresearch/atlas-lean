/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Collect

/-!
# Playing the edge suffix of the KINGDOMINO instance

Each vertex has two disjoint growth strips. Rotate the ports so that the vertex color
corresponds to the one absent output. At each test a proper coloring supplies a live port,
and after placing the prize both strips remain available for future tests.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

variable {A B C D : List PlacedCell} {i j k n s u v : ℕ} {f : ℕ → Fin 3}

/-- The output strip of a port. Relative to the selected middle color, the preceding port
modulo three goes on the left and the following port on the right. -/
def lane (f : ℕ → Fin 3) (i k : ℕ) : ℤ :=
  if (k + 1) % 3 = (f i).val then 12 * i + 4 else 12 * i + 10

/-- All active terminals can grow, and the chosen port of each vertex is absent. -/
def Supply (B : List PlacedCell) (n : ℕ) (f : ℕ → Fin 3) :=
  ∀ i < n, ∀ k < 3, (k = (f i).val → Absent B (wire i k 401)) ∧
    (k ≠ (f i).val → Ready B (wire i k 401) (lane f i k))

/-- For distinct pairs `(i, k)` and `(j, s)` with `k, s < 3`, `k ≠ f i` and `s ≠ f j`, the
starting columns of the two lanes differ by more than three. -/
theorem apart (hk : k < 3) (hs : s < 3) (a : k ≠ (f i).val) (b : s ≠ (f j).val)
    (ne : i ≠ j ∨ k ≠ s) : lane f i k + 3 < lane f j s ∨ lane f j s + 3 < lane f i k := by
  by_cases h : i = j
  · subst j; unfold lane; split_ifs <;> omega
  · unfold lane; split_ifs <;> omega

private theorem keep {a b : ℤ} {x : ℕ} (r : Ready B x a) (sub : B ⊆ C)
    (g : Adds B C (Strip b)) (h : a + 3 < b ∨ b + 3 < a) : Ready C x a := by
  apply r.keep sub
  exact g.mono fun z hz => by unfold Strip at hz; omega

private theorem offer (hi : i < n) (hk : k < 3) (hs : s ≤ 1) (fit : Fits B)
    (supply : Supply B n f) (lock : Sealed B) (fresh : Absent B (contact j k s)) :
    ∃ C, Plays B (tap i (contact j k s) k) C ∧ Fits C ∧ Supply C n f ∧
      (k ≠ (f i).val → Hot C (wire i k 401) (contact j k s) (lane f i k)) ∧
      (C = B ∨ k ≠ (f i).val ∧ Adds B C (Strip (lane f i k))) := by
  have he : wire i k 401 % 2 = 0 := by unfold wire; omega
  have hc : contact j k s % 2 = 0 := by unfold contact; omega
  by_cases h : k = (f i).val
  · have a := (supply i hi k hk).1 h
    exact ⟨B, .cons (.lose (lock.impossible a a) he he)
      (.cons (.lose (lock.impossible a fresh) he hc) .nil), fit, supply,
      fun hn => (hn h).elim, .inl rfl⟩
  obtain ⟨C, p, g, add, hot⟩ := fire ((supply i hi k hk).2 h) fit hc
  refine ⟨C, p, g, ?_, fun _ => hot, .inr ⟨h, add⟩⟩
  intro l hl t ht
  obtain ⟨d, r⟩ := supply l hl t ht
  refine ⟨fun e => (tap_step p lock fresh).1 _ ?_ (d e), ?_⟩
  · unfold wire contact; rcases le_or_gt l j <;> omega
  intro ht'
  by_cases e : l = i ∧ t = k
  · obtain ⟨rfl, rfl⟩ := e; exact hot.ready
  · have ne : l ≠ i ∨ t ≠ k := by omega
    exact keep (r ht') p.subset add (apart ht hk ht' h ne)

private theorem runTest (hu : u < n) (hv : v < n) (hk : k < 3) (hne : f u ≠ f v)
    (fit : Fits B) (lock : Sealed B) (supply : Supply B n f) (hf : Fresh B (3 * j + k)) :
    ∃ D, Plays B (test j u v k) D ∧ Fits D ∧ Supply D n f ∧ Fresh D (3 * j + k + 1) := by
  obtain ⟨fa, fb, fp⟩ := hf j k hk le_rfl
  obtain ⟨A, p, fitA, supA, left, _⟩ := offer hu hk (by decide) fit supply lock fa
  have carry := (tap_step p lock fa).1
  have fb' := carry _ (by unfold contact; omega) fb
  have lockA := lock.mono p.subset
  obtain ⟨C, q, fitC, supC, right, g⟩ := offer hv hk (by decide) fitA supA lockA fb'
  have hp := (tap_step q lockA fb').1 _ (by unfold prize contact; omega)
    (carry _ (by unfold prize contact; omega) fp)
  have source : ∃ i, i < n ∧ k ≠ (f i).val ∧
      (Hot C (wire i k 401) (contact j k 0) (lane f i k) ∨
       Hot C (wire i k 401) (contact j k 1) (lane f i k)) := by
    by_cases h : k = (f v).val
    · have eq := g.resolve_right fun hg => hg.1 h
      have h' : k ≠ (f u).val := fun e => hne (Fin.ext (e.symm.trans h))
      exact ⟨u, hu, h', .inl (eq.symm ▸ left h')⟩
    · exact ⟨v, hv, h, .inr (right h)⟩
  obtain ⟨i, _, a, good⟩ := source
  obtain ⟨D, t, fitD, add, ready⟩ := collect good fitC hp (by unfold contact; omega)
    (by unfold contact; omega) (by unfold prize; omega)
  have play : Plays B (test j u v k) D := (p.thenPlay q).thenPlay t
  obtain ⟨fresh, off, _⟩ := test_step hk play lock hf
  refine ⟨D, play, fitD, ?_, fresh⟩
  intro l hl s hs
  refine ⟨fun e => off l s hs ((supply l hl s hs).1 e), ?_⟩
  intro e
  by_cases hh : l = i ∧ s = k
  · obtain ⟨rfl, rfl⟩ := hh; exact ready
  · have ne : l ≠ i ∨ s ≠ k := by omega
    exact keep ((supC l hl s hs).2 e) t.subset add (apart hs hk e a ne)

/-- Suppose `Fits B`, `Sealed B`, `Supply B n f` and `Fresh B (3 * j)` hold. If each edge in
`es` has both endpoints below `n` and `f` gives them distinct colors, there is a play of all
checks for `es`, numbering the edges from `j`, that loses no crowned tile and ends on a board
satisfying `Fits`. -/
theorem runChecks {es : List (ℕ × ℕ)} (fit : Fits B) (lock : Sealed B) (supply : Supply B n f)
    (hf : Fresh B (3 * j)) (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ f e.1 ≠ f e.2) :
    ∃ D, Plays B ((es.zipIdx j).flatMap checks) D ∧ Fits D := by
  induction es generalizing B j with
  | nil => exact ⟨_, .nil, fit⟩
  | cons e es ih =>
    obtain ⟨⟨hu, hv, hne⟩, ht⟩ := List.forall_mem_cons.mp he
    obtain ⟨A, p, g, a, hf'⟩ := runTest (j := j) (k := 0) hu hv (by decide) hne fit lock supply hf
    have l := lock.mono p.subset
    obtain ⟨C, q, g', b, hf''⟩ := runTest (j := j) (k := 1) hu hv (by decide) hne g l a hf'
    have l' := l.mono q.subset
    obtain ⟨D, r, g'', c, hf'''⟩ := runTest (j := j) (k := 2) hu hv (by decide) hne g' l' b hf''
    rw [show 3 * j + 2 + 1 = 3 * (j + 1) by omega] at hf'''
    obtain ⟨E, t, fitE⟩ := ih g'' (l'.mono r.subset) c hf''' ht
    rw [List.zipIdx_cons, List.flatMap_cons]
    exact ⟨E, ((p.thenPlay q).thenPlay r).thenPlay t, fitE⟩

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
