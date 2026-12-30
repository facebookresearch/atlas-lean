/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Carries
public import Mathlib.Data.List.SplitBy
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Decoding signed runs

A piece records a signed letter and a parameter for its multiplicity. The parameter stays
the same when the sign changes. The zero index supplies the unit multiplicity for constants.
Only explicit stretches enter the list of length constraints. Decoding is defined on words
over the entire run alphabet.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A I V : Type}

/-- A signed letter together with the index of its length. -/
abbrev Piece (A I : Type) := (A × Bool) × I

/-- Expand one piece using the lengths `x`. -/
def expand (x : I → ℕ) (p : Piece A I) := List.replicate (x p.2) p.1

/-- Decode a run using the adjusted multiplicity for its length, retaining its sign. -/
def decodeRun (f : ℕ → ℕ) (a : (A × ℕ) × Bool) :=
  List.replicate (f a.1.2) (a.1.1, a.2)

/-- Evaluate a list of explicit stretches and signed variables by concatenation.
The function `g` interprets explicit stretches, and `z` assigns positive variable images. -/
def interpret {P : Type} (g : List P → List (A × Bool)) (z : V → List (A × Bool))
    (s : List (List P ⊕ (V × Bool))) :=
  s.flatMap (Sum.elim g fun v => if v.2 then z v.1 else FreeGroup.invRev (z v.1))

/-- Substitution commutes with inverse reversal if flipping each letter sends its
replacement to the inverse reversal of the original replacement. -/
theorem invRev_subst {B : Type} (d : A × Bool → List (B × Bool))
    (hd : ∀ a : A × Bool, d (a.1, !a.2) = FreeGroup.invRev (d a)) (w : List (A × Bool)) :
    (FreeGroup.invRev w).flatMap d = FreeGroup.invRev (w.flatMap d) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show FreeGroup.invRev (a :: w) = FreeGroup.invRev w ++ [(a.1, !a.2)] by
      simp [FreeGroup.invRev], List.flatMap_append, ih, List.flatMap_cons, List.flatMap_cons,
      FreeGroup.invRev_append, hd, List.flatMap_nil, List.append_nil]

/-- The number of chunks is at most the number of letters, for any splitting relation. -/
theorem chunkCount {P : Type} (r : P → P → Bool) (w : List P) :
    (w.splitBy r).length ≤ w.length := by
  suffices ∀ l : List (List P), [] ∉ l → l.length ≤ l.flatten.length by
    simpa using this (w.splitBy r) (List.nil_notMem_splitBy _ _)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or, List.length_cons, List.flatten_cons, List.length_append]
    rintro ⟨ha, hl⟩
    have := ih hl
    have := List.length_pos_of_ne_nil (Ne.symm ha)
    omega

variable [DecidableEq A]

/-- Group adjacent pieces with the same signed letter, ignoring their parameter indices. -/
def runs (w : List (Piece A I)) :=
  w.splitBy (fun p q => decide (p.1 = q.1))

/-- Encode a stretch by one signed letter per run. The unsigned tag records the old atom
and the sum of the indexed lengths. -/
def packRuns (x : I → ℕ) (w : List (Piece A I)) : List ((A × ℕ) × Bool) :=
  (runs w).flatMap fun u =>
    match u with
    | [] => []
    | p :: _ => [((p.1.1, ((u.map Prod.snd).map x).sum), p.1.2)]

omit [DecidableEq A] in
/-- A chain of pieces with identical signed letter expands to that letter repeated the sum of
the lengths, with no positivity assumption. -/
lemma expand_eq (y : I → ℕ) {p : Piece A I} {u : List (Piece A I)}
    (h : (p :: u).IsChain fun a b => a.1 = b.1) :
    (p :: u).flatMap (expand y) =
      List.replicate ((((p :: u).map Prod.snd).map y).sum) p.1 := by
  induction u generalizing p with
  | nil => simp [expand]
  | cons q u ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
    rw [List.flatMap_cons, ih ht, ← he]
    simp only [List.map_cons, List.sum_cons, List.replicate_add, expand]

private lemma decode_stretch (x y : I → ℕ) (f : ℕ → ℕ) (w : List (Piece A I))
    (he : ∀ u ∈ runs w, f ((u.map Prod.snd).map x).sum = ((u.map Prod.snd).map y).sum) :
    (packRuns x w).flatMap (decodeRun f) = w.flatMap (expand y) := by
  have hw : (runs w).flatten = w := List.flatten_splitBy _ _
  conv_rhs => rw [← hw, List.flatten_eq_flatMap, List.flatMap_assoc]
  rw [packRuns, List.flatMap_assoc]
  apply List.flatMap_congr
  intro u hu
  cases u with
  | nil => rfl
  | cons p u =>
    have chain : (p :: u).IsChain fun a b => a.1 = b.1 :=
      (List.isChain_of_mem_splitBy hu).imp fun _ _ h => of_decide_eq_true h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, decodeRun,
      he _ hu, id_eq, expand_eq y chain]

private lemma num_runs (ws : List (List (Piece A I))) :
    (ws.flatMap runs).length ≤ ws.flatten.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.flatten_cons, List.length_append, List.length_append]
    exact Nat.add_le_add (chunkCount _ w) ih

/-- For an alphabet with decidable equality, take stretches with at most `n` pieces in
total and a finite parameter set with parameter zero fixed at one. Replace the parameters
by values below `runBound n`, fixing zeros, ones and parities. A parity-preserving decoder
of multiplicity at most `n * runBound n + 1` expands each packed stretch to the adjusted
pieces. This also holds for sides using these stretches and arbitrary signed variable images. -/
theorem backwardRuns [Finite I] [Zero I] (x : I → ℕ) (h₀ : x 0 = 1)
    (ws : List (List (Piece A I))) {n : ℕ} (hws : ws.flatten.length ≤ n) :
    ∃ (y : I → ℕ) (f : ℕ → ℕ), y 0 = 1 ∧ (∀ i, y i < runBound n) ∧
      (∀ i, y i % 2 = x i % 2) ∧ (∀ i, x i ≤ 1 → y i = x i) ∧
      (∀ k, f k ≤ n * runBound n + 1) ∧ (∀ k, f k % 2 = k % 2) ∧
      (∀ w ∈ ws, (packRuns x w).flatMap (decodeRun f) = w.flatMap (expand y)) ∧
      ∀ {U : Type} (z : U → List ((A × ℕ) × Bool)) (s : List (List (Piece A I) ⊕ (U × Bool))),
        (∀ w, Sum.inl w ∈ s → w ∈ ws) →
        (interpret (packRuns x) z s).flatMap (decodeRun f) =
          interpret (fun w => w.flatMap (expand y)) (fun v => (z v).flatMap (decodeRun f)) s := by
  let es := (ws.flatMap runs).map (List.map Prod.snd)
  have count : es.length ≤ n := by
    unfold es
    rw [List.length_map]
    exact (num_runs ws).trans hws
  have size (e) (he : e ∈ es) : e.length ≤ n := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨w, hw, hu⟩ := List.mem_flatMap.mp hu
    have h := (List.sublist_flatten_of_mem hu).length_le
    rw [runs, List.flatten_splitBy] at h
    rw [List.length_map]
    exact h.trans ((List.sublist_flatten_of_mem hw).length_le.trans hws)
  obtain ⟨y, f, hy, hp, hfix, hf, hfp, he⟩ := shortenSums x es count size
  have stretch (w) (hw : w ∈ ws) :
      (packRuns x w).flatMap (decodeRun f) = w.flatMap (expand y) := by
    apply decode_stretch
    intro u hu
    exact he _ (List.mem_map.mpr ⟨u, List.mem_flatMap.mpr ⟨w, hw, hu⟩, rfl⟩)
  refine ⟨y, f, (hfix 0 h₀.le).trans h₀, hy, hp, hfix, hf, hfp, stretch, ?_⟩
  intro U z s hs
  unfold interpret
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  rintro (w | ⟨v, b⟩) hm
  · exact stretch w (hs w hm)
  · cases b
    · apply invRev_subst (decodeRun f) _ (z v)
      intro a
      simp [decodeRun, FreeGroup.invRev]
    · rfl

end MathlibExt.GroupTheory.WordCompression
