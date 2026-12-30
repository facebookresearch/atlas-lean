/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShuffleSquare
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to UNSHUFFLING A SQUARE

This module proves `satDec_polyManyOneRed_shuffleSquare`: SAT reduces to UNSHUFFLING A SQUARE.

Source:
S. Buss and M. Soltys, "Unshuffling a square is NP-hard", Journal of Computer and System
Sciences 80(4) (2014), 766-776, doi:10.1016/j.jcss.2013.11.002, arXiv:1211.7161
(Section 1, definition of shuffle and square; Theorem 3).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShuffleSquare

open Cslib.Language
open List (replicate range)

private theorem isShuffle_symm {u v w : List ℕ} (h : IsShuffle u v w) : IsShuffle v u w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

private theorem isShuffle_perm {u v w : List ℕ} (h : IsShuffle u v w) : w.Perm (u ++ v) := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact ih.cons a
  | right a _ ih => exact (ih.cons a).trans List.perm_middle.symm

private theorem isShuffle_nil_self : ∀ w : List ℕ, IsShuffle [] w w
  | [] => .nil
  | a :: w => .right a (isShuffle_nil_self w)

/-! ### Squares read with a queue -/

-- Reading `w` from left to right, a queue that starts as `q` can end empty: each symbol of `w`
-- joins the end of the queue, or equals its front and removes it.
private def Drains (q w : List ℕ) : Prop := ∃ u, IsShuffle u (q ++ u) w

private theorem drains_nil {q : List ℕ} : Drains q [] ↔ q = [] := by
  simp [Drains, isShuffle_nil_iff]

private theorem drains_cons {q w : List ℕ} {x : ℕ} :
    Drains q (x :: w) ↔ Drains (q ++ [x]) w ∨ ∃ q', q = x :: q' ∧ Drains q' w := by
  simp only [Drains, isShuffle_cons_iff]
  constructor
  · rintro ⟨u, ⟨u, rfl, h⟩ | ⟨v, hv, h⟩⟩
    · exact .inl ⟨u, by simpa using h⟩
    · cases q with
      | nil =>
        obtain rfl : u = x :: v := hv
        exact .inl ⟨v, isShuffle_symm h⟩
      | cons y q =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hv
        exact .inr ⟨q, rfl, u, h⟩
  · rintro (⟨u, h⟩ | ⟨q, rfl, u, h⟩)
    · exact ⟨x :: u, .inl ⟨u, rfl, by simpa using h⟩⟩
    · exact ⟨u, .inr ⟨q ++ u, rfl, h⟩⟩

-- A symbol `s` that occurs just before and just after `X`, and nowhere else, is matched with
-- itself, so `X` removes everything queued before the first `s`.
private theorem drains_block {s : ℕ} {w : List ℕ} (hw : s ∉ w) (X q p : List ℕ) (hX : s ∉ X)
    (hq : s ∉ q) :
    Drains (q ++ s :: p) (X ++ s :: w) ↔ ∃ y, IsShuffle q y X ∧ Drains (p ++ y) w := by
  induction X generalizing q p with
  | nil =>
    simp only [List.nil_append, drains_cons, isShuffle_nil_iff]
    constructor
    · rintro (⟨u, h⟩ | ⟨q', hq', h⟩)
      · exact absurd ((isShuffle_perm h).mem_iff.mpr (by simp)) hw
      · cases q with
        | nil =>
          obtain rfl := (List.cons.inj hq').2
          exact ⟨[], ⟨rfl, rfl⟩, by simpa using h⟩
        | cons a q => exact absurd (by simp [(List.cons.inj hq').1]) hq
    · rintro ⟨y, ⟨rfl, rfl⟩, h⟩
      exact .inr ⟨p, rfl, by simpa using h⟩
  | cons x X ih =>
    obtain ⟨hx, hX'⟩ := not_or.mp (mt List.mem_cons.mpr hX)
    have ih₁ := ih q (p ++ [x]) hX' hq
    simp only [List.append_assoc, List.singleton_append] at ih₁
    rw [List.cons_append, drains_cons, List.append_assoc, List.cons_append, ih₁]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨q', hq', h⟩)
      · exact ⟨x :: y, .right x hy, h⟩
      · cases q with
        | nil => exact absurd (List.cons.inj hq').1 hx
        | cons a q =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hq'
          obtain ⟨y, hy, h⟩ := (ih q p hX' fun h => hq (.tail _ h)).mp h
          exact ⟨y, .left _ hy, h⟩
    · rintro ⟨y, hy, h⟩
      rcases isShuffle_cons_iff.mp hy with ⟨q, rfl, hy'⟩ | ⟨y, rfl, hy'⟩
      · exact .inr ⟨_, rfl, (ih q p hX' fun h => hq (.tail _ h)).mpr ⟨y, hy', h⟩⟩
      · exact .inl ⟨y, hy', h⟩

-- The blocks `Xs` in a row, each between two copies of a symbol of its own: `s`, `s + 1`, ...
private def fence (s : ℕ) (Xs : List (List ℕ)) : List ℕ :=
  (Xs.zipIdx s).flatMap fun X => X.2 :: (X.1 ++ [X.2])

-- Starting with `q`, each block in turn removes the current word as a subsequence and leaves the
-- word of its other symbols; the last word left is empty.
private def Passes : List ℕ → List (List ℕ) → Prop
  | q, [] => q = []
  | q, X :: Xs => ∃ y, IsShuffle q y X ∧ Passes y Xs

private theorem mem_fence {s x : ℕ} {Xs : List (List ℕ)} (h : x ∈ fence s Xs) :
    s ≤ x ∨ ∃ X ∈ Xs, x ∈ X := by
  obtain ⟨⟨X, i⟩, hi, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨h₁, -, h₂⟩ := List.mem_zipIdx hi
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  exacts [.inl h₁, .inr ⟨X, by simp [h₂], hx⟩, .inl h₁]

private theorem drains_fence {s : ℕ} {q : List ℕ} {Xs : List (List ℕ)} (hq : ∀ x ∈ q, x < s)
    (hXs : ∀ X ∈ Xs, ∀ x ∈ X, x < s) : Drains q (fence s Xs) ↔ Passes q Xs := by
  induction Xs generalizing s q with
  | nil => exact drains_nil
  | cons X Xs ih =>
    obtain ⟨hX, hXs⟩ := List.forall_mem_cons.mp hXs
    have hw : s ∉ fence (s + 1) Xs := fun h => by
      rcases mem_fence h with h | ⟨Y, hY, h⟩
      · omega
      · exact (hXs Y hY s h).false
    rw [show fence s (X :: Xs) = s :: (X ++ s :: fence (s + 1) Xs) by simp [fence], drains_cons,
      or_iff_left fun ⟨q', hq', _⟩ => (hq s (by simp [hq'])).false,
      drains_block hw X q [] (fun h => (hX s h).false) fun h => (hq s h).false]
    refine exists_congr fun y => and_congr_right fun hy => ih (fun x hx => ?_) fun Y hY x hx =>
      (hXs Y hY x hx).trans s.lt_succ_self
    exact (hX x ((isShuffle_perm hy).mem_iff.mpr (List.mem_append_right _ hx))).trans
      s.lt_succ_self

/-! ### Testing for a subsequence -/

-- The word `P` with the marker `1` after each symbol.
private def marked (P : List ℕ) : List ℕ := P.flatMap fun x => [x, 1]

private theorem isShuffle_marked_cons {p : ℕ} {y t P : List ℕ} (hy : 1 ∉ y)
    (h : IsShuffle y t (marked (p :: P))) :
    (∃ y' t', y = p :: y' ∧ t = 1 :: t' ∧ IsShuffle y' t' (marked P)) ∨
      ∃ t', t = p :: 1 :: t' ∧ IsShuffle y t' (marked P) := by
  simp only [marked, List.flatMap_cons, List.cons_append, List.nil_append,
    isShuffle_cons_iff] at h
  rcases h with ⟨y, rfl, ⟨_, rfl, -⟩ | ⟨t, rfl, h⟩⟩ | ⟨_, rfl, ⟨_, rfl, -⟩ | ⟨t, rfl, h⟩⟩
  · simp at hy
  · exact .inl ⟨y, t, rfl, rfl, h⟩
  · simp at hy
  · exact .inr ⟨t, rfl, h⟩

-- Two blocks `marked P` in a row let the subsequences of `P` through unchanged, and nothing else.
private theorem marked_iff {y z P : List ℕ} (hy : 1 ∉ y) (hP : 1 ∉ P) :
    (∃ t, IsShuffle y t (marked P) ∧ IsShuffle t z (marked P)) ↔ z = y ∧ y.Sublist P := by
  constructor
  · rintro ⟨t, h₁, h₂⟩
    have hz : 1 ∉ z := by
      have c₁ := (isShuffle_perm h₁).count_eq 1
      have c₂ := (isShuffle_perm h₂).count_eq 1
      rw [List.count_append] at c₁ c₂
      rw [List.count_eq_zero_of_not_mem hy] at c₁
      exact List.count_eq_zero.mp (by omega)
    replace h₂ := isShuffle_symm h₂
    induction P generalizing y z t with
    | nil =>
      obtain ⟨rfl, rfl⟩ := isShuffle_nil_iff.mp h₁
      exact ⟨(isShuffle_nil_iff.mp h₂).1, .refl _⟩
    | cons p P ih =>
      obtain ⟨hp, hP⟩ := not_or.mp (mt List.mem_cons.mpr hP)
      rcases isShuffle_marked_cons hy h₁ with ⟨y, t, rfl, rfl, h₃⟩ | ⟨t, rfl, h₃⟩ <;>
        rcases isShuffle_marked_cons hz h₂ with ⟨z, t', rfl, ht, h₄⟩ | ⟨t', ht, h₄⟩
      · obtain rfl := (List.cons.inj ht).2
        obtain ⟨rfl, hs⟩ := ih (fun h => hy (.tail _ h)) hP t h₃ (fun h => hz (.tail _ h)) h₄
        exact ⟨rfl, hs.cons_cons p⟩
      · exact absurd (List.cons.inj ht).1 hp
      · exact absurd (List.cons.inj ht).1.symm hp
      · obtain rfl := (List.cons.inj (List.cons.inj ht).2).2
        obtain ⟨rfl, hs⟩ := ih hy hP t h₃ hz h₄
        exact ⟨rfl, hs.cons p⟩
  · rintro ⟨rfl, h⟩
    induction h with
    | slnil => exact ⟨[], .nil, .nil⟩
    | cons p _ ih =>
      obtain ⟨t, h₁, h₂⟩ := ih (fun h => hP (.tail _ h)) hy
      exact ⟨p :: 1 :: t, .right p (.right 1 h₁), .left p (.left 1 h₂)⟩
    | cons_cons p _ ih =>
      obtain ⟨t, h₁, h₂⟩ := ih (fun h => hP (.tail _ h)) (fun h => hy (.tail _ h))
      exact ⟨1 :: t, .left p (.right 1 h₁), .right p (.left 1 h₂)⟩

/-! ### Words of sets of vertices -/

-- A set of vertices is given by its indicator function `f`. The vertex `v` is written as `v + 2`
-- twice, with a `0` in between when it is not in the set.
private def vertexWord (f : ℕ → Bool) (v : ℕ) : List ℕ :=
  if f v then [v + 2, v + 2] else [v + 2, 0, v + 2]

private def setWord (f : ℕ → Bool) (n : ℕ) : List ℕ := (range n).flatMap (vertexWord f)

private theorem mem_vertexWord {f : ℕ → Bool} {v x : ℕ} (h : x ∈ vertexWord f v) :
    x = v + 2 ∨ x = 0 := by
  unfold vertexWord at h
  split at h <;> simp at h <;> omega

private theorem mem_setWord {f : ℕ → Bool} {n x : ℕ} (h : x ∈ setWord f n) :
    x < n + 2 ∧ x ≠ 1 := by
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
  have := List.mem_range.mp hv
  have := mem_vertexWord h
  omega

private theorem exists_eq_cons_of_ne_zero {k x : ℕ} {y w : List ℕ} (hx : x ≠ 0)
    (h : IsShuffle (replicate k 0) y (x :: w)) :
    ∃ y', y = x :: y' ∧ IsShuffle (replicate k 0) y' w :=
  (isShuffle_cons_iff.mp h).resolve_left fun ⟨_, h, _⟩ =>
    hx (List.eq_of_mem_replicate (h ▸ List.mem_cons_self))

-- Removing `k` zeros from the word of the empty set leaves the word of a set of size `k`.
private theorem exists_setWord {k : ℕ} {y vs : List ℕ} (hvs : vs.Nodup)
    (h : IsShuffle (replicate k 0) y (vs.flatMap (vertexWord fun _ => false))) :
    ∃ f : ℕ → Bool, vs.countP f = k ∧ y = vs.flatMap (vertexWord f) := by
  induction vs generalizing k y with
  | nil =>
    obtain ⟨hk, rfl⟩ := isShuffle_nil_iff.mp h
    exact ⟨fun _ => false, ((List.replicate_eq_nil_iff 0).mp hk).symm, rfl⟩
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hvs
    have extend (b : Bool) {l : ℕ} {y : List ℕ}
        (h : IsShuffle (replicate l 0) y (vs.flatMap (vertexWord fun _ => false))) :
        ∃ f : ℕ → Bool, (v :: vs).countP f = l + b.toNat ∧
          vertexWord (fun _ => b) v ++ y = (v :: vs).flatMap (vertexWord f) := by
      obtain ⟨f, rfl, rfl⟩ := ih hvs h
      have hf : ∀ u ∈ vs, Function.update f v b u = f u := fun u hu =>
        Function.update_of_ne (by rintro rfl; exact hv hu) _ _
      refine ⟨Function.update f v b, ?_, ?_⟩
      · rw [List.countP_cons, List.countP_congr fun u hu => by rw [hf u hu]]
        cases b <;> simp
      · rw [List.flatMap_cons, List.flatMap_congr (f := vertexWord (Function.update f v b))
          (g := vertexWord f) fun u hu => by simp [vertexWord, hf u hu]]
        simp [vertexWord]
    obtain ⟨y, rfl, h₁⟩ := exists_eq_cons_of_ne_zero (by simp) h
    rcases isShuffle_cons_iff.mp h₁ with ⟨l, hl, h₂⟩ | ⟨y, rfl, h₂⟩
    · obtain _ | k := k
      · simp at hl
      · obtain rfl := (List.cons.inj hl).2
        obtain ⟨y, rfl, h₃⟩ := exists_eq_cons_of_ne_zero (by simp) h₂
        exact extend true h₃
    · obtain ⟨y, rfl, h₃⟩ := exists_eq_cons_of_ne_zero (by simp) h₂
      exact extend false h₃

-- Conversely, removing one zero for each element of a set leaves the word of the set.
private theorem isShuffle_setWord (f : ℕ → Bool) (vs : List ℕ) :
    IsShuffle (replicate (vs.countP f) 0) (vs.flatMap (vertexWord f))
      (vs.flatMap (vertexWord fun _ => false)) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    cases h : f v
    · simpa [vertexWord, h] using ih.right (v + 2) |>.right 0 |>.right (v + 2)
    · simpa [vertexWord, h, List.replicate_succ] using
        ih.right (v + 2) |>.left 0 |>.right (v + 2)

-- The word of a set that contains `v` has no subsequence `v 0 v`.
private theorem not_sublist_of_mem {f : ℕ → Bool} {v : ℕ} (hf : f v = true) {vs : List ℕ}
    (hvs : vs.Nodup) : ¬ [v + 2, 0, v + 2].Sublist (vs.flatMap (vertexWord f)) := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    obtain ⟨hu, hvs⟩ := List.nodup_cons.mp hvs
    rw [List.flatMap_cons]
    by_cases huv : u = v
    · subst huv
      have hr : u + 2 ∉ vs.flatMap (vertexWord f) := fun h => by
        obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
        obtain rfl : u = w := by have := mem_vertexWord h; omega
        exact hu hw
      have hs : ¬ [0, u + 2].Sublist (vs.flatMap (vertexWord f)) := fun h =>
        hr (h.subset (by simp))
      simp [vertexWord, hf, List.cons_sublist_cons', hr, hs]
    · cases h : f u <;> simp [vertexWord, h, List.cons_sublist_cons', Ne.symm huv, ih hvs]

-- For `i < j`, the word of a set is a subsequence of the word of `{i}` followed by the word of
-- `{j}` exactly when the set contains `i` or `j`.
private theorem setWord_sublist_iff {f : ℕ → Bool} {n i j : ℕ} (hij : i < j) (hj : j < n) :
    (setWord f n).Sublist (setWord (· == i) n ++ setWord (· == j) n) ↔
      f i = true ∨ f j = true := by
  constructor
  · intro h
    by_contra hf
    simp only [not_or, Bool.not_eq_true] at hf
    have hs : [i, j].Sublist (range n) := by
      have := (List.singleton_sublist.mpr (List.mem_range.mpr hij)).append (.refl [j])
      rw [← List.range_succ] at this
      exact this.trans (List.range_sublist.mpr hj)
    have h' : ([i + 2, 0, i + 2] ++ [j + 2, 0, j + 2]).Sublist
        (setWord (· == i) n ++ setWord (· == j) n) := by
      simpa [vertexWord, hf] using (hs.flatMap (vertexWord f)).trans h
    obtain ⟨l₁, l₂, he, h₁, h₂⟩ := List.sublist_append_iff.mp h'
    rcases List.append_eq_append_iff.mp he with ⟨t, rfl, -⟩ | ⟨t, -, rfl⟩
    · exact not_sublist_of_mem (by simp) List.nodup_range
        ((List.sublist_append_left _ _).trans h₁)
    · exact not_sublist_of_mem (by simp) List.nodup_range
        ((List.sublist_append_right _ _).trans h₂)
  · have key (u : ℕ) (hu : f u = true) : (setWord f n).Sublist (setWord (· == u) n) := by
      refine .flatMap_right _ fun v _ => ?_
      by_cases hv : v = u
      · subst hv
        simp [vertexWord, hu]
      · cases h : f v <;> simp [vertexWord, hv, h]
    rintro (h | h)
    · exact (key i h).trans (List.sublist_append_left _ _)
    · exact (key j h).trans (List.sublist_append_right _ _)

/-! ### The word of a vertex cover instance -/

private def edgeBlock (n : ℕ) (e : ℕ × ℕ) : List ℕ :=
  marked (setWord (· == e.1) n ++ setWord (· == e.2) n)

-- The first two blocks leave the word of a set of `k` vertices; the blocks of each edge let it
-- through when the set contains an end of the edge; the last two remove it.
private def blocks (n k : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  replicate k 0 :: setWord (fun _ => false) n ::
    (es.flatMap (fun e => [edgeBlock n e, edgeBlock n e]) ++
      [setWord (fun _ => false) n, replicate k 0])

private theorem passes_edges {n : ℕ} {f : ℕ → Bool} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (Xs : List (List ℕ)) :
    Passes (setWord f n) (es.flatMap (fun e => [edgeBlock n e, edgeBlock n e]) ++ Xs) ↔
      (∀ e ∈ es, f e.1 = true ∨ f e.2 = true) ∧ Passes (setWord f n) Xs := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨⟨h₁, h₂⟩, he⟩ := List.forall_mem_cons.mp he
    rw [List.forall_mem_cons, and_assoc, ← ih he, ← setWord_sublist_iff h₁ h₂]
    have hc (g : ℕ → Bool) : 1 ∉ setWord g n := fun h => (mem_setWord h).2 rfl
    have key {z : List ℕ} := marked_iff (z := z) (hc f)
      (by simp [hc] : 1 ∉ setWord (· == e.1) n ++ setWord (· == e.2) n)
    constructor
    · rintro ⟨t, ht, z, hz, h⟩
      obtain ⟨rfl, hs⟩ := key.mp ⟨t, ht, hz⟩
      exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩
      obtain ⟨t, ht, hz⟩ := key.mpr ⟨rfl, hs⟩
      exact ⟨t, ht, _, hz, h⟩

-- The word of an instance is a square exactly when some set of `k` vertices contains an end of
-- every edge.
private theorem feasible_iff {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    ShuffleSquareFeasible (fence (n + 2) (blocks n k es)) ↔
      ∃ f : ℕ → Bool, (range n).countP f = k ∧ ∀ e ∈ es, f e.1 = true ∨ f e.2 = true := by
  have hz : ∀ x ∈ replicate k 0, x < n + 2 := fun x h => by
    rw [List.eq_of_mem_replicate h]
    omega
  have hs (g : ℕ → Bool) : ∀ x ∈ setWord g n, x < n + 2 := fun x h => (mem_setWord h).1
  have hb (e : ℕ × ℕ) : ∀ x ∈ edgeBlock n e, x < n + 2 := by
    simp only [edgeBlock, marked, List.mem_flatMap, List.mem_append]
    rintro x ⟨y, hy, hx⟩
    have := hy.elim (hs _ y) (hs _ y)
    simp at hx
    omega
  have hXs : ∀ X ∈ blocks n k es, ∀ x ∈ X, x < n + 2 := by
    intro X hX
    simp only [blocks, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil,
      or_false] at hX
    rcases hX with rfl | rfl | ⟨e, -, rfl | rfl⟩ | rfl | rfl
    exacts [hz, hs _, hb e, hb e, hs _, hz]
  change Drains [] _ ↔ _
  rw [drains_fence (by simp) hXs]
  constructor
  · rintro ⟨y, hy, z, hz, h⟩
    obtain rfl : y = replicate k 0 := by simpa using (isShuffle_perm hy).symm
    obtain ⟨f, hf, rfl⟩ := exists_setWord List.nodup_range hz
    exact ⟨f, hf, ((passes_edges he _).mp h).1⟩
  · rintro ⟨f, rfl, hf⟩
    have h := isShuffle_setWord f (range n)
    exact ⟨_, isShuffle_nil_self _, _, h, (passes_edges he _).mpr
      ⟨hf, _, isShuffle_symm h, _, isShuffle_symm (isShuffle_nil_self _), rfl⟩⟩

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing mem_edges)

private theorem vertexCover_iff {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) = true ↔ ∃ f : ℕ → Bool, (range n).countP f = k ∧
      ∀ e ∈ edgesOfBits n bits, f e.1 = true ∨ f e.2 = true := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb, KGVerify.cover_iff]
  have hc (f : ℕ → Bool) :
      (range n).countP f = (Finset.univ.filter fun v : Fin n => f v = true).card := by
    rw [← List.map_coe_finRange_eq_range, List.countP_map, List.countP_eq_length_filter]
    rfl
  constructor
  · rintro ⟨s, rfl, hs⟩
    let f (v : ℕ) : Bool := decide (v ∈ s.map Fin.valEmbedding)
    have hf (v : Fin n) : f v = true ↔ v ∈ s := by simp [f, Fin.val_inj]
    refine ⟨f, by simp [hc, hf], fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := edge_increasing he
    have := hs ⟨e.1, h₁.trans h₂⟩ ⟨e.2, h₂⟩ h₁
    simpa [KGVerify.Mode.ok, (mem_edges hb h₁ h₂).mp he, ← hf] using this
  · rintro ⟨f, hf, he⟩
    refine ⟨_, (hc f).symm.trans hf, fun u v huv => ?_⟩
    cases ha : adjBits n bits u v
    · rfl
    · simpa [KGVerify.Mode.ok] using he (u, v) ((mem_edges hb huv v.2).mpr ha)

/-! ### Polynomial time -/

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

private theorem polyFence {α : Type} [BitstringEncoding α] {s : α → ℕ} {Xs : α → List (List ℕ)}
    (hs : PolyRaw s) (hX : PolyRaw Xs) : PolyRaw fun a => fence (s a) (Xs a) := by
  have hi : PolyRaw fun q : α × (List ℕ × ℕ) => s q.1 + q.2.2 :=
    ((PolyRaw.fst.comp hs).pair (PolyRaw.snd.comp PolyRaw.snd)).comp
      Cslib.Complexity.PolynomialEncoding.BinaryNatArith.natAdd_raw
  refine (hX.listFlatMapIdx (f := fun a X => (s a + X.2) :: (X.1 ++ [s a + X.2]))
    (hi.cons ((PolyRaw.snd.comp PolyRaw.fst).append hi.singleton))).congr fun a => ?_
  simp [fence, List.zipIdx_eq_map_add (i := s a), List.flatMap_map]

private theorem polySetWord {α : Type} [BitstringEncoding α] {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : PolyRaw fun a => range (n a)) (hf : PolyRaw fun q : α × ℕ => f q.1 q.2) :
    PolyRaw fun a => setWord (f a) (n a) := by
  have hv : PolyRaw fun q : α × ℕ => q.2 + 2 := (PolyRaw.snd.comp PolyRaw.succ).comp PolyRaw.succ
  exact hn.listFlatMap
    (hf.ite (hv.cons hv.singleton) (hv.cons ((PolyRaw.const 0).cons hv.singleton)))

private theorem polyEdgeBlock {α : Type} [BitstringEncoding α] {n : α → ℕ} {e : α → ℕ × ℕ}
    (hn : PolyRaw fun a => range (n a)) (he : PolyRaw e) :
    PolyRaw fun a => edgeBlock (n a) (e a) := by
  have hc {u : α → ℕ} (hu : PolyRaw u) : PolyRaw fun a => setWord (· == u a) (n a) :=
    polySetWord (f := fun a v => v == u a) hn
      ((PolyRaw.snd.pair (PolyRaw.fst.comp hu)).comp PolyRaw.natEq)
  exact ((hc (he.comp PolyRaw.fst)).append (hc (he.comp PolyRaw.snd))).listFlatMap
    (f := fun _ x => [x, 1]) (PolyRaw.snd.cons (PolyRaw.const 1).singleton)

-- An encoded graph instance with its parsed form: vertex count, edges, target size, and a number
-- that is not used. The vertex count and the target size are in binary, but the length of the
-- encoding bounds them.
private abbrev Input := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def wordOf (p : Input) : List ℕ :=
  fence (min p.2.1 p.1.length + 2)
    (blocks (min p.2.1 p.1.length) (min p.2.2.2.1 p.1.length) p.2.2.1)

private theorem polyWordOf : PolyRaw wordOf := by
  have hL : PolyRaw fun p : Input => p.1.length := PolyRaw.fst.comp PolyRaw.length
  have hmin {g : Input → ℕ} (hg : PolyRaw g) : PolyRaw fun p => min (g p) p.1.length := by
    refine (((hg.pair hL).comp PolyRaw.natLt).ite hg hL).congr fun p => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  have hrange {g : Input → ℕ} (hg : PolyRaw g) :
      PolyRaw fun p : Input => range (min (g p) p.1.length) :=
    (hmin hg).range Polynomial.X fun p => by
      have h := PolyRaw.length_le_encode_list p.1
      rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
  have hn : PolyRaw fun p : Input => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hes : PolyRaw fun p : Input => p.2.2.1 := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw fun p : Input => p.2.2.2.1 :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hz : PolyRaw fun p : Input => replicate (min p.2.2.2.1 p.1.length) 0 :=
    ((hrange hk).listMap (f := fun _ _ => 0) (PolyRaw.const 0)).congr fun p => by simp
  have hf := polySetWord (f := fun _ _ => false) (hrange hn) (PolyRaw.const false)
  have hb := polyEdgeBlock (n := fun q : Input × (ℕ × ℕ) => min q.1.2.1 q.1.1.length)
    (PolyRaw.fst.comp (hrange hn)) PolyRaw.snd
  exact polyFence (((hmin hn).comp PolyRaw.succ).comp PolyRaw.succ)
    (hz.cons (hf.cons ((hes.listFlatMap (hb.cons hb.singleton)).append (hf.cons hz.singleton))))

open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte polyIsEmpty polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

-- An input that is no graph instance goes to a word with one symbol, which is not a square.
private theorem vertexCover_reduction :
    Cslib.Complexity.PolyManyOneRed vertexCoverDec shuffleSquareDec := by
  obtain ⟨F, hF, spec⟩ := polyWordOf
  have hc := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then bitEncode ([0] : List ℕ)
      else F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (hc.comp polyIsEmpty) (polyConst _) ((polyPack polyEncode hc).comp hF), fun x => ?_⟩
  have sq (w : List ℕ) : shuffleSquareDec (bitEncode w) = true ↔ ShuffleSquareFeasible w := by
    simp only [shuffleSquareDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact and_iff_right trivial
  have bad : shuffleSquareDec (bitEncode ([0] : List ℕ)) = false := by
    rw [Bool.eq_false_iff, ne_eq, sq]
    simp [ShuffleSquareFeasible, isShuffle_cons_iff, isShuffle_nil_iff]
  beta_reduce
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [ite_eq_left (by simp [cliqueToDensest, hx]), bad]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · have hd : cliqueToDensest (encodeKG k n bits) =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by simp [cliqueToDensest, hb]
    have hl : (encodeKG k n bits).length = k + (n + (bits.length + 1) + 1) := by simp [encodeKG]
    have hw : wordOf (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2) =
        fence (n + 2) (blocks n k (edgesOfBits n bits)) := by
      simp only [wordOf]
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    rw [hd, ite_eq_right (by rw [PolyRaw.encode_pair]; cases bitEncode n <;> simp [delimit]),
      ← PolyRaw.encode_pair, spec, hw, Bool.eq_iff_iff, sq, vertexCover_iff hb,
      feasible_iff fun e he => edge_increasing he]
  · rw [ite_eq_left (by simp [cliqueToDensest, hb]), bad, Bool.eq_false_iff]
    exact fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to UNSHUFFLING A SQUARE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Buss and Soltys (2014), Theorem 3. -/
public theorem satDec_polyManyOneRed_shuffleSquare :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shuffleSquareDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    vertexCover_reduction

end MetaMathlibExt.Complexity.NPComplete.ShuffleSquare
