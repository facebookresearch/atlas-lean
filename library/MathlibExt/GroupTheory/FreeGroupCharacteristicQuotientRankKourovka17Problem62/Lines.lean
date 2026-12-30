/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Cuts
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Group

/-!
# Lines in a free group with equidistributed turns

Oriented geodesic lines in the Cayley tree of a free group. A *turn* of a line is a pair of
consecutive labels; the second is never the inverse of the first. This module studies lines in which
all possible turns occur about equally often in every long interval (`IsRegular`). In rank at least
three, let the image of such a line under an automorphism `e` run, for a long enough interval, along
a translate of the image of another one with the same error under an automorphism `f`, as seen from
two pins (`Line.Pin`). Then `f⁻¹ ∘ e` is, up to a change of base point, a permutation of the
letters, which matches the labels of the two lines between the pins
(`Line.exists_relabelling_of_pins`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted

open FreeGroup hiding map_one map_mul map_inv

variable {n : ℕ}

/-! ### Lines and the sequences that follow them -/

/-- The sequence `d` of letters is regular with error `b`: if `k ≤ 3 * b + 1` and the interval from
`i` to `j` has more than `turnCount n * k + b` integers, then for any two different letters `a` and
`c` there are `k + 1` different indices `m` with `i < m < j` such that the inverse of `d (m - 1)` is
`a` and `d m` is `c`. A line is regular with error `b` if the sequence of its labels is. -/
def IsRegular (d : ℤ → Letter n) (b : ℕ) : Prop :=
  ∀ (i j : ℤ) (k : ℕ), k ≤ 3 * b + 1 → (turnCount n * k + b : ℕ) < j + 1 - i →
    ∀ a c : Letter n, a ≠ c → ∃ f : Fin (k + 1) → ℤ, Function.Injective f ∧
      ∀ t, i < f t ∧ f t < j ∧ invLetter (d (f t - 1)) = a ∧ d (f t) = c

/-- An oriented geodesic line in the free group of rank `n`, with vertices indexed by the integers.
Forward along the line, the direction from `vertex i` to every later vertex is `label i`; back along
the line, the direction from `vertex i` to every earlier vertex is the inverse of `label (i - 1)`.
No `label i` is the inverse of `label (i - 1)`. -/
structure Line (n : ℕ) where
  /-- The vertex with index `i`. -/
  vertex : ℤ → FreeRank n
  /-- The letter that leads from the vertex with index `i` to the next one. -/
  label : ℤ → Letter n
  step : ∀ i, vertex (i + 1) = vertex i * FreeGroup.mk [label i]
  forward : ∀ i j, i < j → direction (vertex i) (vertex j) = some (label i)
  backward : ∀ i j, j < i → direction (vertex i) (vertex j) = some (invLetter (label (i - 1)))
  proper : ∀ i, invLetter (label (i - 1)) ≠ label i

namespace Line
variable (L : Line n)

/-- The vertices with indices `i < j` are different. -/
lemma vertex_ne {i j : ℤ} (h : i < j) : L.vertex i ≠ L.vertex j := by
  intro he
  have hh := L.forward i j h
  simp [direction, he] at hh

/-- Vertices with different indices are different. -/
private lemma vertex_injective : Function.Injective L.vertex := by
  intro i j h
  rcases lt_trichotomy i j with hl | hl | hl
  · exact False.elim (L.vertex_ne hl h)
  · exact hl
  · exact False.elim (L.vertex_ne hl h.symm)

/-- If `(vertex i, label i)` and `(vertex j, label j)` are crossings of `X` and `Y` and `i < m < j`,
then from `vertex m` the sequence `X` points back along the line, to the inverse of `label (m - 1)`,
and `Y` points forward, to `label m`. -/
private lemma pointsTo_of_crosses {X Y : ElementSeq n} {i j m : ℤ}
    (hi : Crosses X Y (L.vertex i) (L.label i)) (hj : Crosses X Y (L.vertex j) (L.label j))
    (him : i < m) (hmj : m < j) :
    PointsTo X (L.vertex m) (invLetter (L.label (m - 1))) ∧
      PointsTo Y (L.vertex m) (L.label m) := by
  obtain ⟨p, hp⟩ := hi.2
  obtain ⟨q, hq⟩ := hj.1
  constructor
  · refine ⟨p, fun t ht => ?_⟩
    change direction (L.vertex m) (X t) = _
    rw [direction_eq_of_ne (L.vertex_ne him) (by rw [L.forward _ _ him]; exact hp t ht)]
    exact L.backward _ _ him
  · refine ⟨q, fun t ht => ?_⟩
    have hh : direction (L.vertex j) (Y t) ≠ direction (L.vertex j) (L.vertex m) := by
      rw [L.backward _ _ hmj, show direction (L.vertex j) (Y t) = _ from hq t ht]
      exact fun he => L.proper j (Option.some.inj he.symm)
    exact (direction_eq_of_ne (L.vertex_ne hmj).symm hh).trans (L.forward _ _ hmj)

/-- Every crossing of `X` and `Y` lies on the line: it is a pair `(vertex i, label i)`. -/
private def Traces (X Y : ElementSeq n) : Prop :=
  ∀ v d, Crosses X Y v d → ∃ i, v = L.vertex i ∧ d = L.label i

/-- Let the line be regular with error `b`, let `(vertex i, label i)` and `(vertex j, label j)` be
crossings of `X` and `Y`, let `k ≤ 3 * b + 1`, and let the interval from `i` to `j` have more than
`turnCount n * k + b` integers. Then any two different letters have `k + 1` different vertices from
which `X` points to the first and `Y` to the second. -/
private lemma isWide {X Y : ElementSeq n} {b : ℕ} (h : IsRegular L.label b) {i j : ℤ}
    (hi : Crosses X Y (L.vertex i) (L.label i)) (hj : Crosses X Y (L.vertex j) (L.label j)) (k : ℕ)
    (hk : k ≤ 3 * b + 1) (hl : (turnCount n * k + b : ℕ) < j + 1 - i) : IsWide X Y (k + 1) := by
  intro a c hac
  obtain ⟨f, hf, hp⟩ := h i j k hk hl a c hac
  refine ⟨L.vertex ∘ f, L.vertex_injective.comp hf, fun t => ?_⟩
  obtain ⟨h₁, h₂, rfl, rfl⟩ := hp t
  exact L.pointsTo_of_crosses hi hj h₁ h₂

/-- Let the line be regular with error `b`, let every crossing of `X` and `Y` lie on it, and let
`k ≤ 3 * b + 1`. Then `X` and `Y` have at most `turnCount n * k + b` crossings, or any two different
letters have `k + 1` different vertices from which `X` points to the first and `Y` to the second. -/
private lemma crossingsLE_or_isWide {X Y : ElementSeq n} {b : ℕ} (h : IsRegular L.label b)
    (ht : L.Traces X Y) (k : ℕ) (hk : k ≤ 3 * b + 1) :
    CrossingsLE X Y (turnCount n * k + b) ∨ IsWide X Y (k + 1) := by
  classical
  refine or_iff_not_imp_right.mpr fun hw => ?_
  let P := fun i => Crosses X Y (L.vertex i) (L.label i)
  let r : ℤ := ↑(turnCount n * k + b)
  have short (i j : ℤ) (hi : P i) (hj : P j) : j + 1 - i ≤ r :=
    le_of_not_gt fun hlt => hw (L.isWide h hi hj k hk hlt)
  by_cases he : ∃ i, P i
  · obtain ⟨i, hi⟩ := he
    let S := (Finset.Icc (i - r) (i + r)).filter P
    have hs (j : ℤ) (hj : P j) : j ∈ S := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by
        have := short i j hi hj; have := short j i hj hi; omega), hj⟩
    have hs' : S.Nonempty := ⟨i, hs i hi⟩
    let a := S.min' hs'
    let c := S.max' hs'
    have ha : P a := (Finset.mem_filter.mp (S.min'_mem hs')).2
    have hc : P c := (Finset.mem_filter.mp (S.max'_mem hs')).2
    refine ⟨(Finset.Icc a c).image (fun j => (L.vertex j, L.label j)), ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Int.card_Icc]
      exact Int.toNat_le.mpr (short a c ha hc)
    · intro v d hv
      obtain ⟨j, rfl, rfl⟩ := ht v d hv
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr
        ⟨S.min'_le j (hs j hv), S.le_max' j (hs j hv)⟩, rfl⟩
  · refine ⟨∅, by simp, ?_⟩
    intro v d hv
    obtain ⟨j, rfl, rfl⟩ := ht v d hv
    exact False.elim (he ⟨j, hv⟩)

/-! ### Which crossings lie on a line -/

/-- If the direction from `v` to `g * a`, for a letter `a`, is `d` and the direction from `v` to `g`
is not, then `v = g` and `d = a`. -/
private lemma eq_of_direction_step {g v : FreeRank n} {a d : Letter n} (h₁ : direction v g ≠ some d)
    (h₂ : direction v (g * FreeGroup.mk [a]) = some d) : v = g ∧ d = a := by
  by_cases he : v = g
  · subst g
    rw [direction, inv_mul_cancel_left] at h₂
    exact ⟨rfl, (Option.some.inj h₂).symm⟩
  have hx : direction g (g * FreeGroup.mk [a]) = some a := by
    rw [direction, inv_mul_cancel_left]; rfl
  by_cases hy : direction g v = some a
  · obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hy
    have ht : v = g * FreeGroup.mk [a] * FreeGroup.mk w := by
      rw [mul_assoc, mul_mk, show [a] ++ w = (g⁻¹ * v).toWord from hw.symm, mk_toWord,
        mul_inv_cancel_left]
    have hm : IsReduced (a :: w) := hw ▸ isReduced_toWord (x := g⁻¹ * v)
    have hn : (FreeGroup.mk w).toWord = w := by
      rw [toWord_mk, (hm.infix (L₁ := w) ⟨[a], [], by simp⟩).reduce_eq]
    have hp : (FreeGroup.mk w)⁻¹.toWord.head? = some d := by
      rw [direction, ht, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] at h₂
      exact h₂
    have hq : (v⁻¹ * g).toWord = invRev w ++ invRev [a] := by
      rw [← invRev_append, show [a] ++ w = (g⁻¹ * v).toWord from hw.symm, ← toWord_inv]; simp
    rw [toWord_inv, hn] at hp
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hp
    exact False.elim (h₁ (by rw [direction, hq, hl]; rfl))
  exact False.elim (h₁ ((direction_eq_of_ne (Ne.symm he) (hx.trans_ne (Ne.symm hy))).symm.trans h₂))

/-- Let `i ≤ j`. If the direction from `v` to `vertex j` is `d` and the direction from `v` to
`vertex i` is not, then `v = vertex m` and `d = label m` for some `m` with `i ≤ m < j`. -/
private lemma exists_vertex_eq {i j : ℤ} {v : FreeRank n} {d : Letter n} (hij : i ≤ j)
    (hi : direction v (L.vertex i) ≠ some d) (hj : direction v (L.vertex j) = some d) :
    ∃ m, i ≤ m ∧ m < j ∧ v = L.vertex m ∧ d = L.label m := by
  by_cases he : i = j
  · exact False.elim (hi (he.symm ▸ hj))
  by_cases hc : direction v (L.vertex (i + 1)) = some d
  · rw [L.step] at hc
    exact ⟨i, le_rfl, by omega, eq_of_direction_step hi hc⟩
  · obtain ⟨m, h₁, h₂, h₃⟩ := exists_vertex_eq (i := i + 1) (by omega) hc hj
    exact ⟨m, by omega, h₂, h₃⟩
termination_by (j - i).toNat
decreasing_by omega

/-- The sequences `X` and `Y` visit the line: for every `M` there are indices `i ≤ j` such that
`vertex i` is a term of `X` and `vertex j` a term of `Y`, both of position at least `M`. -/
private def Visits (X Y : ElementSeq n) : Prop :=
  ∀ M : ℕ, ∃ i j : ℤ, i ≤ j ∧ (∃ m ≥ M, X m = L.vertex i) ∧ ∃ m ≥ M, Y m = L.vertex j

/-- If `X` and `Y` visit the line, then every crossing of `X` and `Y` lies on it. -/
private lemma traces_of_visits {X Y : ElementSeq n} (h : L.Visits X Y) : L.Traces X Y := by
  intro v d hxy
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hxy
  obtain ⟨i, j, hij, ⟨s, hs, hs'⟩, t, ht, ht'⟩ := h (max p q)
  obtain ⟨m, _, _, hm⟩ := L.exists_vertex_eq (v := v) (d := d) hij
    (by rw [← hs']; exact hq s (by omega)) (by rw [← ht']; exact hp t (by omega))
  exact ⟨m, hm⟩

/-- The sequence `X` forks at `v`: for every letter `a`, infinitely many of its terms do not lie in
the direction `a` from `v`. -/
private def Forks (X : ElementSeq n) (v : FreeRank n) : Prop :=
  ∀ a M, ∃ m ≥ M, direction v (X m) ≠ some a

/-- If `X` forks at `v` and `v ≠ u`, then infinitely many terms of `X` lie in the direction from `u`
to `v`. -/
private lemma exists_direction_eq_of_forks {X : ElementSeq n} {v : FreeRank n} (hf : Forks X v)
    (u : FreeRank n) (M : ℕ) (hne : v ≠ u) : ∃ m ≥ M, direction u (X m) = direction u v := by
  obtain ⟨a, ha⟩ := exists_head?_eq_some (g := v⁻¹ * u) (by rw [Ne, inv_mul_eq_one]; exact hne)
  obtain ⟨m, hm, hx⟩ := hf a M
  exact ⟨m, hm, direction_eq_of_ne hne (by rw [show direction v u = some a from ha]; exact hx)⟩

/-- If `X` forks at `vertex i` and `Y` at `vertex j`, where `i ≤ j ≤ i + N`, then `X` and `Y` have
at most `N` crossings. -/
private lemma crossingsLE {X Y : ElementSeq n} {i j : ℤ} {N : ℕ} (hij : i ≤ j)
    (hN : j - i ≤ (N : ℤ)) (hl : Forks X (L.vertex i)) (hr : Forks Y (L.vertex j)) :
    CrossingsLE X Y N := by
  refine ⟨(Finset.Ico i j).image (fun k => (L.vertex k, L.label k)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Int.card_Ico]; omega
  intro v d hv
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hv
  have hi : direction v (L.vertex i) ≠ some d := by
    by_cases he : L.vertex i = v
    · simp [he, direction]
    obtain ⟨m, hm, heq⟩ := exists_direction_eq_of_forks hl v q he
    rw [← heq]; exact hq m hm
  have hj : direction v (L.vertex j) = some d := by
    by_cases he : L.vertex j = v
    · obtain ⟨m, hm, heq⟩ := hr d p
      rw [he] at heq
      exact False.elim (heq (hp m hm))
    obtain ⟨m, hm, heq⟩ := exists_direction_eq_of_forks hr v p he
    rw [← heq]; exact hp m hm
  obtain ⟨m, hm, hm', rfl, rfl⟩ := L.exists_vertex_eq hij hi hj
  exact Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm, hm'⟩, rfl⟩

/-- Let `n ≥ 3`, let `X` and `Y` escape and have at most `turnCount n * (2 * b + 1) + b` crossings,
and let any two different letters have `2 * b + 1` different vertices from which `X` points to the
first and `Y` to the second. If every crossing of the images of `X` and `Y` under `e` lies on a line
that is regular with error `b`, then `e` is a relabelling. -/
private lemma isRelabelling_of_isWide (hn : 3 ≤ n) (e : FreeRank n ≃* FreeRank n)
    {X Y : ElementSeq n} (hX : Escapes X) (hY : Escapes Y) {k b : ℕ} (hk : k = b + b + 1)
    (hw : IsWide X Y k) (ht : CrossingsLE X Y (turnCount n * k + b)) (h : IsRegular L.label b)
    (hL : L.Traces (e ∘ X) (e ∘ Y)) : IsRelabelling e := by
  have hp : 0 < turnCount n := Nat.mul_pos (by omega) (by omega)
  let l := k + b / turnCount n
  have hl : l ≤ 3 * b + 1 := by
    have := Nat.div_le_self b (turnCount n)
    unfold l; omega
  have ht₁ : turnCount n * (b / turnCount n) ≤ b := Nat.mul_div_le _ _
  have ht₂ : b < turnCount n * (b / turnCount n + 1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_lt b hp
    have := Nat.mod_add_div b (turnCount n)
    omega
  rcases L.crossingsLE_or_isWide h hL l hl with hb | hw'
  · by_contra he
    have hh := (turnCount_mul_le hn e hX hY hw hb).2 he
    unfold l at hh
    rw [Nat.mul_add] at hh
    omega
  · have hx : e.symm ∘ (e ∘ X) = X := funext fun j => e.symm_apply_apply (X j)
    have hy : e.symm ∘ (e ∘ Y) = Y := funext fun j => e.symm_apply_apply (Y j)
    have hh := (turnCount_mul_le hn e.symm (hX.map e) (hY.map e) hw'
      (N := turnCount n * k + b) (by rw [hx, hy]; exact ht)).1
    unfold l at hh
    rw [Nat.add_assoc, Nat.mul_add] at hh
    omega

/-! ### Lines that span an interval of another line -/

/-- The line `M` spans, through `e`, the interval from `i` to `j` of the line `L`: for every `N`
there are indices `s ≤ t` such that the preimages under `e` of the vertices `s` and `t` of `M` have
length at least `N`, the first lies from `L.vertex i` in the direction back along `L`, and the
second lies from `L.vertex j` in the direction forward along `L`. -/
private def Spans (M : Line n) (e : FreeRank n ≃* FreeRank n) (i j : ℤ) : Prop :=
  ∀ N : ℕ, ∃ s t : ℤ, s ≤ t ∧ N ≤ norm (e.symm (M.vertex s)) ∧ N ≤ norm (e.symm (M.vertex t)) ∧
    direction (L.vertex i) (e.symm (M.vertex s)) = some (invLetter (L.label (i - 1))) ∧
    direction (L.vertex j) (e.symm (M.vertex t)) = some (L.label j)

/-- If `M` spans, through `e`, the interval from `i` to `j` of `L`, and `i ≤ u` and `v ≤ j`, then it
spans the interval from `u` to `v`. -/
private lemma spans_mono {M : Line n} {e : FreeRank n ≃* FreeRank n} {i j u v : ℤ}
    (h : L.Spans M e i j) (hi : i ≤ u) (hj : v ≤ j) : L.Spans M e u v := by
  intro N
  obtain ⟨s, t, hst, hs, ht, ha, hb⟩ := h N
  refine ⟨s, t, hst, hs, ht, ?_, ?_⟩
  · rcases hi.eq_or_lt with rfl | hi
    · exact ha
    · refine (direction_eq_of_ne (L.vertex_ne hi) ?_).trans (L.backward _ _ hi)
      rw [ha, L.forward _ _ hi]; exact fun he => L.proper i (Option.some.inj he)
  · rcases hj.eq_or_lt with rfl | hj
    · exact hb
    · refine (direction_eq_of_ne (L.vertex_ne hj).symm ?_).trans (L.forward _ _ hj)
      rw [hb, L.backward _ _ hj]; exact fun he => L.proper j (Option.some.inj he.symm)

/-- Let `n ≥ 3` and `x ≠ z`, and let `f` be a sequence whose term `f m` has length at least `m` and
does not lie in the direction from `x` to `z`. Then there is a sequence `X` with `X (2 * m) = f m`
that escapes and forks at `x`, and all of whose terms lie in the direction from `z` to `x`. -/
private lemma exists_forks (hn : 3 ≤ n) (x z : FreeRank n) (hxz : x ≠ z) (f : ElementSeq n)
    (h : ∀ m, m ≤ norm (f m)) (hf : ∀ m, direction x (f m) ≠ direction x z) :
    ∃ X : ElementSeq n, Escapes X ∧ Forks X x ∧ (∀ m, X (2 * m) = f m) ∧
      (∀ m, direction z (X m) = direction z x) := by
  have fresh (m : ℕ) : ∃ g : FreeRank n, m ≤ norm g ∧ direction x g ≠ direction x z ∧
    direction x g ≠ direction x (f m) := by
    obtain ⟨a, h₁, h₂⟩ := exists_letter_ne_ne hn (direction x z) (direction x (f m))
    obtain ⟨g, hg, ha⟩ := exists_lt_norm_head?_eq a (norm x + m)
    have ht := norm_mul_le x⁻¹ (x * g)
    rw [inv_mul_cancel_left, norm_inv_eq] at ht
    have he : direction x (x * g) = some a := by rw [direction, inv_mul_cancel_left, ha]
    exact ⟨x * g, by omega, by rw [he]; exact h₁, by rw [he]; exact h₂⟩
  choose g hg hg₁ hg₂ using fresh
  let X := fun m : ℕ => if m % 2 = 0 then f (m / 2) else g (m / 2)
  have even (m) : X (2 * m) = f m := by simp [X]
  have odd (m) : X (2 * m + 1) = g m := by
    simp only [X, ite_eq_right (show (2 * m + 1) % 2 ≠ 0 by omega),
      show (2 * m + 1) / 2 = m by omega]
  refine ⟨X, ?_, ?_, even, ?_⟩
  · intro k
    refine ⟨2 * k, fun m hm => ?_⟩
    exact le_trans (by omega : k ≤ m / 2) (by unfold X; split <;> first | exact h _ | exact hg _)
  · intro d N
    by_cases he : direction x (f N) = some d
    · exact ⟨2 * N + 1, by omega, by rw [odd, ← he]; exact hg₂ N⟩
    · exact ⟨2 * N, by omega, by rw [even]; exact he⟩
  · intro m
    apply direction_eq_of_ne hxz
    unfold X; split <;> first | exact hf _ | exact hg₁ _

/-- The number `turnCount n * (2 * b + 1) + b`. -/
def overlapBound (n b : ℕ) : ℕ := turnCount n * (b + b + 1) + b

/-- Let `n ≥ 3`, and let `L` and `M` be regular with error `b`. If `M` spans, through `e`, an
interval from `i` to `j` of `L` with `j - i ≥ overlapBound n b`, then `e` is a relabelling. -/
private lemma isRelabelling_of_spans (hn : 3 ≤ n) (M : Line n) (e : FreeRank n ≃* FreeRank n)
    {b : ℕ} (hL : IsRegular L.label b) (hM : IsRegular M.label b) {i j : ℤ}
    (hij : (overlapBound n b : ℤ) ≤ j - i) (h : L.Spans M e i j) : IsRelabelling e := by
  let u := i + overlapBound n b
  have hdeg : 2 ≤ turnCount n := by
    have h₁ : 2 ≤ 2 * n := by omega
    exact Nat.le_trans h₁ (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * n - 1))
  have hguard : 2 ≤ overlapBound n b := by
    unfold overlapBound
    exact hdeg.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < b + b + 1)).trans
      (Nat.le_add_right ..))
  have hi : i < i + 1 := by omega
  have hu : u - 1 < u := by omega
  have hiu : i < u := by unfold u; omega
  choose s t hst hs ht ha hb using L.spans_mono h (le_refl i) (show u ≤ j by unfold u; omega)
  obtain ⟨X, hX, hX', hXe, hXd⟩ := exists_forks hn (L.vertex i) (L.vertex (i + 1)) (L.vertex_ne hi)
    (fun m => e.symm (M.vertex (s m))) hs (fun m => by
      rw [ha, L.forward _ _ hi]; exact fun he => L.proper i (Option.some.inj he))
  obtain ⟨Y, hY, hY', hYe, hYd⟩ := exists_forks hn (L.vertex u) (L.vertex (u - 1))
    (L.vertex_ne hu).symm
    (fun m => e.symm (M.vertex (t m))) ht (fun m => by
      rw [hb, L.backward _ _ hu]; exact fun he => L.proper u (Option.some.inj he.symm))
  have hbnd : CrossingsLE X Y (overlapBound n b) := L.crossingsLE hiu.le
    (by unfold u; omega) hX' hY'
  have hwide : IsWide X Y (b + b + 1) := by
    have ht (m : ℤ) (hm : i + 1 ≤ m) (hm' : m ≤ u - 1) : Crosses X Y (L.vertex m) (L.label m) := by
      have hx (k : ℕ) : direction (L.vertex m) (X k) = some (invLetter (L.label (m - 1))) := by
        rcases hm.eq_or_lt with rfl | hlt
        · exact (hXd k).trans (L.backward _ _ hi)
        · refine (direction_eq_of_ne (L.vertex_ne hlt) ?_).trans (L.backward _ _ hlt)
          rw [hXd, L.backward _ _ hi, L.forward _ _ hlt]
          exact fun he => L.proper _ (Option.some.inj he)
      have hy (k : ℕ) : direction (L.vertex m) (Y k) = some (L.label m) := by
        rcases hm'.eq_or_lt with rfl | hlt
        · exact (hYd k).trans (L.forward _ _ hu)
        · refine (direction_eq_of_ne (L.vertex_ne hlt).symm ?_).trans (L.forward _ _ hlt)
          rw [hYd, L.forward _ _ hu, L.backward _ _ hlt]
          exact fun he => L.proper _ (Option.some.inj he.symm)
      exact ⟨⟨0, fun k _ => hy k⟩, 0, fun k _ =>
        (hx k).trans_ne (fun he => L.proper m (Option.some.inj he))⟩
    apply L.isWide hL (ht (i + 1) le_rfl (by unfold u; omega))
      (ht (u - 1) (by unfold u; omega) le_rfl)
    · omega
    unfold u overlapBound
    rw [Nat.mul_succ]
    omega
  apply M.isRelabelling_of_isWide hn e hX hY (show b + b + 1 = b + b + 1 from rfl) hwide hbnd hM
  apply M.traces_of_visits
  intro k
  exact ⟨s k, t k, hst k, ⟨2 * k, by omega, by simp [hXe]⟩, 2 * k, by omega, by simp [hYe]⟩

/-- Let `n ≥ 3`, and let `L` and `M` be regular with error `b`. If `M` spans, through `e`, an
interval from `i` to `j` of `L` with `j - i ≥ overlapBound n b`, then there are a vertex `v`, a
permutation `σ` of the letters and an integer `q` such that `e (v * a * v⁻¹) = σ a` for every letter
`a`, and `M.vertex (m + q) = e (L.vertex m * v⁻¹)` and `M.label (m + q) = σ (L.label m)` whenever
`i ≤ m ≤ j`. -/
private lemma exists_relabelling_of_spans (hn : 3 ≤ n) (M : Line n) (e : FreeRank n ≃* FreeRank n)
    {b : ℕ} (hL : IsRegular L.label b) (hM : IsRegular M.label b) {i j : ℤ}
    (hij : (overlapBound n b : ℤ) ≤ j - i) (h : L.Spans M e i j) :
    ∃ (v : FreeRank n) (σ : Equiv.Perm (Letter n)) (q : ℤ),
      (∀ a, e (v * FreeGroup.mk [a] * v⁻¹) = FreeGroup.mk [σ a]) ∧ ∀ m, i ≤ m → m ≤ j →
        M.vertex (m + q) = e (L.vertex m * v⁻¹) ∧ M.label (m + q) = σ (L.label m) := by
  obtain ⟨v, σ, N, hletter, ht⟩ := L.isRelabelling_of_spans hn M e hL hM hij h
  let atM := fun m => e (L.vertex m * v⁻¹)
  have hits (m : ℤ) (hm : i ≤ m) (hm' : m ≤ j) :
      ∃ r, M.vertex r = atM m ∧ M.label r = σ (L.label m) := by
    let x := L.vertex m * v⁻¹
    obtain ⟨s, t, hst, hs, h₁, h₂, h₃⟩ := L.spans_mono h hm hm' (norm x + N)
    have hdir (k : ℤ) (hk : norm x + N ≤ norm (e.symm (M.vertex k))) :
        direction (atM m) (M.vertex k) = (direction (L.vertex m) (e.symm (M.vertex k))).map σ := by
      have hl := norm_mul_le x (x⁻¹ * e.symm (M.vertex k))
      rw [mul_inv_cancel_left] at hl
      have he := ht (x⁻¹ * e.symm (M.vertex k)) (by omega)
      rw [map_mul, map_inv, e.apply_symm_apply] at he
      simpa [atM, x, direction, mul_assoc] using he
    have ha : direction (atM m) (M.vertex s) ≠ some (σ (L.label m)) := by
      rw [hdir s hs, h₂, Option.map_some]
      exact fun he => L.proper m (σ.injective (Option.some.inj he))
    have hb : direction (atM m) (M.vertex t) = some (σ (L.label m)) := by rw [hdir t h₁, h₃]; rfl
    obtain ⟨r, _, _, hr, hd⟩ := M.exists_vertex_eq hst ha hb
    exact ⟨r, hr.symm, hd.symm⟩
  obtain ⟨r, hr, hd⟩ := hits i le_rfl (by omega)
  refine ⟨v, σ, r - i, hletter, ?_⟩
  intro m hm hm'
  revert hm'
  refine Int.leInduction (motive := fun m _ => m ≤ j →
    M.vertex (m + (r - i)) = atM m ∧ M.label (m + (r - i)) = σ (L.label m)) ?_ ?_ m hm
  · intro _
    rw [show i + (r - i) = r by omega]; exact ⟨hr, hd⟩
  · intro m hm ih hm'
    obtain ⟨hv, hd⟩ := ih (by omega)
    have hv' : M.vertex (m + 1 + (r - i)) = atM (m + 1) := by
      rw [show m + 1 + (r - i) = m + (r - i) + 1 by omega, M.step, hv, hd, ← hletter]
      unfold atM
      rw [L.step, ← map_mul]
      congr 1
      group
    obtain ⟨s, hs, hs'⟩ := hits (m + 1) (by omega) hm'
    exact ⟨hv', by rw [M.vertex_injective (hv'.trans hs.symm), hs']⟩

/-! ### Pins -/

/-- The pair `(p, a)` is a pin of the line at the index `m`, through the automorphism `e`: for all
long enough `g`, if `g` lies from `vertex m` in the direction back along the line, then the
direction from `p` to `e g` is not `a`, and if `g` lies from `vertex m` in the direction forward
along the line, then the direction from `p` to `e g` is `a`. -/
def Pin (e : FreeRank n ≃* FreeRank n) (m : ℤ) (p : FreeRank n) (a : Letter n) : Prop :=
  ∃ N, ∀ g : FreeRank n, N ≤ norm g →
    (direction (L.vertex m) g = some (invLetter (L.label (m - 1))) → direction p (e g) ≠ some a) ∧
    (direction (L.vertex m) g = some (L.label m) → direction p (e g) = some a)

/-- If `g` has length at least `norm x + k`, then `x⁻¹ * g` has length at least `k`. -/
private lemma le_norm_inv_mul (x g : FreeRank n) {k : ℕ} (h : norm x + k ≤ norm g) :
    k ≤ norm (x⁻¹ * g) := by
  have ht := norm_mul_le x (x⁻¹ * g)
  rw [mul_inv_cancel_left] at ht
  omega

/-- If `n ≥ 3` and the line is regular with error `b`, then for every automorphism `e`, letter `a`
and integer `i` there is a pin `(p, a)` through `e` at some index `m` with `i < m ≤ i + b`. -/
lemma exists_pin (hn : 3 ≤ n) (e : FreeRank n ≃* FreeRank n) (a : Letter n) {b : ℕ}
    (hr : IsRegular L.label b) (i : ℤ) : ∃ m p, i < m ∧ m < i + b + 1 ∧ L.Pin e m p a := by
  obtain ⟨v, x, y, N, hne, h⟩ := exists_separating_turn hn e a
  obtain ⟨f, _, hf⟩ := hr i (i + b + 1) 0 (by omega) (by simp; omega) x y hne
  obtain ⟨hi, hj, hx, hy⟩ := hf 0
  refine ⟨f 0, e (L.vertex (f 0) * v⁻¹), hi, hj, norm (L.vertex (f 0)) + N, fun g hg => ?_⟩
  have ht := h ((L.vertex (f 0))⁻¹ * g) (le_norm_inv_mul (L.vertex (f 0)) g hg)
  have he : direction (e (L.vertex (f 0) * v⁻¹)) (e g) =
      (e (v * ((L.vertex (f 0))⁻¹ * g))).toWord.head? := by
    simp [direction, mul_assoc]
  rw [he, hx, hy]
  exact ht

/-- For all `x`, `a` and `N` there is an element of length at least `N` in the direction `a` from
`x`. -/
private lemma exists_le_norm_direction_eq (x : FreeRank n) (a : Letter n) (N : ℕ) :
    ∃ g : FreeRank n, N ≤ norm g ∧ direction x g = some a := by
  obtain ⟨g, hg, ha⟩ := exists_lt_norm_head?_eq a (norm x + N)
  have ht := norm_mul_le x⁻¹ (x * g)
  rw [inv_mul_cancel_left, norm_inv_eq] at ht
  exact ⟨x * g, by omega, by rw [direction, inv_mul_cancel_left, ha]⟩

/-- If `i < m` and the direction from `vertex m` to `x` is not the one back along the line, then `x`
lies from `vertex i` in the direction forward along the line. -/
private lemma direction_eq_label {m i : ℤ} (h : i < m) {x : FreeRank n}
    (he : direction (L.vertex m) x ≠ some (invLetter (L.label (m - 1)))) :
    direction (L.vertex i) x = some (L.label i) :=
  (direction_eq_of_ne (L.vertex_ne h).symm (by rwa [L.backward _ _ h])).trans (L.forward _ _ h)

/-- If `i < m` and the direction from `vertex i` to `x` is not the one forward along the line, then
`x` lies from `vertex m` in the direction back along the line. -/
private lemma direction_eq_invLetter_label {m i : ℤ} (h : i < m) {x : FreeRank n}
    (he : direction (L.vertex i) x ≠ some (L.label i)) :
    direction (L.vertex m) x = some (invLetter (L.label (m - 1))) :=
  (direction_eq_of_ne (L.vertex_ne h) (by rwa [L.forward _ _ h])).trans (L.backward _ _ h)

/-- If `n ≥ 3` and `(p, a)` and `(q, b)` are pins through `e` at indices `i` and `j` with
`i + 1 < j`, then the direction from `p` to `q` is `a` and the direction from `q` to `p` is not
`b`. -/
lemma direction_of_pins (hn : 3 ≤ n) {e : FreeRank n ≃* FreeRank n} {i j : ℤ} {p q : FreeRank n}
    {a b : Letter n} (hi : L.Pin e i p a) (hj : L.Pin e j q b) (hij : i + 1 < j) :
    direction p q = some a ∧ direction q p ≠ some b := by
  obtain ⟨c, hc⟩ := hi
  obtain ⟨d, hd⟩ := hj
  let m := i + 1
  have h : i < j := by omega
  obtain ⟨l, hl, hl'⟩ := exists_le_norm_direction_eq (L.vertex i) (invLetter (L.label (i - 1)))
    (max c d)
  obtain ⟨r, hr, hr'⟩ := exists_le_norm_direction_eq (L.vertex j) (L.label j) (max c d)
  obtain ⟨a₀, ha, hb⟩ := exists_letter_ne_ne hn (some (L.label m))
    (some (invLetter (L.label (m - 1))))
  obtain ⟨x, hx, hx'⟩ := exists_le_norm_direction_eq (L.vertex m) a₀ (max c d)
  have hpl := (hc l ((le_max_left ..).trans hl)).1 hl'
  have hqr := (hd r ((le_max_right ..).trans hr)).2 hr'
  have hql := (hd l ((le_max_right ..).trans hl)).1
    (L.direction_eq_invLetter_label h (hl'.trans_ne (fun he => L.proper i (Option.some.inj he))))
  have hpr := (hc r ((le_max_left ..).trans hr)).2
    (L.direction_eq_label h (hr'.trans_ne (fun he => L.proper j (Option.some.inj he.symm))))
  have hpx := (hc x ((le_max_left ..).trans hx)).2
    (L.direction_eq_label (show i < m by unfold m; omega) (hx'.trans_ne hb))
  have hqx := (hd x ((le_max_right ..).trans hx)).1 (L.direction_eq_invLetter_label hij
    (hx'.trans_ne ha))
  have hpq : p ≠ q := by rintro rfl; exact hqx (hpx.trans (hpr.symm.trans hqr))
  constructor
  · by_contra he
    have hh := direction_eq_of_ne hpq (hpx.trans_ne (Ne.symm he))
    exact hqx (hh.trans ((direction_eq_of_ne hpq (hpr.trans_ne (Ne.symm he))).symm.trans hqr))
  · intro he
    have h₁ := direction_eq_of_ne hpq.symm (x := e l) (fun h₀ => hql (h₀.trans he))
    have h₂ := direction_eq_of_ne hpq.symm (x := e x) (fun h₀ => hqx (h₀.trans he))
    exact hpl (h₁.trans (h₂.symm.trans hpx))

/-- Let `(p, a)` and `(q, b)` be pins of `L` through `e` at the indices `i` and `j`. Suppose that
for every `N` there are indices `s ≤ t` such that the vertices `s` and `t` of `M` have length at
least `N`, the direction from `p` to the image under `f` of the first is not `a`, and the direction
from `q` to the image under `f` of the second is `b`. Then `M` spans, through `f⁻¹ ∘ e`, the
interval from `i + 1` to `j - 1` of `L`. -/
private lemma spans_of_pins {M : Line n} {e f : FreeRank n ≃* FreeRank n} {i j : ℤ}
    {p q : FreeRank n} {a b : Letter n}
    (hi : L.Pin e i p a) (hj : L.Pin e j q b)
    (h : ∀ N : ℕ, ∃ s t, s ≤ t ∧ N ≤ norm (M.vertex s) ∧ N ≤ norm (M.vertex t) ∧
      direction p (f (M.vertex s)) ≠ some a ∧ direction q (f (M.vertex t)) = some b) :
    L.Spans M (e.trans f.symm) (i + 1) (j - 1) := by
  obtain ⟨c, hc⟩ := hi
  obtain ⟨d, hd⟩ := hj
  obtain ⟨A, hA⟩ := exists_norm_le_mul_norm (e.trans f.symm)
  intro N
  let k := max N (max c d)
  obtain ⟨s, t, hst, hs, ht, h₁, h₂⟩ := h (A * k + 1)
  have high (x : FreeRank n) (hx : A * k + 1 ≤ norm x) : k ≤ norm (e.symm (f x)) := by
    have he := hA (e.symm (f x))
    rw [MulEquiv.trans_apply, e.apply_symm_apply, f.symm_apply_apply] at he
    by_contra! hl
    have := he.trans (Nat.mul_le_mul_left A hl.le)
    omega
  have h₃ := high _ hs
  have h₄ := high _ ht
  refine ⟨s, t, hst, (le_max_left ..).trans h₃, (le_max_left ..).trans h₄, ?_, ?_⟩
  · apply L.direction_eq_invLetter_label (show i < i + 1 by omega)
    intro he
    have hh := (hc _ ((le_max_left c d).trans ((le_max_right ..).trans h₃))).2 he
    exact h₁ (by simpa using hh)
  · apply L.direction_eq_label (show j - 1 < j by omega)
    intro he
    have hh := (hd _ ((le_max_right c d).trans ((le_max_right ..).trans h₄))).1 he
    exact hh (by simpa using h₂)

/-! ### Translations along a line -/

/-- The line with vertices `g * vertex i` and the same labels. -/
private def translate (g : FreeRank n) : Line n where
  vertex i := g * L.vertex i
  label := L.label
  step i := by rw [L.step, mul_assoc]
  forward i j h := by simpa [direction, mul_assoc] using L.forward i j h
  backward i j h := by simpa [direction, mul_assoc] using L.backward i j h
  proper := L.proper

/-- A translate of a line that is regular with error `b` is regular with error `b`. -/
private lemma regular_translate {b : ℕ} (h : IsRegular L.label b) (g : FreeRank n) :
    IsRegular (L.translate g).label b := h

/-- Multiplication by `x` on the left adds `P` to the indices of the vertices:
`vertex (i + P) = x * vertex i` for every `i`. -/
def IsTranslatedBy (x : FreeRank n) (P : ℤ) : Prop := ∀ i, L.vertex (i + P) = x * L.vertex i

/-- If `vertex (i + P) = x * vertex i` for every `i`, then `vertex (i + k * P) = x ^ k * vertex i`
for all integers `i` and `k`. -/
lemma vertex_add_mul {x : FreeRank n} {P : ℤ} (h : L.IsTranslatedBy x P) (i k : ℤ) :
    L.vertex (i + k * P) = x ^ k * L.vertex i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, h, ih, zpow_add, zpow_one]; group
  | pred t ih =>
    let k : ℤ := -(t : ℤ)
    change L.vertex (i + (k - 1) * P) = x ^ (k - 1) * L.vertex i
    have ht := h (i + (k - 1) * P)
    change L.vertex (i + k * P) = x ^ k * L.vertex i at ih
    rw [show i + (k - 1) * P + P = i + k * P by ring, ih] at ht
    rw [zpow_sub, zpow_one]
    rw [show x ^ k * x⁻¹ * L.vertex i = x⁻¹ * (x ^ k * L.vertex i) by group, ht,
      inv_mul_cancel_left]

/-- If `(v, a)` is a pin through `e` at `m`, and multiplication by `x` on the left adds `P` to the
indices of the vertices, then `(e x * v, a)` is a pin through `e` at `m + P`. -/
lemma pin_add {e : FreeRank n ≃* FreeRank n} {v : FreeRank n} {a : Letter n} {m : ℤ}
    (h : L.Pin e m v a) {x : FreeRank n} {P : ℤ} (ht : L.IsTranslatedBy x P) :
    L.Pin e (m + P) (e x * v) a := by
  obtain ⟨N, hN⟩ := h
  refine ⟨norm x + N, fun g hg => ?_⟩
  have hh := hN (x⁻¹ * g) (le_norm_inv_mul x g hg)
  have hd : L.label (m + P) = L.label m := by
    have he := L.step (m + P)
    rw [show m + P + 1 = m + 1 + P by omega, ht, L.step m, ht, ← mul_assoc] at he
    have he' := congrArg toWord (mul_left_cancel he)
    simpa using he'.symm
  have hb : invLetter (L.label (m + P - 1)) = invLetter (L.label (m - 1)) := by
    have h₁ := L.backward (m + P) (m + P - 1) (by omega)
    rw [show m + P - 1 = m - 1 + P by omega, ht, ht] at h₁
    have h₂ := L.backward m (m - 1) (by omega)
    rw [show m + P - 1 = m - 1 + P by omega]
    exact Option.some.inj (by simpa [direction, mul_assoc, h₂] using
      (show some (invLetter (L.label (m - 1 + P))) = direction (L.vertex m) (L.vertex (m - 1)) from
        by simpa [direction, mul_assoc] using h₁.symm).trans h₂)
  rw [ht, hd, hb]
  simpa [direction, mul_assoc] using hh

/-- Let `n ≥ 3`, let `e` and `f` be automorphisms and `u` an element of the free group, let `L` and
`M` be regular with error `b`, and let `(p, a)` and `(q, c)` be pins of `L` through `e` at indices
`i` and `j` with `j - i ≥ overlapBound n b + 2`. Suppose that for every `N` there are indices
`s ≤ t` such that the vertices `s` and `t` of `M` have length at least `N`, the direction from `p`
to `u * f (M.vertex s)` is not `a`, and the direction from `q` to `u * f (M.vertex t)` is `c`. Then
there are a vertex `v`, a permutation `σ` of the letters and an integer `r` such that
`f⁻¹ (e (v * d * v⁻¹)) = σ d` for every letter `d`, and
`u * f (M.vertex (m + r)) = e (L.vertex m * v⁻¹)` and `M.label (m + r) = σ (L.label m)` whenever
`i < m < j`. -/
lemma exists_relabelling_of_pins (hn : 3 ≤ n) {M : Line n} {e f : FreeRank n ≃* FreeRank n}
    {i j : ℤ} {p q : FreeRank n}
    {a c : Letter n} {b : ℕ} (hL : IsRegular L.label b) (hM : IsRegular M.label b)
    (hi : L.Pin e i p a) (hj : L.Pin e j q c) (hij : (overlapBound n b : ℤ) + 2 ≤ j - i)
    (u : FreeRank n) (h : ∀ N : ℕ, ∃ s t, s ≤ t ∧ N ≤ norm (M.vertex s) ∧ N ≤ norm (M.vertex t) ∧
      direction p (u * f (M.vertex s)) ≠ some a ∧ direction q (u * f (M.vertex t)) = some c) :
    ∃ (v : FreeRank n) (σ : Equiv.Perm (Letter n)) (r : ℤ),
      (∀ d, f.symm (e (v * FreeGroup.mk [d] * v⁻¹)) = FreeGroup.mk [σ d]) ∧
      ∀ m, i < m → m < j →
        u * f (M.vertex (m + r)) = e (L.vertex m * v⁻¹) ∧ M.label (m + r) = σ (L.label m) := by
  let g := f.symm u
  have hs : L.Spans (M.translate g) (e.trans f.symm) (i + 1) (j - 1) := by
    refine L.spans_of_pins hi hj ?_
    intro N
    obtain ⟨s, t, hst, hs, ht, h₁, h₂⟩ := h (norm g + N)
    have hl (x : FreeRank n) (hx : norm g + N ≤ norm x) : N ≤ norm (g * x) := by
      have hh := norm_mul_le g⁻¹ (g * x)
      rw [inv_mul_cancel_left, norm_inv_eq] at hh
      omega
    exact ⟨s, t, hst, hl _ hs, hl _ ht, by simpa [translate, g] using h₁, by
      simpa [translate, g] using h₂⟩
  obtain ⟨v, σ, r, hr, hm⟩ := L.exists_relabelling_of_spans hn _ _ hL (M.regular_translate hM g)
    (by omega) hs
  refine ⟨v, σ, r, hr, fun m h₁ h₂ => ?_⟩
  obtain ⟨h₃, h₄⟩ := hm m (by omega) (by omega)
  exact ⟨by simpa [translate, g] using congrArg f h₃, h₄⟩

end Line

end MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
