/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Lines
public import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Relators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic.Group

/-!
# Books from periodic lines

A `Seed` for a coding consists of periodic lines, two for each generator, whose turns are
equidistributed and which are determined by the labels in any long enough interval, even after a
permutation of the letters. In rank at least three, a coding with a seed has a book
(`Seed.nonempty_book`).
-/

namespace MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted

open FreeGroup hiding map_one map_mul map_inv

variable {n : ℕ}

/-! ### Automorphisms modulo inner automorphisms -/

/-- An automorphism of the free group of rank `n`. -/
private abbrev Frame (n : ℕ) : Type := FreeRank n ≃* FreeRank n

/-- The automorphisms `e` and `f` are equivalent modulo inner automorphisms: there is a `g` with
`e x = g * f x * g⁻¹` for all `x`. -/
private def InnerEquivalent (e f : Frame n) : Prop := ∃ g : FreeRank n, ∀ x, e x = g * f x * g⁻¹

/-- Every automorphism is equivalent to itself modulo inner automorphisms. -/
private lemma InnerEquivalent.refl (e : Frame n) : InnerEquivalent e e := ⟨1, by simp⟩

/-- Equivalence modulo inner automorphisms is symmetric. -/
private lemma InnerEquivalent.symm {e f : Frame n} (h : InnerEquivalent e f) :
    InnerEquivalent f e := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, fun x => by rw [hg]; group⟩

/-- Equivalence modulo inner automorphisms is transitive. -/
private lemma InnerEquivalent.trans {e f g : Frame n} (h : InnerEquivalent e f)
    (h' : InnerEquivalent f g) : InnerEquivalent e g := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact ⟨u * v, fun x => by rw [hu, hv]; group⟩

/-- A set of automorphisms that contains exactly one member of each class of automorphisms modulo
inner automorphisms. -/
private structure FrameReps (n : ℕ) where
  /-- The chosen automorphisms. -/
  reps : Set (Frame n)
  full : ∀ e, ∃ f ∈ reps, InnerEquivalent e f
  unique : ∀ {e f}, e ∈ reps → f ∈ reps → InnerEquivalent e f → e = f

/-- For every `n` there is a set of automorphisms with exactly one member in each class modulo inner
automorphisms. -/
private lemma nonempty_frameReps (n : ℕ) : Nonempty (FrameReps n) := by
  let s : Setoid (Frame n) := ⟨InnerEquivalent, InnerEquivalent.refl, InnerEquivalent.symm,
    InnerEquivalent.trans⟩
  refine ⟨⟨Set.range (Quotient.out : Quotient s → _), ?_, ?_⟩⟩
  · intro e
    let q := Quotient.mk s e
    exact ⟨q.out, ⟨q, rfl⟩, Quotient.exact (Quotient.out_eq q).symm⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h
    have he : Quotient.mk s x.out = Quotient.mk s y.out := Quotient.sound h
    rw [Quotient.out_eq, Quotient.out_eq] at he
    exact congrArg Quotient.out he

/-- Let `n ≥ 3`, and let `e` and `f` be chosen automorphisms. If `f⁻¹ (e (v * a * v⁻¹)) = a` for
every letter `a`, then `e = f` and `v = 1`. -/
private lemma FrameReps.eq_of_letters (A : FrameReps n) (hn : 3 ≤ n) {e f : Frame n}
    (he : e ∈ A.reps) (hf : f ∈ A.reps) {v : FreeRank n}
    (h : ∀ a : Letter n, f.symm (e (v * FreeGroup.mk [a] * v⁻¹)) = FreeGroup.mk [a]) :
    e = f ∧ v = 1 := by
  let g := ((MulAut.conj v).trans e).trans f.symm
  have hg : g = MulEquiv.refl _ := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro i
    exact h (i, true)
  have hh (x : FreeRank n) : e (v * x * v⁻¹) = f x := f.symm.injective (by
    rw [f.symm_apply_apply]; exact DFunLike.congr_fun hg x)
  have heq := A.unique hf he ⟨e v, fun x => by rw [← hh, map_mul, map_mul, map_inv]⟩
  subst f
  refine ⟨rfl, ?_⟩
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hv : v ∈ Subgroup.center (FreeRank n) := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have h₁ := e.injective (hh x)
    exact (mul_inv_eq_iff_eq_mul.mp h₁).symm
  rwa [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hv

/-! ### Seeds -/

/-- A seed for a coding `p`: for each generator `i` a forward line, on which multiplication by the
relator of `i` on the left adds `period i` to the indices of the vertices, and a backward line with
the same vertices in the opposite order. All these lines are regular with the same error, `width` is
at least `Line.overlapBound n error + 2`, and every period is larger than
`200 * (width + error + 4)`. If a permutation `σ` of the letters carries the labels of the forward
line of `i` at the indices strictly between `l` and `l + width` to the labels of one of all these
lines at the indices shifted by `r`, then that line is the forward line of `i`, `σ` is the identity,
and `r` is a multiple of `period i`. -/
public structure Seed (p : Coding n) where
  /-- The error in the regularity of the lines. -/
  error : ℕ
  /-- The length of the intervals that identify a line. -/
  width : ℤ
  large : Line.overlapBound n error + (2 : ℤ) ≤ width
  /-- The period of the line of a generator. -/
  period : Fin n → ℤ
  enough : ∀ i, 200 * (width + error + 4) < period i
  /-- The line of a generator, forward for `true` and backward for `false`. -/
  line : Fin n → Bool → Line n
  regular : ∀ i s, IsRegular (line i s).label error
  shift : ∀ i, (line i true).IsTranslatedBy (p.relator i) (period i)
  rev : ∀ i m, (line i false).vertex m = (line i true).vertex (-m)
  code : ∀ i j s (σ : Equiv.Perm (Letter n)) (l r : ℤ),
    (∀ m, l < m → m < l + width → (line j s).label (m + r) = σ ((line i true).label m)) →
      j = i ∧ s = true ∧ σ = Equiv.refl _ ∧ ∃ k : ℤ, r = k * period i

namespace Seed
variable {p : Coding n} (S : Seed p)

/-- Let `n ≥ 3`, let `e` and `f` be chosen automorphisms, and let `(x, a)` and `(y, c)` be pins
through `e` of the forward line of `i` at indices `l` and `r` with `r - l ≥ S.width`. Suppose that
for every `N` there are indices `m ≤ t` such that the vertices `m` and `t` of the line of `j` and
`s` have length at least `N`, the direction from `x` to `u * f ((S.line j s).vertex m)` is not `a`,
and the direction from `y` to `u * f ((S.line j s).vertex t)` is `c`. Then `j = i`, `s = true`,
`f = e`, and `u` is an integral power of `e (p.relator i)`. -/
private lemma eq_of_vertices (hn : 3 ≤ n) (A : FrameReps n) {e f : Frame n} (he : e ∈ A.reps)
    (hf : f ∈ A.reps)
    {i j : Fin n} {s : Bool} {l r : ℤ} {x y : FreeRank n} {a c : Letter n}
    (hl : (S.line i true).Pin e l x a) (hr : (S.line i true).Pin e r y c)
    (hsize : S.width ≤ r - l) (u : FreeRank n)
    (h : ∀ N : ℕ, ∃ m t, m ≤ t ∧
      N ≤ norm ((S.line j s).vertex m) ∧ N ≤ norm ((S.line j s).vertex t) ∧
      direction x (u * f ((S.line j s).vertex m)) ≠ some a ∧
      direction y (u * f ((S.line j s).vertex t)) = some c) :
    j = i ∧ s = true ∧ f = e ∧ ∃ k : ℤ, u = e (p.relator i) ^ k := by
  have hbig := S.large
  obtain ⟨v, σ, q, hv, hq⟩ := (S.line i true).exists_relabelling_of_pins hn (S.regular i true)
    (S.regular j s)
    hl hr (by omega) u h
  obtain ⟨rfl, rfl, rfl, k, rfl⟩ := S.code i j s σ l q (fun m h₁ h₂ => (hq m h₁ (by omega)).2)
  obtain ⟨rfl, rfl⟩ := A.eq_of_letters hn he hf hv
  have hh := (hq (l + 1) (by omega) (by omega)).1
  rw [Line.vertex_add_mul _ (S.shift _) _ _, map_mul, map_zpow, inv_one, mul_one, ← mul_assoc] at hh
  refine ⟨rfl, rfl, rfl, -k, ?_⟩
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel (hh.trans (one_mul _).symm))

/-- All the periods of a seed are positive. -/
private lemma period_pos (i : Fin n) : 0 < S.period i := by
  have := S.enough i
  have := S.large
  omega

end Seed

/-! ### Words read along the image of a line -/

/-- The word that leads from `x` to `y`: the reduced word of `x⁻¹ * y`. -/
private def pathWord (x y : FreeRank n) : Word n := (x⁻¹ * y).toWord

/-- The word that leads from `x` to `y` is reduced. -/
private lemma isReduced_pathWord (x y : FreeRank n) : IsReduced (pathWord x y) := isReduced_toWord

/-- Multiplying `x` on the right by the word that leads from `x` to `y` gives `y`. -/
private lemma mul_mk_pathWord (x y : FreeRank n) : x * FreeGroup.mk (pathWord x y) = y := by
  rw [pathWord, mk_toWord, mul_inv_cancel_left]

/-- The word that leads from `y` to `x` is the formal inverse of the one that leads from `x` to
`y`. -/
private lemma pathWord_swap (x y : FreeRank n) : pathWord y x = invRev (pathWord x y) := by
  rw [pathWord, pathWord, ← toWord_inv]; simp

/-- If the directions from `y` to `x` and to `z` differ, then the word that leads from `x` to `z` is
the one from `x` to `y` followed by the one from `y` to `z`. -/
private lemma pathWord_append {x y z : FreeRank n} (h : direction y x ≠ direction y z) :
    pathWord x z = pathWord x y ++ pathWord y z := by
  obtain ⟨a, b, c, hx, hy, hz⟩ := exists_tripod (x⁻¹ * y) (y⁻¹ * z)
  have he : (y⁻¹ * x).toWord = invRev b ++ invRev a := by
    rw [← invRev_append, ← hx, ← toWord_inv]; simp
  have hb : invRev b = [] := by
    unfold direction at h
    rw [he, hy] at h
    cases hh : invRev b with
    | nil => rfl
    | cons => rw [hh] at h; exact False.elim (h rfl)
  have hb' : b = [] := by rw [← invRev_invRev (L₁ := b), hb]; rfl
  unfold pathWord
  rw [hx, hy, hb, hb', List.append_nil, List.nil_append, ← hz]; simp [mul_assoc]

/-- If the word that leads from `x` to `y` is `u ++ a :: v`, then the direction from `x * u` to `x`
is not `a`, and the direction from `x * u` to `y` is `a`. -/
private lemma direction_of_pathWord_eq {x y : FreeRank n} {u v : Word n} {a : Letter n}
    (h : pathWord x y = u ++ a :: v) :
    direction (x * FreeGroup.mk u) x ≠ some a ∧ direction (x * FreeGroup.mk u) y = some a := by
  have hr := isReduced_pathWord x y
  rw [h] at hr
  have hu : IsReduced u := hr.infix ⟨[], a :: v, rfl⟩
  have hv : IsReduced (a :: v) := hr.infix ⟨u, [], by simp⟩
  have hy := mul_mk_pathWord x y
  rw [h, ← mul_mk, ← mul_assoc] at hy
  constructor
  · rw [direction, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, toWord_inv, toWord_mk,
      hu.reduce_eq]
    exact Ne.symm ((isReduced_append_singleton_iff hu a).mp (hr.infix ⟨[], v, by simp⟩))
  · rw [direction, ← hy, inv_mul_cancel_left, toWord_mk, hv.reduce_eq]; rfl

/-- The line `L` displays the word `w` from `x` through `e`: for every `N` there are indices `s ≤ t`
such that the vertices `s` and `t` of `L` have length at least `N` and, for every splitting
`w = u ++ a :: v`, the direction from `x * u` to the image under `e` of the first is not `a`, while
the direction from `x * u` to the image of the second is `a`. -/
private def Displays (L : Line n) (e : Frame n) (x : FreeRank n) (w : Word n) : Prop :=
  ∀ N : ℕ, ∃ s t, s ≤ t ∧ N ≤ norm (L.vertex s) ∧ N ≤ norm (L.vertex t) ∧
    ∀ u a v, w = u ++ a :: v →
      direction (x * FreeGroup.mk u) (e (L.vertex s)) ≠ some a ∧
      direction (x * FreeGroup.mk u) (e (L.vertex t)) = some a

/-- For every index `i` and every `N` there is an index `j < i` whose vertex has length at least
`N`. -/
private lemma Line.exists_lt_le_norm (L : Line n) (i : ℤ) (N : ℕ) :
    ∃ j, j < i ∧ N ≤ norm (L.vertex j) := by
  induction N generalizing i with
  | zero => exact ⟨i - 1, by omega, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, hm, hm'⟩ := ih i
    obtain ⟨r, hr, hr'⟩ := ih m
    obtain ⟨t, ht, ht'⟩ := ih r
    by_cases he : k < norm (L.vertex t)
    · exact ⟨t, by omega, he⟩
    by_cases he' : k < norm (L.vertex r)
    · exact ⟨r, by omega, he'⟩
    by_cases he'' : k < norm (L.vertex m)
    · exact ⟨m, hm, he''⟩
    have hx : direction (L.vertex r) (L.vertex t) ≠ direction (L.vertex r) (L.vertex m) := by
      rw [L.backward _ _ ht, L.forward _ _ hr]; exact fun h => L.proper r (Option.some.inj h)
    have aux (z : FreeRank n) (hz : L.vertex r ≠ z) (hle : norm z ≤ norm (L.vertex r)) :
        direction (L.vertex r) z = direction (L.vertex r) 1 := by
      by_contra h
      have hjoin := pathWord_append (Ne.symm h)
      have heq := congrArg List.length hjoin
      have hp : (pathWord (L.vertex r) z).length ≠ 0 := by
        rw [Ne, pathWord, List.length_eq_zero_iff, toWord_eq_nil_iff, inv_mul_eq_one]; exact hz
      simp only [List.length_append, pathWord, inv_one, one_mul] at heq
      unfold norm at hle
      unfold pathWord at hp
      omega
    exact False.elim (hx ((aux _ (L.vertex_ne ht).symm (by omega)).trans
      (aux _ (L.vertex_ne hr) (by omega)).symm))

/-- For every index `i` and every `N` there is an index `j > i` whose vertex has length at least
`N`. -/
private lemma Line.exists_gt_le_norm (L : Line n) (i : ℤ) (N : ℕ) :
    ∃ j, i < j ∧ N ≤ norm (L.vertex j) := by
  let R : Line n := {
    vertex := fun j => L.vertex (-j)
    label := fun j => invLetter (L.label (-j - 1))
    step := fun j => by
      have h := L.step (-j - 1)
      rw [show -j - 1 + 1 = -j by omega] at h
      rw [show -(j + 1) = -j - 1 by omega, h, mul_assoc,
        show FreeGroup.mk [invLetter (L.label (-j - 1))] =
          (FreeGroup.mk [L.label (-j - 1)])⁻¹ from rfl,
        mul_inv_cancel, mul_one]
    forward := fun j k h => L.backward _ _ (by omega)
    backward := fun j k h => by
      rw [show -(j - 1) - 1 = -j by omega, L.forward _ _ (by omega)]
      simp [invLetter]
    proper := fun j => by
      rw [show -(j - 1) - 1 = -j by omega]
      simpa [invLetter] using Ne.symm (L.proper (-j)) }
  obtain ⟨j, hj, h⟩ := R.exists_lt_le_norm (-i) N
  exact ⟨-j, by omega, h⟩

/-- If `n ≥ 3` and `(x, a)` and `(y, b)` are pins of `L` through `e` at indices `i` and `j` with
`i + 1 < j`, then `L` displays, from `x` and through `e`, the word that leads from `x` to `y`. -/
private lemma displays_of_pins {L : Line n} {e : Frame n} {x y : FreeRank n} {i j : ℤ}
    {a b : Letter n} (hn : 3 ≤ n) (hx : L.Pin e i x a) (hy : L.Pin e j y b) (hij : i + 1 < j) :
    Displays L e x (pathWord x y) := by
  obtain ⟨h₁, h₂⟩ := L.direction_of_pins hn hx hy hij
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  intro N
  obtain ⟨s, hs, hs'⟩ := L.exists_lt_le_norm i (max N c)
  obtain ⟨t, ht, ht'⟩ := L.exists_gt_le_norm j (max N d)
  have hxs := (hc _ ((le_max_right ..).trans hs')).1 (L.backward _ _ hs)
  have hyt := (hd _ ((le_max_right ..).trans ht')).2 (L.forward _ _ ht)
  have hxt : direction x (e (L.vertex t)) = direction x y := by
    have hne : y ≠ x := by intro h; rw [h] at h₁; simp [direction] at h₁
    exact direction_eq_of_ne hne (hyt.trans_ne (Ne.symm h₂))
  have hw := pathWord_append (x := e (L.vertex s)) (y := x) (z := e (L.vertex t))
    (fun eq => hxs (eq.trans (hxt.trans h₁)))
  rw [pathWord_append (z := e (L.vertex t)) (fun eq => h₂ (eq.trans hyt))] at hw
  refine ⟨s, t, by omega, (le_max_left ..).trans hs', (le_max_left ..).trans ht', ?_⟩
  intro u d' v he
  rw [he] at hw
  have hh : pathWord (e (L.vertex s)) (e (L.vertex t)) = (pathWord (e (L.vertex s)) x ++ u) ++
      d' :: (v ++ pathWord y (e (L.vertex t))) := by rw [hw]; simp
  have := direction_of_pathWord_eq hh
  rwa [← mul_mk, ← mul_assoc, mul_mk_pathWord] at this

/-- The word `w` with the orientation `s`: the word itself for `true`, and its formal inverse for
`false`. -/
private def orient (s : Bool) (w : Word n) : Word n := if s then w else invRev w

/-- Changing the orientation inverts the word formally. -/
private lemma orient_not (b : Bool) (w : Word n) : orient (!b) w = invRev (orient b w) := by
  cases b <;> simp [orient, invRev_invRev]

/-! ### Rows: the word of one period -/

namespace Seed

/-- A row of `i` and `e`: a pin `(start, letter)`, through `e`, of the forward line of the generator
`i` at the index `index`. -/
private structure Row {p : Coding n} (S : Seed p) (i : Fin n) (e : Frame n) where
  /-- The vertex of the pin. -/
  start : FreeRank n
  /-- The letter of the pin. -/
  letter : Letter n
  /-- The index of the pin. -/
  index : ℤ
  pin : (S.line i true).Pin e index start letter

namespace Row
variable {p : Coding n} {S : Seed p} {i j : Fin n} {e f : Frame n} (R : Row S i e)

/-- The product of `e (p.relator i)` and the start of the row. -/
private def finish : FreeRank n := e (p.relator i) * R.start

/-- The word that leads from the start of the row to its finish. -/
private def word : Word n := pathWord R.start R.finish

/-- The start of the row for `true`, and its finish for `false`. -/
private def origin (s : Bool) : FreeRank n := if s then R.start else R.finish

/-- The finish and the letter of the row are a pin at the index of the row plus `S.period i`. -/
private lemma pin_finish : (S.line i true).Pin e (R.index + S.period i) R.finish R.letter :=
  (S.line i true).pin_add R.pin (S.shift i)

/-- If `n ≥ 3`, then the line of `i` with the orientation `s` displays, from `R.origin s` and
through `e`, the word of the row with the orientation `s`. -/
private lemma displays (hn : 3 ≤ n) (s : Bool) :
    Displays (S.line i s) e (R.origin s) (orient s R.word) := by
  have h := displays_of_pins hn R.pin R.pin_finish (by have := S.enough i; have := S.large; omega)
  cases s
  · intro N
    obtain ⟨a, b, hab, ha, hb, h₁⟩ := h N
    refine ⟨-b, -a, by omega, by rwa [S.rev, neg_neg], by rwa [S.rev, neg_neg], ?_⟩
    intro u d v he
    change invRev (pathWord R.start R.finish) = _ at he
    have ht : pathWord R.start R.finish = invRev v ++ invLetter d :: invRev u := by
      rw [← invRev_invRev (L₁ := pathWord R.start R.finish), he, invRev_append, invRev_cons,
        List.append_assoc]
      rfl
    obtain ⟨h₂, h₃⟩ := h₁ _ _ _ ht
    have hy : R.finish * FreeGroup.mk u =
        R.start * FreeGroup.mk (invRev v) * FreeGroup.mk [invLetter d] := by
      have hw := mul_mk_pathWord R.start R.finish
      rw [ht, ← mul_mk, show invLetter d :: invRev u = [invLetter d] ++ invRev u from rfl, ← mul_mk,
        show FreeGroup.mk (invRev u) = (FreeGroup.mk u)⁻¹ from rfl] at hw
      rw [← hw]; group
    have hc (z : FreeRank n) : direction (R.finish * FreeGroup.mk u) z = some d ↔
        direction (R.start * FreeGroup.mk (invRev v)) z ≠ some (invLetter d) := by
      have := head?_inv_letter_mul_iff (invLetter d) ((R.start * FreeGroup.mk (invRev v))⁻¹ * z)
      rw [hy, direction, mul_inv_rev, mul_assoc, direction]
      simpa only [show invLetter (invLetter d) = d by simp [invLetter]] using this
    rw [S.rev, S.rev, neg_neg, neg_neg]
    exact ⟨fun hh => (hc _).mp hh h₃, (hc _).mpr h₂⟩
  · exact h

/-- The words `pre` and `arm` are marked in the row: there are pins `(u, R.letter)` and
`(v, R.letter)` through `e` at indices `l` and `r` with `R.index + 1 < l`,
`r + 1 < R.index + S.period i` and `S.width ≤ r - l` such that `R.start * pre = u` and `arm` is the
word that leads from `u` to `v` followed by `R.letter`. -/
private def Marks (pre arm : Word n) : Prop :=
  ∃ l r u v, R.index + 1 < l ∧ r + 1 < R.index + S.period i ∧ S.width ≤ r - l ∧
    (S.line i true).Pin e l u R.letter ∧ (S.line i true).Pin e r v R.letter ∧
    R.start * FreeGroup.mk pre = u ∧ arm = pathWord u v ++ [R.letter]

/-- Let `n ≥ 3`, and let `(u, R.letter)` be a pin through `e` at an index `l` with `R.index + 1 < l`
and `l + 1 < R.index + S.period i`. If the direction from `e (p.relator i) ^ k * u` to the start of
the row is not `R.letter` and its direction to the finish is, then `k = 0`. -/
private lemma eq_zero_of_direction (hn : 3 ≤ n) {l : ℤ} {u : FreeRank n}
    (hl : (S.line i true).Pin e l u R.letter) (h₁ : R.index + 1 < l)
    (h₂ : l + 1 < R.index + S.period i) (k : ℤ)
    (h₃ : direction (e (p.relator i) ^ k * u) R.start ≠ some R.letter)
    (h₄ : direction (e (p.relator i) ^ k * u) R.finish = some R.letter) : k = 0 := by
  have ht : (S.line i true).IsTranslatedBy ((p.relator i) ^ k) (k * S.period i) :=
    fun j => (S.line i true).vertex_add_mul (S.shift i) j k
  have hh := (S.line i true).pin_add hl ht
  rw [map_zpow] at hh
  have hp := S.period_pos i
  rcases lt_trichotomy k 0 with h | h | h
  · have hm := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hp.le
    rw [neg_one_mul] at hm
    exact False.elim (h₃ ((S.line i true).direction_of_pins hn hh R.pin (by omega)).1)
  · exact h
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hp.le
    rw [one_mul] at hm
    exact False.elim (((S.line i true).direction_of_pins hn R.pin_finish hh (by omega)).2 h₄)

/-- Let `n ≥ 3`, let `e` and `f` be chosen automorphisms, let `R` be a row of `i` and `e`, let `T`
be a row of `j` and `f`, and let `pre` and `arm` be marked in `R`. If the word of `T` with the
orientation `s` is `w ++ arm ++ z`, then `j = i`, `s = true`, `f = e`, and
`(R.start * pre) * (T.origin s * w)⁻¹` is an integral power of `e (p.relator i)`. -/
private lemma locate (hn : 3 ≤ n) (A : FrameReps n) (he : e ∈ A.reps) (hf : f ∈ A.reps)
    (T : Row S j f) {pre arm : Word n} (hmark : R.Marks pre arm) (s : Bool) (w z : Word n)
    (heq : orient s T.word = w ++ arm ++ z) :
    j = i ∧ s = true ∧ f = e ∧
      (R.start * FreeGroup.mk pre) * (T.origin s * FreeGroup.mk w)⁻¹ ∈
        Set.range (fun k : ℤ => e (p.relator i) ^ k) := by
  obtain ⟨l, r, u, v, hl, hr, hsize, h₁, h₂, hu, rfl⟩ := hmark
  rw [hu]
  let g := u * (T.origin s * FreeGroup.mk w)⁻¹
  have hbig := S.large
  have hdir := ((S.line i true).direction_of_pins hn h₁ h₂ (by omega)).1
  obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp (show (pathWord u v).head? =
    some R.letter from hdir)
  suffices h : ∀ N : ℕ, ∃ m t, m ≤ t ∧
      N ≤ norm ((S.line j s).vertex m) ∧ N ≤ norm ((S.line j s).vertex t) ∧
      direction u (g * f ((S.line j s).vertex m)) ≠ some R.letter ∧
      direction v (g * f ((S.line j s).vertex t)) = some R.letter by
    obtain ⟨hj, hs, hf', k, hk⟩ := S.eq_of_vertices hn A he hf h₁ h₂ hsize g h
    exact ⟨hj, hs, hf', k, hk.symm⟩
  intro N
  obtain ⟨m, t, hmt, hm, ht', ha⟩ := T.displays hn s N
  refine ⟨m, t, hmt, hm, ht', ?_, ?_⟩
  · have hh := (ha w R.letter (tail ++ [R.letter] ++ z) (by rw [heq, ht]; simp)).1
    simpa [direction, g, mul_assoc] using hh
  · have hh := (ha (w ++ pathWord u v) R.letter z (by rw [heq]; simp)).2
    have hv : g * (T.origin s * FreeGroup.mk (w ++ pathWord u v)) = v := by
      rw [← mul_mk]
      calc
        _ = u * FreeGroup.mk (pathWord u v) := by unfold g; group
        _ = v := mul_mk_pathWord _ _
    rw [← hv, direction, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact hh

/-- Let `n ≥ 3`, let `e` be a chosen automorphism, and let `pre` and `arm` be marked in the row,
with `pre` reduced. If the word of the row is `w ++ arm ++ z`, then `w = pre`. -/
private lemma eq_prefix (hn : 3 ≤ n) (A : FrameReps n) (he : e ∈ A.reps) {pre arm : Word n}
    (hmark : R.Marks pre arm) (hpre : IsReduced pre) (w z : Word n) (heq : R.word = w ++ arm ++ z) :
    w = pre := by
  obtain ⟨_, _, _, k, hk⟩ := R.locate hn A he he R hmark true w z heq
  obtain ⟨l, r, u, v, hl, hr, hsize, h₁, h₂, hu, rfl⟩ := hmark
  change e (p.relator i) ^ k = R.start * FreeGroup.mk pre * (R.start * FreeGroup.mk w)⁻¹ at hk
  have hbig := S.large
  obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp
    (show (pathWord u v).head? = some R.letter from ((S.line i true).direction_of_pins hn h₁ h₂
      (by omega)).1)
  have hw : pathWord R.start R.finish = w ++ R.letter :: (tail ++ [R.letter] ++ z) := by
    change R.word = _; rw [heq, ht]; simp
  obtain ⟨hb, hf⟩ := direction_of_pathWord_eq hw
  have he' : e (p.relator i) ^ (-k) * u = R.start * FreeGroup.mk w := by
    rw [zpow_neg, hk, hu]; group
  rw [← he'] at hb hf
  have hk' := R.eq_zero_of_direction hn h₁ hl (by omega) (-k) hb hf
  rw [hk', zpow_zero, one_mul, ← hu] at he'
  have hw' : IsReduced w := (hw ▸ isReduced_pathWord R.start R.finish : IsReduced (w ++ R.letter ::
    (tail ++ [R.letter] ++ z))).infix ⟨[], _, rfl⟩
  have hmk := congrArg toWord (mul_left_cancel he')
  rw [toWord_mk, toWord_mk, hpre.reduce_eq, hw'.reduce_eq] at hmk
  exact hmk.symm

/-- If `n ≥ 3` and `u` and `v` are marked in the row, then `v` has more than one letter. -/
private lemma one_lt_length (hn : 3 ≤ n) {u v : Word n} (h : R.Marks u v) : 1 < v.length := by
  obtain ⟨l, r, x, y, _, _, hsize, hl, hr, _, rfl⟩ := h
  have hbig := S.large
  have hd := ((S.line i true).direction_of_pins hn hl hr (by omega)).1
  have hu : pathWord x y ≠ [] := fun h => by change (pathWord x y).head? = _ at hd; simp [h] at hd
  simpa using List.length_pos_iff.mpr hu

end Row

end Seed

/-! ### Thirty-two panels in the word of a row -/

namespace Panel
variable (s : Panel n)

/-- The left arm followed by the centre. -/
private def first : Word n := s.leftArm ++ [s.center]

/-- The centre followed by the right arm. -/
private def last : Word n := s.center :: s.rightArm

/-- The part of the word before the back. -/
private def stop : Word n := s.left ++ s.center :: s.rightArm

/-- The word of a panel is the part before the back followed by the back. -/
private lemma word_eq_stop_append : s.word = s.stop ++ s.back := by simp [word, stop, right]

/-- The word of a panel is its front, then its left arm followed by the centre, then the part after
the centre. -/
private lemma word_eq_front_append : s.word = s.front ++ s.first ++ s.right := by
    simp [word, first, left]

/-- The part before the back is the part before the centre, then the centre followed by the right
arm. -/
private lemma stop_eq : s.stop = s.left ++ s.last := rfl

/-- The panel itself for `true`, and the panel turned around for `false`. -/
private def signed (b : Bool) : Panel n := if b then s else s.turn

/-- Turning a panel around inverts its word formally. -/
private lemma turn_word : s.turn.word = invRev s.word := by
  rw [word, word, invRev_append, invRev_cons]
  simp only [left, right, turn, invRev_append, List.append_assoc]
  rfl

/-- The word of `s.signed b` is the word of `s` with the orientation `b`. -/
private lemma signed_word (b : Bool) : (s.signed b).word = orient b s.word := by
  cases b
  · exact s.turn_word
  · rfl

/-- Changing the orientation of a panel turns it around. -/
private lemma signed_not (b : Bool) : s.signed (!b) = (s.signed b).turn := by
  cases b <;> simp [signed, turn, invRev_invRev, invLetter]

/-- The left arm followed by the centre, in the panel turned around, is the formal inverse of the
centre followed by the right arm. -/
private lemma turn_first : s.turn.first = invRev s.last := by
  rw [last, invRev_cons]; rfl

/-- The part after the centre, in the panel turned around, is the formal inverse of the part before
the centre. -/
private lemma turn_right : s.turn.right = invRev s.left := by
  rw [left, invRev_append]; rfl

end Panel

namespace Seed.Row
variable {p : Coding n} {S : Seed p} {i : Fin n} {e : Frame n} (R : Row S i e)

/-- A layout of a row: 32 panels of the word of the row. In each of them the front and the left arm
followed by the centre are marked, and so are the part before the centre and the centre followed by
the right arm. If `c < d`, then the part of the panel `c` before its back is not longer than the
front of the panel `d`. -/
private structure Layout (R : Row S i e) where
  /-- The panels. -/
  panel : Fin 32 → Panel n
  sound : ∀ c, (panel c).word = R.word
  first : ∀ c, R.Marks (panel c).front (panel c).first
  last : ∀ c, R.Marks (panel c).left (panel c).last
  sorted : ∀ c d, c < d → (panel c).stop.length ≤ (panel d).front.length

/-- If `n ≥ 3`, then every row has a layout. -/
private lemma nonempty_layout (hn : 3 ≤ n) : Nonempty R.Layout := by
  let L := S.line i true
  let D := S.width + S.error + 4
  have hw := S.large
  have hp := S.enough i
  have hd : S.width + S.error + 4 = D := rfl
  have hd' : 0 < D := by omega
  choose m x hm hm' hpin using fun k : ℤ =>
    L.exists_pin hn e R.letter (S.regular i true) (R.index + k * D)
  have pos (k : ℤ) (hk : 1 ≤ k) : R.index + 1 < m k := by
    have ht := hm k
    have := mul_le_mul_of_nonneg_right hk hd'.le
    rw [one_mul] at this
    omega
  have fin (k : ℤ) (hk : k ≤ 100) : m k + 1 < R.index + S.period i := by
    have ht := hm' k
    have := mul_le_mul_of_nonneg_right hk hd'.le
    omega
  have size (k l : ℤ) (hkl : k < l) : S.width ≤ m l - m k := by
    have ht := hm' k
    have hl := hm l
    have he := mul_le_mul_of_nonneg_right (show k + 1 ≤ l by omega) hd'.le
    rw [add_mul, one_mul] at he
    omega
  have rel (k l : ℤ) (hkl : k < l) :
      direction (x k) (x l) = some R.letter ∧ direction (x l) (x k) ≠ some R.letter := by
    have := size k l hkl
    exact L.direction_of_pins hn (hpin k) (hpin l) (by omega)
  have front (k : ℤ) (hk : 1 ≤ k) : direction (x k) R.start ≠ some R.letter :=
    (L.direction_of_pins hn R.pin (hpin k) (pos k hk)).2
  have back (k : ℤ) (hk : k ≤ 100) : direction (x k) R.finish = some R.letter :=
    (L.direction_of_pins hn (hpin k) R.pin_finish (fin k hk)).1
  have join (k l : ℤ) (hk : 1 ≤ k) (hkl : k < l) :
      pathWord R.start (x l) = pathWord R.start (x k) ++ pathWord (x k) (x l) :=
    pathWord_append fun he => front k hk (he.trans (rel k l hkl).1)
  let idx := fun c : Fin 32 => (3 * (c.val : ℤ) + 1)
  have build (c : Fin 32) : ∃ s : Panel n, s.word = R.word ∧ R.Marks s.front s.first ∧
      R.Marks s.left s.last ∧ s.front = pathWord R.start (x (idx c)) ∧
      s.stop = pathWord R.start (x (idx c + 2)) ++ [R.letter] := by
    let k := idx c
    have hk : 1 ≤ k := by unfold k idx; omega
    have hk' : k + 2 ≤ 100 := by unfold k idx; omega
    obtain ⟨u, hu⟩ := List.head?_eq_some_iff.mp (show (pathWord (x (k + 1)) (x (k + 2))).head? =
      some R.letter from (rel _ _ (by omega)).1)
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp (show (pathWord (x (k + 2)) R.finish).head? =
      some R.letter from back _ hk')
    let s : Panel n :=
      ⟨pathWord R.start (x k), pathWord (x k) (x (k + 1)), R.letter, u ++ [R.letter], v⟩
    have hs : s.left = pathWord R.start (x (k + 1)) := (join _ _ hk (by omega)).symm
    have hl : s.last = pathWord (x (k + 1)) (x (k + 2)) ++ [R.letter] := by rw [hu]; rfl
    have ht : s.stop = pathWord R.start (x (k + 2)) ++ [R.letter] := by
      rw [s.stop_eq, hs, hl, join (k + 1) (k + 2) (by omega) (by omega), List.append_assoc]
    have he : R.word = pathWord R.start (x (k + 2)) ++ pathWord (x (k + 2)) R.finish :=
      pathWord_append fun he => front _ (by omega : 1 ≤ k + 2) (he.trans (back _ hk'))
    refine ⟨s, ?_, ?_, ?_, rfl, ht⟩
    · rw [s.word_eq_stop_append, ht, he, hv, List.append_assoc]; rfl
    · exact ⟨m k, m (k + 1), x k, x (k + 1), pos _ hk, fin _ (by omega), size _ _ (by omega),
        hpin k, hpin (k + 1), mul_mk_pathWord _ _, rfl⟩
    · rw [hs, hl]
      exact ⟨m (k + 1), m (k + 2), x (k + 1), x (k + 2), pos _ (by omega), fin _ hk',
        size _ _ (by omega), hpin (k + 1), hpin (k + 2), mul_mk_pathWord _ _, rfl⟩
  choose s hs hf hl hfront hstop using build
  refine ⟨⟨s, hs, hf, hl, fun c d hcd => ?_⟩⟩
  have he : idx c + 2 < idx d := by unfold idx; omega
  have hg : 1 ≤ idx c + 2 := by unfold idx; omega
  have hne : pathWord (x (idx c + 2)) (x (idx d)) ≠ [] := by
    have hh := (rel _ _ he).1
    change (pathWord _ _).head? = _ at hh
    intro hx'; rw [hx'] at hh; contradiction
  rw [hstop, hfront, join _ _ hg he, List.length_append, List.length_append, List.length_singleton]
  exact Nat.add_le_add_left (List.length_pos_iff.mpr hne) _

end Seed.Row

/-! ### The words of all rows form a book -/

namespace Seed
variable {p : Coding n} {S : Seed p} {A : FrameReps n}

/-- A generator together with a chosen automorphism. -/
private abbrev Idx (A : FrameReps n) : Type := Fin n × ↥A.reps

/-- Sheets of a seed: a row with a layout for every generator and every chosen automorphism. -/
private structure Sheets (S : Seed p) (A : FrameReps n) where
  /-- The row of a generator and a chosen automorphism. -/
  row : ∀ i : Idx A, S.Row i.1 i.2.val
  /-- The layout of that row. -/
  layout : ∀ i, (row i).Layout

namespace Sheets
variable (D : Sheets S A)

/-- The word of the row of a generator and a chosen automorphism, with an orientation. -/
private def signedWord (i : Idx A × Bool) : Word n := orient i.2 (D.row i.1).word

/-- The panel `c` of the row of a generator and a chosen automorphism, with an orientation. -/
private def signedPanel (i : Idx A × Bool) (c : Fin 32) : Panel n :=
    ((D.layout i.1).panel c).signed i.2

/-- The word of the panel `D.signedPanel i c` is `D.signedWord i`. -/
private lemma sound (i : Idx A × Bool) (c : Fin 32) :
    (D.signedPanel i c).word = D.signedWord i := by
  rw [signedPanel, Panel.signed_word, (D.layout i.1).sound]; rfl

/-- Let `n ≥ 3`, and let `u` and `v` be marked in the row of `i`, with `u` reduced. If the word of
the row of `j` with the orientation `b` is `x ++ v ++ y`, then `j = i`, `b = true` and `x = u`. -/
private lemma locate (hn : 3 ≤ n) {i j : Idx A} {b : Bool} {u v x y : Word n}
    (hm : (D.row i).Marks u v) (hu : IsReduced u) (h : D.signedWord (j, b) = x ++ v ++ y) :
    j = i ∧ b = true ∧ x = u := by
  obtain ⟨h₁, h₂, h₃, _⟩ := (D.row i).locate hn A i.2.property j.2.property (D.row j) hm b x y h
  have he : j = i := Prod.ext h₁ (Subtype.ext h₃)
  subst j b
  exact ⟨rfl, rfl, (D.row i).eq_prefix hn A i.2.property hm hu x y h⟩

/-- Let `n ≥ 3`. If the left arm followed by the centre of the panel `D.signedPanel i c` occurs in
`D.signedWord j` between `x` and `y`, then `j = i`, `x` is the front of the panel, and `y` is the
part after its centre. -/
private lemma exclusive (hn : 3 ≤ n) (i j : Idx A × Bool) (c : Fin 32) (x y : Word n)
    (h : D.signedWord j = x ++ (D.signedPanel i c).first ++ y) :
    j = i ∧ x = (D.signedPanel i c).front ∧ y = (D.signedPanel i c).right := by
  rcases i with ⟨i, _ | _⟩ <;> obtain ⟨j, b⟩ := j
  · let s := (D.layout i).panel c
    change D.signedWord (j, b) = x ++ s.turn.first ++ y at h
    have hrev : D.signedWord (j, !b) = invRev y ++ s.last ++ invRev x := by
      change orient (!b) (D.row j).word = _
      rw [orient_not, show orient b (D.row j).word = _ from h, invRev_append, invRev_append,
        s.turn_first, invRev_invRev, List.append_assoc]
    have hr : IsReduced s.word := by
      rw [show s.word = _ from (D.layout i).sound c]; exact isReduced_pathWord _ _
    have hu : IsReduced s.left := hr.infix ⟨[], s.center :: s.right, rfl⟩
    obtain ⟨rfl, hb, hy⟩ := D.locate hn ((D.layout i).last c) hu hrev
    have : b = false := by simpa using hb
    subst b
    have he : y = s.turn.right := by rw [s.turn_right, ← hy, invRev_invRev]
    refine ⟨rfl, ?_, he⟩
    change x = s.turn.front
    have hh : s.turn.word = D.signedWord (j, false) := D.sound (j, false) c
    rw [← hh, s.turn.word_eq_front_append, he] at h
    exact List.append_cancel_right (List.append_cancel_right h.symm)
  · let s := (D.layout i).panel c
    change D.signedWord (j, b) = x ++ s.first ++ y at h
    have hr : IsReduced s.word := by
      rw [show s.word = _ from (D.layout i).sound c]; exact isReduced_pathWord _ _
    have hu : IsReduced s.front := hr.infix
      ⟨[], s.first ++ s.right, by rw [s.word_eq_front_append]; simp⟩
    obtain ⟨rfl, rfl, rfl⟩ := D.locate hn ((D.layout i).first c) hu h
    refine ⟨rfl, rfl, ?_⟩
    have hh : s.word = D.signedWord (j, true) := D.sound (j, true) c
    rw [← hh, s.word_eq_front_append] at h
    exact List.append_cancel_left h.symm

/-- If `n ≥ 3`, then different generators, chosen automorphisms or orientations have different
words. -/
private lemma injective (hn : 3 ≤ n) : Function.Injective D.signedWord := by
  intro i j h
  have he : D.signedWord j = (D.signedPanel i 0).front ++ (D.signedPanel i 0).first ++
    (D.signedPanel i 0).right := by
    rw [← h, ← D.sound i 0, Panel.word_eq_front_append]
  exact (D.exclusive hn i j 0 _ _ he).1.symm

/-- If the centre of the panel `c` lies in the arms or at the centre of the panel `d` of the same
word, then `d = c`. -/
private lemma apart (i : Idx A × Bool) (c d : Fin 32)
    (h₁ : (D.signedPanel i d).front.length ≤ (D.signedPanel i c).left.length)
    (h₂ : (D.signedPanel i c).left.length < (D.signedPanel i d).left.length + 1 +
      (D.signedPanel i d).rightArm.length) :
    d = c := by
  obtain ⟨i, b⟩ := i
  have hh := ((D.layout i).sound c).trans ((D.layout i).sound d).symm
  have hlen := congrArg List.length hh
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have he := (D.layout i).sorted d c h
    cases b <;> simp only [signedPanel, Panel.signed, Bool.false_eq_true, ite_false, ite_true,
      Panel.turn, Panel.word, Panel.left, Panel.right, Panel.stop, List.length_append,
      List.length_cons, invRev_length] at he hlen h₁ h₂ <;> omega
  · have he := (D.layout i).sorted c d h
    cases b <;> simp only [signedPanel, Panel.signed, Bool.false_eq_true, ite_false, ite_true,
      Panel.turn, Panel.word, Panel.left, Panel.right, Panel.stop, List.length_append,
      List.length_cons, invRev_length] at he hlen h₁ h₂ <;> omega

/-- The word of the row of `i` and `e` represents `x⁻¹ * e (p.relator i) * x`, where `x` is the
start of the row. -/
private lemma mk_word_eq (i : Idx A) :
    FreeGroup.mk (D.row i).word =
      (D.row i).start⁻¹ * i.2.val (p.relator i.1) * (D.row i).start := by
  rw [Row.word, pathWord, mk_toWord, Row.finish, mul_assoc]

/-- The word of every row, with either orientation, represents an element of `p.relators`. -/
private lemma mk_signedWord_mem (i : Idx A × Bool) :
    FreeGroup.mk (D.signedWord i) ∈ p.relators := by
  obtain ⟨i, b⟩ := i
  have ht : FreeGroup.mk (D.row i).word ∈ p.relators := by
    rw [D.mk_word_eq]
    have hi : i.2.val (p.relator i.1) ∈ p.relators := ⟨i.1, i.2.val, Or.inl rfl⟩
    simpa [MulAut.conj_apply] using p.stable (MulAut.conj (D.row i).start⁻¹) _ hi
  cases b
  · exact p.closed_inv _ ht
  · exact ht

/-- Every element of `p.relators` is a conjugate of the element that the word of some row, with some
orientation, represents. -/
private lemma exists_conj_of_mem (g : FreeRank n) (hg : g ∈ p.relators) :
    ∃ t w, w ∈ Set.range D.signedWord ∧ g = t * FreeGroup.mk w * t⁻¹ := by
  obtain ⟨i, e, he⟩ := hg
  obtain ⟨f, hf, x, hx⟩ := A.full e
  let j : Idx A := (i, ⟨f, hf⟩)
  have ht : e (p.relator i) = (x * (D.row j).start) * FreeGroup.mk (D.row j).word *
    (x * (D.row j).start)⁻¹ := by
    rw [hx, D.mk_word_eq]
    change x * f (p.relator i) * x⁻¹ = x * (D.row j).start * ((D.row j).start⁻¹ * f (p.relator i) *
      (D.row j).start) * _
    group
  rcases he with he | he
  · exact ⟨_, _, ⟨(j, true), rfl⟩, he.trans ht⟩
  · refine ⟨x * (D.row j).start, _, ⟨(j, false), rfl⟩, he.trans ?_⟩
    change (e (p.relator i))⁻¹ = _ * (FreeGroup.mk (D.row j).word)⁻¹ * _
    rw [ht]; group

include D in
/-- If `n ≥ 3` and there are sheets of a seed for `p`, then there is a book for `p`. -/
private lemma nonempty_book (hn : 3 ≤ n) : Nonempty (Book p) := by
  classical
  let a : Letter n := (⟨0, by omega⟩, true)
  let panel := Function.extend D.signedWord D.signedPanel
    (fun _ _ => (⟨[], [], a, [], []⟩ : Panel n))
  have ht (i) : panel (D.signedWord i) = D.signedPanel i := (D.injective hn).extend_apply _ _ _
  refine ⟨⟨Set.range D.signedWord, ?_, ?_, D.exists_conj_of_mem, panel, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · change IsReduced (invRev (pathWord _ _)); rw [← pathWord_swap]; exact isReduced_pathWord _ _
    · exact isReduced_pathWord _ _
  · rintro _ ⟨i, rfl⟩; exact D.mk_signedWord_mem i
  · rintro _ ⟨i, rfl⟩ c; rw [ht, D.sound]
  · rintro _ ⟨⟨i, b⟩, rfl⟩ c
    have he : invRev (D.signedWord (i, b)) = D.signedWord (i, !b) := (orient_not _ _).symm
    rw [he, ht, ht]
    exact ⟨⟨_, rfl⟩, Panel.signed_not _ _⟩
  · rintro _ ⟨⟨i, b⟩, rfl⟩ c
    rw [ht]
    have h₁ := (D.row i).one_lt_length hn ((D.layout i).first c)
    have h₂ := (D.row i).one_lt_length hn ((D.layout i).last c)
    cases b <;> simp [signedPanel, Panel.signed, Panel.turn, Panel.first, Panel.last,
      ← List.length_eq_zero_iff, invRev_length] at h₁ h₂ ⊢ <;> omega
  · rintro _ ⟨i, rfl⟩; rw [ht]; exact D.apart i
  · rintro _ ⟨i, rfl⟩ c x y ⟨j, hj⟩
    rw [ht] at hj ⊢
    exact (D.exclusive hn i j c x y (by rw [hj, Panel.first]; simp)).2

end Sheets

include S in
/-- If `n ≥ 3` and there is a seed for `p`, then there is a book for `p`. -/
public lemma nonempty_book (hn : 3 ≤ n) : Nonempty (Book p) := by
  obtain ⟨A⟩ := nonempty_frameReps n
  have hr (i : Idx A) : Nonempty (S.Row i.1 i.2.val) := by
    let d : Letter n := (⟨0, by omega⟩, true)
    obtain ⟨m, x, _, _, hx⟩ := (S.line i.1 true).exists_pin hn i.2.val d (S.regular i.1 true) 0
    exact ⟨⟨x, d, m, hx⟩⟩
  let R := fun i => Classical.choice (hr i)
  let D : Sheets S A := ⟨R, fun i => Classical.choice ((R i).nonempty_layout hn)⟩
  exact D.nonempty_book hn

end Seed

end MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
