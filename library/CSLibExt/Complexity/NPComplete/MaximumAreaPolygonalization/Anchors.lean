/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pocket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Closing a small polygonal path with two distant vertices

Assume the ordinary points satisfy the diagonal bounds of `Inside`
and the deficit and size bounds of `Room` hold. A clear ordering meeting the
absolute doubled area target forces the distant vertices to be consecutive
and fixes their two other neighbors up to reversal. Supporting lines show that
exchanging the outer path for the vertical base preserves `Clear`.
For distinct vertices and at least one ordinary point, both cycles
have at least three vertices and this preserves simplicity.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

open Boundary

local notation "V" => ℝ × ℝ
local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

private def line (a b c : ℝ) (p : V) := a * p.1 + b * p.2 + c

private theorem mix (a b c t u : ℝ) (x y : V) (h : t + u = 1) :
    line a b c (t • x + u • y) = t * line a b c x + u * line a b c y := by
  simp only [line, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith only [congrArg (fun z : ℝ => z * c) h]

private theorem support {a b c : ℝ} {x y u v : V}
    (hx : line a b c x = 0) (hy : line a b c y = 0)
    (hu : u = x ∨ u = y ∨ 0 < line a b c u)
    (hv : v = x ∨ v = y ∨ 0 < line a b c v) : Fits (x, y) (u, v) := by
  have hz (z : V) (h : z ∈ segment ℝ x y) : line a b c z = 0 := by
    obtain ⟨t, s, _, _, ht, rfl⟩ := h
    rw [mix _ _ _ _ _ _ _ ht, hx, hy]
    ring
  have aux (p q z : V) (hp : p = x ∨ p = y ∨ 0 < line a b c p)
      (hq : 0 < line a b c q) (h : line a b c z = 0) (hm : z ∈ segment ℝ p q) :
      z = p ∧ (z = x ∨ z = y) := by
    obtain ⟨t, s, ht, hs, ht', rfl⟩ := hm
    rw [mix _ _ _ _ _ _ _ ht'] at h
    have hn : 0 ≤ line a b c p := by
      rcases hp with rfl | rfl | h' <;> linarith
    have hs' : s = 0 := by
      by_contra! hn'
      have := mul_pos (lt_of_le_of_ne hs (Ne.symm hn')) hq
      linarith [mul_nonneg ht hn]
    have ht'' : t = 1 := by linarith
    simp only [ht'', hs', one_smul, zero_smul, add_zero, one_mul, zero_mul] at h ⊢
    exact ⟨True.intro, hp.imp_right (fun h' => h'.resolve_right (by linarith))⟩
  by_cases hv' : 0 < line a b c v
  · right; right
    intro z hz' hm
    have h := aux _ _ _ hu hv' (hz _ hz') hm
    exact ⟨h.2, Or.inl h.1⟩
  by_cases hu' : 0 < line a b c u
  · right; right
    intro z hz' hm
    have h := aux _ _ _ hv hu' (hz _ hz') (by rwa [segment_symm])
    exact ⟨h.2, Or.inr h.1⟩
  rcases hu with rfl | rfl | h <;> rcases hv with h' | h' | h' <;>
    first | contradiction | (subst v; simp [Fits, segment_same])
  all_goals grind

/-- Parameters `0 < e ≤ R < M` for the vertical base length, small
coordinate bound, and abscissa of the distant vertices. -/
structure Anchors where
  M : ℝ
  R : ℝ
  e : ℝ
  pos : 0 < e
  near : e ≤ R
  far : R < M

namespace Anchors

variable (g : Anchors)

/-- Lower distant vertex. -/
def P : V := (g.M, -g.M)

/-- Upper distant vertex. -/
def Q : V := (g.M, g.M)

/-- Upper endpoint of the small vertical base. -/
def A : V := (0, g.e)

/-- Lower endpoint of the small vertical base. -/
def B : V := (0, 0)

/-- An ordinary small point lies in the radius-`R` box with both diagonal
coordinates `x - y` and `x + y` at least `e`. -/
def Inside (p : V) : Prop :=
  |p.1| ≤ g.R ∧ |p.2| ≤ g.R ∧ g.e ≤ p.1 - p.2 ∧ g.e ≤ p.1 + p.2

private theorem mpos : 0 < g.M := g.pos.trans (g.near.trans_lt g.far)
private theorem rpos : 0 < g.R := g.pos.trans_le g.near

private def Small (x : V) := x = g.A ∨ x = B ∨ g.Inside x

private theorem box {x : V} (hx : g.Small x) : |x.1| ≤ g.R ∧ |x.2| ≤ g.R := by
  rcases hx with rfl | rfl | h
  · simpa [A, abs_of_pos g.pos] using And.intro g.rpos.le g.near
  · simpa [B] using g.rpos.le
  · exact ⟨h.1, h.2.1⟩

private theorem upper {x : V} (hx : x = g.P ∨ x = g.Q ∨ g.Small x) :
    x = g.Q ∨ x = g.A ∨ 0 < line (g.M - g.e) (-g.M) (g.M * g.e) x := by
  have hm := g.mpos
  have he := g.pos
  rcases hx with rfl | rfl | rfl | rfl | hx
  · right; right
    simp only [line, P]
    nlinarith
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    simpa [line, B] using mul_pos hm he
  · right; right
    have h₁ := mul_pos hm (he.trans_le hx.2.2.1)
    have h₂ := mul_pos (sub_pos.mpr ((le_abs_self _).trans hx.1 |>.trans_lt g.far)) he
    unfold line
    linarith

private theorem lower {x : V} (hx : x = g.P ∨ x = g.Q ∨ g.Small x) :
    x = B ∨ x = g.P ∨ 0 < line 1 1 0 x := by
  rcases hx with rfl | rfl | rfl | rfl | hx
  · exact Or.inr (Or.inl rfl)
  · right; right
    simp only [line, Q]
    linarith [g.mpos]
  · right; right
    simpa [line, A] using g.pos
  · exact Or.inl rfl
  · right; right
    simpa [line] using g.pos.trans_le hx.2.2.2

private theorem side {x : V} (hx : x = g.P ∨ x = g.Q ∨ g.Small x) :
    x = g.P ∨ x = g.Q ∨ 0 < line (-1) 0 g.M x := by
  refine hx.imp_right fun h => h.imp_right fun hs => ?_
  have := (le_abs_self x.1).trans (g.box hs).1 |>.trans_lt g.far
  unfold line
  linarith

private theorem vertical {x : V} (hx : g.Small x) :
    x = B ∨ x = g.A ∨ 0 < line 1 0 0 x := by
  rcases hx with rfl | rfl | hx
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · right; right
    unfold line
    linarith [hx.2.2.1, hx.2.2.2, g.pos]

private theorem small_ends {l : List (V)} (hl : ∀ x ∈ l, g.Inside x) {f : D}
    (hf : f ∈ path g.A l B) : g.Small f.1 ∧ g.Small f.2 := by
  have h (x : V) (hx : x ∈ g.A :: B :: l) : g.Small x := by
    simp only [List.mem_cons] at hx
    exact hx.imp_right fun h' => h'.imp_right (hl x)
  exact ⟨h _ (ends hf).1, h _ (ends hf).2⟩

/-- If every intermediate vertex satisfies `g.Inside`, including the coordinate and diagonal
bounds, then closing the path with the vertical base preserves and reflects `Clear`. -/
theorem close {l : List (V)} (hl : ∀ x ∈ l, g.Inside x) :
    Clear (edges (B :: g.A :: l)) ↔ Clear (path g.A l B) := by
  rw [edges_cons, path]
  refine ⟨fun h => h.subset (List.subset_cons_of_subset _ (List.Subset.refl _)), ?_⟩
  intro h
  apply h.cons
  intro f hf
  have hs := g.small_ends hl hf
  exact support (by simp [line, B]) (by simp [line, A])
    (g.vertical hs.1) (g.vertical hs.2)

private theorem outside (u w : V) (l : List (V)) :
    edges (g.P :: g.Q :: u :: (l ++ [w])) =
      (g.P, g.Q) :: (g.Q, u) :: (path u l w ++ [(w, g.P)]) := by
  rw [edges_cons, path, path, path_split, path]

private theorem insert {l : List (V)} (hl : ∀ x ∈ l, g.Inside x) :
    Clear (edges (g.P :: g.Q :: g.A :: (l ++ [B]))) ↔ Clear (edges (B :: g.A :: l)) := by
  rw [g.outside, g.close hl]
  refine ⟨fun h => h.subset (by intro x hx; simp [hx]), ?_⟩
  intro h
  let S (p : V) := p = g.P ∨ p = g.Q ∨ g.Small p
  have hP : S g.P := Or.inl rfl
  have hQ : S g.Q := Or.inr (Or.inl rfl)
  have hA : S g.A := Or.inr (Or.inr (Or.inl rfl))
  have hB : S B := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hs (f : D) (hf : f ∈ path g.A l B) : S f.1 ∧ S f.2 := by
    have he := g.small_ends hl hf
    exact ⟨Or.inr (Or.inr he.1), Or.inr (Or.inr he.2)⟩
  have hb : Clear (path g.A l B ++ [(B, g.P)]) := by
    have h' : Clear ((B, g.P) :: path g.A l B) := by
      apply h.cons
      intro f hf
      exact support (by simp [line, B]) (by simp [line, P])
        (g.lower (hs f hf).1) (g.lower (hs f hf).2)
    exact h'.subset (by intro f hf; simpa [or_comm] using hf)
  have hs' (f : D) (hf : f ∈ path g.A l B ++ [(B, g.P)]) : S f.1 ∧ S f.2 := by
    rcases List.mem_append.mp hf with h' | h'
    · exact hs f h'
    · rw [List.mem_singleton.mp h']
      exact ⟨hB, hP⟩
  have hq : Clear ((g.Q, g.A) :: (path g.A l B ++ [(B, g.P)])) := by
    apply hb.cons
    intro f hf
    exact support (by simp [line, Q]; ring) (by simp [line, A])
      (g.upper (hs' f hf).1) (g.upper (hs' f hf).2)
  apply hq.cons
  intro f hf
  have h' : S f.1 ∧ S f.2 := by
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact ⟨hQ, hA⟩
    · exact hs' f hf'
  exact support (by simp [line, P]) (by simp [line, Q]) (g.side h'.1) (g.side h'.2)

private def bounded (r : ℝ) (x : V) := |x.1| ≤ r ∧ |x.2| ≤ r

private theorem term_le {r s : ℝ} {x y : V} (hx : bounded r x) (hy : bounded s y) :
    |term (x, y)| ≤ 2 * r * s := by
  have hr := (abs_nonneg _).trans hx.1
  have m₁ := mul_le_mul hx.1 hy.2 (abs_nonneg _) hr
  have m₂ := mul_le_mul hx.2 hy.1 (abs_nonneg _) hr
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul]
  linarith

private theorem path_le {r s : ℝ} (hr : r ≤ s) (x y : V) (l : List (V))
    (hx : bounded s x) (hy : bounded s y) (hl : ∀ p ∈ l, bounded r p)
    (hn : bounded r x ∨ l ≠ []) :
    |total (path x l y)| ≤ (l.length + 1 : ℝ) * (2 * s * r) := by
  induction l generalizing x with
  | nil =>
    have h := term_le (hn.resolve_right (by simp)) hy
    simpa [total, path, mul_assoc, mul_comm, mul_left_comm] using h
  | cons z l ih =>
    have hz := hl z List.mem_cons_self
    have h := ih z ⟨hz.1.trans hr, hz.2.trans hr⟩
      (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (Or.inl hz)
    rw [path, show total ((x, z) :: path z l y) =
      term (x, z) + total (path z l y) by simp [total]]
    refine (abs_add_le _ _).trans ?_
    rw [List.length_cons, Nat.cast_succ]
    linarith [term_le hx hz]

private theorem boundP : bounded g.M g.P := by simp [bounded, P, abs_of_pos g.mpos]
private theorem boundQ : bounded g.M g.Q := by simp [bounded, Q, abs_of_pos g.mpos]

/-- A nonnegative deficit `t` and two strict bounds for `n` ordinary points.
With `t` added, the bound for `n + 4` edges each touching a small point must
be below `2 * g.M ^ 2`, and that for `n + 1` small edges below `g.M * g.e`. -/
def Room (n : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ (n + 4 : ℝ) * (2 * g.M * g.R) + t < 2 * g.M ^ 2 ∧
    (n + 1 : ℝ) * (2 * g.R * g.R) + t < g.M * g.e

/-- Required absolute twice area at deficit `t`. -/
def target (t : ℝ) := 2 * g.M ^ 2 + g.M * g.e - t

private theorem forced {l r : List (V)} {n : ℕ} {t : ℝ}
    (hr : g.Room n t) (hl : ∀ x ∈ l ++ r, g.Small x)
    (hlen : (l ++ r).length = n + 2) (h₁ : l ≠ []) (h₂ : r ≠ []) :
    |total (edges (g.P :: (l ++ g.Q :: r)))| < g.target t := by
  have hl' := path_le g.far.le _ _ l g.boundP g.boundQ
    (fun x h => g.box (hl x (List.mem_append_left _ h))) (Or.inr h₁)
  have hr' := path_le g.far.le _ _ r g.boundQ g.boundP
    (fun x h => g.box (hl x (List.mem_append_right _ h))) (Or.inr h₂)
  rw [edges_cons, path_split, show ∀ es fs, total (es ++ fs) = total es + total fs by
    intros; simp [total]]
  apply lt_of_le_of_lt (abs_add_le _ _)
  have hs : (l.length : ℝ) + r.length = n + 2 := by
    rw [List.length_append] at hlen
    exact_mod_cast hlen
  unfold target
  linarith only [hl', hr', hr.2.1, mul_pos g.mpos g.pos,
    congrArg (fun z => z * (2 * g.M * g.R)) hs]

private theorem positive {l : List (V)} {n : ℕ} {t : ℝ}
    (hr : g.Room n t) (hl : ∀ x ∈ l, g.Small x) (hlen : l.length = n + 2) :
    0 < total (edges (g.P :: g.Q :: l)) := by
  have he := path_le g.far.le _ _ l g.boundQ g.boundP (fun x h => g.box (hl x h))
    (Or.inr (by intro h; simp [h] at hlen))
  rw [hlen, Nat.cast_add, Nat.cast_ofNat] at he
  rw [edges_cons, path, show total ((g.P, g.Q) :: path g.Q l g.P) =
      2 * g.M ^ 2 + total (path g.Q l g.P) by simp [total, term, P, Q]; ring]
  linarith only [(abs_le.mp he).1, hr.1, hr.2.1, mul_pos g.mpos g.rpos]

private theorem loss {u w : V} (hu : g.Small u) (hw : g.Small w)
    (hne : ¬(u = g.A ∧ w = B)) :
    term (g.Q, u) + term (w, g.P) ≤ 0 := by
  have h₁ : u.2 - u.1 ≤ w.1 + w.2 := by
    rcases hu with rfl | rfl | hu <;> rcases hw with rfl | rfl | hw <;>
      simp only [A, B, Inside, not_true_eq_false, and_self] at * <;>
      linarith [g.pos]
  simp only [term, Q, P]
  linarith only [mul_le_mul_of_nonneg_left h₁ g.mpos.le]

private theorem sum_outer (u w : V) (l : List (V)) :
    total (edges (g.P :: g.Q :: u :: (l ++ [w]))) =
    2 * g.M ^ 2 + (term (g.Q, u) + term (w, g.P)) + total (path u l w) := by
  rw [g.outside]
  simp [total, term, P, Q]
  ring

variable {s l : List (V)} {t : ℝ}

private theorem ordinary (hs : ∀ x ∈ s, g.Inside x)
    (hl : l.Perm (g.A :: B :: s)) : ∀ x ∈ l, g.Small x := by
  intro x hx
  have h := hl.mem_iff.mp hx
  simp only [List.mem_cons] at h
  exact h.imp_right fun h' => h'.imp_right (hs x)

private theorem orient (hs : ∀ x ∈ s, g.Inside x) (hr : g.Room s.length t)
    (hp : l.Perm (g.P :: g.Q :: g.A :: B :: s)) (hc : Clear (edges l))
    (ht : g.target t ≤ |total (edges l)|) :
    ∃ r, r.Perm (g.A :: B :: s) ∧ Clear (edges (g.P :: g.Q :: r)) ∧
      g.target t ≤ total (edges (g.P :: g.Q :: r)) := by
  have finish (r : List (V)) (h : r.Perm (g.A :: B :: s))
      (h'' : g.target t ≤ |total (edges (g.P :: g.Q :: r))|) :
      g.target t ≤ total (edges (g.P :: g.Q :: r)) := by
    have hn := g.positive hr (g.ordinary hs h) (by simpa using h.length_eq)
    rwa [abs_of_pos hn] at h''
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr List.mem_cons_self)
  have hrot := Boundary.rotate (l ++ g.P :: r) l.length
  rw [List.rotate_append_length_eq, List.cons_append] at hrot
  have hp' : (r ++ l).Perm (g.Q :: g.A :: B :: s) := by
    have h := (List.perm_append_comm (l₁ := g.P :: r) (l₂ := l)).trans hp
    exact h.cons_inv
  have hc' : Clear (edges (g.P :: (r ++ l))) :=
    hc.subset (fun _ h => hrot.mem_iff.mp h)
  have ht' : g.target t ≤ |total (edges (g.P :: (r ++ l)))| := by
    unfold total
    rwa [(hrot.map term).sum_eq]
  obtain ⟨u, w, he⟩ := List.append_of_mem (hp'.mem_iff.mpr List.mem_cons_self)
  rw [he] at hp' hc' ht'
  have huw := (List.perm_middle.symm.trans hp').cons_inv
  by_cases hu : u = []
  · subst u
    exact ⟨w, huw, hc', finish w huw ht'⟩
  by_cases hw : w = []
  · subst w
    rw [List.append_nil] at huw
    obtain ⟨hd, hneg⟩ := Boundary.reverse hc'
    have h' := (List.reverse_perm u).trans huw
    have hi : g.target t ≤ |total (edges (g.P :: (u ++ [g.Q]).reverse))| := by
      rw [hneg, abs_neg]
      exact ht'
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at hd hi
    exact ⟨_, h', hd, finish _ h' hi⟩
  exact (not_lt_of_ge ht' (g.forced hr (g.ordinary hs huw) (by simpa using huw.length_eq)
    hu hw)).elim

private theorem attach {u w : V} (hs : ∀ x ∈ s, g.Inside x) (hr : g.Room s.length t)
    (hp : (u :: (l ++ [w])).Perm (g.A :: B :: s))
    (ht : g.target t ≤ total (edges (g.P :: g.Q :: u :: (l ++ [w])))) :
    u = g.A ∧ w = B := by
  have hm := g.ordinary hs hp
  have hu := hm u List.mem_cons_self
  have hw := hm w (by simp)
  have hl : ∀ x ∈ l, bounded g.R x := fun x h => g.box (hm x (by simp [h]))
  have hb := path_le le_rfl _ _ l (g.box hu) (g.box hw) hl (Or.inl (g.box hu))
  have he : l.length = s.length := by simpa using hp.length_eq
  rw [he] at hb
  rw [g.sum_outer, target] at ht
  by_contra h
  linarith only [ht, (abs_le.mp hb).2, g.loss hu hw h, hr.2.2]

private theorem boundary_sum (l : List (V)) :
    total (edges (g.P :: g.Q :: g.A :: (l ++ [B]))) =
      2 * g.M ^ 2 + g.M * g.e + total (edges (B :: g.A :: l)) := by
  rw [g.sum_outer, edges_cons, path]
  simp [total, term, Q, A, B, P]

/-- Under the diagonal and size bounds, any clear ordering meeting the
absolute area target yields a single clear cycle on the small vertices. The cycle
starts with the vertical edge from `B` to `g.A`, and its signed twice area
is at least `-t`. Conversely, inserting the two distant vertices at that
edge of any such cycle attains the target. -/
theorem pocket_iff (hs : ∀ x ∈ s, g.Inside x) (hr : g.Room s.length t) :
    (∃ l, l.Perm (g.P :: g.Q :: g.A :: B :: s) ∧ Clear (edges l) ∧
      g.target t ≤ |total (edges l)|) ↔
    ∃ r, r.Perm s ∧ Clear (edges (B :: g.A :: r)) ∧ -t ≤ total (edges (B :: g.A :: r)) := by
  constructor
  · rintro ⟨l, hp, hc, ht⟩
    obtain ⟨_ | ⟨u, r⟩, h, h', h''⟩ := g.orient hs hr hp hc ht
    · simp at h
    rcases List.eq_nil_or_concat r with rfl | ⟨l, w, rfl⟩
    · have := h.length_eq
      simp at this
    rw [List.concat_eq_append] at h h' h''
    obtain ⟨rfl, rfl⟩ := g.attach hs hr h h''
    have hl : l.Perm s := by
      simpa using (List.perm_middle.symm.trans h.cons_inv).cons_inv
    refine ⟨l, hl, (g.insert (fun x hx => hs x (hl.mem_iff.mp hx))).mp h', ?_⟩
    rw [g.boundary_sum, target] at h''
    linarith
  · rintro ⟨r, hp, hc, ht⟩
    refine ⟨g.P :: g.Q :: g.A :: (r ++ [B]), ?_,
      (g.insert (fun x hx => hs x (hp.mem_iff.mp hx))).mpr hc, ?_⟩
    · exact .cons _ (.cons _ (.cons _ (List.perm_middle.trans (.cons _ (by simpa using hp)))))
    · rw [g.boundary_sum, target]
      exact le_trans (by linarith) (le_abs_self _)

open MinimumAreaPolygonalization (MinimumAreaPolygonalizationInstance point coord WellFormed
  twiceSignedArea)
open QuadraticProgramming (ratVal)

/-- A well-formed instance lists distinct points in the real plane. -/
theorem point_inj {i : MinimumAreaPolygonalizationInstance} (h : WellFormed i) :
    Function.Injective (point i) := by
  intro a b hab
  apply h.1
  simpa [point, Prod.ext_iff] using hab

private theorem bound_iff (i : MinimumAreaPolygonalizationInstance)
    (σ : Equiv.Perm (Fin i.1.length)) :
    ratVal i.2 ≤ (|twiceSignedArea i σ| : ℚ) / 2 ↔
      2 * (ratVal i.2 : ℝ) ≤ |∑ k, term (point i (σ k), point i (σ (finRotate _ k)))| := by
  have he : (∑ k, term (point i (σ k), point i (σ (finRotate _ k)))) =
      (twiceSignedArea i σ : ℝ) := by
    simp [twiceSignedArea, term, point, mul_comm]
  rw [he, le_div_iff₀' (by norm_num : (0 : ℚ) < 2)]
  norm_cast

/-- In a well-formed instance with the specified four distinguished points
and ordinary points `s` satisfying `g.Inside`, suppose the doubled
threshold is `g.target t` and the size bounds `g.Room` hold. Feasibility
is equivalent to a clear cycle through the small points, starting with
the vertical base directed upward and having signed twice area at least `-t`. -/
theorem feasible_iff {i : MinimumAreaPolygonalizationInstance} (hi : WellFormed i)
    (hp : (List.ofFn (point i)).Perm (g.P :: g.Q :: g.A :: B :: s))
    (hs : ∀ x ∈ s, g.Inside x) (hr : g.Room s.length t)
    (ht : 2 * (ratVal i.2 : ℝ) = g.target t) :
    MaximumAreaPolygonalizationFeasible i ↔
    ∃ r, r.Perm s ∧ Clear (edges (B :: g.A :: r)) ∧ -t ≤ total (edges (B :: g.A :: r)) := by
  have hn : 3 ≤ i.1.length := by
    have h := hp.length_eq
    simp only [List.length_ofFn, List.length_cons] at h
    omega
  rw [← g.pocket_iff hs hr]
  unfold MaximumAreaPolygonalizationFeasible
  simp only [bound_iff, ht]
  rw [Boundary.order_iff (point i) hn (point_inj hi)]
  exact exists_congr fun l => and_congr_left' ⟨fun h => h.trans hp, fun h => h.trans hp.symm⟩

end Anchors

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
