/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicDefs
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Order.FixedPoints
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# NP membership for directed Steiner tree on planar acyclic graphs

`directedSteinerTreePlanarAcyclic_mem_NP` proves NP membership for the equal-weight problem.
A certificate gives the horizontal order of the incident vertices and the vertical order of
the arcs. At each vertex, all incident arcs must lie on the same side of each arc spanning
the vertex. A monotone fixed point turns these orders into a straight-line planar drawing.

A topological order certifies acyclicity. A mask selects the subgraph, where checking incoming
arcs suffices to establish reachability by induction on the topological order. All four lists
have length at most twice the number of input arcs, giving a quadratic bit bound.

## Attribution
Problem and planar acyclic equal-weight restriction:
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984),
  147-160, doi:10.1016/0196-6774(84)90045-2, Section 1, STEINER TREE IN GRAPHS [ND12],
  crediting J. S. Provan, Report No. UNC/ORSA/TR-83/10, UNC Chapel Hill (1983) (not read;
  unverified).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic

open MetaMathlibExt FiveColor SimpleGraph
open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

noncomputable section

variable {V E : Type}

/-! ### Realizing compatible orders by a planar drawing -/

private structure Strip (V E : Type) where
  x : V → ℝ
  l : E → V
  r : E → V
  inc : ∀ e, x (l e) < x (r e)
  inj : Function.Injective x
  simple : ∀ e f, l e = l f → r e = r f → e = f

namespace Strip

variable (s : Strip V E)

private def inside (e : E) (t : ℝ) := s.x (s.l e) < t ∧ t < s.x (s.r e)

private def covers (e : E) (t : ℝ) := s.x (s.l e) ≤ t ∧ t ≤ s.x (s.r e)

private def tip (e : E) (v : V) := v = s.l e ∨ v = s.r e

private def line (y : V → ℝ) (e : E) (t : ℝ) :=
  y (s.l e) + (t - s.x (s.l e)) * ((y (s.r e) - y (s.l e)) /
    (s.x (s.r e) - s.x (s.l e)))

private theorem atTip (y : V → ℝ) {v : V} {e : E} (h : s.tip e v) :
    s.line y e (s.x v) = y v := by
  rcases h with rfl | rfl
  · simp [line]
  · unfold line
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (s.inc e).ne')]
    ring

private theorem between (y : V → ℝ) {e : E} {t : ℝ} (h : s.inside e t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      s.line y e t = a * y (s.l e) + b * y (s.r e) := by
  let b := (t - s.x (s.l e)) / (s.x (s.r e) - s.x (s.l e))
  have hd := sub_pos.mpr (s.inc e)
  refine ⟨1 - b, b, sub_pos.mpr ((div_lt_one hd).mpr (by linarith [h.2])),
    div_pos (sub_pos.mpr h.1) hd, by ring, ?_⟩
  unfold line b
  ring

private theorem lineMono {y z : V → ℝ} (hy : y ≤ z) {e : E} {t : ℝ} (h : s.inside e t) :
    s.line y e t ≤ s.line z e t := by
  have hd := sub_pos.mpr (s.inc e)
  unfold line
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr (hy (s.r e))),
    mul_nonneg (sub_nonneg.mpr h.2.le) (sub_nonneg.mpr (hy (s.l e)))]

private structure Order (s : Strip V E) where
  z : E → ℕ
  inj : Function.Injective z
  below : V → E → Prop
  cut : ∀ {v e f}, below v e → ¬below v f → z f < z e
  agree : ∀ {v e f}, s.inside e (s.x v) → s.tip f v → (below v e ↔ z f < z e)

private structure Balance (s : Strip V E) (o : s.Order) where
  y : V → ℝ
  gap : V → ℝ
  range : ∀ v, 0 ≤ y v ∧ y v ≤ 1
  upper : ∀ {v e}, s.inside e (s.x v) → o.below v e → y v + gap v ≤ s.line y e (s.x v)
  lower : ∀ {v e}, s.inside e (s.x v) → ¬o.below v e → s.line y e (s.x v) ≤ y v - gap v
  up : ∀ v, y v + gap v = 1 ∨
    ∃ e, s.inside e (s.x v) ∧ o.below v e ∧ y v + gap v = s.line y e (s.x v)
  down : ∀ v, y v - gap v = 0 ∨
    ∃ e, s.inside e (s.x v) ∧ ¬o.below v e ∧ y v - gap v = s.line y e (s.x v)

private theorem fixed {A : Type} [CompleteLattice A] (F : A →o A) : ∃ y, F y = y :=
  ⟨F.lfp, F.map_lfp⟩

private theorem balance [Finite E] (o : s.Order) : Nonempty (s.Balance o) := by
  classical
  let instLocalAuto1 := Fintype.ofFinite E
  let I := Set.Icc (0 : ℝ) 1
  let instLocalAuto2 : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let Y := V → ↥I
  let val := fun (y : Y) (v : V) => (y v).val
  let bounds : (V → E → Prop) → V → Y → ℝ → Finset ℝ :=
    fun (p : V → E → Prop) (v : V) (y : Y) (d : ℝ) =>
    insert d ((Finset.univ.filter (fun e => s.inside e (s.x v) ∧ p v e)).image
      (fun e => s.line (val y) e (s.x v)))
  have mem (p : V → E → Prop) (v : V) (y : Y) (d a : ℝ) :
      a ∈ bounds p v y d ↔ a = d ∨
        ∃ e, s.inside e (s.x v) ∧ p v e ∧ a = s.line (val y) e (s.x v) := by
    simp [bounds, and_assoc, eq_comm]
  have rng (p : V → E → Prop) (v : V) (y : Y) (d a : ℝ) (hd : d ∈ I)
      (ha : a ∈ bounds p v y d) : 0 ≤ a ∧ a ≤ 1 := by
    rcases (mem _ _ _ _ _).mp ha with rfl | ⟨e, he, -, rfl⟩
    · exact hd
    obtain ⟨b, c, hb, hc, hbc, eq⟩ := s.between (val y) he
    have h (w : V) : 0 ≤ val y w ∧ val y w ≤ 1 := (y w).property
    rw [eq]
    constructor
    · exact add_nonneg (mul_nonneg hb.le (h _).1) (mul_nonneg hc.le (h _).1)
    · nlinarith [mul_le_of_le_one_right hb.le (h (s.l e)).2,
        mul_le_of_le_one_right hc.le (h (s.r e)).2]
  let q := fun v e => ¬o.below v e
  let U := fun (y : Y) v => (bounds o.below v y 1).min' (Finset.insert_nonempty _ _)
  let L := fun (y : Y) v => (bounds q v y 0).max' (Finset.insert_nonempty _ _)
  have hu (y : Y) (v : V) : U y v ∈ bounds o.below v y 1 := Finset.min'_mem _ _
  have hl (y : Y) (v : V) : L y v ∈ bounds q v y 0 := Finset.max'_mem _ _
  have leU (y : Y) v a (h : a ∈ bounds o.below v y 1) : U y v ≤ a :=
    Finset.min'_le _ _ h
  have leL (y : Y) v a (h : a ∈ bounds q v y 0) : a ≤ L y v := Finset.le_max' _ _ h
  let F : Y →o Y := {
    toFun := fun y v => ⟨(U y v + L y v) / 2, by
      have h₁ := rng _ _ _ _ _ ⟨zero_le_one, le_rfl⟩ (hu y v)
      have h₂ := rng _ _ _ _ _ ⟨le_rfl, zero_le_one⟩ (hl y v)
      exact ⟨by linarith, by linarith⟩⟩
    monotone' := by
      intro y z hy v
      have hv : val y ≤ val z := fun w => hy w
      have u : U y v ≤ U z v := by
        rcases (mem _ _ _ _ _).mp (hu z v) with h | ⟨e, he, ht, h⟩
        · exact leU _ _ _ ((mem _ _ _ _ _).mpr (.inl h))
        rw [h]
        exact (leU _ _ _ ((mem _ _ _ _ _).mpr (.inr ⟨e, he, ht, rfl⟩))).trans
          (s.lineMono hv he)
      have l : L y v ≤ L z v := by
        rcases (mem _ _ _ _ _).mp (hl y v) with h | ⟨e, he, ht, h⟩
        · exact leL _ _ _ ((mem _ _ _ _ _).mpr (.inl h))
        rw [h]
        exact (s.lineMono hv he).trans (leL _ _ _ ((mem _ _ _ _ _).mpr (.inr ⟨e, he, ht, rfl⟩)))
      exact div_le_div_of_nonneg_right (add_le_add u l) (by norm_num : (0 : ℝ) ≤ 2) }
  let instLocalAuto3 : CompleteLattice ↥I := Set.Icc.completeLattice (a := (0 : ℝ)) (b := 1)
  obtain ⟨y, hy⟩ := fixed (A := Y) F
  let g := fun v => (U y v - L y v) / 2
  have mid (v : V) : (U y v + L y v) / 2 = val y v :=
    congrArg Subtype.val (congrFun hy v)
  have up (v : V) : val y v + g v = U y v := by unfold g; linarith [mid v]
  have dn (v : V) : val y v - g v = L y v := by unfold g; linarith [mid v]
  refine ⟨⟨val y, g, fun v => (y v).property, ?_, ?_, ?_, ?_⟩⟩
  · intro v e h b
    rw [up]
    exact leU _ _ _ ((mem _ _ _ _ _).mpr (.inr ⟨e, h, b, rfl⟩))
  · intro v e h b
    rw [dn]
    exact leL _ _ _ ((mem _ _ _ _ _).mpr (.inr ⟨e, h, b, rfl⟩))
  · intro v
    rw [up]
    exact (mem _ _ _ _ _).mp (hu _ _)
  · intro v
    rw [dn]
    exact (mem _ _ _ _ _).mp (hl _ _)

private theorem tip_or_inside {e : E} {t : ℝ} (h : s.covers e t) :
    (∃ v, s.tip e v ∧ s.x v = t) ∨ s.inside e t := by
  rcases h.1.eq_or_lt with he | he
  · exact .inl ⟨_, .inl rfl, he⟩
  rcases h.2.eq_or_lt with hf | hf
  · exact .inl ⟨_, .inr rfl, hf.symm⟩
  exact .inr ⟨he, hf⟩

-- An affine difference cannot have an interior minimum below both endpoint values.
private theorem separate (y : V → ℝ) {e f : E} (hne : e ≠ f) {t d : ℝ}
    (hd : d ≤ 0) (he : s.inside e t) (hf : s.inside f t)
    (hl : ∀ v, s.tip e v → s.inside f (s.x v) → d < y v - s.line y f (s.x v))
    (hr : ∀ v, s.tip f v → s.inside e (s.x v) → d < s.line y e (s.x v) - y v) :
    d < s.line y e t - s.line y f t := by
  let a := max (s.x (s.l e)) (s.x (s.l f))
  let b := min (s.x (s.r e)) (s.x (s.r f))
  let D := fun u => s.line y e u - s.line y f u
  have ha : a < t := max_lt he.1 hf.1
  have hb : t < b := lt_min he.2 hf.2
  have left : d < D a ∨ (s.l e = s.l f ∧ d ≤ D a) := by
    rcases lt_trichotomy (s.x (s.l e)) (s.x (s.l f)) with h | h | h
    · left
      unfold D a
      rw [max_eq_right h.le, s.atTip y (e := f) (.inl rfl)]
      exact hr _ (.inl rfl) ⟨h, hf.1.trans he.2⟩
    · right
      refine ⟨s.inj h, ?_⟩
      unfold D a
      rw [max_eq_left h.ge, s.atTip y (e := e) (.inl rfl), s.inj h,
        s.atTip y (e := f) (.inl rfl), sub_self]
      exact hd
    · left
      unfold D a
      rw [max_eq_left h.le, s.atTip y (e := e) (.inl rfl)]
      exact hl _ (.inl rfl) ⟨h, he.1.trans hf.2⟩
  have right : d < D b ∨ (s.r e = s.r f ∧ d ≤ D b) := by
    rcases lt_trichotomy (s.x (s.r e)) (s.x (s.r f)) with h | h | h
    · left
      unfold D b
      rw [min_eq_left h.le, s.atTip y (e := e) (.inr rfl)]
      exact hl _ (.inr rfl) ⟨hf.1.trans he.2, h⟩
    · right
      refine ⟨s.inj h, ?_⟩
      unfold D b
      rw [min_eq_left h.le, s.atTip y (e := e) (.inr rfl), s.inj h,
        s.atTip y (e := f) (.inr rfl), sub_self]
      exact hd
    · left
      unfold D b
      rw [min_eq_right h.le, s.atTip y (e := f) (.inr rfl)]
      exact hr _ (.inr rfl) ⟨he.1.trans hf.2, h⟩
  have eq : (b - a) * (D t - d) = (b - t) * (D a - d) + (t - a) * (D b - d) := by
    unfold D line
    ring
  have pos : 0 < (b - a) * (D t - d) := by
    rw [eq]
    rcases left with l | ⟨le, l⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb) (sub_pos.mpr l))
        (mul_nonneg (sub_nonneg.mpr ha.le)
          (sub_nonneg.mpr (right.elim LT.lt.le And.right)))
    rcases right with r | ⟨re, -⟩
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr l))
        (mul_pos (sub_pos.mpr ha) (sub_pos.mpr r))
    exact (hne (s.simple _ _ le re)).elim
  exact sub_pos.mp (pos_of_mul_pos_right pos (sub_nonneg.mpr (ha.trans hb).le))

variable {s} {o : s.Order} (b : s.Balance o)

private theorem Balance.interior [Finite V] (v : V) : 0 < b.y v ∧ b.y v < 1 := by
  classical
  let instLocalAuto4 := Fintype.ofFinite V
  by_contra hn
  let A := Finset.univ.filter (fun w => ¬(0 < b.y w ∧ b.y w < 1))
  obtain ⟨w, hw, hm⟩ := Finset.exists_min_image A s.x
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
  have hw' := (Finset.mem_filter.mp hw).2
  have h (e : E) (he : s.inside e (s.x w)) :
      0 < s.line b.y e (s.x w) ∧ s.line b.y e (s.x w) < 1 := by
    have hi : 0 < b.y (s.l e) ∧ b.y (s.l e) < 1 := by
      by_contra hc
      exact he.1.not_ge (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
    obtain ⟨a, c, ha, hc, one, eq⟩ := s.between b.y he
    rw [eq]
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha hi.1) (mul_nonneg hc.le (b.range _).1),
      by linarith [mul_lt_of_lt_one_right ha hi.2,
        mul_le_of_le_one_right hc.le (b.range (s.r e)).2]⟩
  have hu : 0 < b.y w + b.gap w ∧ b.y w + b.gap w ≤ 1 := by
    rcases b.up w with eq | ⟨e, he, -, eq⟩
    · simp [eq]
    rw [eq]
    exact ⟨(h e he).1, (h e he).2.le⟩
  have hl : 0 ≤ b.y w - b.gap w ∧ b.y w - b.gap w < 1 := by
    rcases b.down w with eq | ⟨e, he, -, eq⟩
    · simp [eq]
    rw [eq]
    exact ⟨(h e he).1.le, (h e he).2⟩
  exact hw' ⟨by linarith, by linarith⟩

private theorem Balance.pos [Finite V] [Finite E] (v : V) : 0 < b.gap v := by
  classical
  let instLocalAuto5 := Fintype.ofFinite V
  let instLocalAuto6 := Fintype.ofFinite E
  by_contra! hn
  obtain ⟨w, -, hw⟩ := Finset.exists_min_image Finset.univ b.gap ⟨v, Finset.mem_univ _⟩
  have mn (i : V) := hw i (Finset.mem_univ _)
  have h0 := (mn v).trans hn
  have getU (i : V) (h : b.gap i ≤ 0) :
      ∃ e, s.inside e (s.x i) ∧ o.below i e ∧ b.y i + b.gap i = s.line b.y e (s.x i) :=
    (b.up i).resolve_left (by linarith [(b.interior i).2])
  have getL (i : V) (h : b.gap i ≤ 0) :
      ∃ e, s.inside e (s.x i) ∧ ¬o.below i e ∧ b.y i - b.gap i = s.line b.y e (s.x i) :=
    (b.down i).resolve_left (by linarith [(b.interior i).1])
  -- The order cut must place every lower edge before every upper edge.
  let A := Finset.univ.filter fun p : E × E =>
    ∃ i, b.gap i = b.gap w ∧ s.inside p.1 (s.x i) ∧ o.below i p.1 ∧
      b.y i + b.gap i = s.line b.y p.1 (s.x i) ∧ s.inside p.2 (s.x i) ∧
      ¬o.below i p.2 ∧ b.y i - b.gap i = s.line b.y p.2 (s.x i)
  have ha : A.Nonempty := by
    obtain ⟨e, he, h, eq⟩ := getU w h0
    obtain ⟨f, hf, k, eq'⟩ := getL w h0
    exact ⟨(e, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, rfl, he, h, eq, hf, k, eq'⟩⟩
  obtain ⟨⟨e, f⟩, hp, hm⟩ := Finset.exists_max_image A (fun p => o.z p.1 - o.z p.2) ha
  obtain ⟨i, hi, he, hu, eu, hf, hl, el⟩ := (Finset.mem_filter.mp hp).2
  have hz : o.z f < o.z e := o.cut hu hl
  have sep := s.separate b.y (e := e) (f := f) (fun h => hz.ne' (congrArg o.z h))
    (d := 2 * b.gap w) (by linarith) he hf
  suffices 2 * b.gap w < s.line b.y e (s.x i) - s.line b.y f (s.x i) by linarith
  apply sep
  · intro j tj hj
    have low := b.lower hj (mt (o.agree hj tj).mp hz.not_gt)
    by_contra! h
    have gj : b.gap j = b.gap w := by linarith [mn j]
    obtain ⟨u, uu, bu, eq⟩ := getU j (by linarith)
    have zu := (o.agree uu tj).mp bu
    have m := hm (u, f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, gj, uu, bu, eq,
      hj, mt (o.agree hj tj).mp hz.not_gt, by dsimp; linarith⟩)
    dsimp only at m
    omega
  · intro j tj hj
    have high := b.upper hj ((o.agree hj tj).mpr hz)
    by_contra! h
    have gj : b.gap j = b.gap w := by linarith [mn j]
    obtain ⟨u, uu, bu, eq⟩ := getL j (by linarith)
    have zu : o.z u < o.z f := by
      have ne : u ≠ f := by
        rintro rfl
        rcases tj with rfl | rfl
        · exact (lt_irrefl _ uu.1)
        · exact (lt_irrefl _ uu.2)
      exact lt_of_le_of_ne (not_lt.mp (mt (o.agree uu tj).mpr bu)) (o.inj.ne ne)
    have m := hm (e, u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, gj, hj,
      (o.agree hj tj).mpr hz, by dsimp; linarith, uu, bu, eq⟩)
    dsimp only at m
    omega

private theorem Balance.strict [Finite V] [Finite E] {e f : E} (h : o.z f < o.z e)
    {v : V} (ht : s.tip e v) (hi : s.inside f (s.x v)) :
    s.line b.y f (s.x v) < b.y v := by
  exact (b.lower hi (mt (o.agree hi ht).mp h.not_gt)).trans_lt (sub_lt_self _ (b.pos v))

private theorem Balance.meet [Finite V] [Finite E] {e f : E} (hne : e ≠ f)
    {t : ℝ} (he : s.covers e t) (hf : s.covers f t)
    (eq : s.line b.y e t = s.line b.y f t) : ∃ v, s.tip e v ∧ s.tip f v ∧ s.x v = t := by
  have atEnd (u w : E) (i : V) (h : s.tip u i) (k : s.inside w (s.x i))
      (e' : s.line b.y u (s.x i) = s.line b.y w (s.x i)) : False := by
    rw [s.atTip _ h] at e'
    by_cases p : o.below i w
    · linarith [b.upper k p, b.pos i]
    · linarith [b.lower k p, b.pos i]
  have disj (u w : E) (h : o.z w < o.z u) (hu : s.inside u t) (hw : s.inside w t) :
      s.line b.y w t < s.line b.y u t := by
    apply sub_pos.mp
    apply s.separate _ (fun a => h.ne' (congrArg o.z a)) le_rfl hu hw
    · exact fun _ p q => sub_pos.mpr (b.strict h p q)
    · intro v p q
      exact sub_pos.mpr ((lt_add_of_pos_right _ (b.pos v)).trans_le
        (b.upper q ((o.agree q p).mpr h)))
  rcases s.tip_or_inside he with ⟨v, hv, rfl⟩ | h
  · rcases s.tip_or_inside hf with ⟨w, hw, ew⟩ | k
    · exact ⟨v, hv, s.inj ew ▸ hw, rfl⟩
    exact (atEnd _ _ _ hv k eq).elim
  rcases s.tip_or_inside hf with ⟨w, hw, rfl⟩ | k
  · exact (atEnd _ _ _ hw h eq.symm).elim
  rcases (o.inj.ne hne).lt_or_gt with hl | hr
  · exact ((disj f e hl k h).ne eq).elim
  exact ((disj e f hr h k).ne' eq).elim

private theorem segment {a d : V} {e : E} (y : V → ℝ)
    (h : (a = s.l e ∧ d = s.r e) ∨ (a = s.r e ∧ d = s.l e)) {p : ℝ × ℝ}
    (hp : p ∈ Segment (s.x a, y a) (s.x d, y d)) :
    s.covers e p.1 ∧ s.line y e p.1 = p.2 := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  dsimp only at hx hy
  have hd := sub_pos.mpr (s.inc e)
  rcases h with ⟨rfl', rfl''⟩ | ⟨rfl', rfl''⟩ <;> subst a d <;>
    rw [hx, hy] <;> constructor
  all_goals first
    | unfold covers; constructor <;> nlinarith
    | unfold line; field_simp; ring

private theorem planar [Finite V] [Finite E] (o : s.Order) {G : SimpleGraph V}
    (h : ∀ a d, G.Adj a d → ∃ e, (a = s.l e ∧ d = s.r e) ∨ (a = s.r e ∧ d = s.l e)) :
    G.IsPlanar := by
  obtain ⟨B⟩ := s.balance o
  let P := fun v => (s.x v, B.y v)
  have hinj : Function.Injective P := fun _ _ eq => s.inj (congrArg Prod.fst eq)
  refine .inr ⟨P, hinj, fun _ _ a => hinj.ne a.ne, ?_⟩
  intro a d c g ha hc hn p hp
  obtain ⟨e, he⟩ := h a d ha
  obtain ⟨f, hf⟩ := h c g hc
  have ne : e ≠ f := by
    rintro rfl
    apply hn
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Set.pair_comm]
  obtain ⟨u, eu⟩ := segment B.y he hp.1
  obtain ⟨w, ew⟩ := segment B.y hf hp.2
  obtain ⟨v, hv, kv, eq⟩ := B.meet ne u w (eu.trans ew.symm)
  have ep : P v = p := Prod.ext eq (by
    change B.y v = p.2
    rw [← s.atTip B.y hv, eq, eu])
  rw [← ep]
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · grind [tip]
  · grind [tip]

end Strip

/-! ### Extracting orders from a drawing -/

-- Eliminate the edge ending first. All its neighbours in the interval graph overlap
-- immediately to its left, so the edges below it already precede those above it.
private theorem extendOrder (R : E → E → Prop) (endX : E → ℝ) (irr : ∀ e, ¬R e e)
    (step : ∀ a e c, endX e ≤ endX a → endX e ≤ endX c → R a e → R e c → R a c)
    (A : Finset E) :
    ∃ z : E → ℕ, Set.InjOn z A ∧ ∀ a ∈ A, ∀ c ∈ A, R a c → z a < z c := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ha
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨e, he, hm⟩ := A.exists_min_image endX ha
    let B := A.erase e
    obtain ⟨z, hi, hz⟩ := ih B (Finset.erase_ssubset he)
    let S := B.filter (fun a => R a e)
    let k := S.sup (fun a => z a + 1)
    let w := fun a => if a = e then 2 * k + 1 else 2 * z a + 2
    have hb {a} (h : a ∈ A) (ne : a ≠ e) : a ∈ B := Finset.mem_erase.mpr ⟨ne, h⟩
    refine ⟨w, ?_, ?_⟩
    · intro a h c g eq
      change a ∈ A at h
      change c ∈ A at g
      unfold w at eq
      split at eq <;> split at eq
      · exact by grind
      · omega
      · omega
      · apply hi (hb h ‹a ≠ e›) (hb g ‹c ≠ e›)
        omega
    intro a h c g p
    unfold w
    split
    · subst a
      have ne : c ≠ e := by rintro rfl; exact irr _ p
      rw [ite_eq_right ne]
      have hkc : k ≤ z c := by
        apply Finset.sup_le
        intro u hu
        obtain ⟨hu, ur⟩ := Finset.mem_filter.mp hu
        exact (hz u hu c (hb g ne)
          (step u e c (hm _ (Finset.mem_of_mem_erase hu)) (hm _ g) ur p))
      omega
    rename_i ne
    split
    · subst c
      have hka : z a + 1 ≤ k :=
        Finset.le_sup (f := fun a => z a + 1) (Finset.mem_filter.mpr ⟨hb h ne, p⟩)
      omega
    rename_i nc
    have := hz _ (hb h ne) _ (hb g nc) p
    omega

private theorem compress [Fintype V] {α : Type} [LinearOrder α] (x : V → α) :
    ∃ w : V → ℕ, (∀ i, w i ≤ Fintype.card V) ∧ (∀ i j, w i < w j ↔ x i < x j) ∧
      ∀ i j, w i = w j ↔ x i = x j := by
  let S := fun i => Finset.univ.filter fun j => x j < x i
  have lt {i j} (h : x i < x j) : (S i).card < (S j).card := by
    apply Finset.card_lt_card
    refine ⟨fun k hk => ?_, fun he => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (he
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))).2
  have eq {i j} (h : x i = x j) : S i = S j := by simp [S, h]
  refine ⟨fun i => (S i).card, fun i => Finset.card_le_univ _, ?_, ?_⟩
  · intro i j
    refine ⟨fun h => ?_, lt⟩
    rcases lt_trichotomy (x i) (x j) with p | p | p
    · exact p
    · exact (h.ne (congrArg Finset.card (eq p))).elim
    exact (h.not_ge (lt p).le).elim
  intro i j
  exact ⟨fun h => le_antisymm (le_of_not_gt (fun p => (lt p).ne' h))
    (le_of_not_gt (fun p => (lt p).ne h)), fun h => congrArg Finset.card (eq h)⟩

private theorem heights {G : SimpleGraph V} [Fintype E] (D : Drawing G)
    (s : Strip V E) (hx : s.x = D.x) (adj : ∀ e, G.Adj (s.l e) (s.r e)) :
    ∃ z : E → ℕ, (∀ e, z e ≤ Fintype.card E) ∧ Function.Injective z ∧
      ∀ e f v, s.inside e (s.x v) → s.tip f v →
        (z f < z e ↔ D.y v < D.height (s.l e) (s.r e) (s.x v)) := by
  classical
  let H := fun e => D.height (s.l e) (s.r e)
  have inc (e) : D.x (s.l e) < D.x (s.r e) := hx ▸ s.inc e
  have endH (e v) (h : s.tip e v) : H e (s.x v) = D.y v := by
    rw [hx]
    rcases h with rfl | rfl
    · exact D.height_left _ _
    · exact D.height_right (adj e).ne
  have diff (e f : E) (t : ℝ) (he : s.inside e t) (hf : s.covers f t) :
      H e t ≠ H f t ∨ e = f := by
    by_cases eq : e = f
    · exact .inr eq
    left
    intro h
    have ne : s.l e ≠ s.l f ∨ s.r e ≠ s.r f :=
      or_iff_not_imp_left.mpr fun h₁ h₂ => eq (s.simple _ _ (not_not.mp h₁) h₂)
    rw [Strip.inside, hx] at he
    rw [Strip.covers, hx] at hf
    obtain ⟨v, h', -, hv⟩ := D.height_eq_imp_shared (adj e) (adj f) (inc e) (inc f) ne
      he.1.le he.2.le hf.1 hf.2 h
    rcases h' with rfl | rfl <;> linarith [he.1, he.2]
  let R := fun e f => ∃ t, s.covers e t ∧ s.covers f t ∧ H e t < H f t
  have cross (e f) (h : R e f) :
      s.x (s.l e) < s.x (s.r f) ∧ s.x (s.l f) < s.x (s.r e) := by
    obtain ⟨t, ⟨a, b⟩, ⟨c, d⟩, h⟩ := h
    constructor
    · refine (a.trans d).lt_of_ne fun eq => ?_
      have := s.inj eq
      rw [← a.antisymm (d.trans eq.ge), endH _ _ (.inl rfl), this, endH _ _ (.inr rfl)] at h
      exact lt_irrefl _ h
    · refine (c.trans b).lt_of_ne fun eq => ?_
      have := s.inj eq
      rw [← c.antisymm (b.trans eq.ge), endH f _ (.inl rfl), this, endH _ _ (.inr rfl)] at h
      exact lt_irrefl _ h
  have along (e f) (h : R e f) (u) (eu : s.inside e u) (fu : s.inside f u) :
      H e u < H f u := by
    obtain ⟨t, ⟨a, b⟩, ⟨c, d⟩, h⟩ := h
    have ne : e ≠ f := by rintro rfl; exact lt_irrefl _ h
    have aux (z) (hz : min t u ≤ z) (hz' : z ≤ max t u) : H e z ≠ H f z := by
      by_cases ht : z = t
      · exact ht ▸ h.ne
      apply (diff e f z ?_ ?_).resolve_right ne
      · unfold Strip.inside at *
        grind
      · unfold Strip.covers
        unfold Strip.inside at fu
        grind
    rcases le_total t u with htu | hut
    · rw [min_eq_left htu, max_eq_right htu] at aux
      exact (D.height_lt_iff htu aux).mp h
    rw [min_eq_right hut, max_eq_left hut] at aux
    exact (D.height_lt_iff hut aux).mpr h
  have step (a e c) (ha : s.x (s.r e) ≤ s.x (s.r a)) (hc : s.x (s.r e) ≤ s.x (s.r c))
      (p : R a e) (q : R e c) : R a c := by
    obtain ⟨t, ht, hu⟩ := exists_between (max_lt (max_lt (cross _ _ p).1 (cross _ _ q).2)
      (s.inc e))
    obtain ⟨⟨a', c'⟩, e'⟩ := (max_lt_iff.mp ht).imp_left max_lt_iff.mp
    have aa : s.inside a t := ⟨a', hu.trans_le ha⟩
    have cc : s.inside c t := ⟨c', hu.trans_le hc⟩
    exact ⟨t, ⟨aa.1.le, aa.2.le⟩, ⟨cc.1.le, cc.2.le⟩,
      (along _ _ p t aa ⟨e', hu⟩).trans (along _ _ q t ⟨e', hu⟩ cc)⟩
  obtain ⟨r, ir, mr⟩ := extendOrder R (fun e => s.x (s.r e))
    (by rintro e ⟨t, -, -, h⟩; exact lt_irrefl _ h) step Finset.univ
  obtain ⟨z, bz, lz, ez⟩ := compress r
  have incZ (a c) (h : R a c) : z a < z c :=
    (lz _ _).mpr (mr _ (Finset.mem_univ _) _ (Finset.mem_univ _) h)
  refine ⟨z, bz, fun a c eq => ir (Finset.mem_univ _) (Finset.mem_univ _)
    ((ez a c).mp eq), ?_⟩
  intro e f v he hf
  have ce : s.covers e (s.x v) := ⟨he.1.le, he.2.le⟩
  have cf : s.covers f (s.x v) := by
    rcases hf with rfl | rfl
    · exact ⟨le_rfl, (s.inc f).le⟩
    · exact ⟨(s.inc f).le, le_rfl⟩
  rw [← endH f v hf]
  change z f < z e ↔ H f (s.x v) < H e (s.x v)
  refine ⟨fun h => ?_, fun h => incZ _ _ ⟨_, cf, ce, h⟩⟩
  have ne := (diff _ _ _ he cf).resolve_right (fun heq => h.ne' (congrArg z heq))
  exact lt_of_not_ge fun g => h.not_gt (incZ _ _ ⟨_, ce, cf, g.lt_of_ne ne⟩)

/-! ### Orders on the vertices and arcs of the instance -/

private abbrev Inst := DirectedSteinerTreePlanarAcyclicInstance
private abbrev Edges (A : List (ℕ × ℕ)) := ↥A.toFinset

private def verts (A : List (ℕ × ℕ)) := A.map Prod.fst ++ A.map Prod.snd

private theorem ends {A : List (ℕ × ℕ)} {e : (ℕ × ℕ)} (h : e ∈ A) :
    e.1 ∈ verts A ∧ e.2 ∈ verts A :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem h),
    List.mem_append_right _ (List.mem_map_of_mem h)⟩

private def spans (X : ℕ → ℕ) (e : (ℕ × ℕ)) (v : ℕ) :=
  (X e.1 < X v ∧ X v < X e.2) ∨ (X e.2 < X v ∧ X v < X e.1)

private def touches (e : (ℕ × ℕ)) (v : ℕ) := v = e.1 ∨ v = e.2

private def valid (A : List (ℕ × ℕ)) (X : ℕ → ℕ) (Z : (ℕ × ℕ) → ℕ) :=
  (∀ i ∈ verts A, ∀ j ∈ verts A, X i = X j → i = j) ∧
  (∀ e ∈ A, ∀ f ∈ A, Z e = Z f → e = f) ∧
  ∀ v ∈ verts A, ∀ e ∈ A, spans X e v →
    ∀ f ∈ A, touches f v → ∀ g ∈ A, touches g v → Z f < Z e → Z g < Z e

variable {n : ℕ} {A : List (ℕ × ℕ)}

private def bounded (n : ℕ) (A : List (ℕ × ℕ)) := ∀ e ∈ A, e.1 < n ∧ e.2 < n

private def acyclic (A : List (ℕ × ℕ)) := ∀ v, ¬Relation.TransGen (ArcRel A) v v

private theorem bounded.vertex (h : bounded n A) (v : ℕ) (hv : v ∈ verts A) : v < n := by
  simp only [verts, List.mem_append, List.mem_map] at hv
  rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact (h e he).1
  exact (h e he).2

private theorem edgeMem (e : Edges A) : e.val ∈ A := List.mem_toFinset.mp e.property

private def oriented (s : Strip (Fin n) (Edges A)) :=
  ∀ e, ((s.l e).val = e.val.1 ∧ (s.r e).val = e.val.2) ∨
    ((s.l e).val = e.val.2 ∧ (s.r e).val = e.val.1)

private theorem orient (hb : bounded n A) (ha : acyclic A)
    (x : Fin n → ℝ) (hi : Function.Injective x) :
    ∃ s : Strip (Fin n) (Edges A), s.x = x ∧ oriented s := by
  have aux (e : Edges A) : ∃ a b : Fin n, x a < x b ∧
      ((a.val = e.val.1 ∧ b.val = e.val.2) ∨ (a.val = e.val.2 ∧ b.val = e.val.1)) := by
    let a : Fin n := ⟨_, (hb _ (edgeMem e)).1⟩
    let b : Fin n := ⟨_, (hb _ (edgeMem e)).2⟩
    have ne : a ≠ b := by
      intro eq
      have h : ArcRel A a b := edgeMem e
      rw [eq] at h
      exact ha _ (.single h)
    rcases (hi.ne ne).lt_or_gt with h | h
    · exact ⟨a, b, h, .inl ⟨rfl, rfl⟩⟩
    exact ⟨b, a, h, .inr ⟨rfl, rfl⟩⟩
  choose l r p using aux
  refine ⟨⟨x, l, r, fun e => (p e).1, hi, ?_⟩, rfl, fun e => (p e).2⟩
  intro e f h k
  have nr : ¬(e.val.1 = f.val.2 ∧ e.val.2 = f.val.1) := by
    rintro ⟨a, b⟩
    have he : ArcRel A e.val.1 e.val.2 := edgeMem e
    rw [a, b] at he
    exact ha _ (.tail (.single he) (show ArcRel A f.val.1 f.val.2 from edgeMem f))
  apply Subtype.ext
  have pe := (p e).2
  have pf := (p f).2
  apply Prod.ext <;> grind

private theorem oriented.tip {s : Strip (Fin n) (Edges A)} (h : oriented s)
    (e : Edges A) (v : Fin n) : s.tip e v ↔ touches e.val v.val := by
  unfold Strip.tip touches
  rw [← Fin.val_inj, ← Fin.val_inj]
  rcases h e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] ; tauto

private theorem oriented.span {s : Strip (Fin n) (Edges A)} (h : oriented s)
    {X : ℕ → ℕ} (hx : ∀ i j : Fin n, i.val ∈ verts A → j.val ∈ verts A →
      (s.x i < s.x j ↔ X i.val < X j.val)) (e : Edges A) (v : Fin n)
    (hv : v.val ∈ verts A) : s.inside e (s.x v) ↔ spans X e.val v.val := by
  obtain ⟨u, w⟩ := ends (edgeMem e)
  have ht := h e
  have l : (s.l e).val ∈ verts A := by grind
  have r : (s.r e).val ∈ verts A := by grind
  have lt := (hx _ _ l r).mp (s.inc e)
  unfold Strip.inside spans
  rw [hx _ _ l hv, hx _ _ hv r]
  grind

open Cslib.Complexity.Karp (edgeGraph)

private theorem planar_orders [Nonempty (Fin n)] (hb : bounded n A) (ha : acyclic A)
    (hp : (edgeGraph n A).IsPlanar) :
    ∃ X Z, valid A X Z ∧ (∀ v, X v ≤ (verts A).length) ∧ ∀ e, Z e ≤ A.length := by
  classical
  obtain ⟨D⟩ := drawing_of_planar hp
  obtain ⟨s, hx, h⟩ := orient hb ha D.x D.xinj
  have adj (e : Edges A) : (edgeGraph n A).Adj (s.l e) (s.r e) := by
    rw [edgeGraph, fromRel_adj]
    refine ⟨fun eq => (s.inc e).ne (congrArg s.x eq), ?_⟩
    rcases h e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact .inl (edgeMem e)
    exact .inr (edgeMem e)
  obtain ⟨z, bz, iz, hz⟩ := heights D s hx adj
  let F := fun i (p : i ∈ verts A) => (⟨i, hb.vertex i p⟩ : Fin n)
  let H := fun i : ↥(verts A).toFinset => s.x (F i (List.mem_toFinset.mp i.property))
  obtain ⟨x, bx, xl, ex⟩ := compress H
  let X := fun i => if hi : i ∈ (verts A).toFinset then x ⟨i, hi⟩ else 0
  let Z := fun e => if he : e ∈ A.toFinset then z ⟨e, he⟩ else 0
  have ze (e : Edges A) : Z e.val = z e := dite_eq_left e.property
  have xe (i : ℕ) (hi : i ∈ verts A) : X i = x ⟨i, List.mem_toFinset.mpr hi⟩ :=
    dite_eq_left (List.mem_toFinset.mpr hi)
  have hl (i j : Fin n) (hi : i.val ∈ verts A) (hj : j.val ∈ verts A) :
      s.x i < s.x j ↔ X i.val < X j.val := by
    rw [xe _ hi, xe _ hj, xl]
  refine ⟨X, Z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi j hj eq
    rw [xe _ hi, xe _ hj, ex] at eq
    exact congrArg Fin.val (s.inj eq)
  · intro e he f hf
    let a : Edges A := ⟨e, List.mem_toFinset.mpr he⟩
    let b : Edges A := ⟨f, List.mem_toFinset.mpr hf⟩
    change Z a.val = Z b.val → a.val = b.val
    rw [ze, ze]
    exact fun eq => congrArg Subtype.val (iz eq)
  · intro v hv e he sp f hf tf g hg tg
    let a : Edges A := ⟨e, List.mem_toFinset.mpr he⟩
    let b : Edges A := ⟨f, List.mem_toFinset.mpr hf⟩
    let c : Edges A := ⟨g, List.mem_toFinset.mpr hg⟩
    have m := (h.span hl a (F v hv) hv).mpr sp
    change Z b.val < Z a.val → Z c.val < Z a.val
    rw [ze, ze, ze, hz _ _ _ m ((h.tip b (F v hv)).mpr tf),
      hz _ _ _ m ((h.tip c (F v hv)).mpr tg)]
    exact id
  · intro v
    unfold X
    split
    · exact (bx _).trans (by rw [Fintype.card_coe]; exact List.toFinset_card_le _)
    exact Nat.zero_le _
  intro e
  unfold Z
  split
  · exact (bz _).trans (by rw [Fintype.card_coe]; exact List.toFinset_card_le _)
  exact Nat.zero_le _

private theorem orders_planar (hb : bounded n A) (ha : acyclic A)
    {X : ℕ → ℕ} {Z : (ℕ × ℕ) → ℕ} (h : valid A X Z) : (edgeGraph n A).IsPlanar := by
  let x := fun v : Fin n => if v.val ∈ verts A then (X v : ℝ) else -(v.val : ℝ) - 1
  have hi : Function.Injective x := by
    intro i j eq
    apply Fin.ext
    unfold x at eq
    split at eq <;> split at eq
    · exact h.1 _ ‹_› _ ‹_› (by exact_mod_cast eq)
    · linarith [Nat.cast_nonneg (α := ℝ) (X i), Nat.cast_nonneg (α := ℝ) j.val]
    · linarith [Nat.cast_nonneg (α := ℝ) (X j), Nat.cast_nonneg (α := ℝ) i.val]
    · have e : (i.val : ℝ) = j.val := by linarith
      exact_mod_cast e
  obtain ⟨s, hx, hs⟩ := orient hb ha x hi
  have hl (i j : Fin n) (u : i.val ∈ verts A) (w : j.val ∈ verts A) :
      s.x i < s.x j ↔ X i.val < X j.val := by simp [hx, x, u, w]
  let z := fun e : Edges A => Z e.val
  let below := fun v e => ∀ f, s.tip f v → z f < z e
  have cut {v e f} (p : below v e) (q : ¬below v f) : z f < z e := by
    unfold below at q
    push Not at q
    obtain ⟨a, t, r⟩ := q
    exact r.trans_lt (p a t)
  have agree {v e f} (sp : s.inside e (s.x v)) (t : s.tip f v) :
      below v e ↔ z f < z e := by
    refine ⟨fun b => b f t, fun p g tg => ?_⟩
    have tf := (hs.tip _ _).mp t
    obtain ⟨a, b⟩ := ends (edgeMem f)
    have hv : v.val ∈ verts A := by grind [touches]
    exact h.2.2 _ hv _ (edgeMem e) ((hs.span hl e v hv).mp sp)
      _ (edgeMem f) tf _ (edgeMem g) ((hs.tip _ _).mp tg) p
  have iz : Function.Injective z := fun e f eq =>
    Subtype.ext (h.2.1 _ (edgeMem e) _ (edgeMem f) eq)
  apply Strip.planar (s := s) ⟨z, iz, below, cut, agree⟩
  intro a b ab
  rw [edgeGraph, fromRel_adj] at ab
  rcases ab.2 with p | p
  · let e : Edges A := ⟨_, List.mem_toFinset.mpr p⟩
    refine ⟨e, ?_⟩
    rcases hs e with ⟨u, v⟩ | ⟨u, v⟩
    · exact .inl ⟨Fin.ext u.symm, Fin.ext v.symm⟩
    exact .inr ⟨Fin.ext v.symm, Fin.ext u.symm⟩
  let e : Edges A := ⟨_, List.mem_toFinset.mpr p⟩
  refine ⟨e, ?_⟩
  rcases hs e with ⟨u, v⟩ | ⟨u, v⟩
  · exact .inr ⟨Fin.ext v.symm, Fin.ext u.symm⟩
  exact .inl ⟨Fin.ext u.symm, Fin.ext v.symm⟩

/-! ### Checking acyclicity and reachability -/

private def increasing (A : List (ℕ × ℕ)) (r : ℕ → ℕ) := ∀ e ∈ A, r e.1 < r e.2

private theorem increasing.acyc {r : ℕ → ℕ} (h : increasing A r) : acyclic A := by
  have lt {u v} (p : Relation.TransGen (ArcRel A) u v) : r u < r v := by
    induction p with
    | single q => exact h _ q
    | tail _ q ih => exact ih.trans (h _ q)
  exact fun _ p => lt_irrefl _ (lt p)

private theorem topo (h : acyclic A) :
    ∃ r, increasing A r ∧ ∀ v, r v ≤ (verts A).length := by
  classical
  let S := fun i => (verts A).toFinset.filter (fun j => Relation.TransGen (ArcRel A) j i)
  refine ⟨fun i => (S i).card, ?_, fun i =>
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)⟩
  intro e he
  have q : Relation.TransGen (ArcRel A) e.1 e.2 := .single he
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨a, b.trans q⟩
  · intro hs
    exact h _ (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (ends he).1, q⟩))).2

private def predOK (s : ℕ) (T : List (ℕ × ℕ)) (v : ℕ) :=
  v = s ∨ ∃ e ∈ T, e.2 = v

private def connects (s : ℕ) (L : List ℕ) (T : List (ℕ × ℕ)) :=
  (∀ e ∈ T, predOK s T e.1) ∧ ∀ v ∈ L, predOK s T v

private theorem paths {T : List (ℕ × ℕ)} {s : ℕ} {L : List ℕ} {r : ℕ → ℕ}
    (h : increasing T r) (hc : connects s L T) :
    ∀ v ∈ L, Relation.ReflTransGen (ArcRel T) s v := by
  have aux (k : ℕ) (v : ℕ) (hk : r v = k) (hp : predOK s T v) :
      Relation.ReflTransGen (ArcRel T) s v := by
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases hp with rfl | ⟨e, he, rfl⟩
      · exact .refl
      exact .tail (ih _ ((h _ he).trans_eq hk) _ rfl (hc.1 _ he)) he
  exact fun v hv => aux _ v rfl (hc.2 _ hv)

private theorem trim {T : List (ℕ × ℕ)} {s : ℕ} {L : List ℕ}
    (h : ∀ v ∈ L, Relation.ReflTransGen (ArcRel T) s v) :
    ∃ U, U.Sublist T ∧ connects s L U := by
  classical
  let U := T.filter (fun e => decide (Relation.ReflTransGen (ArcRel T) s e.1))
  have ok {v} (q : Relation.ReflTransGen (ArcRel T) s v) : predOK s U v := by
    cases q with
    | refl => exact .inl rfl
    | @tail a _ p e =>
      exact .inr ⟨(a, v), List.mem_filter.mpr ⟨e, decide_eq_true p⟩, rfl⟩
  exact ⟨U, List.filter_sublist,
    fun _ he => ok (of_decide_eq_true (List.mem_filter.mp he).2), fun _ hv => ok (h _ hv)⟩

/-! ### Certificates indexed by the arc list and its endpoints -/

variable {α β : Type}

private def values [DecidableEq α] (l : List α) (w : List ℕ) (v : α) :=
  (l.zip w).flatMap fun p => if p.1 = v then [p.2] else []

private def readRank [DecidableEq α] (l : List α) (w : List ℕ) (v : α) :=
  (values l w v).foldl (fun _ k => k) 0

private theorem read_map [DecidableEq α] (l : List α) (r : α → ℕ) (v : α) (hv : v ∈ l) :
    readRank l (l.map r) v = r v := by
  have aux (m : List α) (k : ℕ) :
      (values m (m.map r) v).foldl (fun _ a => a) k = if v ∈ m then r v else k := by
    induction m generalizing k with
    | nil => simp [values]
    | cons a m ih =>
      unfold values at *
      by_cases h : a = v
      · subst a
        simp [ih]
      · simp [h, Ne.symm h, ih]
  exact (aux l 0).trans (ite_eq_left hv)

private def pick (A : List (ℕ × ℕ)) (w : List ℕ) :=
  (A.zip w).flatMap fun p => if p.2 = 1 then [p.1] else []

private theorem pick_sub (w : List ℕ) : (pick A w).Sublist A := by
  induction A generalizing w with
  | nil => simp [pick]
  | cons a A ih =>
    cases w with
    | nil => simp [pick]
    | cons k w =>
      unfold pick at *
      by_cases h : k = 1
      · simpa [h] using (ih w).cons_cons a
      · simpa [h] using (ih w).cons a

private theorem mask {T : List (ℕ × ℕ)} (h : T.Sublist A) :
    ∃ w, pick A w = T ∧ w.length = A.length ∧ ∀ k ∈ w, k ≤ 1 := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a _ ih =>
    obtain ⟨w, hw, hl, hb⟩ := ih
    refine ⟨0 :: w, ?_, by simp [hl], ?_⟩
    · simpa [pick] using hw
    · simpa using hb
  | cons_cons a _ ih =>
    obtain ⟨w, hw, hl, hb⟩ := ih
    refine ⟨1 :: w, ?_, by simp [hl], ?_⟩
    · simpa [pick] using hw
    · simpa using hb


private def accepts (i : Inst) (w : (List ℕ × List ℕ × List ℕ × List ℕ)) : Prop :=
  i.2.1.Nodup ∧ bounded i.1 i.2.1 ∧
  increasing i.2.1 (readRank (verts i.2.1) w.1) ∧
  valid i.2.1 (readRank (verts i.2.1) w.2.1) (readRank i.2.1 w.2.2.1) ∧
  i.2.2.1 < i.1 ∧ i.2.2.2.1.Nodup ∧ (∀ t ∈ i.2.2.2.1, t < i.1) ∧ 0 < i.2.2.2.2 ∧
  (pick i.2.1 w.2.2.2).length ≤ i.2.2.2.2 ∧
  connects i.2.2.1 i.2.2.2.1 (pick i.2.1 w.2.2.2)

private theorem sound {i : Inst} {w : (List ℕ × List ℕ × List ℕ × List ℕ)} (h : accepts i w) :
    WellFormed i ∧ DirectedSteinerTreePlanarAcyclicFeasible i := by
  obtain ⟨nd, hb, hi, hv, hs, nt, ht, hp, hl, hc⟩ := h
  have sub : (pick i.2.1 w.2.2.2).Sublist i.2.1 := pick_sub _
  exact ⟨⟨nd, hb, hi.acyc, orders_planar hb hi.acyc hv, hs, nt, ht, hp⟩,
    _, sub, hl, paths (r := readRank (verts i.2.1) w.1)
      (fun e he => hi e (sub.subset he)) hc⟩

private theorem valid_read {X : ℕ → ℕ} {Z : (ℕ × ℕ) → ℕ} (h : valid A X Z) :
    valid A (readRank (verts A) ((verts A).map X)) (readRank A (A.map Z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    rw [read_map _ _ _ hi, read_map _ _ _ hj]
    exact h.1 i hi j hj
  · intro e he f hf
    rw [read_map _ _ _ he, read_map _ _ _ hf]
    exact h.2.1 e he f hf
  intro v hv e he sp f hf tf g hg tg
  unfold spans at sp
  rw [read_map _ _ _ (ends he).1, read_map _ _ _ (ends he).2, read_map _ _ _ hv] at sp
  rw [read_map _ _ _ hf, read_map _ _ _ he, read_map _ _ _ hg]
  exact h.2.2 v hv e he sp f hf tf g hg tg

private def budget : Polynomial ℕ :=
  let m := 2 * Polynomial.X + 2
  7 * (m * (2 * m + 1)) + 3

private theorem complete {i : Inst} {x : List Bool} (hd : bitDecode x = some i)
    (h : WellFormed i ∧ DirectedSteinerTreePlanarAcyclicFeasible i) :
    ∃ w, accepts i w ∧ (bitEncode w).length ≤ budget.eval x.length := by
  obtain ⟨⟨nd, hb, ha, hp, hs, nt, ht, pos⟩, T, sub, len, reach⟩ := h
  let instLocalAuto7 : Nonempty (Fin i.1) := ⟨⟨_, hs⟩⟩
  obtain ⟨r, hi, br⟩ := topo ha
  obtain ⟨X, Z, hv, bx, bz⟩ := planar_orders hb ha hp
  obtain ⟨U, hu, hc⟩ := trim reach
  obtain ⟨w, eq, lw, bw⟩ := mask (hu.trans sub)
  refine ⟨((verts i.2.1).map r, (verts i.2.1).map X, i.2.1.map Z, w),
    ⟨nd, hb, ?_, valid_read hv, hs, nt, ht, pos, ?_, ?_⟩, ?_⟩
  · intro e he
    rw [read_map _ _ _ (ends he).1, read_map _ _ _ (ends he).2]
    exact hi e he
  · change (pick i.2.1 w).length ≤ _
    rw [eq]
    exact hu.length_le.trans len
  · change connects _ _ (pick i.2.1 w)
    rw [eq]
    exact hc
  have la : i.2.1.length ≤ x.length := decoded_middle_list_length_le hd
  have lv : (verts i.2.1).length = 2 * i.2.1.length := by simp [verts, two_mul]
  let m := 2 * x.length + 2
  have bound {δ : Type} (l : List δ) (f : δ → ℕ) (hl : l.length < m)
      (hf : ∀ a, f a ≤ l.length) :
      (bitEncode (l.map f)).length ≤ m * (2 * m + 1) := by
    apply bounded_nat_list_encode_length_le _ _ (by simpa using hl.le)
    intro a h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact (hf b).trans_lt hl
  have lm : (verts i.2.1).length < m := by unfold m; omega
  have am : i.2.1.length < m := by unfold m; omega
  have hr := bound _ r lm br
  have hx := bound _ X lm bx
  have hz := bound _ Z am bz
  have hw := bounded_nat_list_encode_length_le w m (lw.le.trans am.le)
    (fun k hk => (bw k hk).trans_lt (by unfold m; omega))
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  unfold m at hr hx hz hw
  omega

/-! ### Polynomial-time tests over encoded lists -/

private def flag (p : Prop) := @decide p (Classical.propDecidable p)

@[simp] private theorem flag_true (p : Prop) : flag p = true ↔ p := by simp [flag]

variable [BitstringEncoding α] [BitstringEncoding β]

private def Fast (P : α → Prop) := PolyRaw (fun x => flag (P x))

namespace Fast

variable {P Q : α → Prop} {f g : α → ℕ}

private theorem congr (hp : Fast P) (h : ∀ x, P x ↔ Q x) : Fast Q :=
  PolyRaw.congr hp (fun x => congrArg flag (propext (h x)))

private theorem conj (hp : Fast P) (hq : Fast Q) : Fast (fun x => P x ∧ Q x) :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem disj (hp : Fast P) (hq : Fast Q) : Fast (fun x => P x ∨ Q x) :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem neg (hp : Fast P) : Fast (fun x => ¬P x) :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun x =>
    Bool.eq_iff_iff.mpr (by simp [← Bool.not_eq_true])

private theorem imp (hp : Fast P) (hq : Fast Q) : Fast (fun x => P x → Q x) :=
  (hp.neg.disj hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem lt (hf : PolyRaw f) (hg : PolyRaw g) : Fast (fun x => f x < g x) :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem eqN (hf : PolyRaw f) (hg : PolyRaw g) : Fast (fun x => f x = g x) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem eqA {u v : α → (ℕ × ℕ)} (hu : PolyRaw u) (hv : PolyRaw v) :
    Fast (fun x => u x = v x) :=
  ((eqN (hu.comp .fst) (hv.comp .fst)).conj
    (eqN (hu.comp .snd) (hv.comp .snd))).congr fun _ => Prod.ext_iff.symm

private theorem every {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (hr : Fast (fun p : α × β => R p.1 p.2)) : Fast (fun x => ∀ b ∈ l x, R x b) := by
  have h := hl.listFlatMap (f := fun x b => if flag (R x b) then [] else [(0 : ℕ)])
    (PolyRaw.ite hr .nil (.const [0]))
  refine (eqN (h.comp .length) (.const 0)).congr fun x => ?_
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp

private theorem someMem {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (hr : Fast (fun p : α × β => R p.1 p.2)) : Fast (fun x => ∃ b ∈ l x, R x b) := by
  refine (every (R := fun x b => ¬R x b) hl hr.neg).neg.congr fun x => ?_
  simp

end Fast

private theorem lastPoly :
    PolyRaw (fun p : ℕ × List ℕ => p.2.foldl (fun _ a => a) p.1) := by
  apply PolyRaw.foldl (f := fun p : ℕ × ℕ => p.2) .snd Polynomial.X
  intro c l
  rw [Polynomial.eval_X]
  induction l generalizing c with
  | nil =>
    simp only [List.foldl_nil, PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  | cons a l ih =>
    rw [List.foldl_cons]
    refine (ih a).trans ?_
    simp only [PolyRaw.encode_pair, PolyRaw.encode_cons, List.length_append]
    omega

private def fastEq (β : Type) [BitstringEncoding β] :=
  Fast (fun p : β × β => p.1 = p.2)

private theorem readPoly [DecidableEq β] (he : fastEq β) {l : α → List β}
    {w : α → List ℕ} {v : α → β} (hl : PolyRaw l) (hw : PolyRaw w) (hv : PolyRaw v) :
    PolyRaw (fun x => readRank (l x) (w x) (v x)) := by
  have hz := (hl.pair hw).comp .zip
  have eq : Fast (fun p : α × β × ℕ => p.2.1 = v p.1) :=
    ((PolyRaw.snd.comp .fst).pair (PolyRaw.fst.comp hv)).comp
      (show PolyRaw (fun p : β × β => flag (p.1 = p.2)) from he)
  have h : PolyRaw (fun p : α × β × ℕ => if p.2.1 = v p.1 then [p.2.2] else []) := by
    refine (PolyRaw.ite eq (PolyRaw.snd.comp .snd).singleton .nil).congr fun p => ?_
    simp
  exact ((PolyRaw.const 0).pair (hz.listFlatMap
    (f := fun x p => if p.1 = v x then [p.2] else []) h)).comp lastPoly

private theorem pickPoly {l : α → List (ℕ × ℕ)} {w : α → List ℕ} (hl : PolyRaw l)
    (hw : PolyRaw w) : PolyRaw (fun x => pick (l x) (w x)) := by
  apply ((hl.pair hw).comp .zip).listFlatMap
    (f := fun _ p => if p.2 = 1 then [p.1] else [])
  have h : Fast (fun p : α × (ℕ × ℕ) × ℕ => p.2.2 = 1) :=
    Fast.eqN (PolyRaw.snd.comp .snd) (.const _)
  refine (PolyRaw.ite h (PolyRaw.snd.comp .fst).singleton .nil).congr fun p => ?_
  simp

private theorem vertsPoly {l : α → List (ℕ × ℕ)} (hl : PolyRaw l) :
    PolyRaw (fun x => verts (l x)) :=
  (hl.listMap (f := fun _ (e : (ℕ × ℕ)) => e.1) (PolyRaw.snd.comp .fst)).append
    (hl.listMap (f := fun _ (e : (ℕ × ℕ)) => e.2) (PolyRaw.snd.comp .snd))

omit [BitstringEncoding β] in
private theorem distinct_iff (l : List β) :
    l.Nodup ↔ ∀ p ∈ l.zipIdx, ∀ q ∈ l.zipIdx, p.1 = q.1 → p.2 = q.2 := by
  rw [List.nodup_iff_injective_get]
  simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · rintro h p ⟨hp, ep⟩ q ⟨hq, eq⟩ e
    exact congrArg Fin.val (h (a₁ := ⟨_, hp⟩) (a₂ := ⟨_, hq⟩) (ep.trans (e.trans eq.symm)))
  intro h i j e
  exact Fin.ext (h (l.get i, i.val) ⟨i.isLt, rfl⟩ (l.get j, j.val) ⟨j.isLt, rfl⟩ e)

private theorem nodupPoly (he : fastEq β) {l : α → List β} (hl : PolyRaw l) :
    Fast (fun x => (l x).Nodup) := by
  simp_rw [distinct_iff]
  apply Fast.every (hl.comp .zipIdx)
  apply Fast.every (PolyRaw.fst.comp (hl.comp .zipIdx))
  apply Fast.imp
  · exact (((PolyRaw.fst.comp .snd).comp .fst).pair (PolyRaw.snd.comp .fst)).comp
      (show PolyRaw (fun p : β × β => flag (p.1 = p.2)) from he)
  exact Fast.eqN ((PolyRaw.fst.comp .snd).comp .snd) (PolyRaw.snd.comp .snd)

private theorem natSame : fastEq ℕ := Fast.eqN .fst .snd

private theorem arcSame : fastEq (ℕ × ℕ) := Fast.eqA .fst .snd

private theorem touchPoly {e : α → (ℕ × ℕ)} {v : α → ℕ} (he : PolyRaw e) (hv : PolyRaw v) :
    Fast (fun x => touches (e x) (v x)) :=
  (Fast.eqN hv (he.comp .fst)).disj (Fast.eqN hv (he.comp .snd))

private theorem validPoly {l : α → List (ℕ × ℕ)} {X : α → ℕ → ℕ} {Z : α → (ℕ × ℕ) → ℕ}
    (hl : PolyRaw l) (hx : PolyRaw (fun p : α × ℕ => X p.1 p.2))
    (hz : PolyRaw (fun p : α × (ℕ × ℕ) => Z p.1 p.2)) :
    Fast (fun x => valid (l x) (X x) (Z x)) := by
  unfold valid
  have hv := vertsPoly hl
  refine Fast.conj ?_ (Fast.conj ?_ ?_)
  · apply Fast.every hv
    apply Fast.every (PolyRaw.fst.comp hv)
    exact (Fast.eqN (PolyRaw.fst.comp hx)
      (((PolyRaw.fst.comp .fst).pair .snd).comp hx)).imp
        (Fast.eqN (PolyRaw.fst.comp .snd) .snd)
  · apply Fast.every hl
    apply Fast.every (PolyRaw.fst.comp hl)
    exact (Fast.eqN (PolyRaw.fst.comp hz)
      (((PolyRaw.fst.comp .fst).pair .snd).comp hz)).imp
        (Fast.eqA (PolyRaw.fst.comp .snd) .snd)
  apply Fast.every hv
  apply Fast.every (PolyRaw.fst.comp hl)
  have orig : PolyRaw (fun p : (α × ℕ) × (ℕ × ℕ) => p.1.1) := PolyRaw.fst.comp .fst
  have left := (orig.pair (PolyRaw.snd.comp .fst)).comp hx
  have right := (orig.pair (PolyRaw.snd.comp .snd)).comp hx
  have mid : PolyRaw (fun p : (α × ℕ) × (ℕ × ℕ) => X p.1.1 p.1.2) := PolyRaw.fst.comp hx
  apply Fast.imp
  · exact ((Fast.lt left mid).conj (Fast.lt mid right)).disj
      ((Fast.lt right mid).conj (Fast.lt mid left))
  apply Fast.every (orig.comp hl)
  apply Fast.imp (touchPoly .snd (PolyRaw.fst.comp (PolyRaw.fst.comp .snd)))
  apply Fast.every (PolyRaw.fst.comp (orig.comp hl))
  apply Fast.imp (touchPoly .snd (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp .snd))))
  have base : PolyRaw (fun p : (((α × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1.1) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp orig)
  have e := (base.pair (PolyRaw.fst.comp (PolyRaw.fst.comp .snd))).comp hz
  have f := (base.pair (PolyRaw.fst.comp .snd)).comp hz
  have g := (base.pair .snd).comp hz
  exact (Fast.lt f e).imp (Fast.lt g e)

private theorem predPoly {s v : α → ℕ} {T : α → List (ℕ × ℕ)} (hs : PolyRaw s) (ht : PolyRaw T)
    (hv : PolyRaw v) : Fast (fun x => predOK (s x) (T x) (v x)) := by
  unfold predOK
  apply Fast.disj (Fast.eqN hv hs)
  apply Fast.someMem ht
  exact Fast.eqN (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hv)

private theorem checkPoly :
    Fast (fun p : Inst × (List ℕ × List ℕ × List ℕ × List ℕ) => accepts p.1 p.2) := by
  have hn : PolyRaw (fun p : Inst × (List ℕ × List ℕ × List ℕ × List ℕ) => p.1.1) :=
    PolyRaw.fst.comp .fst
  have hi : PolyRaw (fun p : Inst × (List ℕ × List ℕ × List ℕ × List ℕ) => p.1.2) :=
    PolyRaw.fst.comp .snd
  have ha := hi.comp .fst
  have hs := (hi.comp .snd).comp .fst
  have ht := ((hi.comp .snd).comp .snd).comp .fst
  have hb := ((hi.comp .snd).comp .snd).comp .snd
  have hw : PolyRaw (fun p : Inst × (List ℕ × List ℕ × List ℕ × List ℕ) => p.2) := .snd
  have hc := hw.comp .snd
  have hu := pickPoly ha ((hc.comp .snd).comp .snd)
  unfold accepts bounded increasing connects
  refine Fast.conj (nodupPoly arcSame ha) (Fast.conj ?_ (Fast.conj ?_ (Fast.conj ?_
    (Fast.conj (Fast.lt hs hn) (Fast.conj (nodupPoly natSame ht) (Fast.conj ?_
      (Fast.conj (Fast.lt (.const 0) hb) (Fast.conj ?_ (Fast.conj ?_ ?_)))))))))
  · apply Fast.every ha
    exact (Fast.lt (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hn)).conj
      (Fast.lt (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hn))
  · apply Fast.every ha
    exact Fast.lt (readPoly natSame (PolyRaw.fst.comp (vertsPoly ha))
      (PolyRaw.fst.comp (hw.comp .fst)) (PolyRaw.snd.comp .fst))
      (readPoly natSame (PolyRaw.fst.comp (vertsPoly ha))
        (PolyRaw.fst.comp (hw.comp .fst)) (PolyRaw.snd.comp .snd))
  · apply validPoly ha
    · exact readPoly natSame (PolyRaw.fst.comp (vertsPoly ha))
        (PolyRaw.fst.comp (hc.comp .fst)) .snd
    exact readPoly arcSame (PolyRaw.fst.comp ha)
      (PolyRaw.fst.comp ((hc.comp .snd).comp .fst)) .snd
  · apply Fast.every ht
    exact Fast.lt .snd (PolyRaw.fst.comp hn)
  · exact (Fast.lt hb (hu.comp .length)).neg.congr fun _ => not_lt
  · apply Fast.every hu
    exact predPoly (PolyRaw.fst.comp hs) (PolyRaw.fst.comp hu) (PolyRaw.snd.comp .fst)
  apply Fast.every ht
  exact predPoly (PolyRaw.fst.comp hs) (PolyRaw.fst.comp hu) .snd

end

/-! ### Verification on arbitrary bitstrings -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop

private noncomputable def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst × (List ℕ × List ℕ × List ℕ × List ℕ)) (delimit p.1 ++ p.2)).elim false
    (fun q => flag (accepts q.1 q.2))

private theorem verifyPoly : IsPolyTime verify := by
  have hc : PolyCanonical (Inst × (List ℕ × List ℕ × List ℕ × List ℕ)) := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  have hd : PolyDecodable (Inst × (List ℕ × List ℕ × List ℕ × List ℕ)) := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have pack : PolyRaw (fun p : List Bool × List Bool => delimit p.1 ++ p.2) :=
    (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)).append .snd
  have check :
      PolyRaw (fun p : Inst × (List ℕ × List ℕ × List ℕ × List ℕ) => flag (accepts p.1 p.2)) :=
    checkPoly
  exact (pack.comp (PolyRaw.of_bits (PolyRaw.decodeElim hc hd check false))).isPolyTime

private theorem decode_inputs {ι κ : Type} [BitstringEncoding ι] [BitstringEncoding κ]
    (x w : List Bool) : bitDecode (α := ι × κ) (delimit x ++ w) =
      match bitDecode (α := ι) x, bitDecode (α := κ) w with
      | some i, some c => some (i, c)
      | _, _ => none := by
  change (match undelimit (delimit x ++ w) with
    | none => none
    | some (a, b) => match bitDecode (α := ι) a, bitDecode (α := κ) b with
      | some i, some c => some (i, c)
      | _, _ => none) = _
  rw [undelimit_delimit]

private theorem verify_iff (x w : List Bool) :
    verify (x, w) ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts i c := by
  simp only [verify, decode_inputs]
  cases bitDecode (α := Inst) x <;>
    cases bitDecode (α := (List ℕ × List ℕ × List ℕ × List ℕ)) w <;> simp

/-- **DIRECTED STEINER TREE in planar acyclic graphs with equal weights belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem directedSteinerTreePlanarAcyclic_mem_NP :
    directedSteinerTreePlanarAcyclicDec ∈ Cslib.Complexity.NP := by
  refine ⟨budget, verify, verifyPoly, fun x => ?_⟩
  constructor
  · intro h
    unfold directedSteinerTreePlanarAcyclicDec at h
    cases hd : bitDecode (α := Inst) x with
    | none => simp [hd] at h
    | some i =>
      simp only [hd, decide_eq_true_eq] at h
      obtain ⟨c, hc, bound⟩ := complete hd h
      exact ⟨bitEncode c, bound, (verify_iff _ _).mpr ⟨i, c, hd, bitDecode_bitEncode c, hc⟩⟩
  rintro ⟨w, _, hw⟩
  obtain ⟨i, c, hd, _, hc⟩ := (verify_iff x w).mp hw
  simp only [directedSteinerTreePlanarAcyclicDec, hd, decide_eq_true_eq]
  exact sound hc

end MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic
