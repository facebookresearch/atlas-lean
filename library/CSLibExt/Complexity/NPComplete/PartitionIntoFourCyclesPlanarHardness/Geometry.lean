/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Separating the connectors of a planar circuit

For each pair of different segments a linear functional separates their relative interiors.
A point initially in the open segment can therefore move a little without spoiling separation.
At a common endpoint the functional is obtained by separating zero from the segment between
one direction vector and the negative of the other one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Layout

open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)
open Filter Set Topology

private abbrev Pt := ℝ × ℝ

private theorem compact (a b : Pt) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const))

/-- An endpoint can lie on the separating line only if it belongs to the other edge. -/
private def splitLine (a b c d : Pt) : Prop :=
  ∃ (f : StrongDual ℝ Pt) (z : ℝ),
    (∀ x ∈ ({a, b} : Set Pt), f x ≤ z ∧ (f x = z → x ∈ ({c, d} : Set Pt))) ∧
    (∀ y ∈ ({c, d} : Set Pt), z ≤ f y ∧ (f y = z → y ∈ ({a, b} : Set Pt))) ∧
    f a + f b < 2 * z ∧ 2 * z < f c + f d

private theorem split_shared {p a b : Pt} (ha : p ≠ a) (hb : p ≠ b) (hab : a ≠ b)
    (h : segment ℝ p a ∩ segment ℝ p b ⊆ ({p, a} : Set Pt) ∩ {p, b}) :
    splitLine p a p b := by
  have h0 : (0 : Pt) ∉ segment ℝ (p - a) (b - p) := by
    rintro ⟨u, v, hu, hv, huv, he⟩
    have he' : u • (a - p) = v • (b - p) := by
      rw [← neg_sub p a, smul_neg]
      exact neg_eq_iff_add_eq_zero.mpr he
    have hp : p + u • (a - p) ∈ segment ℝ p a := by
      refine ⟨v, u, hv, hu, add_comm u v ▸ huv, ?_⟩
      calc
        _ = (u + v) • p + u • (a - p) := by module
        _ = _ := by rw [huv, one_smul]
    have hq : p + u • (a - p) ∈ segment ℝ p b := by
      rw [he']
      refine ⟨u, v, hu, hv, huv, ?_⟩
      calc
        _ = (u + v) • p + v • (b - p) := by module
        _ = _ := by rw [huv, one_smul]
    have hx := h ⟨hp, hq⟩
    have hs : p + u • (a - p) = p := hx.1.resolve_right fun ea =>
      hx.2.elim (fun ep => ha (ep.symm.trans ea)) (fun eb => hab (ea.symm.trans eb))
    have hu0 := (smul_eq_zero.mp (add_eq_left.mp hs)).resolve_right (sub_ne_zero.mpr ha.symm)
    have hv0 := (smul_eq_zero.mp (he'.symm.trans (add_eq_left.mp hs))).resolve_right
      (sub_ne_zero.mpr hb.symm)
    linarith
  obtain ⟨f, z, hz, hf⟩ := geometric_hahn_banach_point_closed (convex_segment _ _)
    (compact _ _).isClosed h0
  have hx := hf _ (left_mem_segment _ _ _)
  have hy := hf _ (right_mem_segment _ _ _)
  rw [map_zero] at hz
  rw [map_sub] at hx hy
  refine ⟨f, f p, ?_, ?_, by linarith, by linarith⟩
  · rintro x (rfl | rfl)
    · exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · exact ⟨by linarith, fun e => False.elim (by linarith)⟩
  · rintro y (rfl | rfl)
    · exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · exact ⟨by linarith, fun e => False.elim (by linarith)⟩

private theorem splitLine.flip_left {a b c d : Pt} (h : splitLine a b c d) : splitLine b a c d := by
  unfold splitLine at *
  rw [Set.pair_comm b a]
  simpa only [add_comm] using h

private theorem splitLine.flip_right {a b c d : Pt} (h : splitLine a b c d) :
    splitLine a b d c := by
  unfold splitLine at *
  rw [Set.pair_comm d c]
  simpa only [add_comm] using h

private theorem split_edges {a b c d : Pt} (ha : a ≠ b) (hc : c ≠ d)
    (h : segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set Pt) ∩ {c, d}) : splitLine a b c d := by
  have same {p x y : Pt} (hx : p ≠ x) (hy : p ≠ y)
      (hs : segment ℝ p x ∩ segment ℝ p y ⊆ ({p, x} : Set Pt) ∩ {p, y}) : splitLine p x p y := by
    refine split_shared hx hy ?_ hs
    rintro rfl
    have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x ∈ segment ℝ p x :=
      ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
    have hh := (hs ⟨hm, hm⟩).1
    rcases hh with e | e
    · apply hx
      have : p - x = (2 : ℝ) • (p - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x)) := by module
      rw [e, sub_self, smul_zero] at this
      exact sub_eq_zero.mp this
    · apply hx
      have : p - x = (2 : ℝ) • (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x) - x) := by module
      change (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x = x at e
      rw [e, sub_self, smul_zero] at this
      exact sub_eq_zero.mp this
  by_cases hac : a = c
  · subst c; exact same ha hc h
  by_cases had : a = d
  · subst d; rw [segment_symm ℝ c a, Set.pair_comm c a] at h
    exact (same ha hc.symm h).flip_right
  by_cases hbc : b = c
  · subst c; rw [segment_symm ℝ a b, Set.pair_comm a b] at h
    exact (same ha.symm hc h).flip_left
  by_cases hbd : b = d
  · subst d; rw [segment_symm ℝ a b, Set.pair_comm a b, segment_symm ℝ c b,
      Set.pair_comm c b] at h
    exact (same ha.symm hc.symm h).flip_left.flip_right
  have hd : Disjoint (segment ℝ a b) (segment ℝ c d) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have := h ⟨hx, hy⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    grind
  obtain ⟨f, z, w, hl, hzw, hr⟩ := geometric_hahn_banach_compact_closed (convex_segment _ _)
    (compact _ _) (convex_segment _ _) (compact _ _).isClosed hd
  have ea := hl _ (left_mem_segment _ _ _)
  have eb := hl _ (right_mem_segment _ _ _)
  have ec := hr _ (left_mem_segment _ _ _)
  have ed := hr _ (right_mem_segment _ _ _)
  refine ⟨f, z, ?_, ?_, by linarith, by linarith⟩
  · intro x hx
    have e := hl x (by rcases hx with rfl | rfl
                       · exact left_mem_segment _ _ _
                       · exact right_mem_segment _ _ _)
    exact ⟨e.le, fun q => (e.ne q).elim⟩
  · intro y hy
    have e := hzw.trans (hr y (by
      rcases hy with rfl | rfl
      · exact left_mem_segment _ _ _
      · exact right_mem_segment _ _ _))
    exact ⟨e.le, fun q => (e.ne q.symm).elim⟩

/-- A fixed endpoint or a continuously moving point initially in the open base segment. -/
@[expose] public def Tracks (a b : ℝ × ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  x = (fun _ => a) ∨ x = (fun _ => b) ∨ (Continuous x ∧ x 0 ∈ openSegment ℝ a b)

private theorem below {a b c d : Pt} (f : StrongDual ℝ Pt) (z : ℝ)
    (h : ∀ x ∈ ({a, b} : Set Pt), f x ≤ z ∧ (f x = z → x ∈ ({c, d} : Set Pt)))
    (hs : f a + f b < 2 * z) (x : ℝ → Pt) (hx : Tracks a b x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f (x t) ≤ z ∧
      (f (x t) = z → x t ∈ ({a, b} : Set Pt) ∩ {c, d}) := by
  have ha := h a (Or.inl rfl)
  have hb := h b (Or.inr rfl)
  rcases hx with rfl | rfl | ⟨hc, u, v, hu, hv, huv, he⟩
  · exact Eventually.of_forall fun _ => ⟨ha.1, fun e => ⟨Or.inl rfl, ha.2 e⟩⟩
  · exact Eventually.of_forall fun _ => ⟨hb.1, fun e => ⟨Or.inr rfl, hb.2 e⟩⟩
  have h0 : f (x 0) < z := by
    rw [← he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases lt_or_eq_of_le ha.1 with hlt | heq
    · nlinarith only [mul_lt_mul_of_pos_left hlt hu, mul_le_mul_of_nonneg_left hb.1 hv.le,
        congrArg (· * z) huv]
    · have hlt : f b < z := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left ha.1 hu.le, mul_lt_mul_of_pos_left hlt hv,
        congrArg (· * z) huv]
  have he' := (f.continuous.comp hc).continuousAt.eventually_lt continuousAt_const h0
  exact he'.mono fun _ hl => ⟨hl.le, fun eq => (hl.ne eq).elim⟩

private theorem below_segment {p q a b c d : Pt} (f : StrongDual ℝ Pt) (z : ℝ)
    (h : f a + f b < 2 * z)
    (hp : f p ≤ z ∧ (f p = z → p ∈ ({a, b} : Set Pt) ∩ {c, d}))
    (hq : f q ≤ z ∧ (f q = z → q ∈ ({a, b} : Set Pt) ∩ {c, d}))
    {x : Pt} (hx : x ∈ segment ℝ p q) :
    f x ≤ z ∧ (f x = z → x ∈ ({p, q} : Set Pt) ∩ (({a, b} : Set Pt) ∩ {c, d})) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have t : u * z + v * z = z := by rw [← add_mul, huv, one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hp.1 hu
  have h₂ := mul_le_mul_of_nonneg_left hq.1 hv
  refine ⟨by linarith, fun eq => ?_⟩
  rcases hu.eq_or_lt with hu0 | hu'
  · have hv1 : v = 1 := by linarith
    rw [← hu0, hv1, zero_smul, zero_add, one_smul]
    exact ⟨Or.inr rfl, hq.2 (by simpa [← hu0, hv1] using eq)⟩
  rcases hv.eq_or_lt with hv0 | hv'
  · have hu1 : u = 1 := by linarith
    rw [← hv0, hu1, zero_smul, add_zero, one_smul]
    exact ⟨Or.inl rfl, hp.2 (by simpa [← hv0, hu1] using eq)⟩
  have ep : f p = z := hp.1.eq_or_lt.resolve_right fun e => by
    linarith [mul_lt_mul_of_pos_left e hu']
  have eq' : f q = z := hq.1.eq_or_lt.resolve_right fun e => by
    linarith [mul_lt_mul_of_pos_left e hv']
  have he : p = q := by
    have ep' : p = a ∨ p = b := (hp.2 ep).1
    have eq'' : q = a ∨ q = b := (hq.2 eq').1
    rcases ep' with rfl | rfl <;> rcases eq'' with rfl | rfl <;> first | rfl | linarith
  rw [← he, ← add_smul, huv, one_smul]
  exact ⟨Or.inl rfl, hp.2 ep⟩

/-- Two nondegenerate segments meeting only at common endpoints remain separated under
small continuous movements of the four tracked points. Intersections of the new segments
can occur only at endpoints of both new segments and both original segments. -/
public theorem tracked_separation {a b c d : ℝ × ℝ} (ha : a ≠ b) (hc : c ≠ d)
    (h : SimpleGraph.Segment a b ∩ SimpleGraph.Segment c d ⊆ ({a, b} : Set _) ∩ {c, d})
    {w x y z : ℝ → ℝ × ℝ} (hw : Tracks a b w) (hx : Tracks a b x)
    (hy : Tracks c d y) (hz : Tracks c d z) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SimpleGraph.Segment (w t) (x t) ∩ SimpleGraph.Segment (y t) (z t) ⊆
      (({w t, x t} : Set _) ∩ {y t, z t}) ∩ (({a, b} : Set _) ∩ {c, d}) := by
  rw [segment_eq_segment, segment_eq_segment] at h
  obtain ⟨f, k, hf, hg, hf', hg'⟩ := split_edges ha hc h
  have he : ∀ x ∈ ({c, d} : Set Pt), (-f) x ≤ -k ∧ ((-f) x = -k → x ∈ ({a, b} : Set Pt)) := by
    simpa using hg
  have hs : (-f) c + (-f) d < 2 * -k := by simp only [neg_apply]; linarith
  filter_upwards [below f k hf hf' w hw, below f k hf hf' x hx,
      below (-f) (-k) he hs y hy, below (-f) (-k) he hs z hz] with t hw' hx' hy' hz'
  intro p hp
  rw [segment_eq_segment, segment_eq_segment] at hp
  have h₁ := below_segment f k hf' hw' hx' hp.1
  have h₂ := below_segment (-f) (-k) hs hy' hz' hp.2
  have hk : f p = k := le_antisymm h₁.1 (by simpa using h₂.1)
  exact ⟨⟨(h₁.2 hk).1, (h₂.2 (by simp [hk])).1⟩, (h₁.2 hk).2⟩

/-- Disjoint interiors and no vertex in the interior of the other segment. -/
@[expose] public def Clean (a b c d : ℝ × ℝ) : Prop :=
  SimpleGraph.Segment a b ∩ SimpleGraph.Segment c d ⊆ ({a, b} : Set _) ∩ {c, d}

/-- An affine injection preserves the endpoint condition by `image_segment`. -/
public theorem Clean.map {a b c d : ℝ × ℝ} (h : Clean a b c d)
    (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (hf : Function.Injective f) :
    Clean (f a) (f b) (f c) (f d) := by
  simp only [Clean, segment_eq_segment, ← image_segment ℝ f] at h ⊢
  rintro p ⟨⟨q, hq, rfl⟩, ⟨r, hr, he⟩⟩
  obtain rfl := hf he
  have hs := h ⟨hq, hr⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
  exact ⟨hs.1.imp (congrArg f) (congrArg f), hs.2.imp (congrArg f) (congrArg f)⟩

/-- The affine chart with prescribed origin and basis vectors. -/
@[expose] public noncomputable def chart (o u v : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  AffineMap.const ℝ (ℝ × ℝ) o +
    ((LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v).toAffineMap

public theorem chart_apply (o u v x : ℝ × ℝ) :
    chart o u v x = o + (x.1 • u + x.2 • v) := rfl

public theorem chart_injective (o u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Injective (chart o u v) := by
  intro x y hxy
  rw [chart_apply, chart_apply] at hxy
  have e := add_left_cancel hxy
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at e
  apply Prod.ext <;> apply mul_left_cancel₀ h
  · linear_combination v.2 * e.1 - v.1 * e.2
  · linear_combination u.1 * e.2 - u.2 * e.1

private noncomputable def bar (a b : Pt) : Pt := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b

private noncomputable def lens (a b : Pt) (t : ℝ) : Pt →ᵃ[ℝ] Pt :=
  chart (bar a b) ((1 / 2 : ℝ) • (b - a)) (t * (a.2 - b.2), t * (b.1 - a.1))

private theorem lens_inj {a b : Pt} (h : a ≠ b) {t : ℝ} (ht : 0 < t) :
    Function.Injective (lens a b t) := by
  apply chart_injective
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  have hp : 0 < (b.1 - a.1)^2 + (b.2 - a.2)^2 := by
    by_cases ex : b.1 = a.1
    · have ey : b.2 ≠ a.2 := fun he => h (Prod.ext ex he).symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr ey))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ex)) (sq_nonneg _)
  exact ne_of_gt (by nlinarith only [mul_pos ht hp])

/-- Coordinates in the reference diamond: hubs, pivot, left and right terminals. -/
@[expose] public noncomputable def reference (k : Fin 5) : ℝ × ℝ :=
  if k = 0 then (0, 1) else if k = 1 then (0, -1) else if k = 2 then (0, 0)
  else if k = 3 then (-1, 0) else (1, 0)

private noncomputable def move (a b : Pt) (k : Fin 5) (t : ℝ) := lens a b t (reference k)

private theorem move_left (a b : Pt) : move a b 3 = fun _ => a := by
  funext t
  simp only [move, lens, chart_apply, bar, show reference 3 = (-1, 0) by rfl]
  module

private theorem move_right (a b : Pt) : move a b 4 = fun _ => b := by
  funext t
  simp only [move, lens, chart_apply, bar, show reference 4 = (1, 0) by rfl]
  module

private theorem move_zero (a b : Pt) (k : Fin 5) (hk : k.val < 3) : move a b k 0 = bar a b := by
  have e : (reference k).1 = 0 := by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;> rfl
  simp [move, lens, chart_apply, e, ← Prod.mk_zero_zero]

private theorem move_continuous (a b : Pt) (k : Fin 5) : Continuous (move a b k) := by
  unfold move lens
  simp only [chart_apply]
  fun_prop

private theorem move_tracks (a b : Pt) (k : Fin 5) : Tracks a b (move a b k) := by
  by_cases h : k.val < 3
  · refine Or.inr (Or.inr ⟨move_continuous _ _ _, ?_⟩)
    rw [move_zero a b k h]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rcases show k = 3 ∨ k = 4 by omega with rfl | rfl
  · exact Or.inl (move_left _ _)
  · exact Or.inr (Or.inl (move_right _ _))

/-- Thicken each of a finite family of nondegenerate, crossing-free segments to a
five-point diamond. Its three inner points stay in any given open set containing all
midpoints. Segments drawn inside different diamonds can meet only at common terminals. -/
public theorem thicken {I : Type} [Finite I] (a b : I → ℝ × ℝ)
    (hne : ∀ i, a i ≠ b i) (h : ∀ i j, i ≠ j → Clean (a i) (b i) (a j) (b j))
    {D : Set (ℝ × ℝ)} (ho : IsOpen D)
    (hd : ∀ i, (1 / 2 : ℝ) • a i + (1 / 2 : ℝ) • b i ∈ D) :
    ∃ f : I → (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      (∀ i, Function.Injective (f i)) ∧ (∀ i, f i (reference 3) = a i) ∧
      (∀ i, f i (reference 4) = b i) ∧ (∀ i (k : Fin 5), k.val < 3 → f i (reference k) ∈ D) ∧
      ∀ i j, i ≠ j → ∀ k l r s,
        SimpleGraph.Segment (f i (reference k)) (f i (reference l)) ∩
          SimpleGraph.Segment (f j (reference r)) (f j (reference s)) ⊆
        (({f i (reference k), f i (reference l)} : Set _) ∩
          {f j (reference r), f j (reference s)}) ∩ (({a i, b i} : Set _) ∩ {a j, b j}) := by
  have hD : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i (k : Fin 5), k.val < 3 → move (a i) (b i) k t ∈ D := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hk : k.val < 3
    · have he := ((move_continuous (a i) (b i) k).tendsto 0).eventually
        (ho.eventually_mem (by rw [move_zero _ _ _ hk]; exact hd i))
      exact he.mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ he => (hk he).elim
  have hE : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → ∀ k l r s,
      SimpleGraph.Segment (move (a i) (b i) k t) (move (a i) (b i) l t) ∩
        SimpleGraph.Segment (move (a j) (b j) r t) (move (a j) (b j) s t) ⊆
      (({move (a i) (b i) k t, move (a i) (b i) l t} : Set _) ∩
        {move (a j) (b j) r t, move (a j) (b j) s t}) ∩ (({a i, b i} : Set _) ∩ {a j, b j}) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have aux := fun k l r s => tracked_separation (hne i) (hne j) (h i j hij)
      (move_tracks _ _ k) (move_tracks _ _ l) (move_tracks _ _ r) (move_tracks _ _ s)
    exact (eventually_all.mpr fun k => eventually_all.mpr fun l => eventually_all.mpr fun r =>
      eventually_all.mpr fun s => aux k l r s).mono fun _ hh _ => hh
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hD', hE'⟩ := (hp.and ((hD.and hE).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨fun i => lens (a i) (b i) t, fun i => lens_inj (hne i) ht,
    fun i => congrFun (move_left _ _) t, fun i => congrFun (move_right _ _) t, hD', hE'⟩

/-! ### Gluing local affine charts -/

public theorem Clean.swap {a b c d : ℝ × ℝ} (h : Clean a b c d) : Clean b a c d := by
  unfold Clean at *
  rwa [segment_eq_segment, segment_symm ℝ b a, ← segment_eq_segment, Set.pair_comm b a]

public theorem Clean.exchange {a b c d : ℝ × ℝ} (h : Clean a b c d) : Clean c d a b :=
  fun _ h' => (h h'.symm).symm

/-- The ordinary segment has only the two ends. A thickened one has all five points. -/
@[expose] public def Present (thick : Bool) (k : Fin 5) := thick = true ∨ 3 ≤ k.val

/-- Directed representatives of the six edges in a connector or the single ordinary edge. -/
@[expose] public def Join (thick : Bool) (k l : Fin 5) :=
  if thick then k.val < 2 ∧ 2 ≤ l.val else k = 3 ∧ l = 4

private theorem ref_end {k : Fin 5} (hk : 3 ≤ k.val) : k = 3 ∨ k = 4 := by omega

private theorem ref_inj : Function.Injective reference := by
  intro k l
  have h (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h k with rfl | rfl | rfl | rfl | rfl <;>
    rcases h l with rfl | rfl | rfl | rfl | rfl <;> norm_num [reference]

/-- Assemble a finite family of nonintersecting segments, replacing any selected segments
by diamonds. Only endpoints of distinct pieces may be identified. The three private
vertices of each diamond lie in the specified open set containing all the midpoints. -/
public theorem assemble {I V : Type} [Finite I] (thick : I → Bool) (port : I → Fin 5 → V)
    (base : V → ℝ × ℝ) (D : Set (ℝ × ℝ)) (ho : IsOpen D)
    (hcover : ∀ v, ∃ i k, Present (thick i) k ∧ port i k = v)
    (huniq : ∀ i j k l, Present (thick i) k → Present (thick j) l → port i k = port j l →
      (i = j ∧ k = l) ∨ (3 ≤ k.val ∧ 3 ≤ l.val))
    (heq : ∀ i j k l, 3 ≤ (k : Fin 5).val → 3 ≤ (l : Fin 5).val →
      base (port i k) = base (port j l) → port i k = port j l)
    (hne : ∀ i, base (port i 3) ≠ base (port i 4))
    (hclean : ∀ i j, i ≠ j → Clean (base (port i 3)) (base (port i 4))
      (base (port j 3)) (base (port j 4)))
    (hint : ∀ i, (1 / 2 : ℝ) • base (port i 3) + (1 / 2 : ℝ) • base (port i 4) ∈ D)
    (href : ∀ k l r s, Join true k l → Join true r s → (k, l) ≠ (r, s) →
      Clean (reference k) (reference l) (reference r) (reference s)) :
    ∃ p : V → ℝ × ℝ, Function.Injective p ∧
      (∀ i k, 3 ≤ (k : Fin 5).val → p (port i k) = base (port i k)) ∧
      (∀ i k, thick i = true → (k : Fin 5).val < 3 → p (port i k) ∈ D) ∧
      ∀ i j k l r s, Join (thick i) k l → Join (thick j) r s →
        ({port i k, port i l} : Set _) ≠ {port j r, port j s} →
        Clean (p (port i k)) (p (port i l)) (p (port j r)) (p (port j s)) := by
  obtain ⟨f, hf, hl, hr, hd, hs⟩ := thicken _ _ hne hclean ho hint
  have hfi (i : I) : Function.Injective (fun k => f i (reference k)) := (hf i).comp ref_inj
  have endpt (i : I) (k : Fin 5) (hk : 3 ≤ k.val) : f i (reference k) = base (port i k) := by
    rcases ref_end hk with rfl | rfl
    · exact hl i
    · exact hr i
  choose a b hab using hcover
  let p (x : V) := f (a x) (reference (b x))
  have lift_eq (i : I) (k : Fin 5) (hk : Present (thick i) k) :
      p (port i k) = f i (reference k) := by
    let x := port i k
    rcases huniq _ _ _ _ (hab x).1 hk (hab x).2 with ⟨ei, ek⟩ | ⟨ha, hb⟩
    · change f (a x) (reference (b x)) = _
      rw [ei, ek]
    · exact (endpt _ _ ha).trans ((congrArg base (hab x).2).trans (endpt _ _ hb).symm)
  have eq_end (i : I) (k : Fin 5) (hk : 3 ≤ k.val) : p (port i k) = base (port i k) :=
    (lift_eq _ _ (Or.inr hk)).trans (endpt _ _ hk)
  have aux (i : I) (k : Fin 5)
      (hk : f i (reference k) ∈ ({base (port i 3), base (port i 4)} : Set _)) : 3 ≤ k.val := by
    rcases hk with hk | hk
    · rw [show k = 3 from hfi i (hk.trans (hl i).symm)]; decide
    · change f i (reference k) = base (port i 4) at hk
      rw [show k = 4 from hfi i (hk.trans (hr i).symm)]; decide
  refine ⟨p, ?_, eq_end, ?_, ?_⟩
  · intro x y hxy
    change f (a x) (reference (b x)) = f (a y) (reference (b y)) at hxy
    by_cases e : a x = a y
    · rw [e] at hxy
      exact (hab x).2.symm.trans (by rw [e, hfi (a y) hxy, (hab y).2])
    have hp := hs _ _ e (b x) (b x) (b y) (b y)
    rw [segment_eq_segment, segment_eq_segment] at hp
    have hs' := (hp ⟨left_mem_segment _ _ _, hxy.symm ▸ left_mem_segment _ _ _⟩).2
    have hx := aux _ _ hs'.1
    have hy := aux (a y) (b y) (by rw [← hxy]; exact hs'.2)
    rw [endpt _ _ hx, endpt _ _ hy] at hxy
    exact (hab x).2.symm.trans ((heq _ _ _ _ hx hy hxy).trans (hab y).2)
  · intro i k hi hk
    rw [lift_eq _ _ (Or.inl hi)]
    exact hd i k hk
  · intro i j k l r s hij hrs hn
    have both {i : I} {k l} (h : Join (thick i) k l) :
        Present (thick i) k ∧ Present (thick i) l := by
      unfold Join at h
      unfold Present
      split at h
      · simp_all only [true_or, and_self]
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨Or.inr (by decide), Or.inr (by decide)⟩
    rw [lift_eq _ _ (both hij).1, lift_eq _ _ (both hij).2,
      lift_eq _ _ (both hrs).1, lift_eq _ _ (both hrs).2]
    by_cases e : i = j
    · subst j
      cases hh : thick i
      · simp only [hh, Join, Bool.false_eq_true, ↓reduceIte] at hij hrs
        obtain ⟨rfl, rfl⟩ := hij
        obtain ⟨rfl, rfl⟩ := hrs
        exact (hn rfl).elim
      · rw [hh] at hij hrs
        apply Clean.map _ _ (hf i)
        apply href _ _ _ _ hij hrs
        rintro he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hn rfl
    · exact fun _ h => (hs _ _ e _ _ _ _ h).1

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Layout
