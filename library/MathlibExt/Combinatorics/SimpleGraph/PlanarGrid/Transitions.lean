/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.CloseTriangle
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign changes and the absence of folds

A consecutive sector of a finite saturated drawing has three cyclic
representatives. For each injective height exactly one representative
has the middle height at its first vertex. This allows a comparison of
the sign changes for two heights by an injection on a finite set.

Suppose both placements are framed and every original vertex is
surrounded in the second. For a direction separating all labels in
both, the old sectors still have exactly one upward change at each
original vertex for the new heights. With the second placement in
general position, tilting a line through an edge from an original
vertex excludes folds there.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology

open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

variable {V : Type*} {p q : V → Point} {G : SimpleGraph V} {v a b c d : V}
  {f g : V → ℝ} {u : Point}

private def cycle (t : V × V × V) := (t.2.1, t.2.2, t.1)

private def Related (x y : V × V × V) : Prop :=
  x = y ∨ x = cycle y ∨ x = cycle (cycle y)

private theorem Related.left {x y z : V × V × V} (i : Related z x) (j : Related z y) :
    Related x y := by
  rcases i with rfl | rfl | rfl <;> rcases j with e | e | e <;>
    unfold Related cycle at * <;> grind

private abbrev Flags (p : V → Point) (G : SimpleGraph V) (f : V → ℝ) :=
  {x : V × V × V // x.2 ∈ Changes p G f x.1}

private theorem flag {x : V × V × V} :
    x.2 ∈ Changes p G f x.1 ↔ Sector p G x.1 x.2.1 x.2.2 ∧
      ((f x.2.1 < f x.1 ∧ f x.1 < f x.2.2) ∨
      (f x.2.2 < f x.1 ∧ f x.1 < f x.2.1)) := by
  simp only [Changes, mem_ofPred_eq, Jump, Pi.neg_apply, neg_lt_neg_iff]
  tauto

private theorem flag_unique (x y : Flags p G f) (h : Related x.val y.val) : x = y := by
  have i := (flag.mp x.property).2
  have j := (flag.mp y.property).2
  rcases h with e | e | e
  · exact Subtype.ext e
  · rw [e] at i
    simp only [cycle] at i
    rcases i with i | i <;> rcases j with j | j <;> exfalso <;> linarith
  rw [e] at i
  simp only [cycle] at i
  rcases i with i | i <;> rcases j with j | j <;> exfalso <;> linarith

private theorem flag_exists [Finite V] (hs : Saturated p G) (hi : Function.Injective f)
    (x : Flags p G g) : ∃ y : Flags p G f, Related y.val x.val := by
  obtain ⟨⟨v, a, b⟩, hx⟩ := x
  have h : Sector p G v a b := (flag.mp hx).1
  by_cases hv : (f a < f v ∧ f v < f b) ∨ (f b < f v ∧ f v < f a)
  · exact ⟨⟨(v, a, b), flag.mpr ⟨h, hv⟩⟩, .inl rfl⟩
  by_cases ha : (f b < f a ∧ f a < f v) ∨ (f v < f a ∧ f a < f b)
  · exact ⟨⟨(a, b, v), flag.mpr ⟨h.rotate hs, ha⟩⟩, .inr (.inl rfl)⟩
  refine ⟨⟨(b, v, a), flag.mpr ⟨(h.rotate hs).rotate hs, ?_⟩⟩, .inr (.inr rfl)⟩
  have h₁ := hi.ne h.fst.ne
  have h₂ := hi.ne h.snd.ne
  have h₃ := hi.ne (h.close hs).ne
  dsimp
  grind

private theorem flag_onto [Finite V] (hs : Saturated p G) (hi : Function.Injective f)
    (m : Flags p G f → Flags p G g) (hm : Function.Injective m) : Function.Surjective m := by
  choose r hr using flag_exists (g := g) hs hi
  have inj : Function.Injective r := by
    intro x y e
    have i := hr x
    rw [e] at i
    exact flag_unique _ _ (i.left (hr y))
  intro x
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective (inj.comp hm) (r x)
  exact ⟨y, inj hy⟩

private def label (x : Flags p G f) : V × Prop :=
  (x.val.1, f x.val.2.1 < f x.val.1)

private theorem label_inj (h : General p) : Function.Injective (label (G := G)
    (p := p) (f := height p u)) := by
  rintro ⟨⟨v, a, b⟩, hx⟩ ⟨⟨w, c, d⟩, hy⟩ e
  change (v, height p u a < height p u v) = (w, height p u c < height p u w) at e
  obtain ⟨rfl, eq⟩ := Prod.mk.inj e
  have neg : -(height p u) = height p (-u) := funext fun _ => (det_neg _ _).symm
  change (height p u a < height p u v) = (height p u c < height p u v) at eq
  apply Subtype.ext
  rcases hx with i | i <;> rcases hy with j | j
  · exact Prod.ext rfl (Prod.ext (i.unique j h).1 (i.unique j h).2)
  · exact ((neg_lt_neg_iff.mp j.2.1).not_gt (eq ▸ i.2.1)).elim
  · exact ((neg_lt_neg_iff.mp i.2.1).not_gt (eq.symm ▸ j.2.1)).elim
  rw [neg] at i j
  exact Prod.ext rfl (Prod.ext (i.unique j h).1 (i.unique j h).2)

private theorem transport [Finite V] (hs : Saturated p G)
    (hi : Function.Injective (height p u))
    (cover : ∀ x : Flags p G (height p u), ∃ y : Flags p G g, label y = label x) :
    Function.Injective (label (G := G) (p := p) (f := g)) := by
  choose m hm using cover
  have hm' : Function.Injective m := fun x y h => label_inj hs.toGeneral
    ((hm x).symm.trans ((congrArg label h).trans (hm y)))
  have onto := flag_onto hs hi m hm'
  intro x y h
  obtain ⟨x, rfl⟩ := onto x
  obtain ⟨y, rfl⟩ := onto y
  rw [hm, hm] at h
  exact congrArg m (label_inj hs.toGeneral h)

private theorem boundary_dir {p : WithFrame V → Point} {G : SimpleGraph (WithFrame V)}
    (h : Framed p) (i : Fin 3) {a b : WithFrame V}
    (j : Jump p G (height p u) (.inr i) a b) :
    height p u (.inr (i+1)) < height p u (.inr i) ∧
      height p u (.inr i) < height p u (.inr (i+2)) := by
  let v : WithFrame V := .inr i
  let r (w) := p w - p v
  have l : 0 < det2 (r a) u := by
    have e := height_lt.mp j.2.1
    simp [r, v, det2] at e ⊢
    linarith
  have k : 0 < det2 u (r b) := height_lt.mp j.2.2
  have pos := j.1.pos
  have e : i = i+2+1 := by fin_cases i <;> decide
  have left (w) (hw : G.Adj v w) (ne : Sum.inr (i+1) ≠ w) :
      0 < det2 (r (.inr (i+1))) (r w) := h.left_side rfl w hw.ne ne
  have right (w) (hw : G.Adj v w) (ne : Sum.inr (i+2) ≠ w) :
      0 < det2 (r w) (r (.inr (i+2))) := by
    have m := h.left_side e w ne hw.ne
    rw [turn_rot] at m
    exact m
  have ha := j.1.fst
  have hb := j.1.snd
  constructor
  · suffices hp : 0 < det2 (r (.inr (i+1))) u by
      rw [height_lt]
      simp [r, v, det2] at hp ⊢
      linarith
    by_cases ea : Sum.inr (i+1) = a
    · rwa [ea]
    have H := left _ ha ea
    have K : 0 ≤ det2 (r (.inr (i+1))) (r b) := by
      by_cases eb : Sum.inr (i+1) = b
      · simp [eb, det2, mul_comm]
      exact (left _ hb eb).le
    apply pos_of_mul_pos_left _ (show 0 ≤ det2 (r a) (r b) from pos.le)
    rw [cross]
    exact add_pos_of_pos_of_nonneg (mul_pos H k) (mul_nonneg K l.le)
  rw [height_lt]
  change 0 < det2 u (r (.inr (i+2)))
  by_cases eb : Sum.inr (i+2) = b
  · rwa [eb]
  have K := right _ hb eb
  have H : 0 ≤ det2 (r a) (r (.inr (i+2))) := by
    by_cases ea : Sum.inr (i+2) = a
    · simp [ea, det2, mul_comm]
    exact (right _ ha ea).le
  apply pos_of_mul_pos_right _ (show 0 ≤ det2 (r a) (r b) from pos.le)
  rw [cross]
  exact add_pos_of_pos_of_nonneg (mul_pos l K) (mul_nonneg H k.le)

section Comparison

variable [Finite V] {p q : WithFrame V → Point} {G : SimpleGraph (WithFrame V)}

omit [Finite V] in
private theorem neg_height (p : V → Point) (u : Point) :
    -(height p u) = height p (-u) := funext fun _ => (det_neg _ _).symm

private theorem carry (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hs : ∀ v, Surround q G (.inl v)) (hu : u ≠ 0)
    (hi : Function.Injective (height q u)) {v a b : WithFrame V}
    (j : Jump p G (height p u) v a b) : ∃ x y, Jump p G (height q u) v x y := by
  let P (x) := height q u x < height q u v
  suffices H : ∃ x y, Sector p G v x y ∧ P x ∧ ¬ P y by
    obtain ⟨x, y, e, hx, hy⟩ := H
    exact ⟨x, y, e, hx, lt_of_le_of_ne (le_of_not_gt hy) (hi.ne e.snd.ne)⟩
  rcases v with v | i
  · obtain ⟨x, hx, a⟩ := hs v _ (neg_ne_zero.mpr hu)
    obtain ⟨y, hy, b⟩ := hs v _ hu
    have e : height q u x < height q u (.inl v) := by
      rw [height_lt]
      simp [det2] at a ⊢
      linarith
    exact (hp.surround h v).change h.toGeneral P hx hy e (height_lt.mpr b).not_gt
  have d : i ≠ i+1 := by fin_cases i <;> decide
  have d' : i ≠ i+2 := by fin_cases i <;> decide
  have d'' : i+1 ≠ i+2 := by fin_cases i <;> decide
  obtain ⟨k, l⟩ := boundary_dir hp i j
  have same (m) : height p u (.inr m) = height q u (.inr m) := by
    simp [height, hp.fixed, hq.fixed]
  rw [same, same] at k l
  exact change_between P _ _ (hp.adjacent h d) (hp.adjacent h d') k l.not_gt
    (hp.left_side rfl _ (fun e => d' (Sum.inr.inj e)) (fun e => d'' (Sum.inr.inj e)))

/-- For two framed drawings with a common nonzero direction giving injective
heights on both, if the first is saturated and the second surrounds every
original vertex, at most one sector of the first drawing at each vertex
crosses upwards for the height of the second. The graph is finite. -/
theorem Framed.unique_change (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hs : ∀ v, Surround q G (.inl v)) (hu : u ≠ 0)
    (hi : Function.Injective (height p u)) (hj : Function.Injective (height q u))
    {v a b c d : WithFrame V}
    (i : Jump p G (height q u) v a b) (j : Jump p G (height q u) v c d) :
    a = c ∧ b = d := by
  have cover : ∀ x : Flags p G (height p u), ∃ y : Flags p G (height q u),
      label y = label x := by
    rintro ⟨⟨v, x, y⟩, k⟩
    rcases k with k | k
    · obtain ⟨r, s, e⟩ := carry hp h hq hs hu hj k
      exact ⟨⟨(v, r, s), Or.inl e⟩, Prod.ext rfl (propext (iff_of_true e.2.1 k.2.1))⟩
    have nj : Function.Injective (height q (-u)) := by
      rw [← neg_height]
      exact fun _ _ e => hj (neg_injective e)
    have kn := k
    rw [neg_height] at kn
    obtain ⟨r, s, e⟩ := carry hp h hq hs (neg_ne_zero.mpr hu) nj kn
    rw [← neg_height] at e
    exact ⟨⟨(v, r, s), Or.inr e⟩, Prod.ext rfl (propext
      (iff_of_false (neg_lt_neg_iff.mp e.2.1).not_gt (neg_lt_neg_iff.mp k.2.1).not_gt))⟩
  have eq := transport h hi cover (a₁ := ⟨(v, a, b), Or.inl i⟩) (a₂ := ⟨(v, c, d), Or.inl j⟩)
    (Prod.ext rfl (propext (iff_of_true i.2.1 j.2.1)))
  exact Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj eq)).2

end Comparison

/-- Determinants distribute over the direction used for a tilt. -/
theorem det_tilt (u w d : Point) (s : ℝ) :
    det2 (u + s • w) d = det2 u d + s * det2 w d := by
  simp [det2]
  ring

private theorem tilt_ne {w r : Point} (h : det2 u r ≠ 0 ∨ det2 w r ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), det2 (u + t • w) r ≠ 0 := by
  by_cases he : det2 u r = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [det_tilt, he, zero_add]
    exact mul_ne_zero (mem_Ioi.mp ht).ne' (h.resolve_left (not_not.mpr he))
  have hc : Continuous fun t : ℝ => det2 (u + t • w) r := by unfold det2; fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using he)

/-- For a finite collection of nonzero vectors there is a direction not
parallel to any of them, with first coordinate one. -/
theorem avoiding [Finite V] (r : V → Point) (hr : ∀ i, r i ≠ 0) :
    ∃ s : ℝ, ∀ i, det2 (1,s) (r i) ≠ 0 := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, det2 ((1,0) + t • (0,1)) (r i) ≠ 0 := by
    refine eventually_all.mpr fun i => tilt_ne ?_
    by_contra! hn
    simp only [det2, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at hn
    exact hr i (Prod.ext hn.2 hn.1)
  simpa using h.exists

private theorem height_ne {p : V → Point} {a b : V} :
    height p u a ≠ height p u b ↔ det2 u (p a - p b) ≠ 0 := by
  rw [show det2 u (p a - p b) = height p u a - height p u b by
    simp [height, det2]; ring, sub_ne_zero]

private theorem tilt_inj [Finite V] (p : V → Point) (u w : Point)
    (h : ∀ a b, a ≠ b → det2 u (p a - p b) ≠ 0 ∨ det2 w (p a - p b) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (height p (u + t • w)) := by
  have i : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → det2 (u + t • w) (p a - p b) ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun e => tilt_ne (h a b e)
  exact i.mono fun _ hi _ _ he => by_contra fun hn => height_ne.mpr (hi _ _ hn) he

private theorem common_height [Finite V] (hp : Function.Injective p)
    (hq : Function.Injective q) :
    ∃ u, Function.Injective (height p u) ∧ Function.Injective (height q u) := by
  have aux (p : V → Point) (h : Function.Injective p) :=
    tilt_inj p (1,0) (0,1) fun a b e => by
      by_contra! hn
      simp only [det2, Prod.snd_sub, one_mul, Prod.fst_sub, zero_mul, sub_zero, zero_sub,
        neg_sub] at hn
      exact e (h (Prod.ext (by linarith [hn.2]) (by linarith [hn.1])))
  obtain ⟨t, ht, hu⟩ := ((aux p hp).and (aux q hq)).exists
  exact ⟨_, ht, hu⟩

private theorem persist {u w r : Point} (hr : 0 < det2 u r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < det2 (u + t • w) r := by
  have hc : Continuous fun t : ℝ => det2 (u + t • w) r := by unfold det2; fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt (by simpa using hr)

private theorem tilt [Finite V] (hp : Function.Injective p) (hq : Function.Injective q)
    (ha : v ≠ a) (hz : det2 u (q a - q v) = 0) (hb : 0 < det2 u (q b - q v))
    (hc : 0 < det2 u (q c - q v)) (hd : 0 < det2 u (q v - q d)) :
    ∃ w, w ≠ 0 ∧ Function.Injective (height p w) ∧ Function.Injective (height q w) ∧
      height q w a < height q w v ∧ height q w v < height q w b ∧
      height q w v < height q w c ∧ height q w d < height q w v := by
  obtain ⟨z, hi, hj⟩ := common_height hp hq
  obtain ⟨w, i, j, hw⟩ : ∃ w, Function.Injective (height p w) ∧
      Function.Injective (height q w) ∧ 0 < det2 w (q v - q a) := by
    rcases (height_ne.mp (hj.ne ha)).lt_or_gt with e | e
    · refine ⟨-z, ?_, ?_, by rw [det_neg]; exact neg_pos.mpr e⟩
      · rw [← neg_height]; exact fun _ _ k => hi (neg_injective k)
      rw [← neg_height]; exact fun _ _ k => hj (neg_injective k)
    exact ⟨z, hi, hj, e⟩
  have ii := tilt_inj p u w fun _ _ e => Or.inr (height_ne.mp (i.ne e))
  have jj := tilt_inj q u w fun _ _ e => Or.inr (height_ne.mp (j.ne e))
  obtain ⟨t, ht, it, jt, kt, lt, mt⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (ii.and (jj.and ((persist hb).and ((persist hc).and (persist hd)))))).exists
  have hh : 0 < det2 (u + t • w) (q v - q a) := by
    rw [det_tilt, show det2 u (q v - q a) = 0 by simp [det2] at hz ⊢; linarith, zero_add]
    exact mul_pos ht hw
  refine ⟨_, ?_, it, jt, height_lt.mpr hh, height_lt.mpr kt, height_lt.mpr lt, height_lt.mpr mt⟩
  intro e
  simp [e, det2] at hh

section Folds

variable [Finite V] {p q : WithFrame V → Point} {G : SimpleGraph (WithFrame V)}
  {v : V} {a b c : WithFrame V}

private theorem no_fold (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hg : General q) (hs : ∀ v, Surround q G (.inl v))
    (j : Sector p G (.inl v) a b) (k : Sector p G (.inl v) c a)
    (hz : det2 u (q a - q (.inl v)) = 0)
    (hb : 0 < det2 u (q b - q (.inl v))) (hc : 0 < det2 u (q c - q (.inl v))) : False := by
  have hu : u ≠ 0 := by intro e; simp [e, det2] at hb
  obtain ⟨d, hd, neg⟩ := hs v (-u) (neg_ne_zero.mpr hu)
  have n : 0 < det2 u (q (.inl v) - q d) := by
    simp [det2] at neg ⊢
    linarith
  obtain ⟨w, hw, hi, hj, ha, hb', hc', hd'⟩ := tilt h.inj hg.inj j.fst.ne hz hb hc n
  have da : d ≠ a := by
    intro e
    rw [e, det_neg, hz, neg_zero] at neg
    exact lt_irrefl _ neg
  -- Removing the isolated low neighbor still leaves a low-to-high transition.
  let P (i) := height q w i < height q w (.inl v) ∧ i ≠ a
  obtain ⟨x, y, s, ⟨hx, xa⟩, hy⟩ := (hp.surround h v).change h.toGeneral P hd j.snd
    ⟨hd', da⟩ fun e => hb'.not_gt e.1
  have ya : y ≠ a := by
    rintro rfl
    have e := s.unique_start k h.toGeneral
    rw [e] at hx
    exact hc'.not_gt hx
  have ly : height q w (.inl v) < height q w y :=
    lt_of_le_of_ne (le_of_not_gt fun e => hy ⟨e, ya⟩) (hj.ne s.snd.ne)
  exact xa (hp.unique_change h hq hs hw hi hj ⟨s, hx, ly⟩ ⟨j, ha, hb'⟩).1

/-- Suppose two placements of a finite graph are framed, the first is
saturated and the second is in general position with every original vertex
surrounded. Then in the second placement the third vertices of consecutive
sectors on the two sides of an edge from an original vertex lie strictly
on opposite sides of its supporting line. -/
theorem Framed.opposite (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hg : General q) (hs : ∀ v, Surround q G (.inl v))
    (j : Sector p G (.inl v) a b) (k : Sector p G (.inl v) c a) :
    turn (q (.inl v)) (q a) (q b) * turn (q (.inl v)) (q a) (q c) < 0 := by
  let u := q a - q (.inl v)
  have hz : det2 u (q a - q (.inl v)) = 0 := by simp [u, det2, mul_comm]
  have sb : det2 u (q b - q (.inl v)) ≠ 0 := hg.pos j.fst.ne j.snd.ne (j.close h).ne
  have sc : det2 u (q c - q (.inl v)) ≠ 0 := hg.pos k.snd.ne k.fst.ne (k.close h).ne.symm
  rcases sb.lt_or_gt with hb | hb <;> rcases sc.lt_or_gt with hc | hc
  · exact (no_fold hp h hq hg hs j k (u := -u) (by rw [det_neg, hz, neg_zero])
      (by rw [det_neg]; exact neg_pos.mpr hb) (by rw [det_neg]; exact neg_pos.mpr hc)).elim
  · exact mul_neg_of_neg_of_pos hb hc
  · exact mul_neg_of_pos_of_neg hb hc
  exact (no_fold hp h hq hg hs j k hz hb hc).elim

end Folds

end SimpleGraph.PlanarGrid
