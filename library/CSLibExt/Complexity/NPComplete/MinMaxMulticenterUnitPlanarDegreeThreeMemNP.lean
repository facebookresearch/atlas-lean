/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeDefs
import CSLibExt.Complexity.IntegralWitness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinMaxMulticenterMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Certifying planarity for unit MIN-MAX MULTICENTER

We use the unrestricted problem's verifier for the centers. To certify the extra drawing
condition, first replace the horizontal coordinates by their ranks. The vertical constraints
then become strict linear inequalities with small integral coefficients.

The key step is `straighten`: any change of horizontal coordinates preserving their order
admits heights preserving all strict vertex-versus-edge comparisons within each edge's span.
For closedness, normalize the heights and take a weak limit. At a contact inside an edge,
all active edges lie on one line (`touch`). Induction gives corrections on each such line.
They need not agree at vertices shared by several lines. Instead `patch` matches their second
differences, which suffices because adding an affine function does not change a comparison.

Finally `grid` bounds the bit lengths. The verifier compares the two possible vertical orders
of each pair of edges and rules out four distinct neighbors at a vertex. All loops scan lists,
not the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree

open Finset Filter Topology MetaMathlibExt.FiveColor

noncomputable section

variable {V : Type} {x y : V → ℝ} {a b v : V}

/-- Signed area, doubled. For a rightward edge it is positive above the edge. -/
private def area (x y : V → ℝ) (a b v : V) : ℝ :=
  (x b - x a) * (y v - y a) - (x v - x a) * (y b - y a)

private lemma area_sub (x y z : V → ℝ) (a b v : V) :
    area x (y - z) a b v = area x y a b v - area x z a b v := by
  simp only [area, Pi.sub_apply]; ring

private lemma area_area (x y : V → ℝ) (a b l r v : V) :
    area x (area x y a b) l r v = (x b - x a) * area x y l r v := by
  unfold area; ring

/-- A positive maximum cannot occur if each positive entry interpolates two others:
consider the leftmost maximizer. -/
private lemma max_principle {S : Finset V} (x y : V → ℝ)
    (h : ∀ v ∈ S, 0 < y v → ∃ l ∈ S, ∃ r ∈ S, x l < x v ∧ x v < x r ∧ area x y l r v = 0)
    {w : V} (hw : w ∈ S) : y w ≤ 0 := by
  classical
  by_contra! hpos
  obtain ⟨u, hu, top⟩ := S.exists_max_image y ⟨w, hw⟩
  obtain ⟨v, hv, left⟩ := (S.filter fun z => y z = y u).exists_min_image x
    ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hvS, he⟩ := mem_filter.mp hv
  obtain ⟨l, hl, r, hr, h₁, h₂, eq⟩ := h v hvS (he.symm ▸ hpos.trans_le (top w hw))
  have hlt := lt_of_le_of_ne (top l hl) fun e => h₁.not_ge (left l (mem_filter.mpr ⟨hl, e⟩))
  unfold area at eq
  rw [he] at eq
  nlinarith only [eq, mul_pos (sub_pos.mpr h₂) (sub_pos.mpr hlt),
    mul_nonneg (sub_pos.mpr h₁).le (sub_nonneg.mpr (top r hr))]

private lemma interpolate {S : Finset V} (x y : V → ℝ)
    (h : ∀ v ∈ S, y v ≠ 0 → ∃ l ∈ S, ∃ r ∈ S, x l < x v ∧ x v < x r ∧ area x y l r v = 0)
    {w : V} (hw : w ∈ S) : y w = 0 := by
  refine le_antisymm (max_principle x y (fun v hv hp => h v hv hp.ne') hw) ?_
  suffices (-y) w ≤ 0 by simpa using this
  apply max_principle x (-y) _ hw
  intro v hv hp
  obtain ⟨l, hl, r, hr, h₁, h₂, he⟩ := h v hv (by simpa using (neg_pos.mp hp).ne)
  refine ⟨l, hl, r, hr, h₁, h₂, ?_⟩
  simp only [area, Pi.neg_apply] at he ⊢
  linear_combination -he

/-- Specify one second difference per vertex, using an identity row off the active set. -/
private lemma prescribe [Finite V] (x : V → ℝ) (l r : V → V) (f : V → ℝ) :
    ∃ w : V → ℝ, ∀ v, x (l v) < x v → x v < x (r v) → area x w (l v) (r v) v = f v := by
  let _ := Fintype.ofFinite V
  let A : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun w v => if x (l v) < x v ∧ x v < x (r v) then area x w (l v) (r v) v else w v
      map_add' := by
        intro u w; funext v; simp only [Pi.add_apply]; split <;> simp [area]; ring
      map_smul' := by
        intro c w; funext v; simp only [Pi.smul_apply, RingHom.id_apply]; split <;>
          simp [area]; ring }
  have hinj : Function.Injective A := by
    intro u w he
    suffices u - w = 0 from sub_eq_zero.mp this
    funext i
    apply interpolate x (u - w) _ (mem_univ i)
    intro v _ hv
    have eq := congrFun he v
    dsimp only [A, LinearMap.coe_mk, AddHom.coe_mk] at eq
    split at eq
    · rename_i h
      exact ⟨l v, mem_univ _, r v, mem_univ _, h.1, h.2, by rw [area_sub, eq, sub_self]⟩
    · exact (hv (sub_eq_zero.mpr eq)).elim
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj f
  exact ⟨w, fun v hl hr => by simpa [A, hl, hr] using congrFun hw v⟩

open Classical in
private def lineSet (S : Finset V) (x y : V → ℝ) (a b : V) :=
  S.filter fun v => area x y a b v = 0

private def hit (S : Finset V) (E : V → V → Prop) (x y : V → ℝ) (a b v : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ E a b ∧ v ∈ lineSet S x y a b ∧ x a < x v ∧ x v < x b

private lemma ends (S : Finset V) (x y : V → ℝ) (ha : a ∈ S) (hb : b ∈ S) :
    a ∈ lineSet S x y a b ∧ b ∈ lineSet S x y a b := by
  exact ⟨mem_filter.mpr ⟨ha, by simp [area]⟩, mem_filter.mpr ⟨hb, by simp [area]⟩⟩

/-- Lines with overlapping collinear edges can share vertices with other lines. At a vertex
strictly inside an edge only one line can be active, so prescribe its second difference there.
The difference from the desired correction is then affine on every active segment. -/
private lemma patch [Finite V] (S : Finset V) (E : V → V → Prop) (x y : V → ℝ)
    (inj : Function.Injective x)
    (unique : ∀ a b c d v, hit S E x y a b v → hit S E x y c d v →
      lineSet S x y a b = lineSet S x y c d) (z : Finset V → V → ℝ) :
    ∃ w : V → ℝ, ∀ a b v, hit S E x y a b v →
      area x w a b v = area x (z (lineSet S x y a b)) a b v := by
  classical
  have chooseLine (v : V) : ∃ T : Finset V, ∀ a b, hit S E x y a b v → T = lineSet S x y a b := by
    by_cases h : ∃ a b, hit S E x y a b v
    · obtain ⟨a, b, hab⟩ := h
      exact ⟨_, fun c d => unique a b c d v hab⟩
    · exact ⟨∅, fun a b h' => (h ⟨a, b, h'⟩).elim⟩
  choose T hT using chooseLine
  have neighbors (v : V) : ∃ l r, ∀ a b, hit S E x y a b v →
      l ∈ T v ∧ r ∈ T v ∧ x a ≤ x l ∧ x l < x v ∧ x v < x r ∧ x r ≤ x b := by
    by_cases h : ∃ a b, hit S E x y a b v
    · obtain ⟨a, b, hab⟩ := h
      have e := ends S x y hab.1 hab.2.1
      rw [← hT v a b hab] at e
      obtain ⟨l, hl, hmax⟩ := ((T v).filter fun u => x u < x v).exists_max_image x
        ⟨a, mem_filter.mpr ⟨e.1, hab.2.2.2.2.1⟩⟩
      obtain ⟨r, hr, hmin⟩ := ((T v).filter fun u => x v < x u).exists_min_image x
        ⟨b, mem_filter.mpr ⟨e.2, hab.2.2.2.2.2⟩⟩
      obtain ⟨hl, hlv⟩ := mem_filter.mp hl
      obtain ⟨hr, hvr⟩ := mem_filter.mp hr
      refine ⟨l, r, fun c d hcd => ?_⟩
      have ec := ends S x y hcd.1 hcd.2.1
      rw [← hT v c d hcd] at ec
      exact ⟨hl, hr, hmax c (mem_filter.mpr ⟨ec.1, hcd.2.2.2.2.1⟩), hlv, hvr,
        hmin d (mem_filter.mpr ⟨ec.2, hcd.2.2.2.2.2⟩)⟩
    · exact ⟨v, v, fun a b h' => (h ⟨a, b, h'⟩).elim⟩
  choose l r hn using neighbors
  obtain ⟨w, hw⟩ := prescribe x l r (fun v => area x (z (T v)) (l v) (r v) v)
  refine ⟨w, fun a b v hv => ?_⟩
  let U := lineSet S x y a b
  let J := U.filter fun i => x a ≤ x i ∧ x i ≤ x b
  rw [← sub_eq_zero, ← area_sub]
  apply interpolate x (area x (w - z U) a b) _
    (show v ∈ J from mem_filter.mpr ⟨hv.2.2.2.1, hv.2.2.2.2.1.le, hv.2.2.2.2.2.le⟩)
  intro i hi hne
  obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hi
  have hl := h₁.lt_of_ne fun e => hne (by rw [← inj e]; simp [area])
  have hr := h₂.lt_of_ne fun e => hne (by rw [inj e]; simp [area])
  have h : hit S E x y a b i := ⟨hv.1, hv.2.1, hv.2.2.1, hi, hl, hr⟩
  obtain ⟨ml, mr, h₃, h₄, h₅, h₆⟩ := hn i a b h
  have ht : T i = U := hT i a b h
  rw [ht] at ml mr
  refine ⟨l i, mem_filter.mpr ⟨ml, h₃, (h₄.trans hr).le⟩,
    r i, mem_filter.mpr ⟨mr, (hl.trans h₅).le, h₆⟩, h₄, h₅, ?_⟩
  rw [area_area, area_sub, hw i h₄ h₅, ht, sub_self, mul_zero]

variable {c d : V}

private def height (x y : V → ℝ) (a b : V) (t : ℝ) : ℝ :=
  y a + (t - x a) * ((y b - y a) / (x b - x a))

private lemma area_height (y : V → ℝ) (hab : x a < x b) (v : V) :
    area x y a b v = (x b - x a) * (y v - height x y a b (x v)) := by
  have h := (sub_pos.mpr hab).ne'
  unfold height area
  field_simp
  ring

private lemma height_end (y : V → ℝ) (hab : x a < x b) (h : v = a ∨ v = b) :
    height x y a b (x v) = y v := by
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left (sub_pos.mpr hab).ne'
  rw [← neg_sub (y v), mul_neg, ← area_height y hab]
  rcases h with rfl | rfl <;> simp [area]

/-- Each interior endpoint of the other edge is on the indicated side. -/
private def side (x y : V → ℝ) (s : ℝ) (a b v : V) :=
  x a < x v → x v < x b → 0 < s * area x y a b v

private def ordered (x y : V → ℝ) (s : ℝ) (a b c d : V) :=
  side x y s a b c ∧ side x y s a b d ∧ side x y (-s) c d a ∧ side x y (-s) c d b

private lemma original_order {G : SimpleGraph V} (D : Drawing G) (e : G.Adj a b)
    (f : G.Adj c d) (hab : D.x a < D.x b) (hcd : D.x c < D.x d) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ordered D.x D.y s a b c d := by
  by_cases hne : a ≠ c ∨ b ≠ d
  case neg =>
    push Not at hne
    obtain ⟨rfl, rfl⟩ := hne
    exact ⟨1, Or.inl rfl, by simp [ordered, side]⟩
  let W (t : ℝ) := D.x a ≤ t ∧ t ≤ D.x b ∧ D.x c ≤ t ∧ t ≤ D.x d ∧
    ((D.x a < t ∧ t < D.x b) ∨ (D.x c < t ∧ t < D.x d))
  have ne (t) (h : W t) : D.height a b t ≠ D.height c d t := by
    intro he
    obtain ⟨i, hi, hj, hi'⟩ := D.height_eq_imp_shared e f hab hcd hne h.1 h.2.1
      h.2.2.1 h.2.2.2.1 he
    rcases h.2.2.2.2 with hh | hh
    · rcases hi with rfl | rfl <;> grind
    · rcases hj with rfl | rfl <;> grind
  have eq (t u) (ht : W t) (hu : W u) (htu : t ≤ u) :
      D.height a b t < D.height c d t ↔ D.height a b u < D.height c d u := by
    apply D.height_lt_iff htu
    intro z hz hz'
    apply ne
    refine ⟨ht.1.trans hz, hz'.trans hu.2.1, ht.2.2.1.trans hz, hz'.trans hu.2.2.2.1, ?_⟩
    rcases hz.eq_or_lt with rfl | h
    · exact ht.2.2.2.2
    rcases hz'.eq_or_lt with rfl | k
    · exact hu.2.2.2.2
    exact Or.inl ⟨ht.1.trans_lt h, k.trans_le hu.2.1⟩
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t, W t →
      0 < s * (height D.x D.y c d t - height D.x D.y a b t) := by
    by_cases z : ∃ t, W t ∧ D.height a b t < D.height c d t
    · obtain ⟨t, ht, h⟩ := z
      refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
      rw [one_mul, sub_pos]
      exact (le_total t u).elim (fun le => (eq _ _ ht hu le).mp h)
        fun le => (eq _ _ hu ht le).mpr h
    · refine ⟨-1, Or.inr rfl, fun u hu => ?_⟩
      rw [neg_one_mul, neg_sub, sub_pos]
      exact lt_of_le_of_ne (le_of_not_gt fun h => z ⟨u, hu, h⟩) (ne u hu).symm
  have first (v) (hv : v = c ∨ v = d) : side D.x D.y s a b v := by
    intro l r
    have t := h (D.x v) ⟨l.le, r.le, by rcases hv with rfl | rfl; exacts [le_rfl, hcd.le],
      by rcases hv with rfl | rfl; exacts [hcd.le, le_rfl], Or.inl ⟨l, r⟩⟩
    rw [height_end D.y hcd hv] at t
    rw [area_height D.y hab, mul_left_comm]
    exact mul_pos (sub_pos.mpr hab) t
  have second (v) (hv : v = a ∨ v = b) : side D.x D.y (-s) c d v := by
    intro l r
    have t := h (D.x v) ⟨by rcases hv with rfl | rfl; exacts [le_rfl, hab.le],
      by rcases hv with rfl | rfl; exacts [hab.le, le_rfl], l.le, r.le, Or.inr ⟨l, r⟩⟩
    rw [height_end D.y hab hv] at t
    rw [area_height D.y hcd, mul_left_comm, neg_mul, ← mul_neg, neg_sub]
    exact mul_pos (sub_pos.mpr hcd) t
  exact ⟨s, hs, first _ (.inl rfl), first _ (.inr rfl), second _ (.inl rfl), second _ (.inr rfl)⟩

private def weakSide (x y : V → ℝ) (s : ℝ) (a b v : V) :=
  x a < x v → x v < x b → 0 ≤ s * area x y a b v

private lemma weak_end (hinj : Function.Injective x) {s : ℝ} (hab : x a < x b)
    (hv : weakSide x y s a b v) (hl : x a ≤ x v) (hr : x v ≤ x b) :
    0 ≤ s * (y v - height x y a b (x v)) := by
  rcases hl.eq_or_lt with h | h
  · rw [height_end y hab (Or.inl (hinj h).symm), sub_self, mul_zero]
  rcases hr.eq_or_lt with k | k
  · rw [height_end y hab (Or.inr (hinj k)), sub_self, mul_zero]
  have z := hv h k
  rw [area_height y hab, mul_left_comm] at z
  exact nonneg_of_mul_nonneg_right z (sub_pos.mpr hab)

/-- In a weak drawing the two supporting lines agree if they meet inside both edges. -/
private lemma touch (hinj : Function.Injective x) {s t : ℝ} (hs : s ≠ 0)
    (ha : x a < t) (hb : t < x b) (hc : x c < t) (hd : t < x d)
    (h : height x y a b t = height x y c d t)
    (ac : weakSide x y s a b c) (ad : weakSide x y s a b d)
    (ca : weakSide x y (-s) c d a) (cb : weakSide x y (-s) c d b) :
    height x y a b = height x y c d := by
  let g (u : ℝ) := s * (height x y c d u - height x y a b u)
  have hab := ha.trans hb
  have hcd := hc.trans hd
  have left (v) (hv : v = a ∨ v = b) (hv' : weakSide x y (-s) c d v)
      (l : x c ≤ x v) (r : x v ≤ x d) : 0 ≤ g (x v) := by
    dsimp only [g]
    rw [height_end y hab hv, ← neg_sub (y v), mul_neg, ← neg_mul]
    exact weak_end hinj hcd hv' l r
  have right (v) (hv : v = c ∨ v = d) (hv' : weakSide x y s a b v)
      (l : x a ≤ x v) (r : x v ≤ x b) : 0 ≤ g (x v) := by
    dsimp only [g]
    rw [height_end y hcd hv]
    exact weak_end hinj hab hv' l r
  obtain ⟨p, hp, ep⟩ : ∃ u < t, 0 ≤ g u := by
    rcases le_total (x a) (x c) with le | le
    · exact ⟨_, hc, right _ (.inl rfl) ac le (hc.trans hb).le⟩
    · exact ⟨_, ha, left _ (.inl rfl) ca le (ha.trans hd).le⟩
  obtain ⟨q, hq, eq⟩ : ∃ u > t, 0 ≤ g u := by
    rcases le_total (x b) (x d) with le | le
    · exact ⟨_, hb, left _ (.inr rfl) cb (hc.trans hb).le le⟩
    · exact ⟨_, hd, right _ (.inr rfl) ad (ha.trans hd).le le⟩
  let m := s * ((y d - y c) / (x d - x c) - (y b - y a) / (x b - x a))
  have he (u) : g u = (u - t) * m := by
    unfold g m
    unfold height at h ⊢
    linear_combination -s * h
  rw [he] at ep eq
  have mz := le_antisymm (nonpos_of_mul_nonneg_right ep (sub_neg.mpr hp))
    (nonneg_of_mul_nonneg_right eq (sub_pos.mpr hq))
  funext u
  have z := he u
  rw [mz, mul_zero] at z
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hs)).symm

variable {G : SimpleGraph V}

/-- The horizontal orders agree on all vertices. -/
private def sameOrder (D : Drawing G) (x : V → ℝ) :=
  ∀ a b, D.x a < D.x b → x a < x b

private lemma sameOrder.iff {D : Drawing G} (hx : sameOrder D x) (a b : V) :
    x a < x b ↔ D.x a < D.x b := by
  refine ⟨fun h => ?_, hx a b⟩
  rcases lt_trichotomy (D.x a) (D.x b) with e | e | e
  · exact e
  · exact (h.ne (congrArg x (D.xinj e))).elim
  · exact (not_lt_of_ge (hx b a e).le h).elim

private lemma sameOrder.inj {D : Drawing G} (hx : sameOrder D x) : Function.Injective x := by
  intro i j e
  apply D.xinj
  exact le_antisymm (le_of_not_gt fun h => (hx j i h).ne e.symm)
    (le_of_not_gt fun h => (hx i j h).ne e)

/-- Preserve every nonzero side test of the original drawing over the given vertices. -/
private def row (D : Drawing G) (S : Finset V) (p : V × V × V) : Prop :=
  p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S ∧ G.Adj p.1 p.2.1 ∧
  D.x p.1 < D.x p.2.2 ∧ D.x p.2.2 < D.x p.2.1 ∧ area D.x D.y p.1 p.2.1 p.2.2 ≠ 0

private def score (D : Drawing G) (x y : V → ℝ) (p : V × V × V) :=
  area D.x D.y p.1 p.2.1 p.2.2 * area x y p.1 p.2.1 p.2.2

private def fits (D : Drawing G) (S : Finset V) (x y : V → ℝ) :=
  ∀ p, row D S p → 0 < score D x y p

private lemma weak_unique {D : Drawing G} {S : Finset V} (hx : sameOrder D x)
    (h : ∀ p, row D S p → 0 ≤ score D x y p) (ha : hit S G.Adj x y a b v)
    (hc : hit S G.Adj x y c d v) : lineSet S x y a b = lineSet S x y c d := by
  have wk {a b v} {s : ℝ} (ma : a ∈ S) (mb : b ∈ S) (mv : v ∈ S) (e : G.Adj a b)
      (ho : side D.x D.y s a b v) : weakSide x y s a b v := by
    intro l r
    have h₁ := (hx.iff _ _).mp l
    have h₂ := (hx.iff _ _).mp r
    have hp := ho h₁ h₂
    have hr : row D S (a, b, v) := ⟨ma, mb, mv, e, h₁, h₂, right_ne_zero_of_mul hp.ne'⟩
    have hz : 0 ≤ area D.x D.y a b v * area x y a b v := h _ hr
    rcases mul_pos_iff.mp hp with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact mul_nonneg hs.le (nonneg_of_mul_nonneg_right hz he)
    · exact mul_nonneg_of_nonpos_of_nonpos hs.le (nonpos_of_mul_nonneg_right hz he)
  obtain ⟨ma, mb, e, mv, h₁, h₂⟩ := ha
  obtain ⟨mc, md, f, mv', h₃, h₄⟩ := hc
  have hab := h₁.trans h₂
  have hcd := h₃.trans h₄
  obtain ⟨s, hs, o⟩ := original_order D e f ((hx.iff _ _).mp hab) ((hx.iff _ _).mp hcd)
  have onLine {a b} (h : x a < x b) (m : v ∈ lineSet S x y a b) :
      height x y a b (x v) = y v := by
    have he := (mem_filter.mp m).2
    rw [area_height y h] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_pos.mpr h).ne')).symm
  have hh := touch hx.inj (s := s) (by rcases hs with rfl | rfl <;> norm_num) h₁ h₂ h₃ h₄
    ((onLine hab mv).trans (onLine hcd mv').symm) (wk ma mb mc e o.1) (wk ma mb md e o.2.1)
    (wk mc md ma f o.2.2.1) (wk mc md mb f o.2.2.2)
  ext u
  rw [lineSet, lineSet, mem_filter, mem_filter, area_height y hab, area_height y hcd, hh]
  simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hcd).ne']

section Deformation

variable [Finite V] {D : Drawing G} {S : Finset V}

/-- Use the endpoints of one constraint to remove translations and shears, then rescale. -/
private def normalized (D : Drawing G) (S : Finset V) (a b : V) (x y : V → ℝ) :=
  y a = 0 ∧ y b = 0 ∧ (∃ i ∈ S, |y i| = 1) ∧ ∀ p, row D S p → 0 ≤ score D x y p

private def box (V : Type) := Set.Icc (fun _ : V => (-1 : ℝ)) (fun _ => (1 : ℝ))

omit [Finite V] in
private lemma normalize (hr : row D S (a, b, v)) (hx : sameOrder D x) (hy : fits D S x y) :
    ∃ w : box V, normalized D S a b x w := by
  classical
  let z := area x y a b
  obtain ⟨i, hi, hm⟩ := S.exists_max_image (fun u => |z u|) ⟨v, hr.2.2.1⟩
  have hp : 0 < |z i| := (abs_pos.mpr (right_ne_zero_of_mul (hy _ hr).ne')).trans_le
    (hm v hr.2.2.1)
  have hab := hx a b (hr.2.2.2.2.1.trans hr.2.2.2.2.2.1)
  let w (u : V) := if u ∈ S then z u / |z i| else 0
  have bound (u : V) : |w u| ≤ 1 := by
    dsimp only [w]
    split
    · rename_i m
      rw [abs_div, abs_abs]
      exact (div_le_one hp).mpr (hm u m)
    · simp
  refine ⟨⟨w, fun u => (abs_le.mp (bound u)).1, fun u => (abs_le.mp (bound u)).2⟩,
    by simp [w, z, area], by simp [w, z, area], ⟨i, hi, ?_⟩, ?_⟩
  · change |w i| = 1
    simp [w, hi, abs_div, hp.ne']
  · rintro ⟨l, r, j⟩ h
    obtain ⟨hl, hr, hj, _⟩ := h
    have eq : area x w l r j = area x z l r j / |z i| := by
      simp only [area, w, hl, hr, hj, ↓reduceIte]
      ring
    change 0 ≤ area D.x D.y l r j * area x w l r j
    rw [eq, area_area, ← mul_div_assoc, mul_left_comm]
    exact (div_pos (mul_pos (sub_pos.mpr hab) (hy (l, r, j) (by exact ⟨hl, hr, hj, ‹_›⟩))) hp).le

private lemma closed_normalized (D : Drawing G) (S : Finset V) (a b : V) :
    IsClosed {x | ∃ w : box V, normalized D S a b x w} := by
  have : CompactSpace (box V) := isCompact_iff_compactSpace.mp isCompact_Icc
  have ct (i : V) : Continuous fun p : (V → ℝ) × box V => p.2.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  let K := {p : (V → ℝ) × box V | normalized D S a b p.1 p.2}
  have hK : IsClosed K := by
    unfold K normalized
    simp only [Set.ofPred_and, Set.ofPred_exists, Set.ofPred_forall]
    refine (isClosed_eq (ct a) continuous_const).inter
      ((isClosed_eq (ct b) continuous_const).inter (IsClosed.inter ?_ ?_))
    · apply isClosed_iUnion_of_finite
      intro i
      refine IsClosed.inter ?_ (isClosed_eq (ct i).abs continuous_const)
      by_cases hi : i ∈ S <;> simp [hi]
    · apply isClosed_iInter
      intro p
      apply isClosed_iInter
      intro _
      exact isClosed_le continuous_const (by unfold score area; fun_prop)
  convert isClosedMap_fst_of_compactSpace _ hK using 1
  ext x
  simp [K]

/-- Only constraints which are tight in the weak limit need a correction. On each line they
involve fewer vertices, since the normalized drawing is not collinear. -/
private lemma improve (hx : sameOrder D x) (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b)
    (hn : normalized D S a b x y)
    (ih : ∀ T ⊂ S, ∃ z, fits D T x z) : ∃ w, fits D S x w := by
  classical
  obtain ⟨hya, hyb, ⟨i, hi, hyi⟩, hw⟩ := hn
  have proper {l r} (hlr : x l < x r) : lineSet S x y l r ⊂ S := by
    refine ⟨filter_subset _ _, fun sub => ?_⟩
    have onLine (u) (hu : u ∈ S) : area x y l r u = 0 := (mem_filter.mp (sub hu)).2
    have h := area_area x y l r a b i
    unfold area at h
    have hi' := onLine i hi
    have ha' := onLine a ha
    have hb' := onLine b hb
    unfold area at hi' ha' hb'
    rw [hi', ha', hb', hya, hyb] at h
    have e : (x r - x l) * ((x b - x a) * y i) = 0 := by simpa using h.symm
    have := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_pos.mpr hlr).ne')).resolve_left
      (sub_pos.mpr hab).ne'
    simp [this] at hyi
  have pick (T : Finset V) : ∃ z, T ⊂ S → fits D T x z := by
    by_cases h : T ⊂ S
    · exact ⟨_, fun _ => (ih T h).choose_spec⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose z hz using pick
  obtain ⟨w, patching⟩ := patch S G.Adj x y hx.inj (fun _ _ _ _ _ => weak_unique hx hw) z
  have pos (p) (hp : row D S p) (he : score D x y p = 0) : 0 < score D x w p := by
    rcases p with ⟨l, r, j⟩
    obtain ⟨ml, mr, mj, e, hl, hr, hne⟩ := hp
    have h₁ := hx l j hl
    have h₂ := hx j r hr
    have on : j ∈ lineSet S x y l r := mem_filter.mpr ⟨mj, (mul_eq_zero.mp he).resolve_left hne⟩
    have ends' := ends S x y ml mr
    change 0 < area D.x D.y l r j * area x w l r j
    rw [patching l r j ⟨ml, mr, e, on, h₁, h₂⟩]
    exact hz _ (proper (h₁.trans h₂)) (l, r, j) ⟨ends'.1, ends'.2, on, e, hl, hr, hne⟩
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, fits D S x (y + t • w) := by
    unfold fits
    refine eventually_all.mpr fun p => eventually_all.mpr fun hp => ?_
    rcases (hw p hp).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have eq : score D x (y + t • w) p = score D x y p + t * score D x w p := by
        simp only [score, area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [eq, ← h, zero_add]
      exact mul_pos ht (pos p hp h.symm)
    · have ct : Continuous (fun t : ℝ => score D x (y + t • w) p) := by
        unfold score area; fun_prop
      exact (ct.continuousWithinAt (x := 0)).eventually (lt_mem_nhds (by simpa using h))
  obtain ⟨t, ht⟩ := ev.exists
  exact ⟨_, ht⟩

/-- The set of attainable horizontal coordinates is open by strictness. It is also relatively
closed in the cone of coordinates in the same order, by compactness and the correction lemma. -/
private lemma straighten (D : Drawing G) (S : Finset V) :
    ∀ x, sameOrder D x → ∃ y, fits D S x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x hx
    by_cases h : ∃ p, row D S p
    case neg => exact ⟨0, fun p hp => (h ⟨p, hp⟩).elim⟩
    obtain ⟨⟨a, b, v⟩, hr⟩ := h
    let U := {x | ∃ y, fits D S x y}
    let K := {x | ∃ w : box V, normalized D S a b x w}
    let C := {x | sameOrder D x}
    have op : IsOpen U := by
      simp only [U, fits, Set.ofPred_exists, Set.ofPred_forall]
      refine isOpen_iUnion fun y => isOpen_iInter_of_finite fun p =>
        isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const ?_
      unfold score area; fun_prop
    have closed : IsClosed K := closed_normalized D S a b
    have conn : IsPreconnected C := by
      apply Convex.isPreconnected
      intro u hu w hw t s ht hs he l r h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e := mul_le_mul_of_nonneg_left (hu l r h).le ht
      by_cases ht' : 0 < t
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu l r h) ht')
          (mul_le_mul_of_nonneg_left (hw l r h).le hs)
      exact add_lt_add_of_le_of_lt e (mul_lt_mul_of_pos_left (hw l r h) (by linarith))
    have sub : C ∩ U ⊆ K := by
      rintro u ⟨hu, y, hy⟩
      exact normalize hr hu hy
    have rev : C ∩ K ⊆ U := by
      rintro u ⟨hu, y, hy⟩
      exact improve hu hr.1 hr.2.1 (hu a b (hr.2.2.2.2.1.trans hr.2.2.2.2.2.1)) hy
        fun T hT => ih T hT u hu
    have start : D.x ∈ U := by
      exact ⟨D.y, fun p hp => mul_self_pos.mpr hp.2.2.2.2.2.2⟩
    by_contra hbad
    obtain ⟨u, hu, huU, huK⟩ := conn U Kᶜ op closed.isOpen_compl
      (fun u hu => or_iff_not_imp_left.mpr fun hn hK => hn (rev ⟨hu, hK⟩))
      ⟨D.x, fun _ _ h => h, start⟩ ⟨x, hx, fun hK => hbad (rev ⟨hx, hK⟩)⟩
    exact huK (sub ⟨hu, huU⟩)

end Deformation

variable [Fintype V]

private lemma natural_heights (D : Drawing G) (x : V → ℝ) (h : ∃ y, fits D univ x y) :
    ∃ z : V → ℕ, fits D univ x (fun i => z i) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨m, hm⟩ := (Set.finite_range y).bddBelow
  let Y (i : V) := y i - m
  let f (t : ℝ) (i : V) : ℕ := ⌊Y i * t⌋₊
  have lim : Tendsto (fun t i => (f t i : ℝ) / t) atTop (𝓝 Y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nat_floor_mul_div_atTop
      (sub_nonneg.mpr (hm (Set.mem_range_self i)))
  have ev : ∀ᶠ t in atTop, fits D univ x (fun i => (f t i : ℝ) / t) := by
    unfold fits
    refine eventually_all.mpr fun p => eventually_all.mpr fun hp => ?_
    have ct : Continuous (fun z => score D x z p) := by unfold score area; fun_prop
    have he : score D x Y p = score D x y p := by unfold score Y area; ring
    exact (ct.continuousAt.tendsto.comp lim).eventually (lt_mem_nhds (he.symm ▸ hy p hp))
  obtain ⟨t, ht, hf⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨f t, fun p hp => ?_⟩
  have eq : score D x (fun i => (f t i : ℝ)) p =
      score D x (fun i => (f t i : ℝ) / t) p * t := by
    unfold score area
    field_simp
  rw [eq]
  exact mul_pos (hf p hp) ht

private def bits (n : ℕ) := (2 * ((n + n * (n * n) + 1) * (3 * n + 1)) + 1) * (n * (n * n))

/-- Add one slack variable per positive triple, then shrink the integral solution. -/
private lemma small_heights (X z : V → ℕ) (hX : ∀ v, X v ≤ Fintype.card V) :
    ∃ w : V → ℕ, (∀ i, (w i).size ≤ bits (Fintype.card V)) ∧ ∀ a b v,
      0 < area (fun i => X i) (fun i => z i) a b v →
      0 < area (fun i => X i) (fun i => w i) a b v := by
  classical
  let n := Fintype.card V
  let x (i : V) : ℝ := X i
  let I := {p : V × V × V // 0 < area x (fun i => z i) p.1 p.2.1 p.2.2}
  let B (u v : V) : ℤ := (X u : ℤ) - X v
  let A (i : I) : V ⊕ I → ℤ := Sum.elim (fun j =>
    (if j = i.1.1 then B i.1.2.2 i.1.2.1 else 0) +
    (if j = i.1.2.1 then B i.1.1 i.1.2.2 else 0) +
    (if j = i.1.2.2 then B i.1.2.1 i.1.1 else 0)) (fun j => if j = i then -1 else 0)
  have mag (i : I) (j : V ⊕ I) : |A i j| ≤ ((3 * n + 1 : ℕ) : ℤ) := by
    have bound (u v : V) (p : Prop) [Decidable p] : |if p then B u v else 0| ≤ (n : ℤ) := by
      have hu : X u ≤ n := hX _
      have hv : X v ≤ n := hX _
      unfold B; rw [abs_le]; split <;> omega
    cases j with
    | inl j =>
      simp only [A, Sum.elim_inl]
      exact (abs_add_le ..).trans (by
        push_cast
        linarith only [bound i.1.2.2 i.1.2.1 (j = i.1.1), bound i.1.1 i.1.2.2 (j = i.1.2.1),
          bound i.1.2.1 i.1.1 (j = i.1.2.2), abs_add_le
            (if j = i.1.1 then B i.1.2.2 i.1.2.1 else 0)
            (if j = i.1.2.1 then B i.1.1 i.1.2.2 else 0)])
    | inr j => simp only [A, Sum.elim_inr]; split <;> rw [abs_le] <;> omega
  let value (i : I) (w : V → ℕ) := B i.1.2.2 i.1.2.1 * w i.1.1 +
    B i.1.1 i.1.2.2 * w i.1.2.1 + B i.1.2.1 i.1.1 * w i.1.2.2
  have realVal (i : I) (w) : (value i w : ℝ) =
      area x (fun j => w j) i.1.1 i.1.2.1 i.1.2.2 := by
    unfold value area B x; push_cast; ring
  have sum (i : I) (u : V ⊕ I → ℕ) : (∑ j, A i j * (u j : ℤ)) =
      value i (fun j => u (.inl j)) - u (.inr i) := by
    rw [Fintype.sum_sum_type]
    simp [A, value, add_mul, ite_mul, sum_add_distrib, sub_eq_add_neg]
  let init : V ⊕ I → ℕ := Sum.elim z fun i => (value i z - 1).toNat
  have eq (i : I) : (∑ j, A i j * (init j : ℤ)) = 1 := by
    have pos : 0 < value i z := by exact_mod_cast ((realVal i z).symm ▸ i.2 : (0 : ℝ) < value i z)
    rw [sum]
    change value i z - (↑(value i z - 1).toNat : ℤ) = 1
    omega
  obtain ⟨u, hu, small⟩ := Cslib.Complexity.IntegralWitness.small_equalities A (fun _ => 1)
    (3 * n + 1) mag (by intro; rw [abs_le]; omega) ⟨init, eq⟩
  refine ⟨fun j => u (.inl j), fun j => Nat.size_le.mpr ((small (.inl j)).trans_le ?_), ?_⟩
  · have hi : Fintype.card I ≤ n * (n * n) := by
      simpa [n, Fintype.card_prod] using Fintype.card_subtype_le
        (fun p : V × V × V => 0 < area x (fun i => z i) p.1 p.2.1 p.2.2)
    rw [Fintype.card_sum, bits, pow_mul]
    apply le_trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    apply le_trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hi)
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right (by decide)
    change 2 * ((n + Fintype.card I + 1) * (3 * n + 1)) + 1 ≤ _
    gcongr
  · intro a b v hp
    let i : I := ⟨(a, b, v), hp⟩
    have h := hu i
    rw [sum] at h
    rw [← realVal i (fun j => u (.inl j))]
    exact_mod_cast (show 0 < value i (fun j => u (.inl j)) by omega)

omit [Fintype V] in
private lemma area_swap (x y : V → ℝ) (a b v : V) : area x y b a v = -area x y a b v := by
  unfold area; ring

private lemma grid (D : Drawing G) : ∃ X Y : V → ℕ, Function.Injective X ∧
    (∀ i, X i ≤ Fintype.card V) ∧ (∀ i, (Y i).size ≤ bits (Fintype.card V)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → X a < X b → X c < X d →
      ∃ s, (s = (1 : ℝ) ∨ s = -1) ∧ ordered (fun i => X i) (fun i => Y i) s a b c d := by
  classical
  let X (v) := (univ.filter fun i => D.x i < D.x v).card
  let x (i) : ℝ := X i
  have hx : sameOrder D x := by
    intro a b h
    change (X a : ℝ) < X b
    suffices X a < X b by exact_mod_cast this
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.trans h⟩,
      fun sub => ?_⟩
    exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ a, h⟩))).2
  have bound (v) : X v ≤ Fintype.card V := card_le_univ _
  obtain ⟨z, hz⟩ := natural_heights D x (straighten D univ x hx)
  obtain ⟨Y, hY, pos⟩ := small_heights X z bound
  have keep {a b v} {s : ℝ} (e : G.Adj a b) (ho : side D.x D.y s a b v) :
      side x (fun i => Y i) s a b v := by
    intro l r
    have h₁ := (hx.iff _ _).mp l
    have h₂ := (hx.iff _ _).mp r
    have hp := ho h₁ h₂
    have q : row D univ (a, b, v) := ⟨mem_univ _, mem_univ _, mem_univ _, e, h₁, h₂,
      right_ne_zero_of_mul hp.ne'⟩
    have mul : 0 < area D.x D.y a b v * area x (fun i => z i) a b v := hz _ q
    rcases mul_pos_iff.mp hp with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact mul_pos hs (pos a b v (pos_of_mul_pos_right mul he.le))
    · rw [← neg_mul_neg, ← area_swap]
      exact mul_pos (neg_pos.mpr hs) (pos b a v (by
        rw [area_swap, neg_pos]; exact neg_of_mul_pos_right mul he.le))
  refine ⟨X, Y, fun _ _ h => hx.inj (congrArg Nat.cast h), bound, hY, ?_⟩
  intro a b c d e f hab hcd
  obtain ⟨s, hs, o⟩ := original_order D e f ((hx.iff a b).mp (by unfold x; exact_mod_cast hab))
    ((hx.iff c d).mp (by unfold x; exact_mod_cast hcd))
  exact ⟨s, hs, keep e o.1, keep e o.2.1, keep f o.2.2.1, keep f o.2.2.2⟩

end

section Soundness

variable {V : Type} {x y : V → ℝ} {a b c d v : V} {s t : ℝ}

private lemma side.ne (hab : x a < x b) (h : side x y s a b v) (l : x a < x v)
    (r : x v < x b) : y v ≠ height x y a b (x v) := by
  intro he
  have h' := h l r
  rw [area_height y hab, he, sub_self, mul_zero, mul_zero] at h'
  exact lt_irrefl _ h'

private lemma endpoint (hinj : Function.Injective x) (hs : s ≠ 0)
    (hab : x a < x b) (hcd : x c < x d) (hne : ({a, b} : Set V) ≠ {c, d})
    (o : ordered x y s a b c d) (ha : x a ≤ t) (hb : t ≤ x b) (hc : x c ≤ t) (hd : t ≤ x d)
    (he : height x y a b t = height x y c d t) : t = x a ∨ t = x b := by
  by_contra! h
  have l := ha.lt_of_ne h.1.symm
  have r := hb.lt_of_ne h.2
  rcases hc.eq_or_lt with rfl | u
  · exact o.1.ne hab l r ((height_end y hcd (.inl rfl)).symm.trans he.symm)
  rcases hd.eq_or_lt with rfl | w
  · exact o.2.1.ne hab l r ((height_end y hcd (.inr rfl)).symm.trans he.symm)
  have eq := touch hinj hs l r u w he (fun i j => (o.1 i j).le) (fun i j => (o.2.1 i j).le)
    (fun i j => (o.2.2.1 i j).le) (fun i j => (o.2.2.2 i j).le)
  have e : a = c := by
    rcases lt_trichotomy (x a) (x c) with h | h | h
    · exact (o.1.ne hab h (u.trans r) (by rw [eq, height_end y hcd (.inl rfl)])).elim
    · exact hinj h
    · exact (o.2.2.1.ne hcd h (l.trans w) (by rw [← eq, height_end y hab (.inl rfl)])).elim
  have f : b = d := by
    rcases lt_trichotomy (x b) (x d) with h | h | h
    · exact (o.2.2.2.ne hcd (u.trans r) h (by rw [← eq, height_end y hab (.inr rfl)])).elim
    · exact hinj h
    · exact (o.2.1.ne hab (l.trans w) h (by rw [eq, height_end y hcd (.inr rfl)])).elim
  exact hne (by rw [e, f])

private lemma planar {G : SimpleGraph V} (hinj : Function.Injective x)
    (ho : ∀ a b c d, G.Adj a b → G.Adj c d → x a < x b → x c < x d →
      ∃ s, s ≠ 0 ∧ ordered x y s a b c d) : G.IsPlanar := by
  let p i := (x i, y i)
  have inj : Function.Injective p := fun _ _ e => hinj (congrArg Prod.fst e)
  refine Or.inr ⟨p, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro a b c d e f hne q hq
  have forward {a b} (h : G.Adj a b) (m : q ∈ SimpleGraph.Segment (p a) (p b)) :
      ∃ i j, ({a, b} : Set V) = {i, j} ∧ ({p a, p b} : Set (ℝ × ℝ)) = {p i, p j} ∧
        G.Adj i j ∧ x i < x j ∧ x i ≤ q.1 ∧ q.1 ≤ x j ∧ height x y i j q.1 = q.2 := by
    obtain ⟨t, ht, ht', hx, hy⟩ := m
    change q.1 = x a + t * (x b - x a) at hx
    change q.2 = y a + t * (y b - y a) at hy
    rcases lt_or_gt_of_ne (hinj.ne h.ne) with l | l
    · refine ⟨a, b, rfl, rfl, h, l, by nlinarith, by nlinarith, ?_⟩
      rw [height, hx, hy, add_sub_cancel_left, mul_assoc,
        mul_div_cancel₀ _ (sub_pos.mpr l).ne']
    · refine ⟨b, a, Set.pair_comm .., Set.pair_comm .., h.symm, l, by nlinarith,
        by nlinarith, ?_⟩
      have nz := (sub_pos.mpr l).ne'
      rw [height, hx, hy]
      field_simp
      ring
  obtain ⟨i, j, h₁, k₁, ei, hij, hi, hj, eq₁⟩ := forward e hq.1
  obtain ⟨k, l, h₂, k₂, ek, hkl, hk, hl, eq₂⟩ := forward f hq.2
  rw [h₁, h₂] at hne
  rw [k₁, k₂]
  have mem {i j} (hij : x i < x j) (eq : height x y i j q.1 = q.2)
      (h : q.1 = x i ∨ q.1 = x j) : q ∈ ({p i, p j} : Set (ℝ × ℝ)) := by
    rcases h with h | h
    · rw [h, height_end y hij (.inl rfl)] at eq
      exact Or.inl (Prod.ext h eq.symm)
    · rw [h, height_end y hij (.inr rfl)] at eq
      exact Or.inr (Prod.ext h eq.symm)
  obtain ⟨s, hs, o⟩ := ho _ _ _ _ ei ek hij hkl
  obtain ⟨u, hu, r⟩ := ho _ _ _ _ ek ei hkl hij
  exact ⟨mem hij eq₁ (endpoint hinj hs hij hkl hne o hi hj hk hl (eq₁.trans eq₂.symm)),
    mem hkl eq₂ (endpoint hinj hu hkl hij hne.symm r hk hl hi hj (eq₂.trans eq₁.symm))⟩

end Soundness

/-! ### Checking a list of vertex labels and coordinates -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumSpanningTreeDeletingKEdges (Reads Tests Bits pack_ok)
open GeodeticSet.Tests (imp)
open GeodeticSet.Tests renaming or → alt
open MinMaxMulticenter (MinMaxMulticenterInstance Graph MinMaxMulticenterFeasible)

private abbrev Inst := MinMaxMulticenterInstance
private abbrev Point := ℕ × ℕ × ℕ
private abbrev Cert := List Point

private def adjacent (i : Inst) (a b : ℕ) : Prop :=
  a ≠ b ∧ ∃ e ∈ i.2.1, (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)

private lemma adj_iff (i : Inst) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ adjacent i a b := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, adjacent,
    List.mem_map, Prod.mk.injEq, ne_eq, Fin.val_inj, ← exists_or, ← and_or_left]

private def turn (a b v : Point) : ℕ := a.2.1 * b.2.2 + b.2.1 * v.2.2 + v.2.1 * a.2.2

private def above (a b v : Point) : Prop :=
  a.2.1 < v.2.1 → v.2.1 < b.2.1 → turn b a v < turn a b v

private def below (a b v : Point) : Prop :=
  a.2.1 < v.2.1 → v.2.1 < b.2.1 → turn a b v < turn b a v

private def lower (a b c d : Point) : Prop := above a b c ∧ above a b d ∧ below c d a ∧ below c d b

private def crossTest (i : Inst) (a b c d : Point) : Prop :=
  adjacent i a.1 b.1 → adjacent i c.1 d.1 → a.2.1 < b.2.1 → c.2.1 < d.2.1 →
    lower a b c d ∨ lower c d a b

private def degreeTest (i : Inst) (v a b c d : Point) : Prop :=
  adjacent i v.1 a.1 → adjacent i v.1 b.1 → adjacent i v.1 c.1 → adjacent i v.1 d.1 →
    ¬(a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1 ∧ c.1 ≠ d.1)

private def check (i : Inst) (L : Cert) : Prop :=
  (∀ w ∈ i.2.2.1, w = 1) ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
  (∃ a ∈ L, a.1 = 0) ∧ (∀ a ∈ L, a.1 + 1 = i.1 ∨ ∃ b ∈ L, a.1 + 1 = b.1) ∧
  (∀ a ∈ L, ∀ b ∈ L, a.2.1 = b.2.1 → a.1 = b.1) ∧
  (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, crossTest i a b c d) ∧
  ∀ v ∈ L, ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, degreeTest i v a b c d

private lemma lower_iff {V : Type} (p : V → Point) (a b c d : V) :
    lower (p a) (p b) (p c) (p d) ↔
      ordered (fun u => (p u).2.1) (fun u => (p u).2.2) 1 a b c d := by
  have e (a b v : V) : area (fun u => (p u).2.1) (fun u => (p u).2.2) a b v =
      (turn (p a) (p b) (p v) : ℝ) - turn (p b) (p a) (p v) := by
    unfold area turn; push_cast; ring
  simp only [lower, above, below, ordered, side, e, one_mul, neg_one_mul, neg_sub,
    sub_pos, Nat.cast_lt]

private lemma swap_order {V : Type} {x y : V → ℝ} {a b c d : V} {s : ℝ}
    (o : ordered x y s a b c d) : ordered x y (-s) c d a b := by
  rw [ordered, neg_neg]
  exact ⟨o.2.2.1, o.2.2.2, o.1, o.2.1⟩

private lemma sound {i : Inst} {L : Cert} (hi : MinMaxMulticenter.WellFormed i)
    (h : check i L) : WellFormed i := by
  obtain ⟨hw, he, h₀, next, inj, cross, deg⟩ := h
  have all (n : ℕ) (hn : n < i.1) : ∃ a ∈ L, a.1 = n := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      obtain ⟨a, ha, eq⟩ := ih (by omega)
      obtain ⟨b, hb, e⟩ := (next a ha).resolve_left (by omega)
      exact ⟨b, hb, by omega⟩
  choose p hp label using fun u : Fin i.1 => all u u.isLt
  refine ⟨hi, hw, he, ?_, ?_⟩
  · apply planar (x := fun u => (p u).2.1) (y := fun u => (p u).2.2)
    · intro a b h
      apply Fin.ext
      rw [← label a, ← label b]
      exact inj _ (hp a) _ (hp b) (Nat.cast_injective (R := ℝ) h)
    intro a b c d e f l r
    rw [adj_iff, ← label a, ← label b] at e
    rw [adj_iff, ← label c, ← label d] at f
    rcases cross _ (hp a) _ (hp b) _ (hp c) _ (hp d) e f (by exact_mod_cast l)
      (by exact_mod_cast r) with o | o
    · exact ⟨1, one_ne_zero, (lower_iff p a b c d).mp o⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, swap_order ((lower_iff p c d a b).mp o)⟩
  · intro v
    by_contra! h
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hn⟩ := (Set.three_lt_ncard_iff (Set.toFinite _)).mp h
    have adj (u) (hu : u ∈ (Graph i).neighborSet v) : adjacent i (p v).1 (p u).1 := by
      rw [label, label, ← adj_iff]; exact hu
    apply deg _ (hp v) _ (hp a) _ (hp b) _ (hp c) _ (hp d) (adj _ ha) (adj _ hb)
      (adj _ hc) (adj _ hd)
    simpa only [label, ne_eq, Fin.val_inj] using hn

private lemma complete {i : Inst} (h : WellFormed i) :
    ∃ L, check i L ∧ (bitEncode L).length ≤ i.1 * (2 * (4 * i.1 + bits i.1 + 2) + 1) := by
  obtain ⟨hi, hw, he, hg, deg⟩ := h
  have hn : 0 < i.1 := hi.2.2.1.trans_le hi.2.2.2.1
  have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  obtain ⟨D⟩ := drawing_of_planar hg
  obtain ⟨X, Y, hinj, hX, hY, order⟩ := grid D
  simp only [Fintype.card_fin] at hX hY
  let p (a : Fin i.1) : Point := (a, X a, Y a)
  have mem (v) : p v ∈ List.ofFn p := List.mem_ofFn.mpr ⟨v, rfl⟩
  refine ⟨List.ofFn p, ⟨hw, he, ⟨_, mem ⟨0, hn⟩, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
    rcases Nat.eq_or_lt_of_le u.isLt with eq | lt
    · exact .inl eq
    · exact .inr ⟨_, mem ⟨u + 1, lt⟩, rfl⟩
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun a b h => congrArg Fin.val (hinj h)
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro a b c d e f l r
    obtain ⟨s, hs, o⟩ := order a b c d ((adj_iff i a b).mpr e) ((adj_iff i c d).mpr f) l r
    rcases hs with rfl | rfl
    · exact Or.inl ((lower_iff p a b c d).mpr o)
    · exact Or.inr ((lower_iff p c d a b).mpr (by simpa using swap_order o))
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro v a b c d ha hb hc hd neq
    apply (deg v).not_gt
    exact (Set.three_lt_ncard_iff (Set.toFinite _)).mpr ⟨a, b, c, d,
      (adj_iff i v a).mpr ha, (adj_iff i v b).mpr hb,
      (adj_iff i v c).mpr hc, (adj_iff i v d).mpr hd, by simpa [p, Fin.val_inj] using neq⟩
  · apply le_trans (MaximumWeightConnectedSubgraph.length_encode_list_le
      (4 * i.1 + bits i.1 + 2) _ ?_)
    · rw [List.length_ofFn]
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    simp only [p, PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    have hu := Nat.size_le.mpr (v.isLt.trans Nat.lt_two_pow_self)
    have hx := Nat.size_le.mpr ((hX v).trans_lt Nat.lt_two_pow_self)
    have hy := hY v
    omega

/-! ### Polynomial time on the raw input and certificate -/

section

variable {A : Type} [BitstringEncoding A]

-- Adapt the private arithmetic lemmas in MinMaxMulticenterMemNP to the side tests.
private lemma calcNat (op : ℕ → ℕ → ℕ)
    (poly : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => encodeNat (op (decodeNat (a s)) (decodeNat (b s))))
    {u v : A → ℕ} (hu : Reads u) (hv : Reads v) : Reads fun a => op (u a) (v a) := by
  obtain ⟨_, ha, h⟩ := hu
  obtain ⟨_, hb, k⟩ := hv
  refine ⟨_, poly ha hb, fun hx => ?_⟩
  dsimp only
  rw [← Option.some.inj (h hx), ← Option.some.inj (k hx)]
  exact bitDecode_bitEncode _

private lemma plus {u v : A → ℕ} (hu : Reads u) (hv : Reads v) : Reads fun a => u a + v a :=
  calcNat _ polyEncodeAdd hu hv

private lemma times {u v : A → ℕ} (hu : Reads u) (hv : Reads v) : Reads fun a => u a * v a :=
  calcNat _ polyEncodeMul hu hv

variable {a b c d v : A → Point} {i : A → Inst}

private lemma testAdj (hi : Reads i) (ha : Reads a) (hb : Reads b) :
    Tests fun x => adjacent (i x) (a x).1 (b x).1 := by
  refine (ha.fst.eq hb.fst).neg.and ?_
  apply hi.snd.fst.existsMem (r := fun x e => (e.1 = (a x).1 ∧ e.2.1 = (b x).1) ∨
    (e.1 = (b x).1 ∧ e.2.1 = (a x).1))
  have e := (Reads.input (α := A × Point)).snd
  exact alt ((e.fst.eq ha.fst.pre).and (e.snd.fst.eq hb.fst.pre))
    ((e.fst.eq hb.fst.pre).and (e.snd.fst.eq ha.fst.pre))

private lemma readTurn (ha : Reads a) (hb : Reads b) (hv : Reads v) :
    Reads fun x => turn (a x) (b x) (v x) :=
  plus (plus (times ha.snd.fst hb.snd.snd) (times hb.snd.fst hv.snd.snd))
    (times hv.snd.fst ha.snd.snd)

private lemma testAbove (ha : Reads a) (hb : Reads b) (hv : Reads v) :
    Tests fun x => above (a x) (b x) (v x) :=
  imp (ha.snd.fst.lt hv.snd.fst) (imp (hv.snd.fst.lt hb.snd.fst)
    ((readTurn hb ha hv).lt (readTurn ha hb hv)))

private lemma testBelow (ha : Reads a) (hb : Reads b) (hv : Reads v) :
    Tests fun x => below (a x) (b x) (v x) :=
  imp (ha.snd.fst.lt hv.snd.fst) (imp (hv.snd.fst.lt hb.snd.fst)
    ((readTurn ha hb hv).lt (readTurn hb ha hv)))

private lemma testLower (ha : Reads a) (hb : Reads b) (hc : Reads c) (hd : Reads d) :
    Tests fun x => lower (a x) (b x) (c x) (d x) :=
  (testAbove ha hb hc).and ((testAbove ha hb hd).and
    ((testBelow hc hd ha).and (testBelow hc hd hb)))

private lemma testCross (hi : Reads i) (ha : Reads a) (hb : Reads b) (hc : Reads c) (hd : Reads d) :
    Tests fun x => crossTest (i x) (a x) (b x) (c x) (d x) :=
  imp (testAdj hi ha hb) (imp (testAdj hi hc hd) (imp (ha.snd.fst.lt hb.snd.fst)
    (imp (hc.snd.fst.lt hd.snd.fst) (alt (testLower ha hb hc hd) (testLower hc hd ha hb)))))

private lemma testDegree (hi : Reads i) (hv : Reads v) (ha : Reads a) (hb : Reads b)
    (hc : Reads c) (hd : Reads d) : Tests fun x => degreeTest (i x) (v x) (a x) (b x) (c x) (d x) :=
  imp (testAdj hi hv ha) (imp (testAdj hi hv hb) (imp (testAdj hi hv hc) (imp (testAdj hi hv hd)
    ((ha.fst.eq hb.fst).neg.and ((ha.fst.eq hc.fst).neg.and ((ha.fst.eq hd.fst).neg.and
    ((hb.fst.eq hc.fst).neg.and ((hb.fst.eq hd.fst).neg.and (hc.fst.eq hd.fst).neg))))).neg)))

private lemma four {L : A → Cert} (hL : Reads L) (p : A → Point → Point → Point → Point → Prop)
    (h : Tests fun x : (((A × Point) × Point) × Point) × Point =>
      p x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) :
    Tests fun x => ∀ a ∈ L x, ∀ b ∈ L x, ∀ c ∈ L x, ∀ d ∈ L x, p x a b c d := by
  apply hL.all (r := fun x a => ∀ b ∈ L x, ∀ c ∈ L x, ∀ d ∈ L x, p x a b c d)
  apply hL.pre.all (r := fun x b => ∀ c ∈ L x.1, ∀ d ∈ L x.1, p x.1 x.2 b c d)
  apply hL.pre.pre.all (r := fun x c => ∀ d ∈ L x.1.1, p x.1.1 x.1.2 x.2 c d)
  exact hL.pre.pre.pre.all (r := fun x d => p x.1.1.1 x.1.1.2 x.1.2 x.2 d) h

end

private abbrev Input := Inst × Cert

private lemma testCheck : Tests fun x : Input => check x.1 x.2 := by
  have i := (Reads.input (α := Input)).fst
  have L := (Reads.input (α := Input)).snd
  have a := (Reads.input (α := Input × Point)).snd
  have b := (Reads.input (α := (Input × Point) × Point)).snd
  have n := plus a.fst (.const 1)
  refine (i.snd.snd.fst.all (r := fun _ w => w = 1) (Reads.input.snd.eq (.const 1))).and ?_
  refine (i.snd.fst.all (r := fun _ e => e.2.2 = 1) (a.snd.snd.eq (.const 1))).and ?_
  refine (L.existsMem (r := fun _ p => p.1 = 0) (a.fst.eq (.const 0))).and ?_
  have successor : Tests fun x : Input × Point => ∃ q ∈ x.1.2, x.2.1 + 1 = q.1 :=
    L.pre.existsMem (r := fun (x : Input × Point) (q : Point) => x.2.1 + 1 = q.1)
      (n.pre.eq b.fst)
  refine Tests.and ?_ ?_
  · apply L.all (r := fun x p => p.1 + 1 = x.1.1 ∨ ∃ q ∈ x.2, p.1 + 1 = q.1)
    exact alt (P := fun x : Input × Point => x.2.1 + 1 = x.1.1.1)
      (Q := fun x => ∃ q ∈ x.1.2, x.2.1 + 1 = q.1) (n.eq i.fst.pre) successor
  refine (L.all (r := fun x p => ∀ q ∈ x.2, p.2.1 = q.2.1 → p.1 = q.1)
    (L.pre.all (r := fun (x : Input × Point) q => x.2.2.1 = q.2.1 → x.2.1 = q.1)
      (imp (a.snd.fst.pre.eq b.snd.fst) (a.fst.pre.eq b.fst)))).and ?_
  refine (four L (fun x => crossTest x.1) (testCross i.pre.pre.pre.pre a.pre.pre.pre b.pre.pre
    Reads.input.fst.snd Reads.input.snd)).and ?_
  apply L.all (r := fun x v => ∀ a ∈ x.2, ∀ b ∈ x.2, ∀ c ∈ x.2, ∀ d ∈ x.2,
    degreeTest x.1 v a b c d)
  exact four L.pre (fun x => degreeTest x.1.1 x.2)
    (testDegree i.pre.pre.pre.pre.pre a.pre.pre.pre.pre b.pre.pre.pre Reads.input.fst.fst.snd
      Reads.input.fst.snd Reads.input.snd)

-- The first frame contains an unrestricted multicenter certificate. Its own bound must be
-- checked separately: the NP hypothesis only guarantees soundness up to that length.
private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (F : Bits → Bool)
    (q : Bits × Bits) : Bool :=
  R (q.1, firstFrame q.2) && !decide (p.eval q.1.length < (firstFrame q.2).length) &&
    (bitDecode (α := Cert) (afterFrame q.2)).isSome && F (delimit q.1 ++ afterFrame q.2)

private lemma polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} {F : Bits → Bool}
    (hR : IsPolyTime R) (hF : IsPolyTime F) : IsPolyTime (verify p R F) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ha := hw.comp polyFirstFrame
  have hb := hw.comp polyAfterFrame
  have hr := ((PolyRaw.of_bits hx).pair (PolyRaw.of_bits ha)).isPolyTime.comp hR
  have lt := ((PolyRaw.polyEval p ((PolyRaw.of_bits hx).comp PolyRaw.length)).pair
    ((PolyRaw.of_bits ha).comp PolyRaw.length)).comp PolyRaw.natLt
  have bound := (PolyRaw.boolOp (fun z _ => !z) lt lt).isPolyTime
  have dc : PolyDecodable Cert := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hr bound)
      (dc _ hb)) ((polyPack hx hb).comp hF)) ?_
  rintro ⟨x, w⟩
  simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

open Polynomial in
private noncomputable def drawingBound : Polynomial ℕ :=
  X * (2 * (4 * X + (2 * ((X + X * (X * X) + 1) * (3 * X + 1)) + 1) * (X * (X * X)) + 2) + 1)

private lemma bound_input {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hi : MinMaxMulticenter.WellFormed i) :
    i.1 * (2 * (4 * i.1 + bits i.1 + 2) + 1) ≤ drawingBound.eval x.length := by
  obtain ⟨s, t, he, _, ht⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  have h := decoded_middle_list_length_le (a := i.2.1) (bs := i.2.2.1) (c := i.2.2.2) ht
  have le : i.1 ≤ x.length := by
    rw [he, List.length_append]
    exact hi.2.1 ▸ h.trans (Nat.le_add_left ..)
  simp only [drawingBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, bits]
  gcongr

private lemma general (x : Bits) : MinMaxMulticenter.minMaxMulticenterDec x = true ↔
    ∃ i, bitDecode x = some i ∧ MinMaxMulticenter.WellFormed i ∧ MinMaxMulticenterFeasible i := by
  cases hx : bitDecode (α := Inst) x <;> simp [MinMaxMulticenter.minMaxMulticenterDec, hx]

private lemma restricted (x : Bits) : minMaxMulticenterUnitPlanarDegreeThreeDec x = true ↔
    ∃ i, bitDecode x = some i ∧ WellFormed i ∧ MinMaxMulticenterFeasible i := by
  cases hx : bitDecode (α := Inst) x <;> simp [minMaxMulticenterUnitPlanarDegreeThreeDec, hx]

/-- **MIN-MAX MULTICENTER belongs to NP with unit weights and lengths on planar graphs of maximum
degree 3.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minMaxMulticenterUnitPlanarDegreeThree_mem_NP :
    minMaxMulticenterUnitPlanarDegreeThreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := MinMaxMulticenter.minMaxMulticenter_mem_NP
  obtain ⟨F, hF, test⟩ := testCheck
  refine ⟨2 * p + 1 + drawingBound, verify p R F, polyVerify p hR hF, fun x => ?_⟩
  rw [restricted]
  constructor
  · rintro ⟨i, hx, hi, hf⟩
    obtain ⟨w, hw, h⟩ := (spec x).mp ((general x).mpr ⟨i, hx, hi.1, hf⟩)
    obtain ⟨L, hL, hl⟩ := complete hi
    refine ⟨delimit w ++ bitEncode L, ?_, ?_⟩
    · have bound := hl.trans (bound_input hx hi.1)
      simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
    · have yes := (test (pack_ok hx (bitDecode_bitEncode L))).mpr hL
      simp [verify, firstFrame_delimit, afterFrame_delimit, h, hw.not_gt, yes]
  · rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hv
    obtain ⟨⟨⟨h, hw⟩, hd⟩, ht⟩ := hv
    obtain ⟨i, hx, hi, hf⟩ := (general x).mp ((spec x).mpr ⟨_, hw, h⟩)
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
    exact ⟨i, hx, sound hi ((test (pack_ok hx hL)).mp ht), hf⟩

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree
