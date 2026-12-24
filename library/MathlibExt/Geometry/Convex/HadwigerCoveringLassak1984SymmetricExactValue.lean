/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.IlluminationFiniteMinimum
public import MathlibExt.Geometry.Convex.IlluminationInteriorCovering
public import MathlibExt.Geometry.Convex.IlluminationInteriorEquivalence
public import MathlibExt.Geometry.Convex.IlluminationUniformInteriorCovering
public import MathlibExt.Geometry.Convex.UniformSymmetricExternalIllumination
public import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence
public import MathlibExt.Geometry.Convex.CoveringHomothetInteriorEquivalence
import MathlibExt.Geometry.Convex.CubeCovering
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Lassak's covering theorem in dimension three

`ConvexCovering.lassak1984SymmetricExactValue` gives the sharp uniform bound of eight
interior translates for centrally symmetric convex bodies in three dimensions.

For the upper bound we choose three linear functionals in the polar that maximize
the absolute determinant. We try the eight diagonal directions in the resulting
coordinates. If these fail for every maximizing triple, the polar contains six
specific functionals whose bounds let us illuminate the body with three pairs of
opposite directions. The coordinate cube gives the lower bound.

Lassak (1984), reported in Arman, Bondarenko and Prymak, arXiv:2404.00547v1, introduction.
-/

namespace ConvexCovering

open Set

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev D := E →L[ℝ] ℝ

noncomputable section

private def unitVec (i : Fin 3) : E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i

private def vol (p q r : D) : ℝ :=
  p (unitVec 0) * (q (unitVec 1) * r (unitVec 2) - q (unitVec 2) * r (unitVec 1)) +
  p (unitVec 1) * (q (unitVec 2) * r (unitVec 0) - q (unitVec 0) * r (unitVec 2)) +
  p (unitVec 2) * (q (unitVec 0) * r (unitVec 1) - q (unitVec 1) * r (unitVec 0))

private lemma cycleVol (p q r : D) : vol q r p = vol p q r := by unfold vol; ring

private lemma lastVol (p q r : D) (a b c : ℝ) :
    vol p q (a • p + b • q + c • r) = c * vol p q r := by
  simp only [vol, add_apply, smul_apply, smul_eq_mul]
  ring

private structure Frame (P : Set D) (p q r : D) : Prop where
  hp : p ∈ P
  hq : q ∈ P
  hr : r ∈ P
  nz : vol p q r ≠ 0
  bound : ∀ f ∈ P, ∀ g ∈ P, ∀ h ∈ P, |vol f g h| ≤ |vol p q r|

variable {P : Set D} {p q r : D}

private lemma Frame.cycle (h : Frame P p q r) : Frame P q r p :=
  ⟨h.hq, h.hr, h.hp, by rw [cycleVol]; exact h.nz,
    fun f hf g hg k hk ↦ by rw [cycleVol p]; exact h.bound f hf g hg k hk⟩

private lemma Frame.changeLast (h : Frame P p q r) {s : D} (hs : s ∈ P)
    (hv : |vol p q s| = |vol p q r|) : Frame P p q s :=
  ⟨h.hp, h.hq, hs, abs_pos.mp (hv.symm ▸ abs_pos.mpr h.nz : 0 < |vol p q s|),
    fun f hf g hg k hk ↦ (h.bound f hf g hg k hk).trans_eq hv.symm⟩

private lemma Frame.last (h : Frame P p q r) {a b c : ℝ}
    (hs : a • p + b • q + c • r ∈ P) : |c| ≤ 1 := by
  have ht := h.bound p h.hp q h.hq _ hs
  rw [lastVol, abs_mul] at ht
  exact le_of_mul_le_mul_right (by simpa using ht : |c| * |vol p q r| ≤ 1 * |vol p q r|)
    (abs_pos.mpr h.nz)

private lemma Frame.expand (h : Frame P p q r) (s : D) :
    ∃ a b c : ℝ, s = a • p + b • q + c • r := by
  refine ⟨vol s q r / vol p q r, vol p s r / vol p q r, vol p q s / vol p q r, ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  change s (unitVec i) = ((vol s q r / vol p q r) • p +
    (vol p s r / vol p q r) • q + (vol p q s / vol p q r) • r) (unitVec i)
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hn := h.nz
  field_simp
  fin_cases i <;> simp only [vol, Fin.zero_eta, Fin.reduceFinMk] <;> ring

private lemma Frame.coords (h : Frame P p q r) (a b c : ℝ) :
    ∃ x : E, p x = a ∧ q x = b ∧ r x = c := by
  let L := p.toLinearMap.prod (q.toLinearMap.prod r.toLinearMap)
  have hinj : Function.Injective L := by
    intro x y he
    obtain ⟨hx, hy, hz⟩ : p x = p y ∧ q x = q y ∧ r x = r y := by
      simpa [L, Prod.mk.injEq] using he
    ext i
    change (EuclideanSpace.proj i : D) x = EuclideanSpace.proj i y
    obtain ⟨u, v, w, hw⟩ := h.expand (EuclideanSpace.proj i)
    simp [hw, hx, hy, hz]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [E, Module.finrank_prod]
  obtain ⟨x, hx⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj (a, b, c)
  exact ⟨x, by simpa [L] using hx⟩

private lemma Frame.bounds (h : Frame P p q r) {a b c : ℝ}
    (hs : a • p + b • q + c • r ∈ P) : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 :=
  ⟨h.cycle.last (a := b) (b := c) (by convert hs using 1; abel),
    h.cycle.cycle.last (a := c) (b := a) (by convert hs using 1; abel), h.last hs⟩

/- On the face with last coordinate one, any point can replace the last basis vector.
The coordinate bounds in this new basis control differences on the face. -/
private lemma Frame.width (h : Frame P p q r) {a b d e : ℝ}
    (hf : a • p + b • q + r ∈ P) (hg : d • p + e • q + r ∈ P) :
    |a - d| ≤ 1 ∧ |b - e| ≤ 1 := by
  have ht := h.changeLast hf (by simpa using congrArg abs (lastVol p q r a b 1))
  have hb := ht.bounds (a := d - a) (b := e - b) (c := 1) (by convert hg using 1; module)
  rw [abs_sub_comm, abs_sub_comm b]
  exact ⟨hb.1, hb.2.1⟩

private def polarAt (K : Set E) (o : E) : Set D :=
  {f | ∀ x ∈ K, |f (x - o)| ≤ 1}

variable {K : Set E} {o : E}

private lemma compactPolar (ho : o ∈ interior K) : IsCompact (polarAt K o) := by
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  have hc : IsClosed (polarAt K o) := by
    simp only [polarAt, ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : D) (2 / ε)).of_isClosed_subset hc
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_of_shell he (by positivity) (c := (2 : ℝ))
    (by norm_num) ?_
  intro x hx hxe
  have hk := hf (x + o) (hb (by simpa [Metric.mem_ball, dist_eq_norm] using hxe))
  rw [add_sub_cancel_right] at hk
  norm_num at hx
  rw [Real.norm_eq_abs]
  exact hk.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ he]; linarith)

private lemma existsFrame (hK : IsConvexBody K) (ho : o ∈ interior K) :
    ∃ p q r, Frame (polarAt K o) p q r := by
  have hc := compactPolar ho
  let L (i : Fin 3) : D := EuclideanSpace.proj i
  obtain ⟨R, hR, hb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ i, |L i (x - o)| ≤ R := by
    let F (t : E × Fin 3) := |L t.2 (t.1 - o)|
    have hcF : Continuous F :=
      ((continuous_of_discreteTopology (f := L)).comp continuous_snd |>.clm_apply
        (continuous_fst.sub continuous_const)).abs
    obtain ⟨t, ht⟩ := ((hK.1.prod (isCompact_univ (X := Fin 3))).image hcF).bddAbove
    exact ⟨|t| + 1, by positivity, fun x hx i ↦
      (ht (mem_image_of_mem F (show (x, i) ∈ K ×ˢ univ from ⟨hx, trivial⟩))).trans
        (by linarith [le_abs_self t])⟩
  have hl (i) : R⁻¹ • L i ∈ polarAt K o := by
    intro x hx
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa using hb x hx i)
  let V (t : D × D × D) := |vol t.1 t.2.1 t.2.2|
  obtain ⟨⟨p, q, r⟩, ⟨hp, hq, hr⟩, hm⟩ :=
    (hc.prod (hc.prod hc)).exists_isMaxOn
      ⟨(R⁻¹ • L 0, R⁻¹ • L 1, R⁻¹ • L 2), hl 0, hl 1, hl 2⟩
      (show Continuous V by unfold V vol; fun_prop).continuousOn
  refine ⟨p, q, r, hp, hq, hr, ?_, fun f hf g hg k hk ↦ hm (a := (f, g, k)) ⟨hf, hg, hk⟩⟩
  apply abs_pos.mp
  apply lt_of_lt_of_le _ (hm (a := (R⁻¹ • L 0, R⁻¹ • L 1, R⁻¹ • L 2)) ⟨hl 0, hl 1, hl 2⟩)
  have hv (i j) : L i (unitVec j) = if i = j then 1 else 0 := by
    change ((EuclideanSpace.basisFun (Fin 3) ℝ) j) i = _
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  norm_num [V, vol, hv]
  positivity

/- We subtract v when moving into the body. A supporting functional nonpositive
on v keeps the ray x - t • v outside the interior. -/
private def Blocked (P : Set D) (x v : E) : Prop :=
  ∃ f ∈ P, f x = 1 ∧ f v ≤ 0

private def Obstruction (P : Set D) : Prop :=
  ∀ v : Fin 8 → E, ∃ x : E, (∀ f ∈ P, |f x| ≤ 1) ∧ ∀ i, Blocked P x (v i)

private lemma blockingPlane (hK : IsConvexBody K) (ho : o ∈ interior K)
    (hs : ∀ y, y ∈ K ↔ o + o - y ∈ K) {x v : E} (hx : x ∈ frontier K)
    (hv : ∀ t : ℝ, 0 < t → x - t • v ∉ interior K) : Blocked (polarAt K o) (x - o) v := by
  let S := (fun t : ℝ ↦ x - t • v) '' Ici 0
  have hS : Convex ℝ S := by
    rintro _ ⟨s, hs', rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
    refine ⟨a * s + b * t, add_nonneg (mul_nonneg ha hs') (mul_nonneg hb ht), ?_⟩
    match_scalars <;> linarith
  have hd : Disjoint (interior K) S := by
    rw [disjoint_left]
    rintro _ hi ⟨t, ht, rfl⟩
    rcases (mem_Ici.mp ht).eq_or_lt with h | h
    · exact hx.2 (by simpa [← h] using hi)
    exact hv t h hi
  obtain ⟨f, u, hlt, hle⟩ :=
    geometric_hahn_banach_open hK.2.1.interior isOpen_interior hS hd
  have hu (y) (hy : y ∈ K) : f y ≤ u := by
    have hc : IsClosed {z | f z ≤ u} := isClosed_le f.continuous continuous_const
    apply closure_minimal (t := {z | f z ≤ u}) (s := interior K) (fun {_} hz ↦
      (hlt _ hz).le) hc
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2]
    exact subset_closure hy
  have he : f x = u := le_antisymm (hu _ (hK.1.isClosed.frontier_subset hx))
    (hle _ ⟨0, le_rfl, by simp⟩)
  -- Reflection through the center gives the lower bound for the normalized functional.
  have hp := sub_pos.mpr (hlt o ho)
  refine ⟨(u - f o)⁻¹ • f, ?_, ?_, ?_⟩
  · intro y hy
    have hr := hu _ ((hs y).mp hy)
    rw [map_sub, map_add] at hr
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp, map_sub, abs_le]
    constructor <;> linarith [hu _ hy]
  · rw [smul_apply, smul_eq_mul, map_sub, he, inv_mul_cancel₀ hp.ne']
  · have h := hle _ (show x - (1 : ℝ) • v ∈ S from ⟨1, zero_le_one, rfl⟩)
    rw [one_smul, map_sub, he] at h
    rw [smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (by linarith)

open NormedSpace in
private lemma obstructed (hK : IsConvexBody K) (ho : o ∈ interior K)
    (hs : ∀ y, y ∈ K ↔ o + o - y ∈ K) (hn : ¬ CoveredByInteriorTranslates K 8) :
    Obstruction (polarAt K o) := by
  intro v
  by_contra! h
  apply hn
  apply (directionalInteriorFormulationsEquivalent 3 (by decide) K hK 8).mp
  let u (i) := if v i = 0 then unitVec 0 else normalize (-(v i))
  have hu (i) : ‖u i‖ = 1 := by
    unfold u
    split_ifs with hi
    · change ‖(EuclideanSpace.basisFun (Fin 3) ℝ) 0‖ = 1
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _
    exact norm_normalize (neg_ne_zero.mpr hi)
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := h (x - o) fun f hf ↦ hf _ (hK.1.isClosed.frontier_subset hx)
  by_contra! hbad
  apply hi
  apply blockingPlane hK ho hs hx
  intro t ht hin
  have hv : v i ≠ 0 := fun he ↦ hx.2 (by simpa [he] using hin)
  apply hbad i
  refine ⟨hx, hu i, t * ‖-v i‖, mul_pos ht (norm_pos_iff.mpr (neg_ne_zero.mpr hv)), ?_⟩
  simpa [u, hv, mul_smul, sub_eq_add_neg] using hin

private def SymmPolar (P : Set D) : Prop := ∀ f ∈ P, -f ∈ P

private def Corner (P : Set D) (p q r : D) : Prop :=
  ∃ a b c : ℝ, |a| = 1 ∧ |b| = 1 ∧ |c| = 1 ∧ a • p + b • q + c • r ∈ P

/- We use the diagonal argument twice. On the second pass, extra is true, so we
keep track of a corner of the polar coordinate cube throughout the changes of sign. -/
private structure Miss (P : Set D) (p q r : D) (x : E) (extra : Prop) : Prop extends
    Frame P p q r where
  corner : extra → Corner P p q r
  side : ∀ f ∈ P, |f x| ≤ 1
  bad : ∀ v, |p v| = 1 → |q v| = 1 → |r v| = 1 → Blocked P x v

variable {x : E} {extra : Prop}

private lemma Miss.cycle (h : Miss P p q r x extra) : Miss P q r p x extra := by
  refine ⟨h.toFrame.cycle, ?_, h.side, fun v a b c ↦ h.bad v c a b⟩
  intro he
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := h.corner he
  exact ⟨b, c, a, hb, hc, ha, by convert hd using 1; abel⟩

private lemma Miss.orient (h : Miss P p q r x extra) (hs : SymmPolar P) :
    ∃ s : D, Miss P p q s x extra ∧ 0 ≤ s x := by
  rcases le_total 0 (r x) with hr | hr
  · exact ⟨_, h, hr⟩
  have hv : vol p q (-r) = -vol p q r := by simp [vol]; ring
  refine ⟨-r, ⟨h.toFrame.changeLast (hs r h.hr) (by rw [hv, abs_neg]), ?_, h.side,
    fun v a b c ↦ h.bad v a b (by simpa using c)⟩, by simpa using hr⟩
  intro he
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := h.corner he
  exact ⟨a, b, -c, ha, hb, by simpa, by simpa⟩

private lemma missDiagonal (h : Frame P p q r) (hs : SymmPolar P) (hn : Obstruction P)
    (he : extra → Corner P p q r) :
    ∃ p q r x, Miss P p q r x extra ∧ 0 ≤ p x ∧ 0 ≤ q x ∧ 0 ≤ r x := by
  let s (b : Bool) : ℝ := if b then 1 else -1
  let e := Fintype.equivFinOfCardEq (α := Bool × Bool × Bool) (n := 8) (by decide)
  choose v hv using fun i : Fin 8 ↦ h.coords (s (e.symm i).1)
    (s (e.symm i).2.1) (s (e.symm i).2.2)
  obtain ⟨x, hx, hb⟩ := hn v
  have hm : Miss P p q r x extra := by
    refine ⟨h, he, hx, ?_⟩
    intro w hw hq hr
    have sign (t : ℝ) (ht : |t| = 1) : ∃ b, s b = t := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ht with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
    obtain ⟨a, ha⟩ := sign _ hw
    obtain ⟨b, hc⟩ := sign _ hq
    obtain ⟨c, hd⟩ := sign _ hr
    obtain ⟨f, hf, ht, hu⟩ := hb (e (a, b, c))
    obtain ⟨l, m, n, rfl⟩ := h.expand f
    have hz := hv (e (a, b, c))
    simp only [Equiv.symm_apply_apply, ha, hc, hd] at hz
    exact ⟨_, hf, ht, by simpa [hz.1, hz.2.1, hz.2.2] using hu⟩
  obtain ⟨r', hm', hr⟩ := hm.orient hs
  obtain ⟨p', hm'', hp⟩ := hm'.cycle.orient hs
  obtain ⟨q', hm''', hq⟩ := hm''.cycle.orient hs
  exact ⟨_, _, _, _, hm''', hr, hp, hq⟩

private lemma Miss.witness (h : Miss P p q r x extra) {l m n : ℝ}
    (hl : |l| = 1) (hm : |m| = 1) (hn : |n| = 1) :
    ∃ a b c : ℝ, a • p + b • q + c • r ∈ P ∧
      a * p x + b * q x + c * r x = 1 ∧ a * l + b * m + c * n ≤ 0 := by
  obtain ⟨v, h1, h2, h3⟩ := h.toFrame.coords l m n
  obtain ⟨f, hf, he, hu⟩ := h.bad v (h1 ▸ hl) (h2 ▸ hm) (h3 ▸ hn)
  obtain ⟨a, b, c, rfl⟩ := h.toFrame.expand f
  exact ⟨a, b, c, hf, by simpa using he, by simpa [h1, h2, h3] using hu⟩

private lemma twoTerms {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : 1 ≤ a * x + b * y) : 1 ≤ a + b := by
  have hn : 0 ≤ a := by
    by_contra! hh
    nlinarith [mul_neg_of_neg_of_pos hh hx, mul_le_mul_of_nonneg_right hb hy.le]
  have hm : 0 ≤ b := by
    by_contra! hh
    nlinarith [mul_neg_of_neg_of_pos hh hy, mul_le_mul_of_nonneg_right ha hx.le]
  nlinarith [mul_le_mul_of_nonneg_left hx' hn, mul_le_mul_of_nonneg_left hy' hm]

private lemma noTriple {a b c x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (he : a * x + b * y + c * z = 1) (ht : a + b + c ≤ 0) : False := by
  have aux {a b c x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (hx' : x ≤ 1) (hy' : y ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (hc : -1 ≤ c)
      (he : a * x + b * y + c * z = 1) (ht : a + b + c ≤ 0) (hn : c ≤ 0) : False := by
    have hu := twoTerms hx hy hx' hy' ha hb (by nlinarith)
    have hc' : c = -1 := by linarith
    have hap : 0 ≤ a := by linarith
    have hbp : 0 ≤ b := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx' hap, mul_le_mul_of_nonneg_left hy' hbp]
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  rcases le_or_gt c 0 with h | h
  · exact aux hx hy hz hx' hy' ha₂ hb₂ hc₁ he ht h
  rcases le_or_gt a 0 with h' | h'
  · exact aux hy hz hx hy' hz' hb₂ hc₂ ha₁ (by linarith) (by linarith) h'
  exact aux hz hx hy hz' hx' hc₂ ha₂ hb₁ (by linarith) (by linarith) (by linarith)

/- A missed point lies on an axis or in a coordinate plane, since noTriple rules
out three positive coordinates. In either case two blocking planes force the polar
to contain points on the same face differing by (1,1,0). -/
private def PairOnFace (P : Set D) (extra : Prop) : Prop :=
  ∃ p q r : D, Frame P p q r ∧ (extra → Corner P p q r) ∧
    ∃ a b : ℝ, a + b = 1 ∧ a • p + b • q + r ∈ P ∧
      (a - 1) • p + (b - 1) • q + r ∈ P

private lemma Miss.pair (h : Miss P p q r x extra) {a b d e : ℝ}
    (hf : a • p + b • q + r ∈ P) (hg : d • p + e • q + r ∈ P)
    (hu : 1 ≤ a + b) (hl : d + e ≤ -1) : PairOnFace P extra := by
  obtain ⟨ha, hb⟩ := h.toFrame.width hf hg
  rw [abs_le] at ha hb
  refine ⟨p, q, r, h.toFrame, h.corner, a, b, by linarith, hf, ?_⟩
  rwa [show a - 1 = d by linarith, show b - 1 = e by linarith]

private lemma Miss.axis (h : Miss P p q r x extra) (hp : p x = 0) (hq : q x = 0)
    (hr : 0 ≤ r x) : PairOnFace P extra := by
  have coeff {a b c : ℝ} (hf : a • p + b • q + c • r ∈ P)
      (he : a * p x + b * q x + c * r x = 1) : c = 1 := by
    simp only [hp, hq, mul_zero, zero_add] at he
    have hc := (abs_le.mp (h.toFrame.bounds hf).2.2).2
    have hr' := (abs_le.mp (h.side r h.hr)).2
    have hc' : 0 ≤ c := by nlinarith
    nlinarith
  obtain ⟨a, b, c, hf, he, hu⟩ := h.witness (l := -1) (m := -1) (n := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, e, i, hg, hi, hl⟩ := h.witness (l := 1) (m := 1) (n := 1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [coeff hf he] at hu hf
  rw [coeff hg hi] at hl hg
  rw [one_smul] at hf hg
  exact h.pair hf hg (by linarith) (by linarith)

private lemma Miss.plane (h : Miss P p q r x extra) (hs : SymmPolar P)
    (hp : 0 < p x) (hq : 0 < q x) (hr : r x = 0) : PairOnFace P extra := by
  have coeff {a b c : ℝ} (hf : a • p + b • q + c • r ∈ P)
      (he : a * p x + b * q x + c * r x = 1) : 1 ≤ a + b := by
    obtain ⟨ha, hb, -⟩ := h.toFrame.bounds hf
    exact twoTerms hp hq (abs_le.mp (h.side _ h.hp)).2 (abs_le.mp (h.side _ h.hq)).2
      (abs_le.mp ha).2 (abs_le.mp hb).2 (by simpa [hr] using he.ge)
  obtain ⟨a, b, c, hf, he, hu⟩ := h.witness (l := 1) (m := 1) (n := -1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, e, i, hg, hi, hl⟩ := h.witness (l := 1) (m := 1) (n := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hu' := coeff hf he
  have hl' := coeff hg hi
  have hc : c = 1 := by linarith [(abs_le.mp (h.toFrame.bounds hf).2.2).2]
  have hi' : i = -1 := by linarith [(abs_le.mp (h.toFrame.bounds hg).2.2).1]
  rw [hc, one_smul] at hf
  rw [hi'] at hg
  apply h.pair (d := -d) (e := -e) hf _ hu' (by linarith)
  convert hs _ hg using 1
  module

private lemma findPair (h : Frame P p q r) (hs : SymmPolar P) (hn : Obstruction P)
    (he : extra → Corner P p q r) : PairOnFace P extra := by
  obtain ⟨p, q, r, x, hm, hp, hq, hr⟩ := missDiagonal h hs hn he
  rcases hp.eq_or_lt with hp | hp <;> rcases hq.eq_or_lt with hq | hq
  · exact hm.axis hp.symm hq.symm hr
  · rcases hr.eq_or_lt with hr | hr
    · exact hm.cycle.cycle.axis hr.symm hp.symm hq.le
    exact hm.cycle.plane hs hq hr hp.symm
  · rcases hr.eq_or_lt with hr | hr
    · exact hm.cycle.axis hq.symm hr.symm hp.le
    exact hm.cycle.cycle.plane hs hr hp hq.symm
  rcases hr.eq_or_lt with hr | hr
  · exact hm.plane hs hp hq hr.symm
  obtain ⟨a, b, c, hf, ht, hu⟩ := hm.witness (l := 1) (m := 1) (n := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ha, hb, hc⟩ := hm.toFrame.bounds hf
  exact (noTriple hp hq hr (abs_le.mp (hm.side _ hm.hp)).2 (abs_le.mp (hm.side _ hm.hq)).2
    (abs_le.mp (hm.side _ hm.hr)).2 ha hb hc ht (by simpa using hu)).elim

private lemma Frame.negLast (h : Frame P p q r) (hs : SymmPolar P) : Frame P p q (-r) := by
  apply h.changeLast (hs _ h.hr)
  rw [show vol p q (-r) = -vol p q r by simp [vol]; ring, abs_neg]

private lemma cornerPositive (hs : SymmPolar P) (he : Corner P p q r) :
    ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧ a • p + b • q + r ∈ P := by
  obtain ⟨a, b, c, ha, hb, hc, hf⟩ := he
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with hc | hc
  · exact ⟨a, b, ha, hb, by simpa [hc] using hf⟩
  refine ⟨-a, -b, by simpa, by simpa, ?_⟩
  rw [hc] at hf
  convert hs _ hf using 1
  module

private lemma sixPlanes (h : Frame P p q r) (hs : SymmPolar P) (hn : Obstruction P) :
    ∃ p q r : D, Frame P p q r ∧ p + q + r ∈ P ∧ p + r ∈ P ∧ q + r ∈ P := by
  obtain ⟨l, m, n, ht, -, a, b, -, hf, hg⟩ :=
    findPair h hs hn (extra := False) False.elim
  -- Take the second point as the last basis vector. The first becomes (1,1,1).
  have ht' := ht.changeLast hg
    (by simpa using congrArg abs (lastVol l m n (a - 1) (b - 1) 1))
  have he : Corner P l m ((a - 1) • l + (b - 1) • m + n) := by
    refine ⟨1, 1, 1, abs_one, abs_one, abs_one, ?_⟩
    convert hf using 1
    module
  -- With a corner present, the width bound forces the new pair to have u = 0 or v = 0.
  obtain ⟨p, q, r, ht, he', u, v, huv, hf, hg⟩ := findPair ht' hs hn (extra := True) fun _ ↦ he
  obtain ⟨s, t, hs', ht', hk⟩ := cornerPositive hs (he' trivial)
  obtain ⟨h1, h2⟩ := ht.width hk hf
  obtain ⟨h3, h4⟩ := ht.width hk hg
  have hb := ht.bounds (c := 1) (a := u) (b := v) (by simpa using hf)
  rw [abs_le] at h1 h2 h3 h4
  have hu := abs_le.mp hb.1
  have hv := abs_le.mp hb.2.1
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hs' ht'
  rcases hs' with h1' | h1' <;> rcases ht' with h2' | h2'
  · linarith
  · have hu' : u = 1 := by linarith
    have hv' : v = 0 := by linarith
    rw [h1', h2'] at hk
    rw [hu', hv'] at hg
    refine ⟨p, -q, r, (ht.cycle.cycle.negLast hs).cycle, ?_, by simpa [hu', hv'] using hf, ?_⟩
    · convert hk using 1
      module
    · convert hg using 1
      module
  · have hu' : u = 0 := by linarith
    have hv' : v = 1 := by linarith
    rw [h1', h2'] at hk
    rw [hu', hv'] at hg
    refine ⟨-p, q, r, (ht.cycle.negLast hs).cycle.cycle, ?_, ?_, by simpa [hu', hv'] using hf⟩
    · convert hk using 1
      module
    · convert hg using 1
      module
  · linarith

/- In coordinates X, Y, Z with p = X + Y, q = X - Y and r = Z - X, the six planes
give the inequalities |X| + |Y| ≤ 1 and their cyclic permutations. Changing the
maximizing frame gives the dual inequalities for every element of the polar. -/
private lemma polarBounds (h : Frame P p q r) (hs : p + q + r ∈ P)
    (hu : p + r ∈ P) (hv : q + r ∈ P) {a b c : ℝ} (hf : a • p + b • q + c • r ∈ P) :
    |a + b - c| ≤ 1 ∧ |a - b| ≤ 1 ∧ |c| ≤ 1 ∧ |a + b - c| + |a - b| + |c| ≤ 2 := by
  have h₁ := h.cycle.changeLast hu
    (by simpa [add_comm] using congrArg abs (lastVol q r p 0 1 1))
  have h₂ := h₁.cycle.changeLast hv
    (by simpa [add_comm] using congrArg abs (lastVol r (p + r) q 1 0 1))
  have h₃ := h.cycle.cycle.changeLast hs
    (by simpa [add_comm, add_left_comm, add_assoc] using congrArg abs (lastVol r p q 1 1 1))
  have h₄ := h.changeLast hs (by simpa using congrArg abs (lastVol p q r 1 1 1))
  have hX := h₂.cycle.last (a := a) (b := b) (c := c - (a + b))
    (by convert hf using 1; module)
  have hY := h₃.cycle.cycle.last (a := b) (b := c - b) (c := a - b)
    (by convert hf using 1; module)
  obtain ⟨ha, hb, hc⟩ := h.bounds hf
  obtain ⟨hac, hbc, -⟩ := h₄.bounds (a := a - c) (b := b - c) (c := c)
    (by convert hf using 1; module)
  rw [abs_sub_comm] at hX
  refine ⟨hX, hY, hc, ?_⟩
  rw [abs_le] at ha hb hac hbc
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private lemma pairBound {x y : ℝ} (h₁ : |x + y| ≤ 1) (h₂ : |x - y| ≤ 1) :
    |x| + |y| ≤ 1 := by
  rw [abs_le] at h₁ h₂
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private structure NormalAt (x y z a b c : ℝ) : Prop where
  first : |a| ≤ 1
  second : |b| ≤ 1
  third : |c| ≤ 1
  total : |a| + |b| + |c| ≤ 2
  support : a * x + b * y + c * z = 1

private lemma NormalAt.cycle {x y z a b c : ℝ} (h : NormalAt x y z a b c) :
    NormalAt y z x b c a :=
  ⟨h.second, h.third, h.first, by linarith [h.total], by linarith [h.support]⟩

private lemma NormalAt.neg {x y z a b c : ℝ} (h : NormalAt x y z a b c) :
    NormalAt (-x) (-y) (-z) (-a) (-b) (-c) :=
  ⟨by simpa using h.first, by simpa using h.second, by simpa using h.third,
    by simpa using h.total, by simpa using h.support⟩

/- The tilted direction (2,1,0) is blocked if some supporting functional is
nonpositive on it. We also use its opposite and their cyclic permutations. -/
private def TiltBlocked (x y z : ℝ) : Prop :=
  ∃ a b c : ℝ, NormalAt x y z a b c ∧ 2 * a + b ≤ 0

private lemma twoTilts {u : E} {X Y Z : ℝ} (hu : Blocked P x u) (hu' : Blocked P x (-u))
    (h : ∀ f ∈ P, f x = 1 → ∃ a b c, NormalAt X Y Z a b c ∧ f u = 2 * a + b) :
    TiltBlocked X Y Z ∧ TiltBlocked (-X) (-Y) (-Z) := by
  obtain ⟨f, hf, he, ht⟩ := hu
  obtain ⟨g, hg, he', ht'⟩ := hu'
  obtain ⟨a, b, c, hn, hv⟩ := h f hf he
  obtain ⟨d, e, i, hn', hv'⟩ := h g hg he'
  rw [map_neg] at ht'
  exact ⟨⟨a, b, c, hn, by linarith⟩, ⟨-d, -e, -i, hn'.neg, by linarith⟩⟩

private lemma mul_bound (a : ℝ) {x t : ℝ} (h : |x| ≤ t) : a * x ≤ |a| * t :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg a))

/- For x > 1/2 the other two coordinates have magnitude at most 1 - x.
A blocking normal has a ≤ 1/2, so its value is at most a(2x - 1) + 2(1 - x) < 1. -/
private lemma TiltBlocked.half {x y z : ℝ} (h : TiltBlocked x y z)
    (hy : |x| + |y| ≤ 1) (hz : |z| + |x| ≤ 1) : x ≤ 1 / 2 := by
  obtain ⟨a, b, c, ⟨-, hb, -, hs, he⟩, ht⟩ := h
  by_contra! hx
  have hy' : |y| ≤ 1 - x := by linarith [le_abs_self x]
  have hz' : |z| ≤ 1 - x := by linarith [le_abs_self x]
  have ha : a ≤ 1 / 2 := by linarith [(abs_le.mp hb).1]
  have hbc : |b| + |c| ≤ 2 - a := by linarith [le_abs_self a]
  have h₁ := mul_le_mul_of_nonneg_right hbc ((abs_nonneg _).trans hy')
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ 2 * x - 1 by linarith)
  linarith only [he, hx, h₁, h₂, mul_bound b hy', mul_bound c hz']

/- In the half-sized cube, equality in the support bound forces each product
to reach half the magnitude of its coefficient. Thus x,y ≥ 0 force a,b ≥ 0,
and blocking (2,1,0) would require a = b = 0. -/
private lemma TiltBlocked.signs {x y z : ℝ} (h : TiltBlocked x y z)
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) : False := by
  obtain ⟨a, b, c, ⟨-, -, hc, hs, he⟩, ht⟩ := h
  have h₁ := mul_bound a hx
  have h₂ := mul_bound b hy
  have h₃ := mul_bound c hz
  have ha : 0 ≤ a := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le hx', neg_le_abs a]
  have hb : 0 ≤ b := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le hy', neg_le_abs b]
  rw [abs_of_nonneg ha] at h₁
  rw [abs_of_nonneg hb] at h₂
  linarith

private lemma noSixTilts {x y z : ℝ} (hxy : |x| + |y| ≤ 1) (hyz : |y| + |z| ≤ 1)
    (hzx : |z| + |x| ≤ 1) (hu : TiltBlocked x y z ∧ TiltBlocked (-x) (-y) (-z))
    (hv : TiltBlocked y z x ∧ TiltBlocked (-y) (-z) (-x))
    (hw : TiltBlocked z x y ∧ TiltBlocked (-z) (-x) (-y)) : False := by
  have bound {x y z : ℝ} (h : TiltBlocked x y z ∧ TiltBlocked (-x) (-y) (-z))
      (hy : |x| + |y| ≤ 1) (hz : |z| + |x| ≤ 1) : |x| ≤ 1 / 2 := by
    have hn := h.2.half (by simpa using hy) (by simpa using hz)
    exact abs_le.mpr ⟨by linarith, h.1.half hy hz⟩
  have hx := bound hu hxy hzx
  have hy := bound hv hyz hxy
  have hz := bound hw hzx hyz
  -- The signs cannot alternate around a cycle of length three.
  have opposite {x y z : ℝ} (h : TiltBlocked x y z ∧ TiltBlocked (-x) (-y) (-z))
      (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) : 0 ≤ x ↔ ¬ 0 ≤ y := by
    refine ⟨h.1.signs hx hy hz, fun hn ↦ ?_⟩
    by_contra! ht
    exact h.2.signs (by simpa using hx) (by simpa using hy) (by simpa using hz)
      (by linarith) (by linarith)
  have h := opposite hu hx hy hz
  rw [opposite hv hy hz hx, opposite hw hz hx hy, not_not] at h
  exact iff_not_self h

private lemma noObstruction (h : Frame P p q r) (hs : SymmPolar P) (hn : Obstruction P) :
    False := by
  obtain ⟨p, q, r, h, hs, hp, hq⟩ := sixPlanes h hs hn
  -- In the new coordinates these vectors are (2,1,0), (0,2,1) and (1,0,2).
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := h.coords 3 1 (-2)
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := h.coords 2 (-2) 1
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := h.coords 1 1 1
  obtain ⟨x, hx, hb⟩ := hn ![u, -u, v, -v, w, -w, u, -u]
  let X := (p x + q x) / 2
  let Y := (p x - q x) / 2
  let Z := r x + X
  have hxy : |X| + |Y| ≤ 1 := by
    apply pairBound
    · rw [show X + Y = p x by unfold X Y; ring]
      exact hx _ h.hp
    · rw [show X - Y = q x by unfold X Y; ring]
      exact hx _ h.hq
  have hyz : |Y| + |Z| ≤ 1 := by
    apply pairBound
    · rw [show Y + Z = (p + r) x by simp [Z, X, Y]; ring]
      exact hx _ hp
    · rw [show Y - Z = -((q + r) x) by simp [Z, X, Y]; ring, abs_neg]
      exact hx _ hq
  have hzx : |Z| + |X| ≤ 1 := by
    apply pairBound
    · rw [show Z + X = (p + q + r) x by simp [Z, X]; ring]
      exact hx _ hs
    · rw [show Z - X = r x by simp [Z]]
      exact hx _ h.hr
  have normal (f : D) (hf : f ∈ P) (he : f x = 1) :
      ∃ a b c, NormalAt X Y Z a b c ∧ f u = 2 * a + b ∧ f v = 2 * b + c ∧ f w = 2 * c + a := by
    obtain ⟨a, b, c, rfl⟩ := h.expand f
    obtain ⟨ha, hb, hc, ht⟩ := polarBounds h hs hp hq hf
    refine ⟨a + b - c, a - b, c, ⟨ha, hb, hc, ht, ?_⟩, ?_, ?_, ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul] at he
      unfold Z X Y
      linarith
    · simp only [add_apply, smul_apply, smul_eq_mul, hu₁, hu₂, hu₃]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, hv₁, hv₂, hv₃]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, hw₁, hw₂, hw₃]
      ring
  apply noSixTilts hxy hyz hzx
  · apply twoTilts (u := u) (hb 0) (hb 1)
    intro f hf he
    obtain ⟨a, b, c, ht, hu, -⟩ := normal f hf he
    exact ⟨a, b, c, ht, hu⟩
  · apply twoTilts (u := v) (hb 2) (hb 3)
    intro f hf he
    obtain ⟨a, b, c, ht, -, hv, -⟩ := normal f hf he
    exact ⟨b, c, a, ht.cycle, hv⟩
  · apply twoTilts (u := w) (hb 4) (hb 5)
    intro f hf he
    obtain ⟨a, b, c, ht, -, -, hw⟩ := normal f hf he
    exact ⟨c, a, b, ht.cycle.cycle, hw⟩

private lemma center_mem_interior (hK : IsConvexBody K)
    (hs : ∀ y, y ∈ K ↔ o + o - y ∈ K) : o ∈ interior K := by
  obtain ⟨y, hy⟩ := hK.2.2
  have h := hK.2.1.combo_interior_self_mem_interior hy ((hs y).mp (interior_subset hy))
    (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  module

end

/-- **Lassak's theorem for centrally symmetric bodies in dimension 3.** The number $8$ is the least
natural number $q$ such that every centrally symmetric convex body $K \subseteq \mathbb{R}^3$ is
covered by $q$ translates of its interior $\operatorname{int} K$, repetitions allowed. Here $K$ is
centrally symmetric when there is a point $c$ with $x \in K$ if and only if $2c - x \in K$.

Source: Lassak (1984), reported in Arman, Bondarenko and Prymak,
arXiv:2404.00547v1, introduction. -/
public theorem lassak1984SymmetricExactValue :
  IsLeast {q : ℕ | UniformSymmetricInteriorTranslateBound 3 q} 8
    := by
  constructor
  · intro K hK hsymm
    obtain ⟨o, hs⟩ := hsymm
    have ho := center_mem_interior hK hs
    obtain ⟨p, q, r, h⟩ := existsFrame hK ho
    have hp : SymmPolar (polarAt K o) := by
      intro f hf y hy
      simpa only [neg_apply, abs_neg] using hf y hy
    by_contra hn
    exact noObstruction h hp (obstructed hK ho hs hn)
  · intro q hq
    exact symmetricInteriorTranslateBound_ge_two_pow (n := 3) hq

end ConvexCovering
