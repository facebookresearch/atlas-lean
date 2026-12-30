/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Coordinates
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic

/-!
# The rectangle with its two sides glued in reverse
-/

public noncomputable section
open Set Metric Complex Function
namespace Topology.AffineLineSpace
local notation "J" => Icc (-1 : ℝ) 1
local notation "K" => Ioo (-1 : ℝ) 1
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}
attribute [local instance] lineTopology

private lemma sq_le (s : J) : s.val ^ 2 ≤ 1 := by
  have h : 0 ≤ 1 + s.val := by linarith [s.2.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) h]

@[expose]
def arc (s : J) : Circle := ⟨⟨s.val, Real.sqrt (1 - s.val ^ 2)⟩, by
  apply mem_sphere_zero_iff_norm.mpr
  rw [ ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
  change s.val * s.val + Real.sqrt (1 - s.val ^ 2) * Real.sqrt (1 - s.val ^ 2) = 1 ^ 2
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr (sq_le s))]⟩

private lemma arc_cont : Continuous arc := by
  apply Continuous.subtype_mk
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_subtype_val.prodMk ((continuous_const.sub (continuous_subtype_val.pow 2)).sqrt))
private lemma arc_inj : Injective arc := fun _ _ e =>
  Subtype.ext (congrArg (fun u : Circle => (u : ℂ).re) e)

private lemma upper (u : Circle) (hu : 0 ≤ (u : ℂ).im) : ∃ s, arc s = u := by
  have h := Complex.abs_re_le_norm (u : ℂ); rw [Circle.norm_coe] at h
  let s : J := ⟨(u : ℂ).re, abs_le.mp h⟩
  refine ⟨s, Subtype.ext (Complex.ext rfl ?_)⟩
  change Real.sqrt (1 - (u : ℂ).re ^ 2) = (u : ℂ).im
  have e := Complex.sq_norm (u : ℂ); rw [Circle.norm_coe, Complex.normSq_apply] at e
  rw [show 1 - (u : ℂ).re ^ 2 = (u : ℂ).im ^ 2 by nlinarith, Real.sqrt_sq hu]

private def strip (p : J × ℝ) := normalLine (arc p.1, p.2)
private lemma strip_quotient : IsQuotientMap strip := by
  have h := normal_proper.comp
    ((arc_cont.isClosedEmbedding arc_inj).isProperMap.prodMap isProperMap_id)
  apply h.isClosedMap.isQuotientMap h.continuous
  intro L; obtain ⟨⟨u, t⟩, rfl⟩ := onto_lines L
  by_cases hu : 0 ≤ (u : ℂ).im
  · obtain ⟨s, e⟩ := upper u hu; exact ⟨(s, t), by change normalLine (arc s, t) = _; rw [e]⟩
  · obtain ⟨s, e⟩ := upper (-u) (by simp [le_of_not_ge hu])
    exact ⟨(s, -t), by change normalLine (arc s, -t) = _; rw [e, flip_line]⟩

-- The generator only identifies the two vertical edges, reversing the unbounded coordinate.
private abbrev seam (p q : J × ℝ) := p.1.val = -1 ∧ q.1.val = 1 ∧ q.2 = -p.2

private lemma arc_ends {s t : J} (hs : s.val = -1) (ht : t.val = 1) : arc t = -arc s := by
  apply Subtype.ext; rw [Circle.coe_neg]; apply Complex.ext <;> simp [arc, hs, ht]

lemma strip_fiber {p q : J × ℝ}
    (h : normalLine (arc p.1, p.2) = normalLine (arc q.1, q.2)) :
    p = q ∨ (p.1.val = -1 ∧ q.1.val = 1 ∧ q.2 = -p.2) ∨
      (q.1.val = -1 ∧ p.1.val = 1 ∧ p.2 = -q.2) := by
  obtain ⟨a, t⟩ := p; obtain ⟨b, s⟩ := q
  rcases (same_line (arc a) (arc b) t s).mp h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl (Prod.ext (arc_inj e).symm rfl)
  · have r := congrArg (fun u : Circle => (u : ℂ).re) e
    have i := congrArg (fun u : Circle => (u : ℂ).im) e
    change b.val = -a.val at r
    change Real.sqrt (1 - b.val ^ 2) = -Real.sqrt (1 - a.val ^ 2) at i
    have h0 : Real.sqrt (1 - a.val ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (1 - b.val ^ 2), Real.sqrt_nonneg (1 - a.val ^ 2)]
    have h1 := Real.sq_sqrt (sub_nonneg.mpr (sq_le a)); rw [h0] at h1
    rcases (sq_eq_one_iff).mp (show a.val ^ 2 = 1 by linarith) with ha | ha
    · exact Or.inr (Or.inr ⟨by change b.val = -1; linarith, ha, by simp⟩)
    · exact Or.inr (Or.inl ⟨ha, by change b.val = 1; linarith, rfl⟩)

private lemma equal_classes {p q : J × ℝ} (h : strip p = strip q) :
    Quot.mk seam p = Quot.mk seam q := by
  rcases strip_fiber h with rfl | k | k
  · rfl
  · exact Quot.sound k
  · exact (Quot.sound (r := seam) k).symm

private def unbounded : Quot seam ≃ₜ Lines := by
  have hrel (x y) (h : seam x y) : strip x = strip y := by
    apply (same_line ..).mpr; exact Or.inr ⟨arc_ends h.1 h.2.1, h.2.2⟩
  let q := Quot.lift strip hrel
  have hc : Continuous q := continuous_quot_lift _ strip_quotient.continuous
  have hi : Injective q := by rintro ⟨x⟩ ⟨y⟩ e; exact equal_classes e
  have H : IsQuotientMap q := .of_comp continuous_quot_mk hc strip_quotient
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨H, hi⟩).homeomorph _

private def height : K ≃ₜ ℝ := (orderIsoIooNegOneOne ℝ).symm.toHomeomorph
private lemma height_formula (t : K) : height t = t.val / (1 - |t.val|) := by
  unfold height orderIsoIooNegOneOne; rfl

/-- **The plane's unoriented affine lines form an open Möbius strip.**
The quotient of $[-1,1]\times(-1,1)$ that glues $(-1,t)$ to $(1,-t)$ is homeomorphic
to the space of real affine lines. Neither horizontal boundary edge is present.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(b), printed p. 128. -/
def openMobius : Quot (fun p q : J × K => p.1.val = -1 ∧ q.1.val = 1 ∧ q.2.val = -p.2.val) ≃ₜ
    Lines := by
  let e := (Homeomorph.refl J).prodCongr height
  refine (Homeomorph.Quot.congr (rY := seam) e ?_).trans unbounded
  intro p q; change _ ↔ p.1.val = -1 ∧ q.1.val = 1 ∧ height q.2 = -height p.2
  apply and_congr_right; intro _; apply and_congr_right; intro _
  let t : K := ⟨-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩
  have h : height t = -height p.2 := by simp [height_formula, t, neg_div]
  rw [← h, height.injective.eq_iff]
  exact ⟨fun eq => Subtype.ext eq, fun eq => congrArg Subtype.val eq⟩

lemma mobius_read (x : J) (t : K) : openMobius (Quot.mk _ (x, t)) =
    normalLine (arc x, t.val / (1 - |t.val|)) := by
  rw [← height_formula]; rfl

end Topology.AffineLineSpace
