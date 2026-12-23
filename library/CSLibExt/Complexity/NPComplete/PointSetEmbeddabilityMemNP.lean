/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Planar point-set embeddability belongs to NP

A certificate lists the point assigned to each vertex, the edge indices, and the two counts.
The verifier checks well-formedness and the permutation, then uses integer determinants and dot
products to test for crossings and for a vertex lying on an edge. An embedding yields an encoded
certificate of length at most `8 * (n + 1) ^ 2` for an input of length `n`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability

open GeometricTravelingSalesman (point)

/-- The displacement from `a` to `b`. -/
private def displacement {R : Type*} [Sub R] (a b : R × R) : R × R :=
  (b.1 - a.1, b.2 - a.2)

/-- The determinant of the two displacement vectors. -/
private def det {R : Type*} [Mul R] [Sub R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

/-- The dot product of the two displacement vectors. -/
private def dot {R : Type*} [Mul R] [Add R] (u v : R × R) : R :=
  u.1 * v.1 + u.2 * v.2

/-- The point at parameter `t` on the directed line through `a` and `b`. -/
private def along (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

private theorem along_zero (a b : ℝ × ℝ) : along a b 0 = a := by simp [along]
private theorem along_one (a b : ℝ × ℝ) : along a b 1 = b := by simp [along]

private theorem along_injective {a b : ℝ × ℝ} (hab : a ≠ b) :
    Function.Injective (along a b) := by
  intro t s h
  by_contra hts
  apply hab
  apply Prod.ext
  · have he : (t - s) * (b.1 - a.1) = 0 := by
      have hx := congrArg Prod.fst h
      change a.1 + t * (b.1 - a.1) = a.1 + s * (b.1 - a.1) at hx
      linear_combination hx
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hts))).symm
  · have he : (t - s) * (b.2 - a.2) = 0 := by
      have hy := congrArg Prod.snd h
      change a.2 + t * (b.2 - a.2) = a.2 + s * (b.2 - a.2) at hy
      linear_combination hy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hts))).symm

private theorem segment_iff {a b p : ℝ × ℝ} :
    p ∈ SimpleGraph.Segment a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = along a b t := by
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, along, Prod.ext_iff]

private theorem onLine_iff {a b p : ℝ × ℝ} (hab : a ≠ b) :
    det (displacement a b) (displacement a p) = 0 ↔ ∃ t : ℝ, p = along a b t := by
  constructor
  · intro h
    change (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0 at h
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := fun hy =>
        hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      refine ⟨(p.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · change p.1 = a.1 + _ * (b.1 - a.1)
        rw [hx, mul_zero, add_zero]
        have he : (b.2 - a.2) * (p.1 - a.1) = 0 := by rw [hx] at h; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hy)
      · change p.2 = a.2 + (p.2 - a.2) / (b.2 - a.2) * (b.2 - a.2)
        rw [div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · change p.1 = a.1 + (p.1 - a.1) / (b.1 - a.1) * (b.1 - a.1)
        rw [div_mul_cancel₀ _ hx]
        ring
      · change p.2 = a.2 + (p.1 - a.1) / (b.1 - a.1) * (b.2 - a.2)
        field_simp
        linear_combination h
  · rintro ⟨t, rfl⟩
    simp only [det, displacement, along]
    ring

private theorem segment_arithmetic {a b p : ℝ × ℝ} (hab : a ≠ b) :
    p ∈ SimpleGraph.Segment a b ↔
      det (displacement a b) (displacement a p) = 0 ∧
      0 ≤ dot (displacement a p) (displacement a b) ∧
      dot (displacement a p) (displacement a b) ≤ dot (displacement a b) (displacement a b) := by
  have hn : 0 < dot (displacement a b) (displacement a b) := by
    change 0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)
    by_contra! h
    have hx := mul_self_nonneg (b.1 - a.1)
    have hy := mul_self_nonneg (b.2 - a.2)
    have hx' : (b.1 - a.1) * (b.1 - a.1) = 0 := by linarith
    have hy' : (b.2 - a.2) * (b.2 - a.2) = 0 := by linarith
    exact hab (Prod.ext (sub_eq_zero.mp (mul_self_eq_zero.mp hx')).symm
      (sub_eq_zero.mp (mul_self_eq_zero.mp hy')).symm)
  have he (t : ℝ) : dot (displacement a (along a b t)) (displacement a b) =
      t * dot (displacement a b) (displacement a b) := by
    simp only [dot, displacement, along]
    ring
  rw [segment_iff, onLine_iff hab]
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    rw [he]
    exact ⟨⟨t, rfl⟩, mul_nonneg ht0 hn.le, by simpa using mul_le_mul_of_nonneg_right ht1 hn.le⟩
  · rintro ⟨⟨t, rfl⟩, h0, h1⟩
    rw [he] at h0 h1
    refine ⟨t, nonneg_of_mul_nonneg_left h0 hn, ?_, rfl⟩
    apply le_of_mul_le_mul_right _ hn
    simpa only [one_mul] using h1

/-- The numerators and common denominator for the intersection parameters of two lines. -/
private def intersectionData {R : Type*} [Sub R] [Mul R] (a b c d : R × R) : R × R × R :=
  (det (displacement a c) (displacement c d),
    det (displacement a c) (displacement a b), det (displacement a b) (displacement c d))

/-- A strict crossing of two nonparallel lines, with both parameters in `(0, 1)`. -/
private def properCross {R : Type*} [Ring R] [LT R] (a b c d : R × R) : Prop :=
  let (u, v, δ) := intersectionData a b c d
  (0 < u * δ ∧ u * δ < δ * δ) ∧ (0 < v * δ ∧ v * δ < δ * δ)

private theorem cramer {a b c d : ℝ × ℝ} {t s : ℝ}
    (h : along a b t = along c d s) :
    let (u, v, δ) := intersectionData a b c d
    t * δ = u ∧ s * δ = v := by
  have hx : a.1 + t * (b.1 - a.1) = c.1 + s * (d.1 - c.1) := congrArg Prod.fst h
  have hy : a.2 + t * (b.2 - a.2) = c.2 + s * (d.2 - c.2) := congrArg Prod.snd h
  simp only [intersectionData, det, displacement]
  constructor
  · linear_combination (d.2 - c.2) * hx - (d.1 - c.1) * hy
  · linear_combination (b.2 - a.2) * hx - (b.1 - a.1) * hy

private theorem properCross_of_params {a b c d : ℝ × ℝ} {t s : ℝ}
    (h : along a b t = along c d s) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hδ : (intersectionData a b c d).2.2 ≠ 0) :
    properCross a b c d := by
  let data := intersectionData a b c d
  let δ := data.2.2
  let u := data.1
  let v := data.2.1
  obtain ⟨ht, hs⟩ := cramer h
  change t * δ = u at ht
  change s * δ = v at hs
  have hh : 0 < δ * δ := mul_self_pos.mpr hδ
  change (0 < u * δ ∧ u * δ < δ * δ) ∧ (0 < v * δ ∧ v * δ < δ * δ)
  rw [← ht, ← hs, mul_assoc, mul_assoc]
  exact ⟨⟨mul_pos ht₀ hh, by simpa using mul_lt_mul_of_pos_right ht₁ hh⟩,
    ⟨mul_pos hs₀ hh, by simpa using mul_lt_mul_of_pos_right hs₁ hh⟩⟩

private theorem params_of_properCross {a b c d : ℝ × ℝ} (h : properCross a b c d) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧ along a b t = along c d s := by
  let data := intersectionData a b c d
  let δ := data.2.2
  let u := data.1
  let v := data.2.1
  change (0 < u * δ ∧ u * δ < δ * δ) ∧ (0 < v * δ ∧ v * δ < δ * δ) at h
  have hn : δ ≠ 0 := by
    intro he
    simpa [he] using h.1.1
  have hp : 0 < δ * δ := mul_self_pos.mpr hn
  have hparam (w : ℝ) (h₀ : 0 < w * δ) (h₁ : w * δ < δ * δ) :
      0 < w / δ ∧ w / δ < 1 := by
    have he : w / δ * (δ * δ) = w * δ := by rw [← mul_assoc, div_mul_cancel₀ _ hn]
    refine ⟨pos_of_mul_pos_left (he ▸ h₀) hp.le, lt_of_mul_lt_mul_right ?_ hp.le⟩
    simpa only [he, one_mul] using h₁
  obtain ⟨ht₀, ht₁⟩ := hparam u h.1.1 h.1.2
  obtain ⟨hs₀, hs₁⟩ := hparam v h.2.1 h.2.2
  refine ⟨u / δ, v / δ, ht₀, ht₁, hs₀, hs₁, Prod.ext ?_ ?_⟩
  · change a.1 + u / δ * (b.1 - a.1) = c.1 + v / δ * (d.1 - c.1)
    field_simp
    simp only [u, v, δ, data, intersectionData, det, displacement]
    ring
  · change a.2 + u / δ * (b.2 - a.2) = c.2 + v / δ * (d.2 - c.2)
    field_simp
    simp only [u, v, δ, data, intersectionData, det, displacement]
    ring

private theorem along_along (a b : ℝ × ℝ) (u v s : ℝ) :
    along (along a b u) (along a b v) s = along a b (u + s * (v - u)) := by
  apply Prod.ext <;> simp only [along] <;> ring

private theorem between_affine {u v z : ℝ} (h : u < z ∧ z < v ∨ v < z ∧ z < u) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = u + r * (v - u) := by
  rcases h with h | h
  · have hd : 0 < v - u := sub_pos.mpr (h.1.trans h.2)
    refine ⟨(z - u) / (v - u), div_pos (sub_pos.mpr h.1) hd,
      (div_lt_iff₀ hd).2 (by linarith [h.2]), ?_⟩
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  · have hd : 0 < u - v := sub_pos.mpr (h.1.trans h.2)
    refine ⟨(u - z) / (u - v), div_pos (sub_pos.mpr h.2) hd,
      (div_lt_iff₀ hd).2 (by linarith [h.1]), ?_⟩
    rw [show v - u = -(u - v) by ring, mul_neg, div_mul_cancel₀ _ hd.ne']
    ring

private theorem overlapping_intervals {u v t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : u < t ∧ t < v ∨ v < t ∧ t < u) :
    (0 < u ∧ u < 1) ∨ (0 < v ∧ v < 1) ∨
      (u < 0 ∧ 0 < v ∨ v < 0 ∧ 0 < u) ∨
      (u < 1 ∧ 1 < v ∨ v < 1 ∧ 1 < u) ∨
      (u = 0 ∧ v = 1 ∨ v = 0 ∧ u = 1) := by
  obtain h | h := h
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hu, ht₀.trans h.2⟩)))
    · rcases lt_trichotomy v 1 with hv | hv | hv
      · exact Or.inr (Or.inl ⟨ht₀.trans h.2, hv⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
      · exact .inr (.inr (.inr (.inl (.inl ⟨h.1.trans ht₁, hv⟩))))
    · exact Or.inl ⟨hu, h.1.trans ht₁⟩
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hv, ht₀.trans h.2⟩)))
    · rcases lt_trichotomy u 1 with hu | hu | hu
      · exact Or.inl ⟨ht₀.trans h.2, hu⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hu⟩))))
      · exact .inr (.inr (.inr (.inl (.inr ⟨h.1.trans ht₁, hu⟩))))
    · exact Or.inr (Or.inl ⟨hv, h.1.trans ht₁⟩)

private theorem strictly_between_along {u v s : ℝ} (huv : u ≠ v)
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    u < u + s * (v - u) ∧ u + s * (v - u) < v ∨
      v < u + s * (v - u) ∧ u + s * (v - u) < u := by
  have hs : 0 < 1 - s := sub_pos.mpr hs₁
  rcases lt_or_gt_of_ne huv with h | h
  · have hd : 0 < v - u := sub_pos.mpr h
    have h₁ := mul_pos hs₀ hd
    have h₂ := mul_pos hs hd
    left
    constructor <;> linarith
  · have hd : 0 < u - v := sub_pos.mpr h
    have h₁ := mul_pos hs₀ hd
    have h₂ := mul_pos hs hd
    right
    constructor <;> linarith

private theorem interior_ne_endpoints {a b : ℝ × ℝ} (hab : a ≠ b) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) : along a b t ≠ a ∧ along a b t ≠ b := by
  exact ⟨fun h => ht₀.ne' (along_injective hab (h.trans (along_zero a b).symm)),
    fun h => ht₁.ne (along_injective hab (h.trans (along_one a b).symm))⟩

private theorem parallel_impossible {a b c d : ℝ × ℝ} {t s : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (h : along a b t = along c d s) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hδ : (intersectionData a b c d).2.2 = 0)
    (hc : c ∈ SimpleGraph.Segment a b → c = a ∨ c = b)
    (hd : d ∈ SimpleGraph.Segment a b → d = a ∨ d = b)
    (ha : a ∈ SimpleGraph.Segment c d → a = c ∨ a = d)
    (hb : b ∈ SimpleGraph.Segment c d → b = c ∨ b = d)
    (hne : ¬ (a = c ∧ b = d ∨ a = d ∧ b = c)) : False := by
  have hs := (cramer h).2
  change s * (intersectionData a b c d).2.2 = (intersectionData a b c d).2.1 at hs
  rw [hδ, mul_zero] at hs
  have hcLine : det (displacement a b) (displacement a c) = 0 := by
    simp only [intersectionData, det, displacement] at hs ⊢
    linear_combination hs
  have hdLine : det (displacement a b) (displacement a d) = 0 := by
    simp only [intersectionData, det, displacement] at hδ hs ⊢
    linear_combination hδ + hs
  obtain ⟨u, rfl⟩ := (onLine_iff hab).1 hcLine
  obtain ⟨v, rfl⟩ := (onLine_iff hab).1 hdLine
  rw [along_along] at h
  have huv : u ≠ v := fun he => hcd (congrArg (along a b) he)
  have ht := along_injective hab h
  have hi := strictly_between_along huv hs₀ hs₁
  rw [← ht] at hi
  have hmem (r : ℝ) (hr₀ : r ∈ Set.Ioo (0 : ℝ) 1) :
      along a b r ∈ SimpleGraph.Segment a b := segment_iff.2 ⟨r, hr₀.1.le, hr₀.2.le, rfl⟩
  have hin (z : ℝ) (hz : u < z ∧ z < v ∨ v < z ∧ z < u) :
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ along a b z = along (along a b u) (along a b v) r := by
    obtain ⟨r, hr₀, hr₁, he⟩ := between_affine hz
    exact ⟨r, hr₀, hr₁, by rw [along_along, ← he]⟩
  rcases overlapping_intervals ht₀ ht₁ hi with hu | hv | h₀ | h₁ | he
  · exact (hc (hmem u hu)).elim (interior_ne_endpoints hab hu.1 hu.2).1
      (interior_ne_endpoints hab hu.1 hu.2).2
  · exact (hd (hmem v hv)).elim (interior_ne_endpoints hab hv.1 hv.2).1
      (interior_ne_endpoints hab hv.1 hv.2).2
  · obtain ⟨r, hr₀, hr₁, hea⟩ := hin 0 h₀
    rw [along_zero] at hea
    have hh := ha (segment_iff.2 ⟨r, hr₀.le, hr₁.le, hea⟩)
    exact hh.elim
      (fun he => (interior_ne_endpoints hcd hr₀ hr₁).1 (hea.symm.trans he))
      (fun he => (interior_ne_endpoints hcd hr₀ hr₁).2 (hea.symm.trans he))
  · obtain ⟨r, hr₀, hr₁, heb⟩ := hin 1 h₁
    rw [along_one] at heb
    have hh := hb (segment_iff.2 ⟨r, hr₀.le, hr₁.le, heb⟩)
    exact hh.elim
      (fun he => (interior_ne_endpoints hcd hr₀ hr₁).1 (heb.symm.trans he))
      (fun he => (interior_ne_endpoints hcd hr₀ hr₁).2 (heb.symm.trans he))
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [along_zero, along_one] at hne

private theorem pair_eq_iff {α : Type*} {a b c d : α} :
    ({a, b} : Set α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := by
      have hm : a ∈ ({c, d} : Set α) := h ▸ (by simp : a ∈ ({a, b} : Set α))
      simpa using hm
    have hb : b = c ∨ b = d := by
      have hm : b ∈ ({c, d} : Set α) := h ▸ (by simp : b ∈ ({a, b} : Set α))
      simpa using hm
    have hc : c = a ∨ c = b := by
      have hm : c ∈ ({a, b} : Set α) := h.symm ▸ (by simp : c ∈ ({c, d} : Set α))
      simpa using hm
    have hd : d = a ∨ d = b := by
      have hm : d ∈ ({a, b} : Set α) := h.symm ▸ (by simp : d ∈ ({c, d} : Set α))
      simpa using hm
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext z
      simp [or_comm]

/-- The permutation passes exactly when there are no nonincident vertices on edges and no
proper crossings between distinct edges. -/
private theorem drawing_iff {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hf : Function.Injective f) :
    ((∀ ⦃v w x y⦄, G.Adj v w → G.Adj x y → ({v, w} : Set V) ≠ {x, y} →
      SimpleGraph.Segment (f v) (f w) ∩ SimpleGraph.Segment (f x) (f y) ⊆
        ({f v, f w} : Set (ℝ × ℝ)) ∩ {f x, f y}) ∧
      (∀ ⦃v w⦄ u, G.Adj v w → f u ∈ SimpleGraph.Segment (f v) (f w) → u = v ∨ u = w)) ↔
    (∀ ⦃v w⦄ u, G.Adj v w → f u ∈ SimpleGraph.Segment (f v) (f w) → u = v ∨ u = w) ∧
      (∀ ⦃v w x y⦄, G.Adj v w → G.Adj x y → ({v, w} : Set V) ≠ {x, y} →
        ¬ properCross (f v) (f w) (f x) (f y)) := by
  constructor
  · rintro ⟨hcross, hvertices⟩
    refine ⟨hvertices, ?_⟩
    intro v w x y hvw hxy hne h
    obtain ⟨t, s, ht₀, ht₁, hs₀, hs₁, he⟩ := params_of_properCross h
    have hm := hcross hvw hxy hne
      ⟨segment_iff.2 ⟨t, ht₀.le, ht₁.le, rfl⟩, segment_iff.2 ⟨s, hs₀.le, hs₁.le, he⟩⟩
    have hends : along (f v) (f w) t = f v ∨ along (f v) (f w) t = f w := by
      simpa using hm.1
    exact hends.elim (interior_ne_endpoints (fun h => hvw.ne (hf h)) ht₀ ht₁).1
      (interior_ne_endpoints (fun h => hvw.ne (hf h)) ht₀ ht₁).2
  · rintro ⟨hvertices, hcross⟩
    refine ⟨?_, hvertices⟩
    intro v w x y hvw hxy hne p hp
    have hab : f v ≠ f w := fun h => hvw.ne (hf h)
    have hcd : f x ≠ f y := fun h => hxy.ne (hf h)
    have hends {j k l : V} (hj : G.Adj k l)
        (hpj : f j ∈ SimpleGraph.Segment (f k) (f l)) : f j = f k ∨ f j = f l :=
      (hvertices j hj hpj).imp (congrArg f) (congrArg f)
    by_cases hp₁ : p = f v ∨ p = f w
    · refine ⟨by simpa using hp₁, ?_⟩
      rcases hp₁ with rfl | rfl
      · simpa using hends hxy hp.2
      · simpa using hends hxy hp.2
    by_cases hp₂ : p = f x ∨ p = f y
    · exfalso
      apply hp₁
      rcases hp₂ with rfl | rfl
      · exact hends hvw hp.1
      · exact hends hvw hp.1
    obtain ⟨t, ht₀, ht₁, he⟩ := segment_iff.1 hp.1
    obtain ⟨s, hs₀, hs₁, he'⟩ := segment_iff.1 hp.2
    have ht₀' : 0 < t := lt_of_le_of_ne ht₀ fun h =>
      hp₁ (Or.inl (by simpa only [← h, along_zero] using he))
    have ht₁' : t < 1 := lt_of_le_of_ne ht₁ fun h =>
      hp₁ (Or.inr (by simpa only [h, along_one] using he))
    have hs₀' : 0 < s := lt_of_le_of_ne hs₀ fun h =>
      hp₂ (Or.inl (by simpa only [← h, along_zero] using he'))
    have hs₁' : s < 1 := lt_of_le_of_ne hs₁ fun h =>
      hp₂ (Or.inr (by simpa only [h, along_one] using he'))
    have hi := he.symm.trans he'
    exfalso
    by_cases hδ : (intersectionData (f v) (f w) (f x) (f y)).2.2 = 0
    · refine parallel_impossible hab hcd hi ht₀' ht₁' hs₀' hs₁' hδ
        (hends hvw) (hends hvw) (hends hxy) (hends hxy) ?_
      intro h
      exact hne (pair_eq_iff.2 (by simpa only [hf.eq_iff] using h))
    · exact hcross hvw hxy hne (properCross_of_params hi ht₀' ht₁' hs₀' hs₁' hδ)

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit unframeBits unframeBits_encode)
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool

/-- A polynomial-time reader of a field of a (possibly noncanonical) encoding. -/
private structure Reader (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  val : α → β
  run : Bits → Bits
  poly : IsPolyTime run
  correct : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (val a)

/-- A polynomial-time test of a predicate on decodable inputs. -/
private structure Test (α : Type) [BitstringEncoding α] where
  holds : α → Prop
  run : Bits → Bool
  poly : IsPolyTime run
  correct : ∀ {s a}, bitDecode s = some a → (run s = true ↔ holds a)

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) := by
  have he : (firstFrame ∘ delimit : Bits → Bits) = id := by
    funext s
    simpa only [Function.comp_apply, id_eq, List.append_nil] using firstFrame_delimit s []
  rw [← he]
  exact polyDelimit.comp polyFirstFrame

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reader.self : Reader α α where
  val := id
  run := id
  poly := polyIdentity
  correct := id

private def Reader.constant (b : β) : Reader α β where
  val := fun _ => b
  run := fun _ => bitEncode b
  poly := polyConst _
  correct _ := bitDecode_bitEncode _

private def Reader.left (r : Reader α (β × γ)) : Reader α β where
  val a := (r.val a).1
  run s := firstFrame (r.run s)
  poly := r.poly.comp polyFirstFrame
  correct h := (decode_pair_fields (r.correct h)).1

private def Reader.right (r : Reader α (β × γ)) : Reader α γ where
  val a := (r.val a).2
  run s := afterFrame (r.run s)
  poly := r.poly.comp polyAfterFrame
  correct h := (decode_pair_fields (r.correct h)).2

private theorem decoded_pack {a : α} {b : β} {s t : Bits}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) =>
      match bitDecode (α := α) p, bitDecode (α := β) r with
      | some x, some y => some (x, y)
      | _, _ => none) = _
  simp [hs, ht]

private def Reader.atIndex (rs : Reader α (List β)) (j : Reader α ℕ) (b : β) :
    Reader α β where
  val a := (rs.val a).getD (j.val a) b
  run s := if frameLt (j.run s) (rs.run s) then frameAt (j.run s) (rs.run s) else bitEncode b
  poly := polyIte (polyFrameLt j.poly rs.poly) (polyFrameAt j.poly rs.poly) (polyConst _)
  correct h := by
    have hj : decodeNat (j.run _) = j.val _ := Option.some.inj (j.correct h)
    rw [frameLt_decode (rs.correct h), hj]
    split
    · rename_i hlt
      have hj' : decodeNat (j.run _) < (rs.val _).length := hj.symm ▸ of_decide_eq_true hlt
      simpa only [hj, List.getD_eq_getElem _ _ (of_decide_eq_true hlt)] using
        (frameAt_decode (rs.correct h) hj')
    · rename_i hge
      rw [List.getD_eq_default _ _ (by simpa using hge)]
      exact bitDecode_bitEncode _

private def Reader.add (r q : Reader α ℕ) : Reader α ℕ where
  val a := r.val a + q.val a
  run s := encodeNat (decodeNat (r.run s) + decodeNat (q.run s))
  poly := polyEncodeAdd r.poly q.poly
  correct h := by
    rw [(Option.some.inj (r.correct h) : decodeNat _ = _),
      (Option.some.inj (q.correct h) : decodeNat _ = _)]
    exact bitDecode_bitEncode _

private def Reader.mul (r q : Reader α ℕ) : Reader α ℕ where
  val a := r.val a * q.val a
  run s := encodeNat (decodeNat (r.run s) * decodeNat (q.run s))
  poly := polyEncodeMul r.poly q.poly
  correct h := by
    rw [(Option.some.inj (r.correct h) : decodeNat _ = _),
      (Option.some.inj (q.correct h) : decodeNat _ = _)]
    exact bitDecode_bitEncode _

private def Test.and (p q : Test α) : Test α where
  holds a := p.holds a ∧ q.holds a
  run s := p.run s && q.run s
  poly := combine Bool.and p.poly q.poly
  correct h := by simp [p.correct h, q.correct h]

private def Test.or (p q : Test α) : Test α where
  holds a := p.holds a ∨ q.holds a
  run s := p.run s || q.run s
  poly := combine Bool.or p.poly q.poly
  correct h := by simp [p.correct h, q.correct h]

private def Test.not (p : Test α) : Test α where
  holds a := ¬p.holds a
  run s := !p.run s
  poly := polyNotB p.poly
  correct h := by simp only [Bool.not_eq_true', ← Bool.not_eq_true, p.correct h]

private def Test.imp (p q : Test α) : Test α where
  holds a := p.holds a → q.holds a
  run s := !p.run s || q.run s
  poly := combine Bool.or (polyNotB p.poly) q.poly
  correct h := by
    classical
    simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, p.correct h,
      q.correct h, imp_iff_not_or]

private def Test.eqNat (r q : Reader α ℕ) : Test α where
  holds a := r.val a = q.val a
  run s := decide (decodeNat (r.run s) = decodeNat (q.run s))
  poly := polyNatEq r.poly q.poly
  correct h := by
    rw [(Option.some.inj (r.correct h) : decodeNat _ = _),
      (Option.some.inj (q.correct h) : decodeNat _ = _), decide_eq_true_eq]

private def Test.ltNat (r q : Reader α ℕ) : Test α where
  holds a := r.val a < q.val a
  run s := decide (decodeNat (r.run s) < decodeNat (q.run s))
  poly := polyNatLt r.poly q.poly
  correct h := by
    rw [(Option.some.inj (r.correct h) : decodeNat _ = _),
      (Option.some.inj (q.correct h) : decodeNat _ = _), decide_eq_true_eq]

private def Test.count (r : Reader α ℕ) (q : Reader α (List β)) : Test α where
  holds a := (q.val a).length = r.val a
  run s := frameCountEq (r.run s) (q.run s)
  poly := polyFrameCountEq r.poly q.poly
  correct h := by
    rw [frameCountEq_decode (q.correct h),
      (Option.some.inj (r.correct h) : decodeNat _ = _), decide_eq_true_eq]

private def Test.all (r : Reader α (List β)) (q : Test (α × β)) : Test α where
  holds a := ∀ b ∈ r.val a, q.holds (a, b)
  run s := allF (fun x b => q.run (delimit x ++ b)) s (r.run s)
  poly := by
    refine polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp q.poly) polyIdentity r.poly
  correct {s a} h := by
    classical
    rw [allF_decode (Q := fun b => decide (q.holds (a, b))) (r.correct h)]
    · simp only [List.all_eq_true, decide_eq_true_eq]
    · intro b v hb
      apply Bool.eq_iff_iff.2
      simpa only [decide_eq_true_eq] using q.correct (decoded_pack h hb)

private def Test.any (r : Reader α (List β)) (q : Test (α × β)) : Test α where
  holds a := ∃ b ∈ r.val a, q.holds (a, b)
  run s := anyF (fun x b => q.run (delimit x ++ b)) s (r.run s)
  poly := by
    refine polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp q.poly) polyIdentity r.poly
  correct {s a} h := by
    classical
    rw [anyF_decode (Q := fun b => decide (q.holds (a, b))) (r.correct h)]
    · simp only [List.any_eq_true, decide_eq_true_eq]
    · intro b v hb
      apply Bool.eq_iff_iff.2
      simpa only [decide_eq_true_eq] using q.correct (decoded_pack h hb)

/-- A signed integer is read as the difference of two natural numbers. -/
private abbrev Signed (α : Type) [BitstringEncoding α] := Reader α ℕ × Reader α ℕ

private def Signed.val (x : Signed α) (a : α) : ℤ := (x.1.val a : ℤ) - x.2.val a

private def Signed.zero : Signed α := (Reader.constant 0, Reader.constant 0)

private instance instAddSigned : Add (Signed α) where
  add x y := (x.1.add y.1, x.2.add y.2)

private instance instSubSigned : Sub (Signed α) where
  sub x y := (x.1.add y.2, x.2.add y.1)

private instance instMulSigned : Mul (Signed α) where
  mul x y := ((x.1.mul y.1).add (x.2.mul y.2), (x.1.mul y.2).add (x.2.mul y.1))

@[simp] private theorem Signed.val_zero (a : α) : Signed.zero.val a = 0 := by
  simp [Signed.zero, Signed.val, Reader.constant]

@[simp] private theorem Signed.val_add (x y : Signed α) (a : α) :
    (x + y).val a = x.val a + y.val a := by
  change ((x.1.val a + y.1.val a : ℕ) : ℤ) - ((x.2.val a + y.2.val a : ℕ) : ℤ) = _
  unfold Signed.val
  push_cast
  ring

@[simp] private theorem Signed.val_sub (x y : Signed α) (a : α) :
    (x - y).val a = x.val a - y.val a := by
  change ((x.1.val a + y.2.val a : ℕ) : ℤ) - ((x.2.val a + y.1.val a : ℕ) : ℤ) = _
  unfold Signed.val
  push_cast
  ring

@[simp] private theorem Signed.val_mul (x y : Signed α) (a : α) :
    (x * y).val a = x.val a * y.val a := by
  change ((x.1.val a * y.1.val a + x.2.val a * y.2.val a : ℕ) : ℤ) -
    ((x.1.val a * y.2.val a + x.2.val a * y.1.val a : ℕ) : ℤ) = _
  unfold Signed.val
  push_cast
  ring

private def Test.eqInt (x y : Signed α) : Test α :=
  eqNat (x.1.add y.2) (y.1.add x.2)

private def Test.ltInt (x y : Signed α) : Test α :=
  ltNat (x.1.add y.2) (y.1.add x.2)

private def Test.leInt (x y : Signed α) : Test α :=
  (ltInt y x).not

@[simp] private theorem Test.holds_eqInt (x y : Signed α) (a : α) :
    (eqInt x y).holds a ↔ x.val a = y.val a := by
  change x.1.val a + y.2.val a = y.1.val a + x.2.val a ↔ _
  unfold Signed.val
  omega

@[simp] private theorem Test.holds_ltInt (x y : Signed α) (a : α) :
    (ltInt x y).holds a ↔ x.val a < y.val a := by
  change x.1.val a + y.2.val a < y.1.val a + x.2.val a ↔ _
  unfold Signed.val
  omega

@[simp] private theorem Test.holds_leInt (x y : Signed α) (a : α) :
    (leInt x y).holds a ↔ x.val a ≤ y.val a := by
  change ¬(ltInt y x).holds a ↔ _
  simp

private def Reader.through (r : Reader β γ) (q : Reader α β) : Reader α γ where
  val a := r.val (q.val a)
  run s := r.run (q.run s)
  poly := q.poly.comp r.poly
  correct h := r.correct (q.correct h)

private def Test.every (r : Reader α (List β))
    (q : Reader (α × β) α → Reader (α × β) β → Test (α × β)) : Test α :=
  all r (q Reader.self.left Reader.self.right)

private def Test.someOf (r : Reader α (List β))
    (q : Reader (α × β) α → Reader (α × β) β → Test (α × β)) : Test α :=
  any r (q Reader.self.left Reader.self.right)

/-- The values in the list are exactly the integers from zero up to the given bound. -/
private def Covers (n : ℕ) (l : List ℕ) : Prop := ∀ k, k ∈ l ↔ k < n

private def Test.covers (n : Reader α ℕ) (l : Reader α (List ℕ)) : Test α :=
  ((eqNat n (Reader.constant 0)).or
    (someOf l fun _ j => eqNat j (Reader.constant 0))).and
  (every l fun ctx j =>
    (ltNat j (n.through ctx)).and
      ((ltNat (j.add (Reader.constant 1)) (n.through ctx)).imp
        (someOf (l.through ctx) fun ctx' k =>
          eqNat k ((j.through ctx').add (Reader.constant 1)))))

@[simp] private theorem Test.holds_covers (n : Reader α ℕ) (l : Reader α (List ℕ)) (a : α) :
    (covers n l).holds a ↔ Covers (n.val a) (l.val a) := by
  change ((n.val a = 0 ∨ (∃ j ∈ l.val a, j = 0)) ∧
      ∀ j ∈ l.val a, j < n.val a ∧
        (j + 1 < n.val a → ∃ k ∈ l.val a, k = j + 1)) ↔ _
  constructor
  · rintro ⟨h₀, hs⟩ k
    refine ⟨fun hk => (hs k hk).1, ?_⟩
    induction k with
    | zero =>
      intro hp
      obtain h | ⟨j, hj, rfl⟩ := h₀
      · omega
      · exact hj
    | succ k ih =>
      intro hk
      obtain ⟨j, hj, rfl⟩ := (hs k (ih (by omega))).2 hk
      exact hj
  · intro h
    refine ⟨?_, fun j hj => ⟨(h j).1 hj, fun hk => ⟨j + 1, (h (j + 1)).2 hk, rfl⟩⟩⟩
    by_cases he : n.val a = 0
    · exact Or.inl he
    · exact Or.inr ⟨0, (h 0).2 (Nat.pos_of_ne_zero he), rfl⟩

private abbrev EncodedPoint := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev EncodedEdge := ℕ × ℕ

private def Reader.asPoint (r : Reader α EncodedPoint) : Signed α × Signed α :=
  ((r.left.left, r.left.right), (r.right.left, r.right.right))

private def Test.pointNe (r q : Reader α EncodedPoint) : Test α :=
  ((eqInt r.asPoint.1 q.asPoint.1).and (eqInt r.asPoint.2 q.asPoint.2)).not

@[simp] private theorem Test.holds_pointNe (r q : Reader α EncodedPoint) (a : α) :
    (pointNe r q).holds a ↔ point (r.val a) ≠ point (q.val a) := by
  change ¬ ((eqInt _ _).holds a ∧ (eqInt _ _).holds a) ↔ ¬ point (r.val a) = point (q.val a)
  simp only [holds_eqInt]
  have heq : point (r.val a) = point (q.val a) ↔
      (point (r.val a)).1 = (point (q.val a)).1 ∧
        (point (r.val a)).2 = (point (q.val a)).2 := Prod.ext_iff
  exact not_congr heq.symm

private def Test.onSegment (a b p : Reader α EncodedPoint) : Test α :=
  let u := displacement a.asPoint b.asPoint
  let v := displacement a.asPoint p.asPoint
  ((eqInt (det u v) Signed.zero).and (leInt Signed.zero (dot v u))).and
    (leInt (dot v u) (dot u u))

private def realPoint (p : EncodedPoint) : ℝ × ℝ := ((point p).1, (point p).2)

private theorem Test.holds_onSegment (a b p : Reader α EncodedPoint) (w : α)
    (hab : realPoint (a.val w) ≠ realPoint (b.val w)) :
    (onSegment a b p).holds w ↔
      realPoint (p.val w) ∈ SimpleGraph.Segment (realPoint (a.val w)) (realPoint (b.val w)) := by
  let u := displacement a.asPoint b.asPoint
  let v := displacement a.asPoint p.asPoint
  change (((eqInt (det u v) Signed.zero).holds w ∧
      (leInt Signed.zero (dot v u)).holds w) ∧ (leInt (dot v u) (dot u u)).holds w) ↔ _
  rw [segment_arithmetic hab, holds_eqInt, holds_leInt, holds_leInt]
  simp only [u, v, det, displacement, dot, Signed.val_sub, Signed.val_mul, Signed.val_add,
    Signed.val_zero, and_assoc, realPoint]
  norm_cast

private def Test.cross (a b c d : Reader α EncodedPoint) : Test α :=
  let data := intersectionData a.asPoint b.asPoint c.asPoint d.asPoint
  let δ := data.2.2
  let inRange (z : Signed α) :=
    (ltInt Signed.zero (z * δ)).and (ltInt (z * δ) (δ * δ))
  (inRange data.1).and (inRange data.2.1)

private theorem Test.holds_cross (a b c d : Reader α EncodedPoint) (w : α) :
    (cross a b c d).holds w ↔
      properCross (realPoint (a.val w)) (realPoint (b.val w))
        (realPoint (c.val w)) (realPoint (d.val w)) := by
  let data := intersectionData a.asPoint b.asPoint c.asPoint d.asPoint
  let δ := data.2.2
  change (((ltInt Signed.zero (data.1 * δ)).holds w ∧
      (ltInt (data.1 * δ) (δ * δ)).holds w) ∧
    ((ltInt Signed.zero (data.2.1 * δ)).holds w ∧
      (ltInt (data.2.1 * δ) (δ * δ)).holds w)) ↔ _
  simp only [holds_ltInt, properCross, data, δ, intersectionData, det, displacement,
    Signed.val_sub, Signed.val_mul, Signed.val_zero, realPoint]
  norm_cast

private def Test.adjacent (edges : Reader α (List EncodedEdge)) (v w : Reader α ℕ) : Test α :=
  (eqNat v w).not.and (someOf edges fun ctx e =>
    ((eqNat (v.through ctx) e.left).and (eqNat (w.through ctx) e.right)).or
    ((eqNat (v.through ctx) e.right).and (eqNat (w.through ctx) e.left)))

private def Test.sameEdge (v w x y : Reader α ℕ) : Test α :=
  ((eqNat v x).and (eqNat w y)).or ((eqNat v y).and (eqNat w x))

/-- A certificate contains the point count, permutation, edge count, and edge indices. -/
private abbrev Certificate := ℕ × List ℕ × ℕ × List ℕ
private abbrev Input := PointSetEmbeddabilityInstance × Certificate

private def pointCount (r : Reader α Input) : Reader α ℕ := r.right.left
private def permutation (r : Reader α Input) : Reader α (List ℕ) := r.right.right.left
private def edgeCount (r : Reader α Input) : Reader α ℕ := r.right.right.right.left
private def edgeIndices (r : Reader α Input) : Reader α (List ℕ) := r.right.right.right.right
private def graphEdges (r : Reader α Input) : Reader α (List EncodedEdge) := r.left.left
private def graphPoints (r : Reader α Input) : Reader α (List EncodedPoint) := r.left.right

private def edgeAt (r : Reader α Input) (j : Reader α ℕ) : Reader α EncodedEdge :=
  (graphEdges r).atIndex j (0, 0)

private def pointAt (r : Reader α Input) (j : Reader α ℕ) : Reader α EncodedPoint :=
  (graphPoints r).atIndex j ((0, 0), (0, 0))

private def placedPoint (r : Reader α Input) (j : Reader α ℕ) : Reader α EncodedPoint :=
  pointAt r ((permutation r).atIndex j 0)

private def countsAndRanges : Test Input :=
  let r : Reader Input Input := Reader.self
  (Test.count (pointCount r) (graphPoints r)).and
    ((Test.count (pointCount r) (permutation r)).and
    ((Test.count (edgeCount r) (graphEdges r)).and
    ((Test.covers (pointCount r) (permutation r)).and
      (Test.covers (edgeCount r) (edgeIndices r)))))

private theorem countsAndRanges_spec (i : PointSetEmbeddabilityInstance)
    (n : ℕ) (f : List ℕ) (m : ℕ) (es : List ℕ) :
    countsAndRanges.holds (i, n, f, m, es) ↔
      i.2.length = n ∧ f.length = n ∧ i.1.length = m ∧ Covers n f ∧ Covers m es := by
  change (_ ∧ _ ∧ _ ∧ (Test.covers _ _).holds _ ∧ (Test.covers _ _).holds _) ↔ _
  rw [Test.holds_covers, Test.holds_covers]
  rfl

private def distinctPoints : Test Input :=
  Test.every (permutation (Reader.self : Reader Input Input)) fun r j =>
    Test.every (permutation r) fun ctx k =>
      let j := j.through ctx
      let r := r.through ctx
      (Test.eqNat j k).or (Test.pointNe (pointAt r j) (pointAt r k))

private def validEdges : Test Input :=
  Test.every (edgeIndices (Reader.self : Reader Input Input)) fun r j =>
    let e := edgeAt r j
    let ns := pointCount r
    ((Test.ltNat e.left ns).and (Test.ltNat e.right ns)).and
      ((Test.eqNat e.left e.right).not.and
        (Test.every (edgeIndices r) fun ctx k =>
          let r := r.through ctx
          let e := e.through ctx
          let f := edgeAt r k
          ((Test.eqNat (j.through ctx) k).or
            ((Test.eqNat e.left f.left).and (Test.eqNat e.right f.right)).not).and
          ((Test.eqNat e.left f.right).and (Test.eqNat e.right f.left)).not))

private def vertexTest : Test Input :=
  Test.every (permutation (Reader.self : Reader Input Input)) fun r v =>
    Test.every (permutation r) fun ctx w =>
      let v := v.through ctx
      let r := r.through ctx
      (Test.adjacent (graphEdges r) v w).imp
        (Test.every (permutation r) fun ctx' u =>
          let v := v.through ctx'
          let w := w.through ctx'
          let r := r.through ctx'
          ((Test.eqNat u v).or (Test.eqNat u w)).or
            (Test.onSegment (placedPoint r v) (placedPoint r w) (placedPoint r u)).not)

private def crossingTest : Test Input :=
  Test.every (permutation (Reader.self : Reader Input Input)) fun r v =>
    Test.every (permutation r) fun ctx w =>
      let v := v.through ctx
      let r := r.through ctx
      (Test.adjacent (graphEdges r) v w).imp
        (Test.every (permutation r) fun ctx' x =>
          let r := r.through ctx'
          let v := v.through ctx'
          let w := w.through ctx'
          Test.every (permutation r) fun ctx'' y =>
            let r := r.through ctx''
            let v := v.through ctx''
            let w := w.through ctx''
            let x := x.through ctx''
            (Test.adjacent (graphEdges r) x y).imp
              ((Test.sameEdge v w x y).or
                (Test.cross (placedPoint r v) (placedPoint r w)
                  (placedPoint r x) (placedPoint r y)).not))

private def check : Test Input :=
  countsAndRanges.and (distinctPoints.and (validEdges.and (vertexTest.and crossingTest)))

private theorem covers_fin {n : ℕ} {l : List ℕ} (h : Covers n l) (j : Fin n) :
    j.val ∈ l := (h j).2 j.isLt

private theorem distinctPoints_spec (i : PointSetEmbeddabilityInstance) {f es : List ℕ} {m : ℕ}
    (hf : Covers i.2.length f) :
    distinctPoints.holds (i, i.2.length, f, m, es) ↔ (i.2.map point).Nodup := by
  change (∀ j ∈ f, ∀ k ∈ f, j = k ∨ (Test.pointNe _ _).holds _) ↔ _
  simp only [Test.holds_pointNe]
  change (∀ j ∈ f, ∀ k ∈ f,
      j = k ∨ point (i.2.getD j _) ≠ point (i.2.getD k _)) ↔ _
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h j k he
    have hj : j.val < i.2.length := by simpa using j.isLt
    have hk : k.val < i.2.length := by simpa using k.isLt
    have hh := h j ((hf j).2 hj) k ((hf k).2 hk)
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hh
    have he' : point i.2[j.val] = point i.2[k.val] := by simpa only [List.getElem_map] using he
    exact Fin.ext (hh.resolve_right fun hne => hne he')
  · intro h j hj k hk
    have hj' := (hf j).1 hj
    have hk' := (hf k).1 hk
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']
    by_cases he : point i.2[j] = point i.2[k]
    · exact Or.inl (congrArg Fin.val (h
        (a₁ := ⟨j, by simpa using hj'⟩) (a₂ := ⟨k, by simpa using hk'⟩)
        (by simpa only [List.getElem_map] using he)))
    · exact Or.inr he

private theorem validEdges_spec (i : PointSetEmbeddabilityInstance) {f es : List ℕ}
    (he : Covers i.1.length es) :
    validEdges.holds (i, i.2.length, f, i.1.length, es) ↔
      i.1.Nodup ∧ ∀ e ∈ i.1,
        e.1 < i.2.length ∧ e.2 < i.2.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.1 := by
  let get (j : ℕ) := i.1.getD j (0, 0)
  change (∀ j ∈ es, ((get j).1 < i.2.length ∧ (get j).2 < i.2.length) ∧
      (get j).1 ≠ (get j).2 ∧ ∀ k ∈ es,
        (j = k ∨ ¬ ((get j).1 = (get k).1 ∧ (get j).2 = (get k).2)) ∧
        ¬ ((get j).1 = (get k).2 ∧ (get j).2 = (get k).1)) ↔ _
  have hget (j : Fin i.1.length) : get j = i.1[j.val] :=
    List.getD_eq_getElem _ _ j.isLt
  have hmem (j : Fin i.1.length) : get j ∈ i.1 := by
    rw [hget]
    exact List.getElem_mem _
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j k hjk
      have hjk' : get j = get k := by simpa only [hget] using hjk
      have hp := (h j (covers_fin he j)).2.2 k (covers_fin he k)
      exact Fin.ext (hp.1.resolve_right fun hNe =>
        hNe ⟨congrArg Prod.fst hjk', congrArg Prod.snd hjk'⟩)
    · intro e hm
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hm
      let v : Fin i.1.length := ⟨j, hj⟩
      have hv : get v = e := (hget v).trans hje
      have hp := h v (covers_fin he v)
      rw [hv] at hp
      refine ⟨hp.1.1, hp.1.2, hp.2.1, ?_⟩
      intro hm'
      obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 hm'
      let w : Fin i.1.length := ⟨k, hk⟩
      have hw : get w = (e.2, e.1) := (hget w).trans hke
      exact (hp.2.2 w (covers_fin he w)).2 (by simp [hw])
  · rintro ⟨hnd, hw⟩ j hj
    let v : Fin i.1.length := ⟨j, (he j).1 hj⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw (get v) (hmem v)
    refine ⟨⟨h₁, h₂⟩, h₃, ?_⟩
    intro k hk
    let w : Fin i.1.length := ⟨k, (he k).1 hk⟩
    refine ⟨or_iff_not_imp_left.2 (fun hjk => ?_), ?_⟩
    · intro heq
      have hp : get v = get w := Prod.ext heq.1 heq.2
      have hEq : i.1[v.val] = i.1[w.val] := by simpa only [hget] using hp
      have hvw : v = w := hnd hEq
      exact hjk (congrArg Fin.val hvw)
    · intro hrev
      apply h₄
      have hEq : ((get v).2, (get v).1) = get w := Prod.ext hrev.2 hrev.1
      rw [hEq]
      exact hmem w

private theorem position_injective {i : PointSetEmbeddabilityInstance}
    (h : (i.2.map point).Nodup) : Function.Injective (position i) := by
  intro j k he
  have hx : ((point (i.2.get j)).1 : ℝ) = ((point (i.2.get k)).1 : ℝ) := congrArg Prod.fst he
  have hy : ((point (i.2.get j)).2 : ℝ) = ((point (i.2.get k)).2 : ℝ) := congrArg Prod.snd he
  have he' : point (i.2.get j) = point (i.2.get k) :=
    Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
  have hinj := List.nodup_iff_injective_getElem.mp h
  let j' : Fin (i.2.map point).length := ⟨j, by simp⟩
  let k' : Fin (i.2.map point).length := ⟨k, by simp⟩
  have hEq : j' = k' := hinj (by simpa only [List.get_eq_getElem, List.getElem_map] using he')
  exact Fin.ext (congrArg (fun j' : Fin (i.2.map point).length => j'.val) hEq)

private theorem Test.holds_adjacent (r : Reader α (List EncodedEdge)) (v w : Reader α ℕ)
    (a : α) : (adjacent r v w).holds a ↔
      v.val a ≠ w.val a ∧
        ((v.val a, w.val a) ∈ r.val a ∨ (w.val a, v.val a) ∈ r.val a) := by
  change (v.val a ≠ w.val a ∧ (∃ e ∈ r.val a,
    (v.val a = e.1 ∧ w.val a = e.2) ∨ (v.val a = e.2 ∧ w.val a = e.1))) ↔ _
  constructor
  · rintro ⟨hne, e, hm, h | h⟩
    · have he : (v.val a, w.val a) = e := Prod.ext h.1 h.2
      exact ⟨hne, Or.inl (he.symm ▸ hm)⟩
    · have he : (w.val a, v.val a) = e := Prod.ext h.2 h.1
      exact ⟨hne, Or.inr (he.symm ▸ hm)⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, _, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem Test.holds_adjacent_fin (i : PointSetEmbeddabilityInstance)
    (r : Reader α (List EncodedEdge)) (v w : Reader α ℕ)
    (a : α) (x y : Fin i.2.length) (hr : r.val a = i.1)
    (hv : v.val a = x.val) (hw : w.val a = y.val) :
    (adjacent r v w).holds a ↔ (Graph i).Adj x y := by
  rw [holds_adjacent, hr, hv, hw, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [Fin.val_ne_iff]

private theorem placedPoint_eq {i : PointSetEmbeddabilityInstance} {f : List ℕ}
    {m : ℕ} {es : List ℕ} {σ : Fin i.2.length ≃ Fin i.2.length}
    (hσ : ∀ j : Fin i.2.length, f.getD j.val 0 = (σ j).val)
    {r : Reader α Input} {q : Reader α ℕ} {a : α} {j : Fin i.2.length}
    (hr : r.val a = (i, i.2.length, f, m, es)) (hq : q.val a = j.val) :
    realPoint ((placedPoint r q).val a) = position i (σ j) := by
  change realPoint ((r.val a).1.2.getD
    ((r.val a).2.2.1.getD (q.val a) 0) _) = position i (σ j)
  rw [hr, hq]
  change realPoint (i.2.getD (f.getD j.val 0) _) = position i (σ j)
  rw [hσ j, List.getD_eq_getElem _ _ (σ j).isLt]
  rfl

private theorem vertexTest_spec (i : PointSetEmbeddabilityInstance) {f es : List ℕ} {m : ℕ}
    (hf : Covers i.2.length f) (hi : Function.Injective (position i))
    {σ : Fin i.2.length ≃ Fin i.2.length}
    (hσ : ∀ j : Fin i.2.length, f.getD j.val 0 = (σ j).val) :
    vertexTest.holds (i, i.2.length, f, m, es) ↔
      ∀ ⦃v w⦄ u, (Graph i).Adj v w →
        position i (σ u) ∈ SimpleGraph.Segment (position i (σ v)) (position i (σ w)) →
          u = v ∨ u = w := by
  change (∀ v ∈ f, ∀ w ∈ f, (Test.adjacent _ _ _).holds _ →
    ∀ u ∈ f, (u = v ∨ u = w) ∨ ¬ (Test.onSegment _ _ _).holds _) ↔ _
  have adj (v w : Fin i.2.length) :
      (Test.adjacent (graphEdges Reader.self.left.left) Reader.self.left.right
        Reader.self.right).holds (((i, i.2.length, f, m, es), v.val), w.val) ↔
      (Graph i).Adj v w :=
    Test.holds_adjacent_fin i _ _ _ _ v w rfl rfl rfl
  have seg (v w u : Fin i.2.length) (hvw : (Graph i).Adj v w) :
      (Test.onSegment
        (placedPoint (Reader.self.left.left.left) (Reader.self.left.left.right))
        (placedPoint (Reader.self.left.left.left) (Reader.self.left.right))
        (placedPoint (Reader.self.left.left.left) Reader.self.right)).holds
        ((((i, i.2.length, f, m, es), v.val), w.val), u.val) ↔
      position i (σ u) ∈ SimpleGraph.Segment (position i (σ v)) (position i (σ w)) := by
    rw [Test.holds_onSegment] <;>
      rw [placedPoint_eq hσ rfl (rfl : _ = v.val), placedPoint_eq hσ rfl (rfl : _ = w.val)]
    · rw [placedPoint_eq hσ rfl (rfl : _ = u.val)]
    · exact fun he => hvw.ne (σ.injective (hi he))
  constructor
  · intro h v w u hvw hu
    have hh := h v (covers_fin hf v) w (covers_fin hf w)
      ((adj v w).2 hvw) u (covers_fin hf u)
    exact (hh.resolve_right (fun hn => hn ((seg v w u hvw).2 hu))).imp Fin.ext Fin.ext
  · intro h v hv w hw ha u hu
    let v' : Fin i.2.length := ⟨v, (hf v).1 hv⟩
    let w' : Fin i.2.length := ⟨w, (hf w).1 hw⟩
    let u' : Fin i.2.length := ⟨u, (hf u).1 hu⟩
    have hvw := (adj v' w').1 ha
    by_cases hs : position i (σ u') ∈ SimpleGraph.Segment (position i (σ v')) (position i (σ w'))
    · exact Or.inl ((h u' hvw hs).imp (congrArg Fin.val) (congrArg Fin.val))
    · exact Or.inr fun hn => hs ((seg v' w' u' hvw).1 hn)

private theorem crossingTest_spec (i : PointSetEmbeddabilityInstance) {f es : List ℕ} {m : ℕ}
    (hf : Covers i.2.length f) {σ : Fin i.2.length ≃ Fin i.2.length}
    (hσ : ∀ j : Fin i.2.length, f.getD j.val 0 = (σ j).val) :
    crossingTest.holds (i, i.2.length, f, m, es) ↔
      ∀ ⦃v w x y⦄, (Graph i).Adj v w → (Graph i).Adj x y →
        ({v, w} : Set (Fin i.2.length)) ≠ {x, y} →
        ¬ properCross (position i (σ v)) (position i (σ w))
          (position i (σ x)) (position i (σ y)) := by
  change (∀ v ∈ f, ∀ w ∈ f, (Test.adjacent _ _ _).holds _ →
    ∀ x ∈ f, ∀ y ∈ f, (Test.adjacent _ _ _).holds _ →
    (v = x ∧ w = y ∨ v = y ∧ w = x) ∨ ¬ (Test.cross _ _ _ _).holds _) ↔ _
  simp_rw [Test.holds_cross]
  have adj₁ (v w : Fin i.2.length) :
      (Test.adjacent (graphEdges Reader.self.left.left) Reader.self.left.right
        Reader.self.right).holds (((i, i.2.length, f, m, es), v.val), w.val) ↔
      (Graph i).Adj v w :=
    Test.holds_adjacent_fin i _ _ _ _ v w rfl rfl rfl
  have adj₂ (v w x y : Fin i.2.length) :
      (Test.adjacent (graphEdges Reader.self.left.left.left.left) Reader.self.left.right
        Reader.self.right).holds (((((i, i.2.length, f, m, es), v.val), w.val), x.val), y.val) ↔
      (Graph i).Adj x y :=
    Test.holds_adjacent_fin i _ _ _ _ x y rfl rfl rfl
  have same (v w x y : Fin i.2.length) :
      ({v, w} : Set (Fin i.2.length)) = {x, y} ↔
        (v.val = x.val ∧ w.val = y.val ∨ v.val = y.val ∧ w.val = x.val) := by
    rw [pair_eq_iff]
    simp only [Fin.val_inj]
  constructor
  · intro h v w x y hvw hxy hne
    have hh := (h v (covers_fin hf v) w (covers_fin hf w) ((adj₁ v w).2 hvw)
      x (covers_fin hf x) y (covers_fin hf y) ((adj₂ v w x y).2 hxy)).resolve_left
        (fun h => hne ((same v w x y).2 h))
    rw [placedPoint_eq hσ rfl (rfl : _ = v.val), placedPoint_eq hσ rfl (rfl : _ = w.val),
      placedPoint_eq hσ rfl (rfl : _ = x.val), placedPoint_eq hσ rfl (rfl : _ = y.val)] at hh
    exact hh
  · intro h v hv w hw ha x hx y hy hb
    let v' : Fin i.2.length := ⟨v, (hf v).1 hv⟩
    let w' : Fin i.2.length := ⟨w, (hf w).1 hw⟩
    let x' : Fin i.2.length := ⟨x, (hf x).1 hx⟩
    let y' : Fin i.2.length := ⟨y, (hf y).1 hy⟩
    by_cases he : ({v', w'} : Set (Fin i.2.length)) = {x', y'}
    · exact Or.inl ((same v' w' x' y').1 he)
    · right
      rw [placedPoint_eq hσ rfl (rfl : _ = v'.val), placedPoint_eq hσ rfl (rfl : _ = w'.val),
        placedPoint_eq hσ rfl (rfl : _ = x'.val), placedPoint_eq hσ rfl (rfl : _ = y'.val)]
      exact h ((adj₁ v' w').1 ha) ((adj₂ v' w' x' y').1 hb) he

private theorem equiv_of_cover {n : ℕ} {f : List ℕ} (hlen : f.length = n) (hf : Covers n f) :
    ∃ σ : Fin n ≃ Fin n, ∀ j : Fin n, f.getD j.val 0 = (σ j).val := by
  have hj (j : Fin n) : j.val < f.length := hlen.symm ▸ j.isLt
  let g (j : Fin n) : Fin n := ⟨f[j.val], (hf _).1 (List.getElem_mem (hj j))⟩
  have hs : Function.Surjective g := by
    intro k
    obtain ⟨j, hj', he⟩ := List.mem_iff_getElem.1 (covers_fin hf k)
    exact ⟨⟨j, hlen ▸ hj'⟩, Fin.ext he⟩
  refine ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.2 hs, hs⟩, fun j => ?_⟩
  exact List.getD_eq_getElem _ _ (hj j)

private def certificateOf (i : PointSetEmbeddabilityInstance)
    (σ : Fin i.2.length ≃ Fin i.2.length) : Certificate :=
  (i.2.length, List.ofFn (fun j => (σ j).val), i.1.length, List.range i.1.length)

private theorem covers_ofFn (n : ℕ) (σ : Fin n ≃ Fin n) :
    Covers n (List.ofFn (fun j => (σ j).val)) := by
  intro k
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact (σ j).isLt
  · intro hk
    obtain ⟨j, he⟩ := σ.surjective ⟨k, hk⟩
    exact ⟨j, congrArg Fin.val he⟩

private theorem check_sound {i : PointSetEmbeddabilityInstance} {c : Certificate}
    (h : check.holds (i, c)) : WellFormed i ∧ PointSetEmbeddabilityFeasible i := by
  obtain ⟨n, f, m, es⟩ := c
  change countsAndRanges.holds _ ∧ distinctPoints.holds _ ∧ validEdges.holds _ ∧
    vertexTest.holds _ ∧ crossingTest.holds _ at h
  obtain ⟨hr, hP, hE, hV, hC⟩ := h
  obtain ⟨rfl, hl, rfl, hf, he⟩ := (countsAndRanges_spec i n f m es).1 hr
  have hd := (distinctPoints_spec i hf).1 hP
  have hpos := position_injective hd
  obtain ⟨σ, hσ⟩ := equiv_of_cover hl hf
  exact ⟨⟨hd, (validEdges_spec i he).1 hE⟩, σ,
    (drawing_iff (hpos.comp σ.injective)).2
      ⟨(vertexTest_spec i hf hpos hσ).1 hV, (crossingTest_spec i hf hσ).1 hC⟩⟩

private theorem check_complete {i : PointSetEmbeddabilityInstance} (hi : WellFormed i)
    {σ : Fin i.2.length ≃ Fin i.2.length}
    (hσ : (∀ ⦃v w x y⦄, (Graph i).Adj v w → (Graph i).Adj x y →
      ({v, w} : Set (Fin i.2.length)) ≠ {x, y} →
      SimpleGraph.Segment (position i (σ v)) (position i (σ w)) ∩
          SimpleGraph.Segment (position i (σ x)) (position i (σ y)) ⊆
        ({position i (σ v), position i (σ w)} : Set (ℝ × ℝ)) ∩
          {position i (σ x), position i (σ y)}) ∧
      ∀ ⦃v w⦄ u, (Graph i).Adj v w →
        position i (σ u) ∈ SimpleGraph.Segment (position i (σ v)) (position i (σ w)) →
          u = v ∨ u = w) :
    check.holds (i, certificateOf i σ) := by
  let f := List.ofFn (fun j => (σ j).val)
  let es := List.range i.1.length
  have hf := covers_ofFn _ σ
  have he : Covers i.1.length es := fun _ => List.mem_range
  have hval (j : Fin i.2.length) : f.getD j.val 0 = (σ j).val := by
    rw [List.getD_eq_getElem _ _ (by simp [f])]
    simp [f]
  have hpos := position_injective hi.1
  obtain ⟨hV, hC⟩ := (drawing_iff (hpos.comp σ.injective)).1 hσ
  exact ⟨(countsAndRanges_spec i i.2.length f i.1.length es).2
      ⟨rfl, List.length_ofFn, rfl, hf, he⟩,
    (distinctPoints_spec i hf).2 hi.1,
    (validEdges_spec i he).2 hi.2,
    (vertexTest_spec i hf hpos hval).2 hV,
    (crossingTest_spec i hf hval).2 hC⟩

private def verifyRaw (s : Bits) : Bool := (bitDecode (α := Input) s).isSome && check.run s

private def verify (q : Bits × Bits) : Bool := verifyRaw (delimit q.1 ++ q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hi : PolyDecodable PointSetEmbeddabilityInstance :=
    polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_list (polyDecodable_prod hpair hpair))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_prod hn (polyDecodable_list hn)))
  have hv : IsPolyTime verifyRaw :=
    combine Bool.and (polyDecodable_prod hi hc _ polyIdentity) check.poly
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have h := (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hv
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  change verifyRaw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem verify_spec {x w : Bits} :
    verify (x, w) = true ↔
      ∃ (i : PointSetEmbeddabilityInstance) (c : Certificate),
        bitDecode x = some i ∧ bitDecode w = some c ∧ check.holds (i, c) := by
  change verifyRaw (delimit x ++ w) = true ↔ _
  unfold verifyRaw
  cases h : bitDecode (α := Input) (delimit x ++ w) with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨i, c, hx, hw, -⟩
    rw [decoded_pack hx hw] at h
    contradiction
  | some p =>
    obtain ⟨i, c⟩ := p
    have hs := decode_pair_fields h
    rw [firstFrame_delimit, afterFrame_delimit] at hs
    simp only [Option.isSome_some, Bool.true_and, check.correct h, hs.1, hs.2,
      Option.some.injEq]
    exact ⟨fun hc => ⟨i, c, rfl, rfl, hc⟩, by rintro ⟨_, _, rfl, rfl, hc⟩; exact hc⟩

private theorem certificate_length {i : PointSetEmbeddabilityInstance} {x : Bits}
    (hx : bitDecode x = some i) (σ : Fin i.2.length ≃ Fin i.2.length) :
    (bitEncode (certificateOf i σ)).length ≤ 8 * (x.length + 1) ^ 2 := by
  obtain ⟨E, P⟩ := i
  let N := x.length
  have hm : E.length ≤ N := decoded_fst_list_length_le hx
  have hn : P.length ≤ N := decoded_snd_list_length_le hx
  let f := List.ofFn (fun j : Fin P.length => (σ j).val)
  let es := List.range E.length
  have hf : (bitEncode f).length ≤ N * (2 * N + 1) :=
    bounded_nat_list_encode_length_le f N (by simpa [f] using hn)
      fun j hj => ((covers_ofFn _ σ j).1 hj).trans_le hn
  have he : (bitEncode es).length ≤ N * (2 * N + 1) :=
    bounded_nat_list_encode_length_le es N (by simpa [es] using hm)
      fun j hj => (List.mem_range.1 hj).trans_le hm
  have hsn : P.length.size ≤ N := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have hsm : E.length.size ≤ N := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hm
  change (delimit (bitEncode P.length) ++ (delimit (bitEncode f) ++
    (delimit (bitEncode E.length) ++ bitEncode es))).length ≤ 8 * (N + 1) ^ 2
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **PLANAR POINT-SET EMBEDDABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pointSetEmbeddability_mem_NP :
    pointSetEmbeddabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PointSetEmbeddabilityInstance) x with
  | none =>
    simp only [pointSetEmbeddabilityDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hi, -, -⟩ := verify_spec.1 hw
    rw [hx] at hi
    contradiction
  | some i =>
    simp only [pointSetEmbeddabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, σ, hσ⟩
      exact ⟨bitEncode (certificateOf i σ), by simpa using certificate_length hx σ,
        verify_spec.2 ⟨i, _, hx, bitDecode_bitEncode _, check_complete hi hσ⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := verify_spec.1 hw
      rw [hx, Option.some.injEq] at hj
      subst j
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability
