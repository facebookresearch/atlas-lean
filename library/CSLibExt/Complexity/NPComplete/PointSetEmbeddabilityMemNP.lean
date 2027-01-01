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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Planar point-set embeddability belongs to NP

A certificate is a list of natural numbers, the index of the point assigned to each vertex. The
verifier checks that the instance is well-formed and that the list contains every point index
exactly once, then uses integer determinants and dot products to test for proper crossings and for
a vertex lying on an edge other than at its endpoints. A well-formed instance with an embedding,
whose encoding has length `n`, has an accepted certificate with an encoding of length at most
`n * (2 * n + 1)`.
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

/-- The displacements from `a` to `b` and from `a` to `p` have determinant zero, and their dot
product lies between zero and the dot product of the first with itself. In the real plane with
`a ≠ b`, this says that `p` lies on the segment from `a` to `b` (`segment_arithmetic`). -/
private def onSegment {R : Type*} [Ring R] [LE R] (a b p : R × R) : Prop :=
  det (displacement a b) (displacement a p) = 0 ∧
    0 ≤ dot (displacement a p) (displacement a b) ∧
    dot (displacement a p) (displacement a b) ≤ dot (displacement a b) (displacement a b)

private theorem segment_arithmetic {a b p : ℝ × ℝ} (hab : a ≠ b) :
    p ∈ SimpleGraph.Segment a b ↔ onSegment a b p := by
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
  rw [segment_iff, onSegment, onLine_iff hab]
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
      exact hne (Set.pair_eq_pair_iff.2 (by simpa only [hf.eq_iff] using h))
    · exact hcross hvw hxy hne (properCross_of_params hi ht₀' ht₁' hs₀' hs₁' hδ)

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open GeometricTravelingSalesman (toInt)

/-- An integer-valued map that is the difference of two raw polynomial-time maps to the natural
numbers. -/
@[fun_prop]
private def PolyInt {α : Type} [BitstringEncoding α] (x : α → ℤ) : Prop :=
  ∃ p q : α → ℕ, PolyRaw p ∧ PolyRaw q ∧ ∀ a, x a = (p a : ℤ) - q a

section PolyInt

variable {α : Type} [BitstringEncoding α] {x y : α → ℤ}

private theorem PolyInt.toInt {f : α → ℕ × ℕ} (hf : PolyRaw f) :
    PolyInt fun a => toInt (f a) :=
  ⟨_, _, PolyRaw.fst_comp hf, PolyRaw.snd_comp hf, fun _ => rfl⟩

private theorem PolyInt.zero : PolyInt fun _ : α => 0 :=
  ⟨_, _, PolyRaw.const 0, PolyRaw.const 0, fun _ => by simp⟩

private theorem PolyInt.add (hx : PolyInt x) (hy : PolyInt y) : PolyInt fun a => x a + y a := by
  obtain ⟨p, q, hp, hq, hx⟩ := hx
  obtain ⟨r, s, hr, hs, hy⟩ := hy
  refine ⟨fun a => p a + r a, fun a => q a + s a, by fun_prop, by fun_prop, fun a => ?_⟩
  push_cast [hx, hy]
  ring

private theorem PolyInt.sub (hx : PolyInt x) (hy : PolyInt y) : PolyInt fun a => x a - y a := by
  obtain ⟨p, q, hp, hq, hx⟩ := hx
  obtain ⟨r, s, hr, hs, hy⟩ := hy
  refine ⟨fun a => p a + s a, fun a => q a + r a, by fun_prop, by fun_prop, fun a => ?_⟩
  push_cast [hx, hy]
  ring

private theorem PolyInt.mul (hx : PolyInt x) (hy : PolyInt y) : PolyInt fun a => x a * y a := by
  obtain ⟨p, q, hp, hq, hx⟩ := hx
  obtain ⟨r, s, hr, hs, hy⟩ := hy
  refine ⟨fun a => p a * r a + q a * s a, fun a => p a * s a + q a * r a, by fun_prop,
    by fun_prop, fun a => ?_⟩
  push_cast [hx, hy]
  ring

private theorem PolyInt.lt (hx : PolyInt x) (hy : PolyInt y) :
    PolyRaw fun a => decide (x a < y a) := by
  obtain ⟨p, q, hp, hq, hx⟩ := hx
  obtain ⟨r, s, hr, hs, hy⟩ := hy
  refine PolyRaw.congr (f := fun a => decide (p a + s a < r a + q a)) (by fun_prop) fun a => ?_
  simp only [hx, hy, decide_eq_decide]
  omega

private theorem PolyInt.le (hx : PolyInt x) (hy : PolyInt y) :
    PolyRaw fun a => decide (x a ≤ y a) :=
  (PolyRaw.not_comp (hy.lt hx)).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp

private theorem PolyInt.eq (hx : PolyInt x) (hy : PolyInt y) :
    PolyRaw fun a => decide (x a = y a) :=
  (PolyRaw.and_comp (hx.le hy) (hy.le hx)).congr fun a => by simp [le_antisymm_iff]

end PolyInt

attribute [local fun_prop] PolyInt.toInt PolyInt.zero PolyInt.add PolyInt.sub PolyInt.mul
  PolyInt.lt PolyInt.le PolyInt.eq

/-- An integer point as a point of the real plane. -/
private def real (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private theorem onSegment_real (a b p : ℤ × ℤ) :
    onSegment (real a) (real b) (real p) ↔ onSegment a b p := by
  simp only [onSegment, det, dot, displacement, real]
  norm_cast

private theorem properCross_real (a b c d : ℤ × ℤ) :
    properCross (real a) (real b) (real c) (real d) ↔ properCross a b c d := by
  simp only [properCross, intersectionData, det, displacement, real]
  norm_cast

private instance onSegmentDecidable (a b p : ℤ × ℤ) : Decidable (onSegment a b p) :=
  instDecidableAnd

private instance properCrossDecidable (a b c d : ℤ × ℤ) : Decidable (properCross a b c d) :=
  instDecidableAnd

private theorem polyRaw_onSegment {α : Type} [BitstringEncoding α]
    {a b p : α → (ℕ × ℕ) × (ℕ × ℕ)} (ha : PolyRaw a) (hb : PolyRaw b) (hp : PolyRaw p) :
    PolyRaw fun x => decide (onSegment (point (a x)) (point (b x)) (point (p x))) := by
  simp only [onSegment, det, dot, displacement, point]
  fun_prop

private theorem polyRaw_properCross {α : Type} [BitstringEncoding α]
    {a b c d : α → (ℕ × ℕ) × (ℕ × ℕ)} (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c)
    (hd : PolyRaw d) :
    PolyRaw fun x =>
      decide (properCross (point (a x)) (point (b x)) (point (c x)) (point (d x))) := by
  simp only [properCross, intersectionData, det, displacement, point]
  fun_prop

/-- The edges of an instance in both directions. -/
private def arcs (i : PointSetEmbeddabilityInstance) : List (ℕ × ℕ) :=
  i.1 ++ i.1.map fun e => (e.2, e.1)

/-- The point at the index that the list `f` has in position `j`, with default `0` for a missing
index and the origin for a missing point. -/
private def placed (i : PointSetEmbeddabilityInstance) (f : List ℕ) (j : ℕ) : ℤ × ℤ :=
  point (i.2.getD (f.getD j 0) ((0, 0), (0, 0)))

/-- The test, with each vertex `j` at the point `placed i f j`, that for every edge `onSegment`
fails at every vertex other than its endpoints and `properCross` fails for every other edge. -/
private def drawingCheck (i : PointSetEmbeddabilityInstance) (f : List ℕ) : Bool :=
  (arcs i).all fun e =>
    ((List.range i.2.length).all fun u => decide (u = e.1) || decide (u = e.2) ||
      !decide (onSegment (placed i f e.1) (placed i f e.2) (placed i f u))) &&
    (arcs i).all fun e' => decide (e = e') || decide (e = (e'.2, e'.1)) ||
      !decide (properCross (placed i f e.1) (placed i f e.2) (placed i f e'.1) (placed i f e'.2))

open Classical in
/-- The verifier on a decoded instance and a list `f`: the instance is well-formed, the entries of
`f` are exactly the indices of the points, each once, and the drawing test passes. -/
private noncomputable def check (z : PointSetEmbeddabilityInstance × List ℕ) : Bool :=
  decide (WellFormed z.1) && decide (z.2.length = z.1.2.length) &&
    (z.2.all fun j => decide (j < z.1.2.length)) &&
    ((List.range z.1.2.length).all fun j => decide (j ∈ z.2)) && drawingCheck z.1 z.2

open Classical in
private theorem polyRaw_wellFormed : PolyRaw fun i => decide (WellFormed i) := by
  have hP := PolyRaw.listPairwise (h := fun i : PointSetEmbeddabilityInstance => i.2)
    (R := fun _ p q => !decide (toInt p.1 = toInt q.1 ∧ toInt p.2 = toInt q.2))
    (by fun_prop) (by fun_prop)
  have hE := PolyRaw.listPairwise (h := fun i : PointSetEmbeddabilityInstance => i.1)
    (R := fun _ e e' => !decide (e = e')) (by fun_prop) (by fun_prop)
  have hw : PolyRaw fun i : PointSetEmbeddabilityInstance => i.1.all fun e =>
      decide (e.1 < i.2.length) && decide (e.2 < i.2.length) && !decide (e.1 = e.2) &&
        !decide ((e.2, e.1) ∈ i.1) := by fun_prop
  refine (PolyRaw.and_comp hP (PolyRaw.and_comp hE hw)).congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp only [WellFormed, List.Nodup, List.pairwise_map, point, Bool.and_eq_true, ne_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Prod.mk.injEq, and_assoc]

-- Without this, `fun_prop` unfolds the two geometric tests to compare them, which is slow.
attribute [local irreducible] onSegment properCross onSegmentDecidable properCrossDecidable in
attribute [local fun_prop] polyRaw_onSegment polyRaw_properCross in
private theorem polyRaw_check : PolyRaw check := by
  classical
  have hw : PolyRaw fun z : PointSetEmbeddabilityInstance × List ℕ => decide (WellFormed z.1) :=
    PolyRaw.comp (f := Prod.fst) PolyRaw.fst polyRaw_wellFormed
  unfold check drawingCheck arcs placed
  fun_prop

/-- The values in the list are exactly the integers from zero up to the given bound. -/
private def Covers (n : ℕ) (l : List ℕ) : Prop := ∀ k, k ∈ l ↔ k < n

private theorem position_injective {i : PointSetEmbeddabilityInstance}
    (h : (i.2.map point).Nodup) : Function.Injective (position i) := by
  intro j k he
  have hx : ((point (i.2.get j)).1 : ℝ) = ((point (i.2.get k)).1 : ℝ) := congrArg Prod.fst he
  have hy : ((point (i.2.get j)).2 : ℝ) = ((point (i.2.get k)).2 : ℝ) := congrArg Prod.snd he
  have he' : point (i.2.get j) = point (i.2.get k) :=
    Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
  exact Fin.ext ((h.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using he'))

private theorem forall_arcs {i : PointSetEmbeddabilityInstance} (hi : WellFormed i)
    {Q : ℕ × ℕ → Prop} :
    (∀ e ∈ arcs i, Q e) ↔ ∀ v w : Fin i.2.length, (Graph i).Adj v w → Q (v, w) := by
  have hadj (v w : Fin i.2.length) : (Graph i).Adj v w ↔ (v.val, w.val) ∈ arcs i := by
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    simp only [arcs, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h | h⟩
      · exact .inl h
      · exact .inr ⟨_, _, h, rfl, rfl⟩
    · intro h
      have h : (v.val, w.val) ∈ i.1 ∨ (w.val, v.val) ∈ i.1 := by
        rcases h with h | ⟨a, b, h, rfl, rfl⟩
        exacts [.inl h, .inr h]
      refine ⟨fun he => ?_, h⟩
      subst he
      exact (hi.2.2 _ (h.elim id id)).2.2.1 rfl
  refine ⟨fun h v w hvw => h _ ((hadj v w).1 hvw), fun h ⟨a, b⟩ he => ?_⟩
  have hb : a < i.2.length ∧ b < i.2.length := by
    simp only [arcs, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at he
    rcases he with he | ⟨_, _, he, rfl, rfl⟩
    · exact ⟨(hi.2.2 _ he).1, (hi.2.2 _ he).2.1⟩
    · exact ⟨(hi.2.2 _ he).2.1, (hi.2.2 _ he).1⟩
  exact h ⟨a, hb.1⟩ ⟨b, hb.2⟩ ((hadj _ _).2 he)

/-- For a well-formed instance and a list `f` that gives the values of the bijection `σ`, the
drawing test passes exactly when `σ` gives a planar straight-line drawing. -/
private theorem drawingCheck_iff {i : PointSetEmbeddabilityInstance} (hi : WellFormed i)
    {f : List ℕ} {σ : Fin i.2.length ≃ Fin i.2.length}
    (hσ : ∀ j : Fin i.2.length, f.getD j.val 0 = (σ j).val) :
    drawingCheck i f = true ↔
      (∀ ⦃v w x y⦄, (Graph i).Adj v w → (Graph i).Adj x y →
        ({v, w} : Set (Fin i.2.length)) ≠ {x, y} →
        SimpleGraph.Segment (position i (σ v)) (position i (σ w)) ∩
            SimpleGraph.Segment (position i (σ x)) (position i (σ y)) ⊆
          ({position i (σ v), position i (σ w)} : Set (ℝ × ℝ)) ∩
            {position i (σ x), position i (σ y)}) ∧
      ∀ ⦃v w⦄ u, (Graph i).Adj v w →
        position i (σ u) ∈ SimpleGraph.Segment (position i (σ v)) (position i (σ w)) →
          u = v ∨ u = w := by
  have hpos := position_injective hi.1
  have hp (j : Fin i.2.length) : real (placed i f j) = position i (σ j) := by
    rw [placed, hσ j, List.getD_eq_getElem _ _ (σ j).isLt]
    rfl
  have hseg {v w : Fin i.2.length} (u : Fin i.2.length) (h : (Graph i).Adj v w) :
      onSegment (placed i f v) (placed i f w) (placed i f u) ↔
        position i (σ u) ∈ SimpleGraph.Segment (position i (σ v)) (position i (σ w)) := by
    rw [← onSegment_real, hp, hp, hp]
    exact (segment_arithmetic fun he => h.ne (σ.injective (hpos he))).symm
  refine Iff.trans ?_ (drawing_iff (hpos.comp σ.injective)).symm
  simp only [drawingCheck, List.all_eq_true, Bool.and_eq_true, forall_arcs hi, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    ← properCross_real, hp, Prod.mk.injEq, Fin.val_inj, ne_eq, Set.pair_eq_pair_iff,
    Function.comp_apply]
  constructor
  · intro h
    exact ⟨fun v w u hvw hu => ((h v w hvw).1 u u.isLt).elim (Or.imp Fin.ext Fin.ext)
        fun hn => (hn ((hseg u hvw).2 hu)).elim,
      fun v w x y hvw hxy hne => ((h v w hvw).2 x y hxy).resolve_left hne⟩
  · intro h v w hvw
    exact ⟨fun u hu => or_iff_not_imp_right.2 fun hs =>
        (h.1 ⟨u, hu⟩ hvw ((hseg ⟨u, hu⟩ hvw).1 (not_not.1 hs))).imp (congrArg Fin.val)
          (congrArg Fin.val),
      fun x y hxy => or_iff_not_imp_left.2 (h.2 hvw hxy)⟩

private theorem equiv_of_cover {n : ℕ} {f : List ℕ} (hlen : f.length = n) (hf : Covers n f) :
    ∃ σ : Fin n ≃ Fin n, ∀ j : Fin n, f.getD j.val 0 = (σ j).val := by
  have hj (j : Fin n) : j.val < f.length := hlen.symm ▸ j.isLt
  let g (j : Fin n) : Fin n := ⟨f[j.val], (hf _).1 (List.getElem_mem (hj j))⟩
  have hs : Function.Surjective g := by
    intro k
    obtain ⟨j, hj', he⟩ := List.mem_iff_getElem.1 ((hf k).2 k.isLt)
    exact ⟨⟨j, hlen ▸ hj'⟩, Fin.ext he⟩
  refine ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.2 hs, hs⟩, fun j => ?_⟩
  exact List.getD_eq_getElem _ _ (hj j)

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

private theorem check_iff {i : PointSetEmbeddabilityInstance} {f : List ℕ} :
    check (i, f) = true ↔ WellFormed i ∧ f.length = i.2.length ∧ Covers i.2.length f ∧
      drawingCheck i f = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc, Covers, iff_def, forall_and]

/-- **PLANAR POINT-SET EMBEDDABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pointSetEmbeddability_mem_NP :
    pointSetEmbeddabilityDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have c₂ := polyCanonical_prod cn cn
  have d₂ := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list c₂) (polyCanonical_list (polyCanonical_prod c₂ c₂)))
    (polyDecodable_prod (polyDecodable_list d₂) (polyDecodable_list (polyDecodable_prod d₂ d₂)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ PointSetEmbeddabilityFeasible i) (fun x => ?_) polyRaw_check
    (fun i f h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hi, σ, hσ⟩ => ?_
  · unfold pointSetEmbeddabilityDec
    cases bitDecode (α := PointSetEmbeddabilityInstance) x <;> simp
  · obtain ⟨hi, hl, hf, hd⟩ := check_iff.1 h
    obtain ⟨σ, hσ⟩ := equiv_of_cover hl hf
    exact ⟨hi, σ, (drawingCheck_iff hi hσ).1 hd⟩
  · have hf := covers_ofFn _ σ
    refine ⟨_, check_iff.2 ⟨hi, List.length_ofFn, hf, (drawingCheck_iff hi fun j => ?_).2 hσ⟩, ?_⟩
    · simp
    · have hn : i.2.length ≤ (bitEncode i).length :=
        (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
      refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun k hk => ?_).trans ?_
      · rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (((hf k).1 hk).le.trans hn)
      · simpa using Nat.mul_le_mul_right (2 * (bitEncode i).length + 1) hn

end MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability
