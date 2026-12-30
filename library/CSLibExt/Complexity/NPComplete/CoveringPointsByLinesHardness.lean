/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.RangeTabulate
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# SAT reduces to COVERING POINTS BY LINES

The reduction route below is derived here. It composes `Cslib.Complexity.Karp.reduceCol` (SAT to
3-COLOR) with a graph stage (`convertGraph`) mapping `encodeE n es` to a COVERING POINTS BY LINES
instance on `d = |s| + 1` vertices. Correctness of the graph stage (`convertGraph_correct`) holds
on in-range loop-free encodings from `reduceCol` (`GraphColoring.Hardness.reduceCol_range`). Each
vertex-color pair `(v, c)` (`v < d`, `c < 3`) has a binary choice between `r = 6d + 1` parallel
lines of slope `s_i` ("true", positive intercepts in `[1, 7d]`) and `r` parallel lines of slope
`s_i + 1` ("false", negative intercepts `-W^β` with `W = 2^(d + 3)`), intersecting in an `r × r`
integer grid `G_i`. Slopes are spaced by `4 B` (where `B = W^bMax`), separating distinct grids and
preventing any gadget line of one variable from hitting another variable's grid. Inside each grid
`G_i`, exponential spacing of the negative intercepts forces every line outside the `2r` gadget
lines to hit at most `2` points of `G_i`, so any non-gadget line hits at most `6d` grid points in
total. With budget `K = 3d · r`, a counting argument forces every variable to choose either all `r`
true lines or all `r` false lines and leaves no extra lines. Clause points on the `y`-axis force
at least one true color per vertex (not uniqueness: an isolated vertex permits all three, and
`colors_of_cover` chooses one true color per vertex) and forbid any edge from having two endpoints
with the same true color.

## Sources

For the underlying NP-hardness result:
- N. Megiddo and A. Tamir, "On the complexity of locating linear facilities in the plane",
  Operations Research Letters 1 (1982), 194-197, doi:10.1016/0167-6377(82)90039-6
  (not read; unverified).
- P. K. Agarwal, C. M. Procopiuc and K. R. Varadarajan, "Approximation algorithms for k-line
  center", Algorithms - ESA 2002, LNCS 2461 (2002), 54-63, doi:10.1007/3-540-45749-6_9
  (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

open GeometricTravelingSalesman (point toInt)
open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Var (d : ℕ) := Fin d × Fin 3

/-! ### Affine-line geometry -/

private def realPt (q : Pt) : ℝ × ℝ := (point q).map Int.cast Int.cast

private def slopeLine (m b : ℝ) : AffineSubspace ℝ (ℝ × ℝ) :=
  line[ℝ, (0, b), (1, m + b)]

private theorem mem_slopeLine {m b : ℝ} {p : ℝ × ℝ} :
    p ∈ slopeLine m b ↔ p.2 = m * p.1 + b := by
  rw [slopeLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h₁ : r = p.1 := by
      simpa [AffineMap.lineMap_apply_module'] using congrArg Prod.fst hr
    have h₂ : r * m + b = p.2 := by
      simpa [AffineMap.lineMap_apply_module'] using congrArg Prod.snd hr
    subst h₁
    linarith
  · intro h
    refine ⟨p.1, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply_module']
    linarith

private theorem slopeLine_inj {m₁ b₁ m₂ b₂ : ℝ} (h : slopeLine m₁ b₁ = slopeLine m₂ b₂) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    have h0 : ((0 : ℝ), b₁) ∈ slopeLine m₂ b₂ := by
      rw [← h, mem_slopeLine]
      ring
    simpa [mem_slopeLine] using h0
  have hm : m₁ = m₂ := by
    have h1 : ((1 : ℝ), m₁ + b₁) ∈ slopeLine m₂ b₂ := by
      rw [← h, mem_slopeLine]
      ring
    rw [mem_slopeLine] at h1
    linarith
  exact ⟨hm, hb⟩

private theorem collinear_det {a b p₁ p₂ p₃ : ℝ × ℝ}
    (h₁ : p₁ ∈ line[ℝ, a, b]) (h₂ : p₂ ∈ line[ℝ, a, b]) (h₃ : p₃ ∈ line[ℝ, a, b]) :
    (p₂.1 - p₁.1) * (p₃.2 - p₁.2) = (p₂.2 - p₁.2) * (p₃.1 - p₁.1) := by
  obtain ⟨r₁, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h₁
  obtain ⟨r₂, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h₂
  obtain ⟨r₃, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h₃
  simp only [AffineMap.lineMap_apply_module', Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-! ### Exponentially spaced grid construction -/

private def rank (d : ℕ) : ℕ := 6 * d + 1
private def budget (d : ℕ) : ℕ := 3 * d * rank d
private def stepExp (d : ℕ) : ℕ := d + 3
private def baseW (d : ℕ) : ℕ := 2 ^ stepExp d
private def bMax (d : ℕ) : ℕ := 3 * d * d + rank d
private def slopeExp (d : ℕ) : ℕ := stepExp d * bMax d + 2
private def slope (d i : ℕ) : ℕ := (i + 1) * 2 ^ slopeExp d

private def hasEdge (es : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  decide ((u, w) ∈ es) || decide ((w, u) ∈ es)

private theorem hasEdge_comm (es : List (ℕ × ℕ)) (u w : ℕ) :
    hasEdge es u w = hasEdge es w u := by
  simp [hasEdge, Bool.or_comm]

private def uVal (d v a : ℕ) : ℕ :=
  if a = 0 then v + 1 else d + a

private def edgeCode (d u w c : ℕ) : ℕ :=
  3 * (u * d + w) + c + 1

private def betaVal (d : ℕ) (es : List (ℕ × ℕ)) (v c b : ℕ) : ℕ :=
  if b < d ∧ hasEdge es v b then edgeCode d (min v b) (max v b) c else 3 * d * d + b + 1

private def vertPt (v : ℕ) : Pt :=
  ((0, 0), (v + 1, 0))

private def edgePt (d u w c : ℕ) : Pt :=
  ((0, 0), (0, 2 ^ (stepExp d * edgeCode d u w c)))

private def gridPt (d : ℕ) (es : List (ℕ × ℕ)) (v c a b : ℕ) : Pt :=
  let u := uVal d v a
  let x := u + 2 ^ (stepExp d * betaVal d es v c b)
  let y := slope d (3 * v + c) * x + u
  ((x, 0), (y, 0))

private def vertPts (d : ℕ) : List Pt :=
  (List.range d).map vertPt

private def edgePts (d : ℕ) (es : List (ℕ × ℕ)) : List Pt :=
  (List.range d).flatMap fun u =>
    (List.range d).flatMap fun w =>
      if u < w ∧ hasEdge es u w then
        [edgePt d u w 0, edgePt d u w 1, edgePt d u w 2]
      else []

private def gridPtsFor (d : ℕ) (es : List (ℕ × ℕ)) (v c : ℕ) : List Pt :=
  (List.range (rank d)).flatMap fun a =>
    (List.range (rank d)).map fun b =>
      gridPt d es v c a b

private def gridPts (d : ℕ) (es : List (ℕ × ℕ)) : List Pt :=
  (List.range d).flatMap fun v =>
    gridPtsFor d es v 0 ++ gridPtsFor d es v 1 ++ gridPtsFor d es v 2

private def target (d : ℕ) (es : List (ℕ × ℕ)) : CoveringPointsByLinesInstance :=
  (vertPts d ++ edgePts d es ++ gridPts d es, budget d)

/-! ### Bounds and injectivity of parameters -/

private theorem baseW_gt (d : ℕ) : 7 * d < baseW d := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have hw : baseW d = 8 * 2 ^ d := by
    unfold baseW stepExp
    rw [pow_add]
    ring
  omega

private theorem baseW_pow (d k : ℕ) : baseW d ^ k = 2 ^ (stepExp d * k) := by
  rw [baseW, ← pow_mul]

private theorem uVal_pos (d v a : ℕ) : 1 ≤ uVal d v a := by
  unfold uVal
  split <;> omega

private theorem uVal_le {d v a : ℕ} (hv : v < d) (ha : a < rank d) : uVal d v a ≤ 7 * d := by
  unfold uVal rank at *
  split <;> omega

private theorem uVal_inj {d v a₁ a₂ : ℕ} (hv : v < d)
    (h : uVal d v a₁ = uVal d v a₂) : a₁ = a₂ := by
  unfold uVal at h
  split at h <;> split at h <;> omega

private theorem edgeCode_pos (d u w c : ℕ) : 1 ≤ edgeCode d u w c := by
  unfold edgeCode; omega

private theorem edgeCode_le {d u w c : ℕ} (hu : u < d) (hw : w < d) (hc : c < 3) :
    edgeCode d u w c ≤ 3 * d * d := by
  unfold edgeCode
  have : u * d + w < d * d := by nlinarith
  nlinarith

private theorem edgeCode_inj {d u₁ w₁ c₁ u₂ w₂ c₂ : ℕ}
    (hw₁ : w₁ < d) (hw₂ : w₂ < d) (hc₁ : c₁ < 3) (hc₂ : c₂ < 3)
    (h : edgeCode d u₁ w₁ c₁ = edgeCode d u₂ w₂ c₂) : u₁ = u₂ ∧ w₁ = w₂ ∧ c₁ = c₂ := by
  unfold edgeCode at h
  have hc : c₁ = c₂ := by omega
  have hm : u₁ * d + w₁ = u₂ * d + w₂ := by omega
  have hu : u₁ = u₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨hu, by nlinarith, hc⟩

private theorem betaVal_pos (d : ℕ) (es : List (ℕ × ℕ)) (v c b : ℕ) :
    1 ≤ betaVal d es v c b := by
  unfold betaVal
  split
  · exact edgeCode_pos ..
  · omega

private theorem betaVal_le {d : ℕ} {es : List (ℕ × ℕ)} {v c b : ℕ}
    (hv : v < d) (hc : c < 3) (hb : b < rank d) : betaVal d es v c b ≤ bMax d := by
  unfold betaVal bMax
  split
  · next h =>
    have := edgeCode_le (d := d) (u := min v b) (w := max v b) (by omega) (by omega) hc
    omega
  · omega

private theorem betaVal_inj {d : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2)
    {v c b₁ b₂ : ℕ} (hv : v < d) (hc : c < 3)
    (h : betaVal d es v c b₁ = betaVal d es v c b₂) : b₁ = b₂ := by
  have hne_of_edge : ∀ b, hasEdge es v b = true → v ≠ b := by
    intro b hvb
    simp only [hasEdge, Bool.or_eq_true, decide_eq_true_eq] at hvb
    rcases hvb with hm | hm
    · exact (he _ hm).2.2
    · exact (he _ hm).2.2.symm
  unfold betaVal at h
  split at h <;> split at h
  · next h₁ h₂ =>
    obtain ⟨hmin, hmax, -⟩ := edgeCode_inj (by omega) (by omega) hc hc h
    have hv₁ := hne_of_edge b₁ h₁.2
    have hv₂ := hne_of_edge b₂ h₂.2
    omega
  · next h₁ _ =>
    have := edgeCode_le (d := d) (u := min v b₁) (w := max v b₁) (by omega) (by omega) hc
    omega
  · next _ h₂ =>
    have := edgeCode_le (d := d) (u := min v b₂) (w := max v b₂) (by omega) (by omega) hc
    omega
  · omega

private theorem realPt_gridPt (d : ℕ) (es : List (ℕ × ℕ)) (v c a b : ℕ) :
    realPt (gridPt d es v c a b) =
      ((uVal d v a : ℝ) + ((baseW d : ℝ) ^ betaVal d es v c b),
       (slope d (3 * v + c) : ℝ) *
         ((uVal d v a : ℝ) + ((baseW d : ℝ) ^ betaVal d es v c b)) + (uVal d v a : ℝ)) := by
  simp only [realPt, gridPt, point, toInt, Prod.map_apply, Int.ofNat_zero, sub_zero, ← baseW_pow]
  push_cast
  rfl

private theorem gridPt_coords (d : ℕ) (es : List (ℕ × ℕ)) (v c a b : ℕ) :
    point (gridPt d es v c a b) =
      (((uVal d v a + 2 ^ (stepExp d * betaVal d es v c b) : ℕ) : ℤ),
       ((slope d (3 * v + c) * (uVal d v a + 2 ^ (stepExp d * betaVal d es v c b)) +
          uVal d v a : ℕ) : ℤ)) := by
  simp [gridPt, point, toInt]

private theorem gridPt_inj {d : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2)
    {v₁ c₁ a₁ b₁ v₂ c₂ a₂ b₂ : ℕ}
    (hv₁ : v₁ < d) (hc₁ : c₁ < 3) (ha₁ : a₁ < rank d)
    (hv₂ : v₂ < d) (hc₂ : c₂ < 3) (ha₂ : a₂ < rank d)
    (h : point (gridPt d es v₁ c₁ a₁ b₁) = point (gridPt d es v₂ c₂ a₂ b₂)) :
    v₁ = v₂ ∧ c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [gridPt_coords, gridPt_coords, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  have hx' : uVal d v₁ a₁ + 2 ^ (stepExp d * betaVal d es v₁ c₁ b₁) =
      uVal d v₂ a₂ + 2 ^ (stepExp d * betaVal d es v₂ c₂ b₂) := Int.ofNat.inj hx
  have hy' : slope d (3 * v₁ + c₁) * (uVal d v₁ a₁ + 2 ^ (stepExp d * betaVal d es v₁ c₁ b₁)) +
      uVal d v₁ a₁ =
      slope d (3 * v₂ + c₂) * (uVal d v₂ a₂ + 2 ^ (stepExp d * betaVal d es v₂ c₂ b₂)) +
      uVal d v₂ a₂ := Int.ofNat.inj hy
  set x := uVal d v₁ a₁ + 2 ^ (stepExp d * betaVal d es v₁ c₁ b₁)
  rw [← hx'] at hy'
  have hu₁_lt : uVal d v₁ a₁ < x := by
    have := uVal_le hv₁ ha₁
    have := baseW_gt d
    have hpow : baseW d ≤ 2 ^ (stepExp d * betaVal d es v₁ c₁ b₁) := by
      rw [← baseW_pow]
      exact Nat.le_self_pow (Nat.ne_of_gt (betaVal_pos d es v₁ c₁ b₁)) _
    omega
  have hu₂_lt : uVal d v₂ a₂ < x := by
    have := uVal_le hv₂ ha₂
    have := baseW_gt d
    have hpow : baseW d ≤ 2 ^ (stepExp d * betaVal d es v₁ c₁ b₁) := by
      rw [← baseW_pow]
      exact Nat.le_self_pow (Nat.ne_of_gt (betaVal_pos d es v₁ c₁ b₁)) _
    omega
  have hsl : slope d (3 * v₁ + c₁) = slope d (3 * v₂ + c₂) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hi : 3 * v₁ + c₁ = 3 * v₂ + c₂ := by
    unfold slope at hsl
    have hp : 0 < 2 ^ slopeExp d := Nat.two_pow_pos _
    have := Nat.eq_of_mul_eq_mul_right hp hsl
    omega
  have hv : v₁ = v₂ := by omega
  have hc : c₁ = c₂ := by omega
  subst hv hc
  have hu : uVal d v₁ a₁ = uVal d v₁ a₂ := by nlinarith
  have ha : a₁ = a₂ := uVal_inj hv₁ hu
  subst ha
  have hpow : 2 ^ (stepExp d * betaVal d es v₁ c₁ b₁) =
      2 ^ (stepExp d * betaVal d es v₁ c₁ b₂) := by omega
  have hexp : stepExp d * betaVal d es v₁ c₁ b₁ = stepExp d * betaVal d es v₁ c₁ b₂ :=
    Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hβ : betaVal d es v₁ c₁ b₁ = betaVal d es v₁ c₁ b₂ :=
    Nat.eq_of_mul_eq_mul_left (by unfold stepExp; omega) hexp
  exact ⟨rfl, rfl, rfl, betaVal_inj he hv₁ hc₁ hβ⟩

/-! ### Well-formedness of the constructed instance -/

private theorem target_wellFormed {d : ℕ} (hd : 1 ≤ d) {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2) :
    WellFormed (target d es) := by
  refine ⟨?_, ?_⟩
  · simp only [target, List.map_append]
    have hvn : (vertPts d |>.map point).Nodup := by
      rw [vertPts, List.map_map]
      refine List.nodup_range.map fun a b hab => ?_
      simp [vertPt, point, toInt] at hab
      omega
    have hen : (edgePts d es |>.map point).Nodup := by
      have hedgePt_inj : ∀ {u₁ w₁ c₁ u₂ w₂ c₂ : ℕ},
          w₁ < d → w₂ < d → c₁ < 3 → c₂ < 3 →
          point (edgePt d u₁ w₁ c₁) = point (edgePt d u₂ w₂ c₂) →
          u₁ = u₂ ∧ w₁ = w₂ ∧ c₁ = c₂ := by
        intro u₁ w₁ c₁ u₂ w₂ c₂ hw₁ hw₂ hc₁ hc₂ hpt
        simp only [edgePt, point, toInt, Int.ofNat_zero, zero_sub, Prod.mk.injEq, true_and,
          neg_inj, Nat.cast_inj] at hpt
        have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpt
        have hcode := Nat.eq_of_mul_eq_mul_left (by unfold stepExp; omega) hexp
        exact edgeCode_inj hw₁ hw₂ hc₁ hc₂ hcode
      rw [edgePts, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun u hu => ?_, List.nodup_range.pairwise_of_forall_ne fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
      · rw [List.mem_range] at hu
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun w hw => ?_, List.nodup_range.pairwise_of_forall_ne fun w₁ hw₁ w₂ hw₂ hne => ?_⟩
        · rw [List.mem_range] at hw
          split
          · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, not_false⟩
            · exact absurd (hedgePt_inj hw hw (by decide) (by decide) h).2.2 (by decide)
            · exact absurd (hedgePt_inj hw hw (by decide) (by decide) h).2.2 (by decide)
            · exact absurd (hedgePt_inj hw hw (by decide) (by decide) h).2.2 (by decide)
          · simp
        · rw [List.mem_range] at hw₁ hw₂
          intro p hp₁ hp₂
          dsimp only at hp₁ hp₂
          split at hp₁ <;> split at hp₂
          all_goals simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hp₁ hp₂
          rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with h | h | h
          all_goals exact hne (hedgePt_inj hw₁ hw₂ (by decide) (by decide) h).2.1
      · rw [List.mem_range] at hu₁ hu₂
        intro p hp₁ hp₂
        simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hp₁ hp₂
        obtain ⟨w₁, hw₁, h₁⟩ := hp₁
        obtain ⟨w₂, hw₂, h₂⟩ := hp₂
        split at h₁ <;> split at h₂
        all_goals simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h₁ h₂
        rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h
        all_goals exact hne (hedgePt_inj hw₁ hw₂ (by decide) (by decide) h).1
    have hgn : (gridPts d es |>.map point).Nodup := by
      have hfor (v c : ℕ) (hv : v < d) (hc : c < 3) :
          ((gridPtsFor d es v c).map point).Nodup := by
        rw [gridPtsFor, List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun a ha => ?_, List.nodup_range.pairwise_of_forall_ne fun a₁ ha₁ a₂ ha₂ hne => ?_⟩
        · rw [List.mem_range] at ha
          rw [List.map_map]
          refine List.nodup_range.map_on fun b₁ _ b₂ _ hpt => ?_
          exact (gridPt_inj he hv hc ha hv hc ha hpt).2.2.2
        · rw [List.mem_range] at ha₁ ha₂
          intro p hp₁ hp₂
          simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hp₁ hp₂
          obtain ⟨b₁, -, rfl⟩ := hp₁
          obtain ⟨b₂, -, hpt⟩ := hp₂
          exact hne (gridPt_inj he hv hc ha₁ hv hc ha₂ hpt.symm).2.2.1
      have hdisj (v₁ c₁ v₂ c₂ : ℕ) (hv₁ : v₁ < d) (hc₁ : c₁ < 3) (hv₂ : v₂ < d) (hc₂ : c₂ < 3)
          (hne : v₁ ≠ v₂ ∨ c₁ ≠ c₂) :
          ∀ p ∈ (gridPtsFor d es v₁ c₁).map point, ∀ q ∈ (gridPtsFor d es v₂ c₂).map point,
            p ≠ q := by
        intro p hp q hq heq
        simp only [gridPtsFor, List.mem_map, List.mem_flatMap, List.mem_range] at hp hq
        obtain ⟨_, ⟨a₁, ha₁, _, ⟨b₁, -, rfl⟩⟩, rfl⟩ := hp
        obtain ⟨_, ⟨a₂, ha₂, _, ⟨b₂, -, rfl⟩⟩, rfl⟩ := hq
        obtain ⟨rfl, rfl, -, -⟩ := gridPt_inj he hv₁ hc₁ ha₁ hv₂ hc₂ ha₂ heq
        exact hne.elim (fun h => h rfl) (fun h => h rfl)
      rw [gridPts, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun v hv => ?_, List.nodup_range.pairwise_of_forall_ne fun v₁ hv₁ v₂ hv₂ hne => ?_⟩
      · rw [List.mem_range] at hv
        simp only [List.map_append]
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hfor v 0 hv (by decide),
          hfor v 1 hv (by decide),
          hdisj v 0 v 1 hv (by decide) hv (by decide) (Or.inr (by decide))⟩,
          hfor v 2 hv (by decide), fun p hp q hq => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hdisj v 0 v 2 hv (by decide) hv (by decide) (Or.inr (by decide)) p hp q hq
        · exact hdisj v 1 v 2 hv (by decide) hv (by decide) (Or.inr (by decide)) p hp q hq
      · rw [List.mem_range] at hv₁ hv₂
        intro p hp₁ hp₂
        simp only [List.map_append, List.mem_append] at hp₁ hp₂
        rcases hp₁ with (h₁ | h₁) | h₁ <;> rcases hp₂ with (h₂ | h₂) | h₂
        all_goals exact hdisj v₁ _ v₂ _ hv₁ (by decide) hv₂ (by decide) (Or.inl hne) p h₁ p h₂ rfl
    have hve : ∀ p ∈ vertPts d |>.map point, ∀ q ∈ edgePts d es |>.map point, p ≠ q := by
      intro p hp₁ q hp₂ heq
      subst heq
      simp only [vertPts, List.mem_map, List.mem_range] at hp₁
      simp only [edgePts, List.mem_map, List.mem_flatMap, List.mem_range] at hp₂
      obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ := hp₁
      obtain ⟨q, ⟨u, -, w, -, hq⟩, heq⟩ := hp₂
      split at hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        have hne_c (c : ℕ) :
            point (vertPt v) ≠ point (edgePt d u w c) := by
          intro h
          simp only [vertPt, edgePt, point, toInt, Int.ofNat_zero, sub_zero, zero_sub,
            Prod.mk.injEq, true_and] at h
          have : (0 : ℤ) ≤ (2 ^ (stepExp d * edgeCode d u w c) : ℕ) := Int.natCast_nonneg _
          omega
        rcases hq with rfl | rfl | rfl
        · exact hne_c 0 heq.symm
        · exact hne_c 1 heq.symm
        · exact hne_c 2 heq.symm
      · simp at hq
    have hveg : ∀ p ∈ (vertPts d |>.map point) ++ (edgePts d es |>.map point),
        ∀ q ∈ gridPts d es |>.map point, p ≠ q := by
      intro p hp₁ q hp₂ heq
      subst heq
      have hx0 : p.1 = 0 := by
        simp only [List.mem_append, vertPts, edgePts, List.mem_map, List.mem_flatMap,
          List.mem_range] at hp₁
        rcases hp₁ with ⟨_, ⟨v, -, rfl⟩, rfl⟩ | ⟨q, ⟨u, -, w, -, hq⟩, rfl⟩
        · simp [vertPt, point, toInt]
        · split at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> simp [edgePt, point, toInt]
          · simp at hq
      simp only [gridPts, gridPtsFor, List.mem_map, List.mem_flatMap, List.mem_append,
        List.mem_range] at hp₂
      obtain ⟨q, ⟨v, -, hq⟩, rfl⟩ := hp₂
      have hpos : 0 < (point q).1 := by
        have hg (c a b : ℕ) : 0 < (point (gridPt d es v c a b)).1 := by
          rw [gridPt_coords]
          dsimp only
          have := uVal_pos d v a
          have := Nat.two_pow_pos (stepExp d * betaVal d es v c b)
          omega
        rcases hq with (⟨a, -, b, -, rfl⟩ | ⟨a, -, b, -, rfl⟩) | ⟨a, -, b, -, rfl⟩
        · exact hg 0 a b
        · exact hg 1 a b
        · exact hg 2 a b
      omega
    exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hvn, hen, hve⟩, hgn, hveg⟩
  · simp [target, budget, rank]
    omega

/-! ### Forward direction: 3-coloring to a line cover -/

private def lineH (d : ℕ) (vc : Var d) (a : Fin (rank d)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((0, (uVal d vc.1.val a.val : ℝ)),
   (1, (slope d (3 * vc.1.val + vc.2.val) : ℝ) + (uVal d vc.1.val a.val : ℝ)))

private def lineV (d : ℕ) (es : List (ℕ × ℕ)) (vc : Var d) (b : Fin (rank d)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((0, -((2 ^ (stepExp d * betaVal d es vc.1.val vc.2.val b.val) : ℕ) : ℝ)),
   (1, (slope d (3 * vc.1.val + vc.2.val) + 1 : ℝ) -
      ((2 ^ (stepExp d * betaVal d es vc.1.val vc.2.val b.val) : ℕ) : ℝ)))

private theorem lineH_span (d : ℕ) (vc : Var d) (a : Fin (rank d)) :
    line[ℝ, (lineH d vc a).1, (lineH d vc a).2] =
      slopeLine (slope d (3 * vc.1.val + vc.2.val)) (uVal d vc.1.val a.val) := rfl

private theorem lineV_span (d : ℕ) (es : List (ℕ × ℕ)) (vc : Var d) (b : Fin (rank d)) :
    line[ℝ, (lineV d es vc b).1, (lineV d es vc b).2] =
      slopeLine (slope d (3 * vc.1.val + vc.2.val) + 1)
        (-((2 ^ (stepExp d * betaVal d es vc.1.val vc.2.val b.val) : ℕ) : ℝ)) := by
  simp only [lineV, slopeLine, sub_eq_add_neg]

private theorem cover_of_colors {d : ℕ} {es : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hcol : ColProper col es) :
    CoveringPointsByLinesFeasible (target d es) := by
  let e : (Var d × Fin (rank d)) ≃ Fin (budget d) :=
    (Fintype.equivFin (Var d × Fin (rank d))).trans
      (finCongr (by
        simp only [Fintype.card_prod, Fintype.card_fin, budget]
        ring))
  let pick (p : Var d × Fin (rank d)) : (ℝ × ℝ) × (ℝ × ℝ) :=
    if col p.1.1.val = p.1.2 then lineH d p.1 p.2 else lineV d es p.1 p.2
  refine ⟨fun j => pick (e.symm j), fun j => ?_, fun q hq => ?_⟩
  · dsimp only [pick]
    split <;> simp [lineH, lineV, Prod.ext_iff]
  · suffices ∃ p : Var d × Fin (rank d), realPt q ∈ line[ℝ, (pick p).1, (pick p).2] by
      obtain ⟨p, hp⟩ := this
      exact ⟨e p, by simpa [realPt] using hp⟩
    simp only [target, List.mem_append] at hq
    rcases hq with (hv | he) | hg
    · simp only [vertPts, List.mem_map, List.mem_range] at hv
      obtain ⟨v, hv, rfl⟩ := hv
      let vc : Var d := (⟨v, hv⟩, col v)
      let a0 : Fin (rank d) := ⟨0, by unfold rank; omega⟩
      refine ⟨(vc, a0), ?_⟩
      simp only [pick, vc, ↓reduceIte, lineH_span, mem_slopeLine, realPt, vertPt, point, toInt,
        Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero, zero_add,
        sub_zero, Int.cast_natCast, a0, uVal]
    · simp only [edgePts, List.mem_flatMap, List.mem_range] at he
      obtain ⟨u, hu, w, hw, hmem⟩ := he
      split at hmem
      · next hcond =>
        obtain ⟨huw, hedge⟩ := hcond
        have hne : col u ≠ col w := by
          simp only [hasEdge, Bool.or_eq_true, decide_eq_true_eq] at hedge
          rcases hedge with hm | hm
          · exact hcol _ hm
          · exact (hcol _ hm).symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have cover_edge (c : Fin 3) (hq : q = edgePt d u w c.val) :
            ∃ p : Var d × Fin (rank d), realPt q ∈ line[ℝ, (pick p).1, (pick p).2] := by
          have hdisj : col u ≠ c ∨ col w ≠ c := by
            by_contra h
            push Not at h
            exact hne (h.1.trans h.2.symm)
          rcases hdisj with hcu | hcw
          · refine ⟨((⟨u, hu⟩, c), ⟨w, by unfold rank; omega⟩), ?_⟩
            simp only [pick, hcu, ↓reduceIte, lineV_span, mem_slopeLine, hq, realPt, edgePt, point,
              toInt, Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero,
              zero_add, zero_sub, Int.cast_neg, Int.cast_natCast, neg_inj]
            congr 3
            simp [betaVal, hw, hedge, min_eq_left huw.le, max_eq_right huw.le]
          · refine ⟨((⟨w, hw⟩, c), ⟨u, by unfold rank; omega⟩), ?_⟩
            simp only [pick, hcw, ↓reduceIte, lineV_span, mem_slopeLine, hq, realPt, edgePt, point,
              toInt, Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero,
              zero_add, zero_sub, Int.cast_neg, Int.cast_natCast, neg_inj]
            congr 3
            simp [betaVal, hu, hasEdge_comm es w u, hedge, min_eq_right huw.le, max_eq_left huw.le]
        rcases hmem with rfl | rfl | rfl
        · exact cover_edge ⟨0, by decide⟩ rfl
        · exact cover_edge ⟨1, by decide⟩ rfl
        · exact cover_edge ⟨2, by decide⟩ rfl
      · simp at hmem
    · simp only [gridPts, gridPtsFor, List.mem_flatMap, List.mem_append, List.mem_map,
        List.mem_range] at hg
      obtain ⟨v, hv, hmem⟩ := hg
      have cover_grid (c : Fin 3) (a b : Fin (rank d)) (hq : q = gridPt d es v c.val a.val b.val) :
          ∃ p : Var d × Fin (rank d), realPt q ∈ line[ℝ, (pick p).1, (pick p).2] := by
        let vc : Var d := (⟨v, hv⟩, c)
        by_cases hcv : col v = c
        · refine ⟨(vc, a), ?_⟩
          simp only [pick, vc, hcv, ↓reduceIte, lineH_span, mem_slopeLine, hq, realPt_gridPt]
        · refine ⟨(vc, b), ?_⟩
          simp only [pick, vc, hcv, ↓reduceIte, lineV_span, mem_slopeLine, hq, realPt_gridPt,
            ← baseW_pow, Nat.cast_pow]
          ring
      rcases hmem with (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩
      · exact cover_grid ⟨0, by decide⟩ ⟨a, ha⟩ ⟨b, hb⟩ rfl
      · exact cover_grid ⟨1, by decide⟩ ⟨a, ha⟩ ⟨b, hb⟩ rfl
      · exact cover_grid ⟨2, by decide⟩ ⟨a, ha⟩ ⟨b, hb⟩ rfl

/-! ### Backward direction: exponential gap, counting, and coloring extraction -/

private theorem exp_gap_impossible {M W b₁ b₂ b₃ : ℕ} {u₁ u₂ u₃ : ℕ}
    (hW : M + 1 ≤ W) (hu₁ : 1 ≤ u₁) (hu₁' : u₁ ≤ M)
    (hu₃ : 1 ≤ u₃) (hu₃' : u₃ ≤ M) (hne : u₁ ≠ u₂) (hb₁₂ : b₁ < b₂) (hb₂₃ : b₂ < b₃)
    (hcol : ((u₂ : ℝ) - u₁) * (-(W ^ b₃ : ℝ) - -(W ^ b₁ : ℝ)) =
      ((u₃ : ℝ) - u₁) * (-(W ^ b₂ : ℝ) - -(W ^ b₁ : ℝ))) : False := by
  have hW2 : 2 ≤ W := by omega
  have hWpos : (0 : ℝ) < (W : ℝ) ^ b₂ := by positivity
  have hpow₁ : (W : ℝ) ^ b₁ ≤ (W : ℝ) ^ b₂ :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ W)) hb₁₂.le
  have hpow₁_pos : (0 : ℝ) < (W : ℝ) ^ b₁ := by positivity
  have hpow₃ : (W : ℝ) * (W : ℝ) ^ b₂ ≤ (W : ℝ) ^ b₃ := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ W)) hb₂₃
  have hge : ((W : ℝ) - 1) * (W : ℝ) ^ b₂ ≤ (W : ℝ) ^ b₃ - (W : ℝ) ^ b₁ := by nlinarith
  have hlt : (W : ℝ) ^ b₂ - (W : ℝ) ^ b₁ < (W : ℝ) ^ b₂ := by linarith
  have hdiff₁ : (1 : ℝ) ≤ |(u₂ : ℝ) - u₁| := by
    have : 1 ≤ ((u₂ : ℤ) - u₁).natAbs := Int.natAbs_pos.mpr (by omega)
    have hcast : ((((u₂ : ℤ) - u₁).natAbs : ℕ) : ℝ) = |(u₂ : ℝ) - u₁| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast this
  have hdiff₃ : |(u₃ : ℝ) - u₁| < (M : ℝ) := by
    rw [abs_lt]
    constructor
    · exact_mod_cast (by omega : -(M : ℤ) < (u₃ : ℤ) - u₁)
    · exact_mod_cast (by omega : (u₃ : ℤ) - u₁ < M)
  have hW_ge2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW2
  have h1 : (0 : ℝ) ≤ (W : ℝ) ^ b₃ - (W : ℝ) ^ b₁ := by nlinarith
  have h2 : (0 : ℝ) ≤ (W : ℝ) ^ b₂ - (W : ℝ) ^ b₁ := by linarith
  have heq : |(u₂ : ℝ) - u₁| * ((W : ℝ) ^ b₃ - (W : ℝ) ^ b₁) =
      |(u₃ : ℝ) - u₁| * ((W : ℝ) ^ b₂ - (W : ℝ) ^ b₁) := by
    have h' : ((u₂ : ℝ) - u₁) * ((W : ℝ) ^ b₃ - (W : ℝ) ^ b₁) =
        ((u₃ : ℝ) - u₁) * ((W : ℝ) ^ b₂ - (W : ℝ) ^ b₁) := by linarith
    have := congrArg abs h'
    simpa [abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] using this
  have hMle : (M : ℝ) ≤ (W : ℝ) - 1 := by
    have : (M : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast hW
    linarith
  have hlhs : (M : ℝ) * (W : ℝ) ^ b₂ ≤ |(u₂ : ℝ) - u₁| * ((W : ℝ) ^ b₃ - (W : ℝ) ^ b₁) := by
    calc (M : ℝ) * (W : ℝ) ^ b₂
        ≤ ((W : ℝ) - 1) * (W : ℝ) ^ b₂ := by nlinarith
      _ ≤ (W : ℝ) ^ b₃ - (W : ℝ) ^ b₁ := hge
      _ ≤ |(u₂ : ℝ) - u₁| * ((W : ℝ) ^ b₃ - (W : ℝ) ^ b₁) := by nlinarith
  have hrhs : |(u₃ : ℝ) - u₁| * ((W : ℝ) ^ b₂ - (W : ℝ) ^ b₁) < (M : ℝ) * (W : ℝ) ^ b₂ := by
    have h3 : (0 : ℝ) ≤ |(u₃ : ℝ) - u₁| := abs_nonneg _
    have h4 : |(u₃ : ℝ) - u₁| * ((W : ℝ) ^ b₂ - (W : ℝ) ^ b₁) ≤ |(u₃ : ℝ) - u₁| * (W : ℝ) ^ b₂ :=
      mul_le_mul_of_nonneg_left hlt.le h3
    have h5 : |(u₃ : ℝ) - u₁| * (W : ℝ) ^ b₂ < (M : ℝ) * (W : ℝ) ^ b₂ :=
      mul_lt_mul_of_pos_right hdiff₃ hWpos
    linarith
  linarith

private theorem grid_three_collinear {d : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2)
    (vc : Var d) {p q : ℝ × ℝ} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin (rank d)}
    (hne₁₂ : (a₁, b₁) ≠ (a₂, b₂)) (hne₁₃ : (a₁, b₁) ≠ (a₃, b₃)) (hne₂₃ : (a₂, b₂) ≠ (a₃, b₃))
    (h₁ : realPt (gridPt d es vc.1.val vc.2.val a₁.val b₁.val) ∈ line[ℝ, p, q])
    (h₂ : realPt (gridPt d es vc.1.val vc.2.val a₂.val b₂.val) ∈ line[ℝ, p, q])
    (h₃ : realPt (gridPt d es vc.1.val vc.2.val a₃.val b₃.val) ∈ line[ℝ, p, q]) :
    (∃ a : Fin (rank d), line[ℝ, p, q] = line[ℝ, (lineH d vc a).1, (lineH d vc a).2]) ∨
      (∃ b : Fin (rank d), line[ℝ, p, q] = line[ℝ, (lineV d es vc b).1, (lineV d es vc b).2]) := by
  let gp (a b : Fin (rank d)) : ℝ × ℝ := realPt (gridPt d es vc.1.val vc.2.val a.val b.val)
  let u (a : Fin (rank d)) : ℕ := uVal d vc.1.val a.val
  let β (b : Fin (rank d)) : ℕ := betaVal d es vc.1.val vc.2.val b.val
  have hgp_ne : ∀ {x₁ y₁ x₂ y₂ : Fin (rank d)}, (x₁, y₁) ≠ (x₂, y₂) → gp x₁ y₁ ≠ gp x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hne heq
    apply hne
    have hpt : point (gridPt d es vc.1.val vc.2.val x₁.val y₁.val) =
        point (gridPt d es vc.1.val vc.2.val x₂.val y₂.val) := by
      simp only [gp, realPt, Prod.ext_iff, Prod.map_fst, Prod.map_snd, Int.cast_inj] at heq
      exact Prod.ext heq.1 heq.2
    obtain ⟨-, -, ha, hb⟩ :=
      gridPt_inj he vc.1.isLt vc.2.isLt x₁.isLt vc.1.isLt vc.2.isLt x₂.isLt hpt
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hmemH : ∀ a b, gp a b ∈ line[ℝ, (lineH d vc a).1, (lineH d vc a).2] := by
    intro a b
    simp only [gp, lineH_span, mem_slopeLine, realPt_gridPt]
  have hmemV : ∀ a b, gp a b ∈ line[ℝ, (lineV d es vc b).1, (lineV d es vc b).2] := by
    intro a b
    simp only [gp, lineV_span, mem_slopeLine, realPt_gridPt, ← baseW_pow, Nat.cast_pow]
    ring
  have hdet : ∀ {x₁ y₁ x₂ y₂ x₃ y₃ : Fin (rank d)},
      gp x₁ y₁ ∈ line[ℝ, p, q] → gp x₂ y₂ ∈ line[ℝ, p, q] → gp x₃ y₃ ∈ line[ℝ, p, q] →
      ((u x₂ : ℝ) - u x₁) * (-(baseW d ^ β y₃ : ℝ) - -(baseW d ^ β y₁ : ℝ)) =
        ((u x₃ : ℝ) - u x₁) * (-(baseW d ^ β y₂ : ℝ) - -(baseW d ^ β y₁ : ℝ)) := by
    intro x₁ y₁ x₂ y₂ x₃ y₃ g₁ g₂ g₃
    have hd := collinear_det g₁ g₂ g₃
    simp only [gp, realPt_gridPt] at hd
    change ((u x₂ : ℝ) - u x₁) * (-(baseW d ^ β y₃ : ℝ) - -(baseW d ^ β y₁ : ℝ)) = _
    linarith
  have sameA : ∀ {x y₁ y₂ : Fin (rank d)}, y₁ ≠ y₂ →
      gp x y₁ ∈ line[ℝ, p, q] → gp x y₂ ∈ line[ℝ, p, q] →
      line[ℝ, p, q] = line[ℝ, (lineH d vc x).1, (lineH d vc x).2] := by
    intro x y₁ y₂ hne g₁ g₂
    have hptne : gp x y₁ ≠ gp x y₂ := hgp_ne fun h => hne (congrArg Prod.snd h)
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne g₁ g₂ hptne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (hmemH x y₁) (hmemH x y₂) hptne)
  have sameB : ∀ {x₁ x₂ y : Fin (rank d)}, x₁ ≠ x₂ →
      gp x₁ y ∈ line[ℝ, p, q] → gp x₂ y ∈ line[ℝ, p, q] →
      line[ℝ, p, q] = line[ℝ, (lineV d es vc y).1, (lineV d es vc y).2] := by
    intro x₁ x₂ y hne g₁ g₂
    have hptne : gp x₁ y ≠ gp x₂ y := hgp_ne fun h => hne (congrArg Prod.fst h)
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne g₁ g₂ hptne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (hmemV x₁ y) (hmemV x₂ y) hptne)
  by_cases ha₁₂ : a₁ = a₂
  · subst ha₁₂
    exact Or.inl ⟨a₁, sameA (fun hb => hne₁₂ (by simp [hb])) h₁ h₂⟩
  by_cases ha₁₃ : a₁ = a₃
  · subst ha₁₃
    exact Or.inl ⟨a₁, sameA (fun hb => hne₁₃ (by simp [hb])) h₁ h₃⟩
  by_cases ha₂₃ : a₂ = a₃
  · subst ha₂₃
    exact Or.inl ⟨a₂, sameA (fun hb => hne₂₃ (by simp [hb])) h₂ h₃⟩
  by_cases hb₁₂ : b₁ = b₂
  · subst hb₁₂
    exact Or.inr ⟨b₁, sameB ha₁₂ h₁ h₂⟩
  by_cases hb₁₃ : b₁ = b₃
  · subst hb₁₃
    exact Or.inr ⟨b₁, sameB ha₁₃ h₁ h₃⟩
  by_cases hb₂₃ : b₂ = b₃
  · subst hb₂₃
    exact Or.inr ⟨b₂, sameB ha₂₃ h₂ h₃⟩
  exfalso
  have hβne : ∀ {y₁ y₂ : Fin (rank d)}, y₁ ≠ y₂ → β y₁ ≠ β y₂ := fun hne heq =>
    hne (Fin.ext (betaVal_inj he vc.1.isLt vc.2.isLt heq))
  have hune : ∀ {x₁ x₂ : Fin (rank d)}, x₁ ≠ x₂ → u x₁ ≠ u x₂ := fun hne heq =>
    hne (Fin.ext (uVal_inj vc.1.isLt heq))
  have kill : ∀ {x₁ y₁ x₂ y₂ x₃ y₃ : Fin (rank d)},
      x₁ ≠ x₂ → β y₁ < β y₂ → β y₂ < β y₃ →
      gp x₁ y₁ ∈ line[ℝ, p, q] → gp x₂ y₂ ∈ line[ℝ, p, q] → gp x₃ y₃ ∈ line[ℝ, p, q] → False :=
    fun {x₁ _ x₂ _ x₃ _} hx h12 h23 g₁ g₂ g₃ =>
      exp_gap_impossible (M := 7 * d) (W := baseW d) (baseW_gt d)
        (uVal_pos ..) (uVal_le vc.1.isLt x₁.isLt)
        (uVal_pos ..) (uVal_le vc.1.isLt x₃.isLt)
        (hune hx) h12 h23 (hdet g₁ g₂ g₃)
  rcases Nat.lt_or_gt_of_ne (hβne hb₁₂) with h12 | h21
  · rcases Nat.lt_or_gt_of_ne (hβne hb₂₃) with h23 | h32
    · exact kill ha₁₂ h12 h23 h₁ h₂ h₃
    · rcases Nat.lt_or_gt_of_ne (hβne hb₁₃) with h13 | h31
      · exact kill ha₁₃ h13 h32 h₁ h₃ h₂
      · exact kill (Ne.symm ha₁₃) h31 h12 h₃ h₁ h₂
  · rcases Nat.lt_or_gt_of_ne (hβne hb₁₃) with h13 | h31
    · exact kill (Ne.symm ha₁₂) h21 h13 h₂ h₁ h₃
    · rcases Nat.lt_or_gt_of_ne (hβne hb₂₃) with h23 | h32
      · exact kill ha₂₃ h23 h31 h₂ h₃ h₁
      · exact kill (Ne.symm ha₂₃) h32 h21 h₃ h₂ h₁

private theorem gridPt_not_mem_other_gadget {d : ℕ} {es : List (ℕ × ℕ)}
    {vc vc' : Var d} (hne : vc ≠ vc') (a b : Fin (rank d))
    {s' : ℕ} (hs' : s' = slope d (3 * vc'.1.val + vc'.2.val) ∨
      s' = slope d (3 * vc'.1.val + vc'.2.val) + 1)
    {c' : ℝ} (hc' : |c'| ≤ (baseW d ^ bMax d : ℝ)) :
    realPt (gridPt d es vc.1.val vc.2.val a.val b.val) ∉ slopeLine s' c' := by
  rw [mem_slopeLine, realPt_gridPt]
  dsimp only
  set B : ℝ := (baseW d ^ bMax d : ℝ)
  have hBpos : (1 : ℝ) ≤ B := by
    have : 1 ≤ baseW d ^ bMax d := Nat.one_le_pow _ _ (by unfold baseW; positivity)
    dsimp only [B]
    exact_mod_cast this
  have hB4 : ((2 ^ slopeExp d : ℕ) : ℝ) = 4 * B := by
    have hnat : 2 ^ slopeExp d = 4 * baseW d ^ bMax d := by
      rw [slopeExp, pow_add, ← baseW_pow]
      ring
    dsimp only [B]
    exact_mod_cast hnat
  have hi_ne : 3 * vc.1.val + vc.2.val ≠ 3 * vc'.1.val + vc'.2.val := by
    intro heq
    apply hne
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hslope_gap : 4 * B - 1 ≤ |(slope d (3 * vc.1.val + vc.2.val) : ℝ) - (s' : ℝ)| := by
    have hdiff : 4 * B ≤
        |(slope d (3 * vc.1.val + vc.2.val) : ℝ) - (slope d (3 * vc'.1.val + vc'.2.val) : ℝ)| := by
      have hfac : (slope d (3 * vc.1.val + vc.2.val) : ℝ) -
          (slope d (3 * vc'.1.val + vc'.2.val) : ℝ) =
          (((3 * vc.1.val + vc.2.val : ℕ) : ℝ) - (3 * vc'.1.val + vc'.2.val : ℕ)) * (4 * B) := by
        simp only [slope, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hB4]
        ring
      have h4B : (0 : ℝ) ≤ 4 * B := by linarith
      rw [hfac, abs_mul, abs_of_nonneg h4B]
      have hge1 : (1 : ℝ) ≤
          |((3 * vc.1.val + vc.2.val : ℕ) : ℝ) - (3 * vc'.1.val + vc'.2.val : ℕ)| := by
        have hnat : 1 ≤ (((3 * vc.1.val + vc.2.val : ℕ) : ℤ) -
            (3 * vc'.1.val + vc'.2.val : ℕ)).natAbs := Int.natAbs_pos.mpr (by omega)
        have hcast : (((((3 * vc.1.val + vc.2.val : ℕ) : ℤ) -
            (3 * vc'.1.val + vc'.2.val : ℕ)).natAbs : ℕ) : ℝ) =
            |((3 * vc.1.val + vc.2.val : ℕ) : ℝ) - (3 * vc'.1.val + vc'.2.val : ℕ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs]
          push_cast
          rfl
        rw [← hcast]
        exact_mod_cast hnat
      nlinarith
    rcases hs' with rfl | rfl
    · linarith
    · rw [Nat.cast_add, Nat.cast_one]
      have htri := abs_sub_abs_le_abs_sub
        ((slope d (3 * vc.1.val + vc.2.val) : ℝ) - slope d (3 * vc'.1.val + vc'.2.val)) 1
      rw [abs_one] at htri
      have hsub : (slope d (3 * vc.1.val + vc.2.val) : ℝ) -
          (slope d (3 * vc'.1.val + vc'.2.val) + 1) =
          ((slope d (3 * vc.1.val + vc.2.val) : ℝ) - slope d (3 * vc'.1.val + vc'.2.val)) - 1 := by
        ring
      rw [hsub]
      linarith
  set x : ℝ := (uVal d vc.1.val a.val : ℝ) + ((baseW d : ℝ) ^ betaVal d es vc.1.val vc.2.val b.val)
  have hx_ge : (2 : ℝ) ≤ x := by
    have h1 : 1 ≤ uVal d vc.1.val a.val := uVal_pos ..
    have h2 : 1 ≤ baseW d ^ betaVal d es vc.1.val vc.2.val b.val :=
      Nat.one_le_pow _ _ (by unfold baseW; positivity)
    have hsum : 2 ≤ uVal d vc.1.val a.val + baseW d ^ betaVal d es vc.1.val vc.2.val b.val := by
      omega
    dsimp only [x]
    exact_mod_cast hsum
  have hu_le : (uVal d vc.1.val a.val : ℝ) ≤ B := by
    have h1 : uVal d vc.1.val a.val ≤ baseW d := (uVal_le vc.1.isLt a.isLt).trans (baseW_gt d).le
    have h2 : baseW d ≤ baseW d ^ bMax d :=
      Nat.le_self_pow (by unfold bMax rank; omega) _
    dsimp only [B]
    exact_mod_cast h1.trans h2
  intro heq
  have hre : ((slope d (3 * vc.1.val + vc.2.val) : ℝ) - s') * x =
      c' - uVal d vc.1.val a.val := by linarith
  have habs := congrArg abs hre
  have hx0 : (0 : ℝ) ≤ x := by linarith
  rw [abs_mul, abs_of_nonneg hx0] at habs
  have hrhs : |c' - uVal d vc.1.val a.val| ≤ 2 * B := by
    have hu0 : (0 : ℝ) ≤ uVal d vc.1.val a.val := Nat.cast_nonneg _
    have := abs_sub c' (uVal d vc.1.val a.val)
    rw [abs_of_nonneg hu0] at this
    linarith
  nlinarith

private theorem grid_balance {c a b : ℕ} (hc : 0 < c) (ha : a ≤ c + 1) (hb : b ≤ c + 1) :
    c * (a + b) ≤ a * b + c * (c + 1) ∧
      (c * (a + b) = a * b + c * (c + 1) →
        (a = 0 ∧ b = c + 1) ∨ (a = c + 1 ∧ b = 0)) := by
  have h1 : c * (a + b) ≤ a * b + c * (c + 1) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · nlinarith
    rcases eq_or_ne b 0 with rfl | hb0
    · nlinarith
    rcases eq_or_lt_of_le ha with rfl | halt
    · nlinarith
    rcases eq_or_lt_of_le hb with rfl | hblt
    · nlinarith
    nlinarith
  refine ⟨h1, fun heq => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · left; exact ⟨rfl, by nlinarith⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · right; exact ⟨by nlinarith, rfl⟩
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  rcases eq_or_lt_of_le ha with rfl | halt
  · exfalso; nlinarith
  rcases eq_or_lt_of_le hb with rfl | hblt
  · exfalso; nlinarith
  exfalso
  nlinarith

private theorem colors_of_cover {d : ℕ} (hd : 1 ≤ d) {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2)
    (hf : CoveringPointsByLinesFeasible (target d es)) :
    ∃ col : ℕ → Fin 3, ColProper col es := by
  classical
  obtain ⟨L, -, hcov⟩ := hf
  let lineOf (j : Fin (budget d)) : AffineSubspace ℝ (ℝ × ℝ) := line[ℝ, (L j).1, (L j).2]
  let H (vc : Var d) (a : Fin (rank d)) : AffineSubspace ℝ (ℝ × ℝ) :=
    line[ℝ, (lineH d vc a).1, (lineH d vc a).2]
  let V (vc : Var d) (b : Fin (rank d)) : AffineSubspace ℝ (ℝ × ℝ) :=
    line[ℝ, (lineV d es vc b).1, (lineV d es vc b).2]
  have hH_inj : ∀ {vc₁ a₁ vc₂ a₂}, H vc₁ a₁ = H vc₂ a₂ → vc₁ = vc₂ ∧ a₁ = a₂ := by
    intro vc₁ a₁ vc₂ a₂ h
    simp only [H, lineH_span] at h
    obtain ⟨hm, hb⟩ := slopeLine_inj h
    have hsl : slope d (3 * vc₁.1.val + vc₁.2.val) = slope d (3 * vc₂.1.val + vc₂.2.val) := by
      exact_mod_cast hm
    have hi : 3 * vc₁.1.val + vc₁.2.val = 3 * vc₂.1.val + vc₂.2.val := by
      unfold slope at hsl
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hsl
      omega
    have hvc : vc₁ = vc₂ := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst hvc
    have hu : uVal d vc₁.1.val a₁.val = uVal d vc₁.1.val a₂.val := by exact_mod_cast hb
    exact ⟨rfl, Fin.ext (uVal_inj vc₁.1.isLt hu)⟩
  have hV_inj : ∀ {vc₁ b₁ vc₂ b₂}, V vc₁ b₁ = V vc₂ b₂ → vc₁ = vc₂ ∧ b₁ = b₂ := by
    intro vc₁ b₁ vc₂ b₂ h
    simp only [V, lineV_span] at h
    obtain ⟨hm, hb⟩ := slopeLine_inj h
    have hsl : slope d (3 * vc₁.1.val + vc₁.2.val) = slope d (3 * vc₂.1.val + vc₂.2.val) := by
      have hm' : (slope d (3 * vc₁.1.val + vc₁.2.val) : ℝ) =
          (slope d (3 * vc₂.1.val + vc₂.2.val) : ℝ) := by linarith
      exact_mod_cast hm'
    have hi : 3 * vc₁.1.val + vc₁.2.val = 3 * vc₂.1.val + vc₂.2.val := by
      unfold slope at hsl
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hsl
      omega
    have hvc : vc₁ = vc₂ := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst hvc
    have hpow : 2 ^ (stepExp d * betaVal d es vc₁.1.val vc₁.2.val b₁.val) =
        2 ^ (stepExp d * betaVal d es vc₁.1.val vc₁.2.val b₂.val) := by
      have hb' : ((2 ^ (stepExp d * betaVal d es vc₁.1.val vc₁.2.val b₁.val) : ℕ) : ℝ) =
          ((2 ^ (stepExp d * betaVal d es vc₁.1.val vc₁.2.val b₂.val) : ℕ) : ℝ) := by linarith
      exact_mod_cast hb'
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
    have hβ := Nat.eq_of_mul_eq_mul_left (by unfold stepExp; omega) hexp
    exact ⟨rfl, Fin.ext (betaVal_inj he vc₁.1.isLt vc₁.2.isLt hβ)⟩
  have hHV_ne : ∀ vc₁ a vc₂ b, H vc₁ a ≠ V vc₂ b := by
    intro vc₁ a vc₂ b h
    simp only [H, V, lineH_span, lineV_span] at h
    obtain ⟨hm, -⟩ := slopeLine_inj h
    have hsl : slope d (3 * vc₁.1.val + vc₁.2.val) = slope d (3 * vc₂.1.val + vc₂.2.val) + 1 := by
      exact_mod_cast hm
    have heven (i : ℕ) : 2 ∣ slope d i := by
      unfold slope slopeExp
      rw [pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 2 ∣ 2 ^ 2) _) _
    have h1 := heven (3 * vc₁.1.val + vc₁.2.val)
    have h2 := heven (3 * vc₂.1.val + vc₂.2.val)
    omega
  let gadgetLine : (Var d × Fin (rank d)) ⊕ (Var d × Fin (rank d)) →
      AffineSubspace ℝ (ℝ × ℝ) :=
    Sum.elim (fun p => H p.1 p.2) (fun p => V p.1 p.2)
  have hgad_inj : Function.Injective gadgetLine := by
    rintro (⟨vc₁, a₁⟩ | ⟨vc₁, b₁⟩) (⟨vc₂, a₂⟩ | ⟨vc₂, b₂⟩) h
    · obtain ⟨rfl, rfl⟩ := hH_inj h; rfl
    · exact (hHV_ne _ _ _ _ h).elim
    · exact (hHV_ne _ _ _ _ h.symm).elim
    · obtain ⟨rfl, rfl⟩ := hV_inj h; rfl
  let hitH (vc : Var d) : Finset (Fin (rank d)) :=
    Finset.univ.filter fun a => ∃ j, lineOf j = H vc a
  let hitV (vc : Var d) : Finset (Fin (rank d)) :=
    Finset.univ.filter fun b => ∃ j, lineOf j = V vc b
  let isGadget (j : Fin (budget d)) : Prop := ∃ g, lineOf j = gadgetLine g
  let goodIdx : Finset (Fin (budget d)) := Finset.univ.filter isGadget
  let extraIdx : Finset (Fin (budget d)) := Finset.univ.filter fun j => ¬ isGadget j
  have hpart : goodIdx.card + extraIdx.card = budget d := by
    have hdisj : Disjoint goodIdx extraIdx := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => h₂ h₁
    have hunion : goodIdx ∪ extraIdx = Finset.univ := by
      ext j
      simp [goodIdx, extraIdx, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hhit_le : (∑ vc : Var d, ((hitH vc).card + (hitV vc).card)) ≤ goodIdx.card := by
    let hitAll : Finset ((Var d × Fin (rank d)) ⊕ (Var d × Fin (rank d))) :=
      Finset.univ.filter fun g => ∃ j, lineOf j = gadgetLine g
    have hcard : hitAll.card = ∑ vc : Var d, ((hitH vc).card + (hitV vc).card) := by
      have hsum : hitAll =
          (Finset.univ.filter fun p : Var d × Fin (rank d) => ∃ j, lineOf j = H p.1 p.2).disjSum
          (Finset.univ.filter fun p : Var d × Fin (rank d) => ∃ j, lineOf j = V p.1 p.2) := by
        ext x
        cases x <;> simp [hitAll, gadgetLine]
      rw [hsum, Finset.card_disjSum, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun vc _ => ?_
        rw [Finset.card_filter]
      · rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun vc _ => ?_
        rw [Finset.card_filter]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun g => if h : ∃ j, lineOf j = gadgetLine g then
        Classical.choose h else ⟨0, by unfold budget rank; nlinarith⟩) ?_ ?_
    · intro g hg
      have h : ∃ j, lineOf j = gadgetLine g := (Finset.mem_filter.mp hg).2
      simp only [h, ↓reduceDIte, goodIdx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, Classical.choose_spec h⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      have h₁ : ∃ j, lineOf j = gadgetLine g₁ := (Finset.mem_filter.mp hg₁).2
      have h₂ : ∃ j, lineOf j = gadgetLine g₂ := (Finset.mem_filter.mp hg₂).2
      simp only [h₁, h₂, ↓reduceDIte] at heq
      exact hgad_inj ((Classical.choose_spec h₁).symm.trans
        ((congrArg lineOf heq).trans (Classical.choose_spec h₂)))
  let missH (vc : Var d) : Finset (Fin (rank d)) := Finset.univ \ hitH vc
  let missV (vc : Var d) : Finset (Fin (rank d)) := Finset.univ \ hitV vc
  have hmh (vc : Var d) : (hitH vc).card + (missH vc).card = rank d := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (hitH vc))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change (missH vc).card + (hitH vc).card = rank d at this
    omega
  have hmv (vc : Var d) : (hitV vc).card + (missV vc).card = rank d := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (hitV vc))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change (missV vc).card + (hitV vc).card = rank d at this
    omega
  let uncovered : Finset (Var d × Fin (rank d) × Fin (rank d)) :=
    Finset.univ.filter fun t => t.2.1 ∈ missH t.1 ∧ t.2.2 ∈ missV t.1
  have hunc_card : uncovered.card = ∑ vc : Var d, (missH vc).card * (missV vc).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vc _ => ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (rank d),
        (∑ b : Fin (rank d), if a ∈ missH vc ∧ b ∈ missV vc then 1 else 0) =
          if a ∈ missH vc then (missV vc).card else 0 := by
      intro a
      by_cases ha : a ∈ missH vc
      · simp [ha]
      · simp [ha]
    simp only [hinner, Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter, mul_zero, add_zero]
  have hunc_extra : ∀ t ∈ uncovered, ∃ j ∈ extraIdx,
      realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j := by
    rintro ⟨⟨v, c⟩, a, b⟩ ht
    simp only [uncovered, Finset.mem_filter, Finset.mem_univ, true_and, missH, missV,
      Finset.mem_sdiff] at ht
    have hmem : gridPt d es v.val c.val a.val b.val ∈ (target d es).1 := by
      simp only [target, gridPts, gridPtsFor, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      right
      refine ⟨v.val, v.isLt, ?_⟩
      fin_cases c
      · left; left; exact ⟨a.val, a.isLt, b.val, b.isLt, rfl⟩
      · left; right; exact ⟨a.val, a.isLt, b.val, b.isLt, rfl⟩
      · right; exact ⟨a.val, a.isLt, b.val, b.isLt, rfl⟩
    obtain ⟨j, hj⟩ := hcov _ hmem
    refine ⟨j, ?_, hj⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨⟨vc', a'⟩ | ⟨vc', b'⟩, hlj⟩
    · by_cases hvc : (v, c) = vc'
      · subst hvc
        change realPt (gridPt d es v.val c.val a.val b.val) ∈ lineOf j at hj
        rw [hlj] at hj
        simp only [gadgetLine, Sum.elim_inl, H, lineH_span, mem_slopeLine, realPt_gridPt] at hj
        have hu : uVal d v.val a.val = uVal d v.val a'.val := by
          have : (uVal d v.val a.val : ℝ) = (uVal d v.val a'.val : ℝ) := by linarith
          exact_mod_cast this
        have hae : a = a' := Fin.ext (uVal_inj v.isLt hu)
        subst hae
        exact ht.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hlj⟩)
      · have hu_bound : |(uVal d vc'.1.val a'.val : ℝ)| ≤ (baseW d ^ bMax d : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : uVal d vc'.1.val a'.val ≤ baseW d :=
            (uVal_le vc'.1.isLt a'.isLt).trans (baseW_gt d).le
          have h2 : baseW d ≤ baseW d ^ bMax d :=
            Nat.le_self_pow (by unfold bMax rank; omega) _
          exact_mod_cast h1.trans h2
        change realPt (gridPt d es v.val c.val a.val b.val) ∈ lineOf j at hj
        rw [show lineOf j = slopeLine (slope d (3 * vc'.1.val + vc'.2.val))
            (uVal d vc'.1.val a'.val) from hlj] at hj
        exact gridPt_not_mem_other_gadget hvc a b (Or.inl rfl) hu_bound hj
    · by_cases hvc : (v, c) = vc'
      · subst hvc
        change realPt (gridPt d es v.val c.val a.val b.val) ∈ lineOf j at hj
        rw [hlj] at hj
        simp only [gadgetLine, Sum.elim_inr, V, lineV_span, mem_slopeLine, realPt_gridPt,
          ← baseW_pow, Nat.cast_pow] at hj
        have hpow : baseW d ^ betaVal d es v.val c.val b.val =
            baseW d ^ betaVal d es v.val c.val b'.val := by
          have : ((baseW d : ℝ) ^ betaVal d es v.val c.val b.val) =
              ((baseW d : ℝ) ^ betaVal d es v.val c.val b'.val) := by linarith
          exact_mod_cast this
        rw [baseW_pow, baseW_pow] at hpow
        have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
        have hβ := Nat.eq_of_mul_eq_mul_left (by unfold stepExp; omega) hexp
        have hbe : b = b' := Fin.ext (betaVal_inj he v.isLt c.isLt hβ)
        subst hbe
        exact ht.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hlj⟩)
      · have hβ_bound :
            |-((2 ^ (stepExp d * betaVal d es vc'.1.val vc'.2.val b'.val) : ℕ) : ℝ)| ≤
            (baseW d ^ bMax d : ℝ) := by
          rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _), ← baseW_pow]
          have h1 : betaVal d es vc'.1.val vc'.2.val b'.val ≤ bMax d :=
            betaVal_le vc'.1.isLt vc'.2.isLt b'.isLt
          exact_mod_cast Nat.pow_le_pow_right (by unfold baseW; positivity) h1
        change realPt (gridPt d es v.val c.val a.val b.val) ∈ lineOf j at hj
        rw [show lineOf j = slopeLine ((slope d (3 * vc'.1.val + vc'.2.val) + 1 : ℕ) : ℝ)
            (-((2 ^ (stepExp d * betaVal d es vc'.1.val vc'.2.val b'.val) : ℕ) : ℝ)) by
          rw [Nat.cast_add, Nat.cast_one]; exact hlj] at hj
        exact gridPt_not_mem_other_gadget hvc a b (Or.inr rfl) hβ_bound hj
  have hfiber : ∀ j ∈ extraIdx,
      (uncovered.filter fun t =>
        realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j).card ≤ 6 * d := by
    intro j hj
    have hjnot : ¬ isGadget j := (Finset.mem_filter.mp hj).2
    have hper : ∀ vc : Var d,
        (Finset.univ.filter fun ab : Fin (rank d) × Fin (rank d) =>
          realPt (gridPt d es vc.1.val vc.2.val ab.1.val ab.2.val) ∈ lineOf j).card ≤ 2 := by
      intro vc
      by_contra hgt
      push Not at hgt
      set S := Finset.univ.filter fun ab : Fin (rank d) × Fin (rank d) =>
        realPt (gridPt d es vc.1.val vc.2.val ab.1.val ab.2.val) ∈ lineOf j
      have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p₁, hp₁⟩ := h1
      have h2 : (S.erase p₁).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hp₁]; omega)
      obtain ⟨p₂, hp₂⟩ := h2
      have h3 : ((S.erase p₁).erase p₂).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hp₂, Finset.card_erase_of_mem hp₁]; omega)
      obtain ⟨p₃, hp₃⟩ := h3
      have hne₂₁ : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂).1
      have hp₂S : p₂ ∈ S := (Finset.mem_erase.mp hp₂).2
      have hne₃₂ : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃).1
      have hne₃₁ : p₃ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃).2).1
      have hp₃S : p₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃).2).2
      have hm₁ := (Finset.mem_filter.mp hp₁).2
      have hm₂ := (Finset.mem_filter.mp hp₂S).2
      have hm₃ := (Finset.mem_filter.mp hp₃S).2
      rcases grid_three_collinear he vc hne₂₁.symm hne₃₁.symm hne₃₂.symm hm₁ hm₂ hm₃ with
        ⟨a, ha⟩ | ⟨b, hb⟩
      · exact hjnot ⟨Sum.inl (vc, a), ha⟩
      · exact hjnot ⟨Sum.inr (vc, b), hb⟩
    calc (uncovered.filter fun t =>
            realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j).card
        ≤ (Finset.univ.filter fun t : Var d × Fin (rank d) × Fin (rank d) =>
            realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = ∑ vc : Var d, (Finset.univ.filter fun ab : Fin (rank d) × Fin (rank d) =>
            realPt (gridPt d es vc.1.val vc.2.val ab.1.val ab.2.val) ∈ lineOf j).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun vc _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _vc : Var d, 2 := Finset.sum_le_sum fun vc _ => hper vc
      _ = 6 * d := by simp [Var]; ring
  have hunc_le : uncovered.card ≤ extraIdx.card * (6 * d) := by
    have hsub : uncovered ⊆ extraIdx.biUnion fun j =>
        uncovered.filter fun t =>
          realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j := by
      intro t ht
      obtain ⟨j, hj, hmem⟩ := hunc_extra t ht
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨ht, hmem⟩⟩
    calc uncovered.card
        ≤ (extraIdx.biUnion fun j => uncovered.filter fun t =>
            realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ extraIdx, (uncovered.filter fun t =>
            realPt (gridPt d es t.1.1.val t.1.2.val t.2.1.val t.2.2.val) ∈ lineOf j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ extraIdx, (6 * d) := Finset.sum_le_sum hfiber
      _ = extraIdx.card * (6 * d) := by simp
  have hsum_rank : (∑ _vc : Var d, rank d) = budget d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, budget]
    ring
  have hsum_miss : budget d + extraIdx.card ≤
      ∑ vc : Var d, ((missH vc).card + (missV vc).card) := by
    have htot : (∑ vc : Var d, ((hitH vc).card + (hitV vc).card)) +
        (∑ vc : Var d, ((missH vc).card + (missV vc).card)) = 2 * budget d := by
      rw [← Finset.sum_add_distrib]
      have : ∀ vc : Var d, (hitH vc).card + (hitV vc).card +
          ((missH vc).card + (missV vc).card) = 2 * rank d := by
        intro vc
        have := hmh vc
        have := hmv vc
        omega
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul, budget]
      ring
    omega
  have hbal_sum : (∑ vc : Var d, ((missH vc).card * (missV vc).card + (6 * d) * rank d)) ≤
      ∑ vc : Var d, (6 * d) * ((missH vc).card + (missV vc).card) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_rank, ← hunc_card]
    have h1 : (6 * d) * budget d + (6 * d) * extraIdx.card ≤
        (6 * d) * ∑ vc : Var d, ((missH vc).card + (missV vc).card) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hsum_miss
    have h2 : uncovered.card ≤ (6 * d) * extraIdx.card := by simpa [mul_comm] using hunc_le
    omega
  have hbal_le : ∀ vc ∈ (Finset.univ : Finset (Var d)),
      (6 * d) * ((missH vc).card + (missV vc).card) ≤
        (missH vc).card * (missV vc).card + (6 * d) * rank d := fun vc _ =>
    (grid_balance (c := 6 * d) (by omega) (by have := hmh vc; unfold rank at *; omega)
      (by have := hmv vc; unfold rank at *; omega)).1
  have hbal_eq : ∀ vc : Var d,
      (6 * d) * ((missH vc).card + (missV vc).card) =
        (missH vc).card * (missV vc).card + (6 * d) * rank d := by
    have hsum_eq : (∑ vc : Var d, (6 * d) * ((missH vc).card + (missV vc).card)) =
        ∑ vc : Var d, ((missH vc).card * (missV vc).card + (6 * d) * rank d) :=
      le_antisymm (Finset.sum_le_sum hbal_le) hbal_sum
    exact fun vc => (Finset.sum_eq_sum_iff_of_le hbal_le).mp hsum_eq vc (Finset.mem_univ _)
  have hchoice : ∀ vc : Var d,
      ((missH vc).card = 0 ∧ (missV vc).card = rank d) ∨
        ((missH vc).card = rank d ∧ (missV vc).card = 0) := fun vc =>
    (grid_balance (c := 6 * d) (by omega) (by have := hmh vc; unfold rank at *; omega)
      (by have := hmv vc; unfold rank at *; omega)).2 (hbal_eq vc)
  have hextra0 : extraIdx.card = 0 := by
    have hsum_eq : (∑ vc : Var d, ((missH vc).card + (missV vc).card)) = budget d := by
      have hterm : ∀ vc : Var d, (missH vc).card + (missV vc).card = rank d := by
        intro vc
        rcases hchoice vc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      simp only [hterm, hsum_rank]
    omega
  have hall_gadget : ∀ j : Fin (budget d), isGadget j := by
    intro j
    by_contra h
    have : j ∈ extraIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have := Finset.card_pos.mpr ⟨j, this⟩
    omega
  have hex_color : ∀ v : Fin d, ∃ c : Fin 3, (missH (v, c)).card = 0 := by
    intro v
    have hmem : vertPt v.val ∈ (target d es).1 := by
      simp only [target, vertPts, List.mem_append, List.mem_map, List.mem_range]
      left; left; exact ⟨v.val, v.isLt, rfl⟩
    obtain ⟨j, hj⟩ := hcov _ hmem
    change realPt (vertPt v.val) ∈ lineOf j at hj
    obtain ⟨⟨vc, a⟩ | ⟨vc, b⟩, hlj⟩ := hall_gadget j
    · rw [hlj] at hj
      simp only [gadgetLine, Sum.elim_inl, H, lineH_span, mem_slopeLine, realPt, vertPt, point,
        toInt, Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero,
        zero_add, sub_zero, Int.cast_natCast] at hj
      have hu : v.val + 1 = uVal d vc.1.val a.val := by exact_mod_cast hj
      have ha0 : a.val = 0 := by
        unfold uVal at hu
        split at hu
        · assumption
        · omega
      have hvv : vc.1 = v := by
        unfold uVal at hu
        simp only [ha0, ↓reduceIte] at hu
        exact Fin.ext (by omega)
      refine ⟨vc.2, ?_⟩
      have hhit : a ∈ hitH vc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hlj⟩
      have hpos : 0 < (hitH vc).card := Finset.card_pos.mpr ⟨a, hhit⟩
      rw [← hvv]
      rcases hchoice vc with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · have := hmh vc; omega
    · rw [hlj] at hj
      simp only [gadgetLine, Sum.elim_inr, V, lineV_span, mem_slopeLine, realPt, vertPt, point,
        toInt, Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero,
        zero_add, sub_zero, Int.cast_natCast] at hj
      have hpos : (0 : ℝ) < (v.val : ℝ) + 1 := by positivity
      have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (stepExp d * betaVal d es vc.1.val vc.2.val b.val) := by
        positivity
      push_cast at hj
      linarith
  let col (v : ℕ) : Fin 3 := if h : v < d then Classical.choose (hex_color ⟨v, h⟩) else 0
  refine ⟨col, fun e hm => ?_⟩
  obtain ⟨hu_lt, hw_lt, hne⟩ := he e hm
  intro hceq
  set c := col e.1
  have hc1 : (missH (⟨e.1, hu_lt⟩, c)).card = 0 := by
    have := Classical.choose_spec (hex_color ⟨e.1, hu_lt⟩)
    simpa [c, col, hu_lt] using this
  have hc2 : (missH (⟨e.2, hw_lt⟩, c)).card = 0 := by
    have := Classical.choose_spec (hex_color ⟨e.2, hw_lt⟩)
    simpa [c, hceq, col, hw_lt] using this
  let u := min e.1 e.2
  let w := max e.1 e.2
  have huw : u < w := by omega
  have hu_lt' : u < d := by omega
  have hw_lt' : w < d := by omega
  have hedge : hasEdge es u w = true := by
    simp only [hasEdge, Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; simpa [u, w, min_eq_left hlt.le, max_eq_right hlt.le] using hm
    · right; simpa [u, w, min_eq_right hgt.le, max_eq_left hgt.le] using hm
  have hmem : edgePt d u w c.val ∈ (target d es).1 := by
    simp only [target, edgePts, List.mem_append, List.mem_flatMap, List.mem_range]
    left; right
    refine ⟨u, hu_lt', w, hw_lt', ?_⟩
    simp only [huw, hedge, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    have hc_cases : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc_cases with hc0 | hc1' | hc2'
    · simp [hc0]
    · simp [hc1']
    · simp [hc2']
  obtain ⟨j, hj⟩ := hcov _ hmem
  change realPt (edgePt d u w c.val) ∈ lineOf j at hj
  obtain ⟨⟨vc, a⟩ | ⟨vc, b⟩, hlj⟩ := hall_gadget j
  · rw [hlj] at hj
    simp only [gadgetLine, Sum.elim_inl, H, lineH_span, mem_slopeLine, realPt, edgePt, point,
      toInt, Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero,
      zero_add, zero_sub, Int.cast_neg, Int.cast_natCast] at hj
    have h1 : (1 : ℝ) ≤ (uVal d vc.1.val a.val : ℝ) := by exact_mod_cast uVal_pos d vc.1.val a.val
    have h2 : (0 : ℝ) ≤ ((2 ^ (stepExp d * edgeCode d u w c.val) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [hlj] at hj
    simp only [gadgetLine, Sum.elim_inr, V, lineV_span, mem_slopeLine, realPt, edgePt, point,
      toInt, Prod.map_fst, Prod.map_snd, Int.ofNat_zero, sub_self, Int.cast_zero, mul_zero,
      zero_add, zero_sub, Int.cast_neg, Int.cast_natCast, neg_inj] at hj
    have hpow : 2 ^ (stepExp d * edgeCode d u w c.val) =
        2 ^ (stepExp d * betaVal d es vc.1.val vc.2.val b.val) := by exact_mod_cast hj
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
    have hβ : edgeCode d u w c.val = betaVal d es vc.1.val vc.2.val b.val :=
      Nat.eq_of_mul_eq_mul_left (by unfold stepExp; omega) hexp
    have hcode_le : edgeCode d u w c.val ≤ 3 * d * d := edgeCode_le hu_lt' hw_lt' c.isLt
    unfold betaVal at hβ
    split at hβ
    · next hcond =>
      obtain ⟨hmin, hmax, hc'⟩ := edgeCode_inj hw_lt' (by omega) c.isLt vc.2.isLt hβ
      have hce : vc.2 = c := Fin.ext hc'.symm
      have hv_eq : vc.1.val = e.1 ∨ vc.1.val = e.2 := by omega
      have hhitV : b ∈ hitV vc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hlj⟩
      have hposV : 0 < (hitV vc).card := Finset.card_pos.mpr ⟨b, hhitV⟩
      have hmissH_pos : (missH vc).card = rank d := by
        rcases hchoice vc with ⟨-, h2⟩ | ⟨h1, -⟩
        · have := hmv vc; omega
        · exact h1
      rcases hv_eq with hv1 | hv2
      · have hvc : vc = (⟨e.1, hu_lt⟩, c) := Prod.ext (Fin.ext hv1) hce
        rw [hvc, hc1] at hmissH_pos
        unfold rank at hmissH_pos
        omega
      · have hvc : vc = (⟨e.2, hw_lt⟩, c) := Prod.ext (Fin.ext hv2) hce
        rw [hvc, hc2] at hmissH_pos
        unfold rank at hmissH_pos
        omega
    · omega

/-! ### Writing the canonical binary instance -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polySize polyLengthLe polyConst polyDecode polyEncode)

private def order (s : Bits) : ℕ := s.length + 1

private def hasEdgeRaw (s : Bits) (u w : ℕ) : Bool :=
  unaryEdgePresent s u w || unaryEdgePresent s w u

private theorem hasEdgeRaw_encode (n u w : ℕ) (es : List (ℕ × ℕ)) :
    hasEdgeRaw (encodeE n es) u w = hasEdge es u w := by
  simp [hasEdgeRaw, hasEdge, unaryEdgePresent_encode]

private def ptBits (xp xn yp yn : Bits) : Bits :=
  delimit (delimit (delimit xp ++ xn) ++ (delimit yp ++ yn))

private theorem polyPtBits {xp xn yp yn : Bits → Bits}
    (hxp : IsPolyTime xp) (hxn : IsPolyTime xn) (hyp : IsPolyTime yp) (hyn : IsPolyTime yn) :
    IsPolyTime (fun s => ptBits (xp s) (xn s) (yp s) (yn s)) :=
  (polyPack (polyPack hxp hxn) (polyPack hyp hyn)).comp polyDelimit

private def pow2Bits (k : ℕ) : Bits := List.replicate k false ++ [true]

private theorem pow2Bits_eq (k : ℕ) : pow2Bits k = bitEncode (2 ^ k) :=
  (Emit3.encodeNat_two_pow k).symm

private theorem polyPow2 {k : Bits → Bits} (hk : IsPolyTime k) :
    IsPolyTime (fun s => pow2Bits (k s).length) :=
  polyAppend (polyZeros hk) (polyConst [true])

private def vertBits (s : Bits) : Bits :=
  (List.range (order s)).flatMap fun v =>
    ptBits [] [] (bitEncode (v + 1)) []

private def edgeCell (s : Bits) (u w : ℕ) : Bits :=
  let d := order s
  if !decide (w ≤ u) && hasEdgeRaw s u w then
    ptBits [] [] [] (pow2Bits (stepExp d * edgeCode d u w 0)) ++
    ptBits [] [] [] (pow2Bits (stepExp d * edgeCode d u w 1)) ++
    ptBits [] [] [] (pow2Bits (stepExp d * edgeCode d u w 2))
  else []

private def edgeBitsOut (s : Bits) : Bits :=
  (List.range (order s)).flatMap fun u =>
    (List.range (order s)).flatMap (edgeCell s u)

private def betaRaw (s : Bits) (v c b : ℕ) : ℕ :=
  let d := order s
  if !decide (d ≤ b) && hasEdgeRaw s v b then
    edgeCode d (min v b) (max v b) c
  else 3 * d * d + b + 1

private theorem betaRaw_encode (n v c b : ℕ) (es : List (ℕ × ℕ)) :
    betaRaw (encodeE n es) v c b = betaVal (order (encodeE n es)) es v c b := by
  simp [betaRaw, betaVal, hasEdgeRaw_encode, not_le]

private def gridCell (s : Bits) (v c a b : ℕ) : Bits :=
  let d := order s
  let u := uVal d v a
  let x := u + 2 ^ (stepExp d * betaRaw s v c b)
  let y := slope d (3 * v + c) * x + u
  ptBits (bitEncode x) [] (bitEncode y) []

private def gridBitsFor (s : Bits) (v c : ℕ) : Bits :=
  (List.range (rank (order s))).flatMap fun a =>
    (List.range (rank (order s))).flatMap (gridCell s v c a)

private def gridBitsOut (s : Bits) : Bits :=
  (List.range (order s)).flatMap fun v =>
    gridBitsFor s v 0 ++ gridBitsFor s v 1 ++ gridBitsFor s v 2

private def convertGraph (s : Bits) : Bits :=
  delimit (vertBits s ++ edgeBitsOut s ++ gridBitsOut s) ++ bitEncode (budget (order s))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hd : IsPolyTime (fun s : Bits => List.replicate (order s) false) := by
    convert polySize (Polynomial.X + 1) using 2 with s
    simp [order]
  have hsExp : IsPolyTime (fun s : Bits => List.replicate (stepExp (order s)) false) := by
    convert polySize (Polynomial.X + Polynomial.C 4) using 2 with s
    simp [stepExp, order]
  have hrank : IsPolyTime (fun s : Bits => List.replicate (rank (order s)) false) := by
    convert hd.comp (polySize (Polynomial.C 6 * Polynomial.X + 1)) using 2 with s
    simp [rank]
  have hSlopeExp : IsPolyTime (fun s : Bits => List.replicate (slopeExp (order s)) false) := by
    let p : Polynomial ℕ :=
      (Polynomial.X + Polynomial.C 3) *
        (Polynomial.C 3 * Polynomial.X * Polynomial.X + Polynomial.C 6 * Polynomial.X + 1) +
      Polynomial.C 2
    convert hd.comp (polySize p) using 2 with s
    simp only [Function.comp_apply, List.length_replicate, p, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      slopeExp, stepExp, bMax, rank]
    ring_nf
  have hBudget : IsPolyTime (fun s : Bits => bitEncode (budget (order s))) := by
    let p : Polynomial ℕ :=
      Polynomial.C 3 * Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1)
    convert (hd.comp (polySize p)).comp polyLength using 2 with s
    simp only [Function.comp_apply, List.length_replicate, p, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      budget, rank, BinaryNatEncoding.bitEncode_nat]
  have hHasEdge : ∀ {s u w : Bits → Bits}, IsPolyTime s → IsPolyTime u → IsPolyTime w →
      IsPolyTime (fun x => hasEdgeRaw (s x) (u x).length (w x).length) :=
    fun hs hu hw => IsPolyTime.combine Bool.or
      (polyUnaryEdgePresent hs hu hw) (polyUnaryEdgePresent hs hw hu)
  have hVert : IsPolyTime vertBits := by
    have h := polyRange (f := fun _ v => ptBits [] [] (bitEncode (v + 1)) []) (by
      have hsucc : IsPolyTime (fun s => bitEncode ((afterFrame s).length + 1)) := by
        convert (polyAppend polyAfterFrame (polyConst [false])).comp polyLength using 2 with s
        simp [BinaryNatEncoding.bitEncode_nat]
      exact polyPtBits (polyConst []) (polyConst []) hsucc (polyConst [])) hid hd
    convert h using 2 with s
    simp [vertBits]
  have hEdge : IsPolyTime edgeBitsOut := by
    have h := polyGrid hd hd (f := edgeCell) (by
      intro s u w hs hu hw
      have hOne (c : ℕ) : IsPolyTime (fun x =>
          ptBits [] [] [] (pow2Bits (stepExp (order (s x)) *
            edgeCode (order (s x)) (u x).length (w x).length c))) := by
        have hud := polyUnaryMul hu (hs.comp hd)
        have hcode : IsPolyTime (fun x =>
            List.replicate (edgeCode (order (s x)) (u x).length (w x).length c) false) := by
          convert (polyAppend hud hw).comp
            (polySize (Polynomial.C 3 * Polynomial.X + Polynomial.C (c + 1))) using 2 with x
          simp only [Function.comp_apply, List.length_append, List.length_replicate,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            edgeCode]
          ring_nf
        have hexp : IsPolyTime (fun x =>
            List.replicate (stepExp (order (s x)) *
              edgeCode (order (s x)) (u x).length (w x).length c) false) := by
          convert polyUnaryMul (hs.comp hsExp) hcode using 2 with x
          simp
        have hpow : IsPolyTime (fun x =>
            pow2Bits (stepExp (order (s x)) *
              edgeCode (order (s x)) (u x).length (w x).length c)) := by
          convert polyPow2 hexp using 2 with x
          simp
        exact polyPtBits (polyConst []) (polyConst []) (polyConst []) hpow
      exact polyIte
        (IsPolyTime.combine Bool.and (polyNotB ((polyPair hu hw).comp polyLengthLe))
          (hHasEdge hs hu hw))
        (polyAppend (polyAppend (hOne 0) (hOne 1)) (hOne 2))
        (polyConst []))
    convert h using 2 with s
    simp [edgeBitsOut]
  have hGridCell (c : ℕ) : ∀ {s v a b : Bits → Bits},
      IsPolyTime s → IsPolyTime v → IsPolyTime a → IsPolyTime b →
      IsPolyTime (fun x => gridCell (s x) (v x).length c (a x).length (b x).length) := by
    intro s v a b hs hv ha hb
    have huLen : IsPolyTime (fun x =>
        if (a x).isEmpty then v x ++ [false] else List.replicate (order (s x)) false ++ a x) :=
      polyIte (ha.comp polyIsEmpty) (polyAppend hv (polyConst [false]))
        (polyAppend (hs.comp hd) ha)
    have huBin : IsPolyTime (fun x =>
        bitEncode (uVal (order (s x)) (v x).length (a x).length)) := by
      convert huLen.comp polyLength using 2 with x
      simp only [Function.comp_apply, uVal, BinaryNatEncoding.bitEncode_nat]
      cases hax : a x <;> simp
    have hMin : IsPolyTime (fun x => if decide ((b x).length ≤ (v x).length) then b x else v x) :=
      polyIte ((polyPair hv hb).comp polyLengthLe) hb hv
    have hMax : IsPolyTime (fun x => if decide ((b x).length ≤ (v x).length) then v x else b x) :=
      polyIte ((polyPair hv hb).comp polyLengthLe) hv hb
    have hBranch1 : IsPolyTime (fun x =>
        List.replicate (edgeCode (order (s x))
          (min (v x).length (b x).length) (max (v x).length (b x).length) c) false) := by
      convert (polyAppend (polyUnaryMul hMin (hs.comp hd)) hMax).comp
        (polySize (Polynomial.C 3 * Polynomial.X + Polynomial.C (c + 1))) using 2 with x
      simp only [Function.comp_apply, List.length_append, List.length_replicate,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        edgeCode, decide_eq_true_eq]
      split_ifs with hbv
      · rw [min_eq_right hbv, max_eq_left hbv]; ring_nf
      · have hvb : (v x).length ≤ (b x).length := Nat.le_of_not_ge hbv
        rw [min_eq_left hvb, max_eq_right hvb]; ring_nf
    have hBranch2 : IsPolyTime (fun x =>
        List.replicate (3 * order (s x) * order (s x) + (b x).length + 1) false) := by
      have hraw := polyAppend
        (hs.comp (hd.comp (polySize (Polynomial.C 3 * Polynomial.X * Polynomial.X))))
        (polyAppend hb (polyConst [false]))
      convert polyZeros hraw using 2 with x
      simp only [Function.comp_apply, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring_nf
    have hCond := IsPolyTime.combine Bool.and
      (polyNotB ((polyPair hb (hs.comp hd)).comp polyLengthLe)) (hHasEdge hs hv hb)
    have hBetaRep : IsPolyTime (fun x =>
        List.replicate (betaRaw (s x) (v x).length c (b x).length) false) := by
      convert polyIte hCond hBranch1 hBranch2 using 2 with x
      simp only [betaRaw, Function.comp_apply, List.length_replicate]
      split_ifs <;> rfl
    have hWpow : IsPolyTime (fun x =>
        bitEncode (2 ^ (stepExp (order (s x)) *
          betaRaw (s x) (v x).length c (b x).length))) := by
      convert polyPow2 (polyUnaryMul (hs.comp hsExp) hBetaRep) using 2 with x
      simp only [Function.comp_apply, List.length_replicate, pow2Bits_eq]
    have hxBin : IsPolyTime (fun x =>
        bitEncode (uVal (order (s x)) (v x).length (a x).length +
          2 ^ (stepExp (order (s x)) * betaRaw (s x) (v x).length c (b x).length))) := by
      convert polyEncodeAdd huBin hWpow using 2 with x
      simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    have hi1Bin : IsPolyTime (fun x => bitEncode (3 * (v x).length + c + 1)) := by
      convert (hv.comp (polySize (Polynomial.C 3 * Polynomial.X + Polynomial.C (c + 1)))).comp
        polyLength using 2 with x
      simp only [Function.comp_apply, List.length_replicate, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Nat.add_assoc,
        BinaryNatEncoding.bitEncode_nat]
    have hTwoE : IsPolyTime (fun x => bitEncode (2 ^ slopeExp (order (s x)))) := by
      convert polyPow2 (hs.comp hSlopeExp) using 2 with x
      simp only [Function.comp_apply, List.length_replicate, pow2Bits_eq]
    have hSlopeBin : IsPolyTime (fun x =>
        bitEncode (slope (order (s x)) (3 * (v x).length + c))) := by
      convert polyEncodeMul hi1Bin hTwoE using 2 with x
      simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat, slope]
    have hSXBin : IsPolyTime (fun x =>
        bitEncode (slope (order (s x)) (3 * (v x).length + c) *
          (uVal (order (s x)) (v x).length (a x).length +
            2 ^ (stepExp (order (s x)) * betaRaw (s x) (v x).length c (b x).length)))) := by
      convert polyEncodeMul hSlopeBin hxBin using 2 with x
      simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    have hyBin : IsPolyTime (fun x =>
        bitEncode (slope (order (s x)) (3 * (v x).length + c) *
          (uVal (order (s x)) (v x).length (a x).length +
            2 ^ (stepExp (order (s x)) * betaRaw (s x) (v x).length c (b x).length)) +
          uVal (order (s x)) (v x).length (a x).length)) := by
      convert polyEncodeAdd hSXBin huBin using 2 with x
      simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    exact polyPtBits hxBin (polyConst []) hyBin (polyConst [])
  have hGridFor (c : ℕ) : ∀ {s v : Bits → Bits}, IsPolyTime s → IsPolyTime v →
      IsPolyTime (fun x => gridBitsFor (s x) (v x).length c) := by
    intro s v hs hv
    have hpack := polyPack hs hv
    have h := polyRange
      (f := fun p a => (List.range (rank (order (firstFrame p)))).flatMap
        (gridCell (firstFrame p) (afterFrame p).length c a))
      (by
        have hs' := polyFirstFrame.comp polyFirstFrame
        have hinner := polyRange
          (f := fun q b => gridCell (firstFrame (firstFrame q))
            (afterFrame (firstFrame q)).length c (afterFrame q).length b)
          (hGridCell c ((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame)
            ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame)
            (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
          hid (hs'.comp hrank)
        convert hinner using 2 with x
        simp)
      hpack (hs.comp hrank)
    convert h using 2 with x
    simp [gridBitsFor]
  exact polyPack (polyAppend (polyAppend hVert hEdge)
    (by
      have h := polyRange
        (f := fun s v => gridBitsFor s v 0 ++ gridBitsFor s v 1 ++ gridBitsFor s v 2)
        (polyAppend
          (polyAppend (hGridFor 0 polyFirstFrame polyAfterFrame)
            (hGridFor 1 polyFirstFrame polyAfterFrame))
          (hGridFor 2 polyFirstFrame polyAfterFrame))
        hid hd
      convert h using 2 with s
      simp [gridBitsOut])) hBudget

private theorem vertBits_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    vertBits (encodeE n es) = bitEncode (vertPts (order (encodeE n es))) := by
  rw [vertBits, vertPts, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map]
  rfl

private theorem edgeBitsOut_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeBitsOut (encodeE n es) = bitEncode (edgePts (order (encodeE n es)) es) := by
  rw [edgeBitsOut, edgePts, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_assoc]
  congr 1; funext u
  rw [List.flatMap_assoc]
  congr 1; funext w
  by_cases h : u < w ∧ hasEdge es u w = true
  · have hle : ¬ (w ≤ u) := Nat.not_le.mpr h.1
    simp only [edgeCell, hasEdgeRaw_encode, h.1, h.2, hle, decide_false, Bool.not_false,
      Bool.and_self, ↓reduceIte, pow2Bits_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, edgePt, and_self]
    rfl
  · have h' : (!decide (w ≤ u) && hasEdge es u w) = false := by
      by_cases huw : u < w
      · have hne : hasEdge es u w = false := Bool.eq_false_iff.mpr fun hm => h ⟨huw, hm⟩
        simp [hne]
      · simp [Nat.le_of_not_lt huw]
    simp only [edgeCell, hasEdgeRaw_encode, h', h, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_nil]

private theorem gridBitsOut_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    gridBitsOut (encodeE n es) = bitEncode (gridPts (order (encodeE n es)) es) := by
  have hfor (v c : ℕ) : gridBitsFor (encodeE n es) v c =
      bitEncode (gridPtsFor (order (encodeE n es)) es v c) := by
    rw [gridBitsFor, gridPtsFor, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_assoc]
    congr 1; funext a
    rw [List.flatMap_map]
    congr 1; funext b
    simp only [gridCell, gridPt, betaRaw_encode]
    rfl
  rw [gridBitsOut, gridPts, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_assoc]
  congr 1; funext v
  simp only [List.flatMap_append, ← Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, hfor]

private theorem convertGraph_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (encodeE n es) = bitEncode (target (order (encodeE n es)) es) := by
  change _ = delimit (bitEncode (vertPts (order (encodeE n es)) ++
      edgePts (order (encodeE n es)) es ++ gridPts (order (encodeE n es)) es)) ++
    bitEncode (budget (order (encodeE n es)))
  simp only [convertGraph, vertBits_eq, edgeBitsOut_eq, gridBitsOut_eq,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append]

private theorem convertGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = coveringPointsByLinesDec (convertGraph (encodeE n es)) := by
  have hd : 1 ≤ order (encodeE n es) := by simp [order]
  have hn : n ≤ order (encodeE n es) := by simp [order, encodeE_eq]; omega
  have he : ∀ e ∈ es, e.1 < order (encodeE n es) ∧ e.2 < order (encodeE n es) ∧ e.1 ≠ e.2 :=
    fun e hm => ⟨(hb e hm).1.trans_le hn, (hb e hm).2.1.trans_le hn, (hb e hm).2.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, convertGraph_encode]
  simp only [coveringPointsByLinesDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨col, hcol⟩ := (colorable_iff_exists_colProper hb).mp h.2
    exact ⟨target_wellFormed hd he, cover_of_colors hcol⟩
  · intro h
    obtain ⟨col, hcol⟩ := colors_of_cover hd he h.2
    exact ⟨fun e hm => ⟨(hb e hm).1, (hb e hm).2.1⟩,
      (colorable_iff_exists_colProper hb).mpr ⟨col, hcol⟩⟩

/-- **SAT reduces to COVERING POINTS BY LINES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Megiddo and Tamir (1982); recorded in Agarwal, Procopiuc
and Varadarajan (2002). -/
public theorem satDec_polyManyOneRed_coveringPointsByLines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coveringPointsByLinesDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact convertGraph_correct hb

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
