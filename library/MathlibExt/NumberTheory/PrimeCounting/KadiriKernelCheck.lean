/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.NumberTheory.PrimeCounting.KadiriPolynomialCheck
public import MathlibExt.NumberTheory.PrimeCounting.KadiriKernelBoundary

/-!
# Polynomial certificates for weighted reciprocal distances
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

/-- Nine real offsets for each real `δ`, given by one formula on each of the ranges `δ < 0.01`,
`0.01 ≤ δ < 0.03`, `0.03 ≤ δ < 0.06` and `0.06 ≤ δ`. On the last three ranges, the final three, five
and seven offsets are placeholders equal to `1`, whose `weights` are zero. -/
noncomputable def offsets (δ : ℝ) : Fin 9 → ℝ :=
  if δ < 0.01 then ![6*δ, 9*δ, 12*δ, 15*δ, 18*δ, 1, 2, 3, 4]
  else if δ < 0.03 then ![5*δ, 9*δ, 13*δ, 1, 2, 3, 1, 1, 1]
  else if δ < 0.06 then ![4*δ, 8*δ, 1, 2, 1, 1, 1, 1, 1]
  else ![2*δ, 0.62, 1, 1, 1, 1, 1, 1, 1]

/-- Nine signed real weights for each real `δ`, constant on each of the ranges `δ < 0.01`,
`0.01 ≤ δ < 0.03`, `0.03 ≤ δ < 0.06` and `0.06 ≤ δ`. The weight at an index goes with the entry of
`offsets` at the same index. -/
noncomputable def weights (δ : ℝ) : Fin 9 → ℝ :=
  if δ < 0.01 then ![41.002391, -134.019572, 190.681127, -131.231049, 35.5574,
    -1.959647, 1.707417, -1.017335, 0.279268]
  else if δ < 0.03 then ![8.851131, -11.729207, 4.880879, -1.854639, 1.220812,
    -0.368977, 0, 0, 0]
  else if δ < 0.06 then ![4.30002, -2.53443, -1.427455, 0.661866, 0, 0, 0, 0, 0]
  else ![2.237002, -1.237002, 0, 0, 0, 0, 0, 0, 0]

/-- The real number `0.854` if `δ < 0.01`, `0.662` if `0.01 ≤ δ < 0.03`, and `0.514` if
`0.03 ≤ δ`. -/
noncomputable def ratio (δ : ℝ) : ℝ :=
  if δ < 0.01 then 0.854 else if δ < 0.03 then 0.662 else 0.514

/-- For `δ > 0`, each of the nine offsets `offsets δ i` is positive. -/
theorem offsets_pos {δ : ℝ} (hδ : 0 < δ) (i : Fin 9) : 0 < offsets δ i := by
  unfold offsets
  split_ifs <;> fin_cases i <;> norm_num <;> positivity

namespace KernelCheck

open Packed

private structure Row where
  slope : ℕ
  shift : ℕ
  pos : ℕ
  neg : ℕ

private noncomputable def Row.x (r : Row) (δ : ℝ) : ℝ := r.slope * δ + r.shift / 1000

private noncomputable def Row.w (r : Row) : ℝ := (r.pos - (r.neg : ℝ)) / 1000000

private noncomputable def value (l : List Row) (δ b y : ℝ) :=
  (l.map (fun r => r.w * K (1 + r.x δ) b y)).sum

private structure Frac where
  pos : Packed
  neg : Packed
  den : Packed

private def Frac.plus (p q : Frac) : Frac :=
  ⟨p.pos * q.den + q.pos * p.den, p.neg * q.den + q.neg * p.den, p.den * q.den⟩

private def Frac.Valid (x y : ℝ) (f : Frac) (v : ℝ) :=
  ∃ A B D : ℝ, Rep x y f.pos A ∧ Rep x y f.neg B ∧ Rep x y f.den D ∧
    0 < D ∧ A - B = D * v

private theorem Frac.Valid.plus {x y v w : ℝ} {p q : Frac}
    (hp : Valid x y p v) (hq : Valid x y q w) : Valid x y (p.plus q) (v + w) := by
  obtain ⟨A, B, D, hA, hB, hD, hd, hv⟩ := hp
  obtain ⟨E, F, G, hE, hF, hG, hg, hw⟩ := hq
  refine ⟨_, _, _, (hA.mul hG).add (hE.mul hD), (hB.mul hG).add (hF.mul hD),
    hD.mul hG, by positivity, ?_⟩
  linear_combination G * hv + D * hw

private structure Cell where
  delta : Packed
  unit : Packed
  left : Packed
  right : Packed
  num : Packed
  den : Packed

private def Cell.Valid (x y : ℝ) (s : Cell) (δ b t H L : ℝ) :=
  Rep x y s.delta (H * δ) ∧ Rep x y s.unit (H / 1000) ∧
    Rep x y s.left (H * b) ∧ Rep x y s.right (H * (1 - b)) ∧
    Rep x y s.num (H ^ 2 * t ^ 2 * L) ∧ Rep x y s.den L ∧ 0 < H ∧ 0 < L

private def Cell.one (s : Cell) (r : Row) (u : Packed) : Frac :=
  let z := C r.slope * s.delta + C r.shift * s.unit + u
  ⟨C r.pos * z, C r.neg * z, z * z * s.den + s.num⟩

private def Cell.total (s : Cell) : List Row → Frac
  | [] => ⟨C 0, C 0, C 1⟩
  | r :: rs => ((s.one r s.left).plus (s.one r s.right)).plus (s.total rs)

private def Cell.verify (s : Cell) (l : List Row) : Bool :=
  check (s.total l).neg (s.total l).pos

variable {x y δ b t H L : ℝ}

private theorem valid_one {s : Cell} (hs : s.Valid x y δ b t H L) (r : Row) {u : Packed} {a : ℝ}
    (hu : Rep x y u (H * a)) (ha : 0 < r.x δ + a) :
    Frac.Valid x y (s.one r u) (1000000 / (H * L) * (r.w *
      ((r.x δ + a) / ((r.x δ + a) ^ 2 + t ^ 2)))) := by
  obtain ⟨hd, hc, _, _, hn, hl, hH, hL⟩ := hs
  have hz : Rep x y (C r.slope * s.delta + C r.shift * s.unit + u) (H * (r.x δ + a)) := by
    convert! (((rep_C r.slope).mul hd).add ((rep_C r.shift).mul hc)).add hu using 1
    unfold Row.x; ring
  refine ⟨_, _, _, (rep_C r.pos).mul hz, (rep_C r.neg).mul hz,
    ((hz.mul hz).mul hl).add hn, by positivity, ?_⟩
  rw [Row.w, show H * (r.x δ + a) * (H * (r.x δ + a)) * L + H ^ 2 * t ^ 2 * L =
    H ^ 2 * L * ((r.x δ + a) ^ 2 + t ^ 2) by ring]
  have hp : 0 < (r.x δ + a) ^ 2 + t ^ 2 := by positivity
  field_simp

private theorem valid_total {s : Cell} (hs : s.Valid x y δ b t H L) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (l : List Row) (hpos : ∀ r ∈ l, 0 < r.x δ) :
    Frac.Valid x y (s.total l) (1000000 / (H * L) * value l δ b t) := by
  induction l with
  | nil =>
    refine ⟨_, _, _, rep_C 0, rep_C 0, rep_C 1, by norm_num, ?_⟩
    simp [value]
  | cons r rs ih =>
    have hx := hpos r (by simp)
    have h₁ := valid_one hs r hs.2.2.1 (by linarith)
    have h₂ := valid_one hs r hs.2.2.2.1 (by linarith)
    have h₃ := ih fun r hr => hpos r (by simp [hr])
    rw [Cell.total]
    convert! (h₁.plus h₂).plus h₃ using 1
    simp only [value, List.map_cons, List.sum_cons, K, add_sub_cancel_left,
      show 1 + r.x δ - b = r.x δ + (1 - b) by ring]
    ring

private theorem verified {s : Cell} (hs : s.Valid x y δ b t H L) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (l : List Row) (hpos : ∀ r ∈ l, 0 < r.x δ)
    (hv : s.verify l) : 0 ≤ value l δ b t := by
  obtain ⟨A, B, D, hA, hB, _, hd, he⟩ := valid_total hs hb hb' l hpos
  have h := sub_nonneg.mpr (hB.le hA hx hy hv)
  rw [he] at h
  obtain ⟨_, _, _, _, _, _, hH, hL⟩ := hs
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hd) (by positivity)

private inductive Cut where
  | scaled (n : ℕ)
  | fixed (n : ℕ)

private noncomputable def Cut.eval (δ : ℝ) : Cut → ℝ
  | .scaled n => n * δ ^ 2
  | .fixed n => n / 1000000

private def Cut.pack (d u : Packed) : Cut → Packed
  | .scaled n => C n * d * d
  | .fixed n => C n * u * u

private theorem Cut.rep {d u : Packed} (hd : Rep x y d (H * δ)) (hu : Rep x y u (H / 1000))
    (c : Cut) : Rep x y (c.pack d u) (H ^ 2 * c.eval δ) := by
  cases c with
  | scaled n => convert! ((rep_C n).mul hd).mul hd using 1; rw [Cut.eval]; ring
  | fixed n => convert! ((rep_C n).mul hu).mul hu using 1; rw [Cut.eval]; ring

private structure Band where
  lo : ℕ
  hi : ℕ
  ratio : ℕ
  rows : List Row

private def unitScale := C 1000 * (C 1 + X)
private def Band.v (f : Band) := C f.lo + C f.hi * X
private def Band.d (f : Band) := C 1000 * f.v
private def Band.left (f : Band) (r : ℕ) := C r * f.v
private def Band.right (f : Band) (r : ℕ) :=
  C (1000000 - r * f.lo) + C (1000000 - r * f.hi) * X

private def Band.vertical (f : Band) (r : ℕ) (c : Cut) (q : Option Cut) : Cell :=
  let p := c.pack f.d unitScale
  match q with
  | none => ⟨f.d, unitScale, f.left r, f.right r, p + Y * (unitScale * unitScale), C 1⟩
  | some e => ⟨f.d, unitScale, f.left r, f.right r, p + Y * e.pack f.d unitScale, C 1 + Y⟩

private def Band.horizontal (f : Band) : Cell :=
  let z := C 1 + Y
  let h := C 1000 * unitScale
  ⟨f.d * z, unitScale * z, h * Y, h, C 100 * (h * z) * (h * z), C 1⟩

private def Band.test (f : Band) (c : Cut) : List Cut → Bool
  | [] => (f.vertical f.ratio c none).verify f.rows
  | e :: es => (f.vertical f.ratio c (some e)).verify f.rows && f.test e es

private def Band.check (f : Band) (cuts : List Cut) : Bool :=
  f.horizontal.verify f.rows && (f.vertical 0 (.fixed 100000000) none).verify f.rows &&
    f.test (.fixed 0) cuts

private structure Fit (f : Band) (x δ H : ℝ) : Prop where
  hx : 0 ≤ x
  hh : 0 < H
  hu : H = 1000000 * (1 + x)
  hv : H * δ = 1000 * (f.lo + f.hi * x : ℝ)
  hlo : f.ratio * f.lo ≤ 1000000
  hhi : f.ratio * f.hi ≤ 1000000
  hpos : ∀ r ∈ f.rows, 0 < r.x δ

private theorem Fit.unit {f : Band} (h : Fit f x δ H) : Rep x y unitScale (H / 1000) := by
  convert! (rep_C 1000).mul ((rep_C 1).add rep_X) using 1
  rw [h.hu]; norm_num; ring

private theorem Fit.delta {f : Band} (h : Fit f x δ H) : Rep x y f.d (H * δ) := by
  convert! (rep_C 1000).mul ((rep_C f.lo).add ((rep_C f.hi).mul rep_X)) using 1
  rw [h.hv]; norm_num

private theorem Fit.vert {f : Band} (h : Fit f x δ H) {r : ℕ} (hr : r ≤ f.ratio)
    (c : Cut) (q : Option Cut) (hy : 0 ≤ y)
    (he : t ^ 2 * (1 + y * (if q.isSome then 1 else 0)) = c.eval δ +
      y * (q.getD (.fixed 1)).eval δ) :
    (f.vertical r c q).Valid x y δ (r / 1000 * δ) t H
      (1 + y * (if q.isSome then 1 else 0)) := by
  have h₁ : Rep x y (f.left r) (H * (r / 1000 * δ)) := by
    convert! (rep_C r).mul ((rep_C f.lo).add ((rep_C f.hi).mul rep_X)) using 1
    linear_combination (r : ℝ) / 1000 * h.hv
  have h₂ : Rep x y (f.right r) (H * (1 - r / 1000 * δ)) := by
    convert! (rep_C (1000000 - r * f.lo)).add ((rep_C (1000000 - r * f.hi)).mul rep_X) using 1
    rw [Nat.cast_sub ((Nat.mul_le_mul_right _ hr).trans h.hlo),
      Nat.cast_sub ((Nat.mul_le_mul_right _ hr).trans h.hhi)]
    push_cast
    linear_combination h.hu - (r : ℝ) / 1000 * h.hv
  have hc := c.rep (y := y) h.delta h.unit
  cases q with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
      mul_one, Option.getD_none,
      show Cut.eval δ (.fixed 1) = 1 / 1000000 by simp [Cut.eval]] at he ⊢
    refine ⟨h.delta, h.unit, h₁, h₂, ?_, by simpa using! (rep_C (x := x) (y := y) 1),
      h.hh, one_pos⟩
    convert! hc.add (rep_Y.mul (h.unit.mul h.unit)) using 1
    rw [he]; ring
  | some e =>
    simp only [Option.isSome_some, ↓reduceIte, mul_one, Option.getD_some] at he ⊢
    refine ⟨h.delta, h.unit, h₁, h₂, ?_, ?_, h.hh, by positivity⟩
    · convert! hc.add (rep_Y.mul (e.rep h.delta h.unit)) using 1
      rw [mul_assoc, he]; ring
    · simpa using! (rep_C (x := x) 1).add (rep_Y (y := y))

private theorem final_interval {f : Band} (h : Fit f x δ H) {r : ℕ} (hr : r ≤ f.ratio)
    (hb : 0 ≤ (r : ℝ) / 1000 * δ) (hb' : (r : ℝ) / 1000 * δ ≤ 1)
    (c : Cut) (ht : c.eval δ ≤ t ^ 2) (hv : (f.vertical r c none).verify f.rows) :
    0 ≤ value f.rows δ (r / 1000 * δ) t := by
  let y := 1000000 * (t ^ 2 - c.eval δ)
  have hy : 0 ≤ y := mul_nonneg (by norm_num) (sub_nonneg.mpr ht)
  have hs := h.vert hr c none hy (t := t) (by simp [Cut.eval, y]; ring)
  exact verified hs h.hx hy hb hb' f.rows h.hpos hv

private theorem intervals {f : Band} (h : Fit f x δ H) (hb : 0 ≤ (f.ratio : ℝ) / 1000 * δ)
    (hb' : (f.ratio : ℝ) / 1000 * δ ≤ 1) (c : Cut) (es : List Cut)
    (ht : c.eval δ ≤ t ^ 2) (hv : f.test c es) :
    0 ≤ value f.rows δ (f.ratio / 1000 * δ) t := by
  induction es generalizing c with
  | nil => exact final_interval h le_rfl hb hb' c ht hv
  | cons e es ih =>
    rw [Band.test, Bool.and_eq_true] at hv
    rcases le_or_gt (e.eval δ) (t ^ 2) with he | he
    · exact ih e he hv.2
    let y := (t ^ 2 - c.eval δ) / (e.eval δ - t ^ 2)
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr he).le
    have heq : y * (e.eval δ - t ^ 2) = t ^ 2 - c.eval δ := div_mul_cancel₀ _ (by linarith)
    have hs := h.vert le_rfl c (some e) hy (t := t) (by simp; linarith)
    exact verified hs h.hx hy hb hb' f.rows h.hpos hv.1

private theorem horizontal {f : Band} (h : Fit f x δ H) (hb : 0 < b) (hb' : b < 1)
    (hv : f.horizontal.verify f.rows) : 0 ≤ value f.rows δ b 10 := by
  let y := b / (1 - b)
  have hy : 0 ≤ y := div_nonneg hb.le (by linarith)
  have he : y * (1 - b) = b := div_mul_cancel₀ _ (by linarith)
  have hz : Rep x y (C 1 + Y) (1 + y) := by simpa using! (rep_C (x := x) 1).add (rep_Y (y := y))
  have hH : Rep x y (C 1000 * unitScale) H := by
    convert! (rep_C 1000).mul h.unit using 1; norm_num; ring
  have hs : f.horizontal.Valid x y δ b 10 (H * (1 + y)) 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by simpa using! (rep_C (x := x) (y := y) 1),
      mul_pos h.hh (by positivity), one_pos⟩
    · convert! h.delta.mul hz using 1; ring
    · convert! h.unit.mul hz using 1; ring
    · convert! hH.mul rep_Y using 1; linear_combination -H * he
    · convert! hH using 1; linear_combination H * he
    · convert! ((rep_C 100).mul (hH.mul hz)).mul (hH.mul hz) using 1; norm_num; ring
  exact verified hs h.hx hy hb.le hb'.le f.rows h.hpos hv

private theorem bound (f : Band) (cuts : List Cut) (hc : f.check cuts)
    (hlo : f.ratio * f.lo ≤ 1000000) (hhi : f.ratio * f.hi ≤ 1000000)
    (hδ : f.lo ≤ 1000 * δ) (hδ' : 1000 * δ < f.hi) (hp : ∀ r ∈ f.rows, 0 < r.x δ)
    (a w : Fin 9 → ℝ) (ha : ∀ i, 0 < a i)
    (he : ∀ b t, (∑ i, w i * K (1 + a i) b t) = value f.rows δ b t)
    (hr : 0 ≤ f.ratio / 1000 * δ) (hr' : f.ratio / 1000 * δ ≤ 1)
    (hb : 0 < b) (hb' : b < 1) (ht : |t| ≤ 10 → f.ratio / 1000 * δ ≤ b ∧
      f.ratio / 1000 * δ ≤ 1 - b) : 0 ≤ ∑ i, w i * K (1 + a i) b t := by
  let x := (1000 * δ - f.lo) / (f.hi - 1000 * δ)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hxe : x * (f.hi - 1000 * δ) = 1000 * δ - f.lo := div_mul_cancel₀ _ (by linarith)
  have h : Fit f x δ (1000000 * (1 + x)) :=
    ⟨hx, by positivity, rfl, by linarith, hlo, hhi, hp⟩
  rw [Band.check, Bool.and_eq_true, Bool.and_eq_true] at hc
  refine paired_of_boundary a w ha hr ?_ ?_ ?_ hb hb' ht
  · intro y
    rw [he]
    exact intervals h hr hr' _ _ (by simp [Cut.eval, sq_nonneg]) hc.2
  · intro u hu hu'
    rw [he]
    exact horizontal h hu hu' hc.1.1
  · intro y hy
    rw [he]
    have h' := final_interval h (t := y) (Nat.zero_le _) (by simp) (by simp)
      (.fixed 100000000) (by norm_num [Cut.eval]; nlinarith) hc.1.2
    simpa using! h'

open Cut

private def first : Band := ⟨0, 10, 854,
  [⟨6, 0, 41002391, 0⟩, ⟨9, 0, 0, 134019572⟩, ⟨12, 0, 190681127, 0⟩,
   ⟨15, 0, 0, 131231049⟩, ⟨18, 0, 35557400, 0⟩, ⟨0, 1000, 0, 1959647⟩,
   ⟨0, 2000, 1707417, 0⟩, ⟨0, 3000, 0, 1017335⟩, ⟨0, 4000, 279268, 0⟩]⟩

private def firstCuts : List Cut :=
  [scaled 140, scaled 600, scaled 1400, scaled 2000, fixed 4000000, fixed 20000000]

private theorem firstCheck : first.check firstCuts := by decide +kernel

private def second : Band := ⟨10, 30, 662,
  [⟨5, 0, 8851131, 0⟩, ⟨9, 0, 0, 11729207⟩, ⟨13, 0, 4880879, 0⟩,
   ⟨0, 1000, 0, 1854639⟩, ⟨0, 2000, 1220812, 0⟩, ⟨0, 3000, 0, 368977⟩]⟩

private def secondCuts : List Cut := [scaled 260, scaled 350, fixed 1000000, fixed 4000000]

private theorem secondCheck : second.check secondCuts := by decide +kernel

private def third : Band := ⟨30, 60, 514,
  [⟨4, 0, 4300020, 0⟩, ⟨8, 0, 0, 2534430⟩, ⟨0, 1000, 0, 1427455⟩,
   ⟨0, 2000, 661866, 0⟩]⟩

private def thirdCuts : List Cut := [fixed 3900000, fixed 10300000]

private theorem thirdCheck : third.check thirdCuts := by decide +kernel

private def fourth : Band := ⟨60, 96, 514, [⟨2, 0, 2237002, 0⟩, ⟨0, 620, 0, 1237002⟩]⟩

private theorem fourthCheck : fourth.check [] := by decide +kernel

private def Band.part (f : Band) (r : Row) : Frac :=
  let z := C r.slope * f.d + C r.shift * unitScale
  let t (a : Packed) : Frac := ⟨C (1969920 * r.pos), C (1969920 * r.neg), a⟩
  ((t (z + f.d)).plus (t (z + f.right 1000))).plus
    ⟨C (1146444 * r.neg), C (1146444 * r.pos), z⟩

private def Band.total (f : Band) (m n : ℕ) : List Row → Frac
  | [] => Frac.plus ⟨C 0, C (m * 1000000), f.d⟩
      ⟨C 0, C (n * 1000000), C 1000 * unitScale⟩
  | r :: rs => (f.part r).plus (f.total m n rs)

private def Band.pole (f : Band) (m n : ℕ) : Bool :=
  Packed.check (f.total m n f.rows).neg (f.total m n f.rows).pos

private noncomputable def term (δ : ℝ) (r : Row) :=
  1.96992 * (r.w * K (1 + r.x δ) (1 - δ) 0) - 1.146444 * (r.w / r.x δ)

private theorem valid_part {f : Band} (h : Fit f x δ H) (hd : 0 < δ) (hd' : δ < 1)
    (hl : f.lo ≤ 1000) (hu : f.hi ≤ 1000) (r : Row) (hr : 0 < r.x δ) :
    Frac.Valid x 0 (f.part r) (1000000000000 / H * term δ r) := by
  let z := C r.slope * f.d + C r.shift * unitScale
  have hz : Rep x 0 z (H * r.x δ) := by
    convert! ((rep_C r.slope).mul h.delta).add ((rep_C r.shift).mul h.unit) using 1
    unfold Row.x; ring
  have hy : Rep x 0 (f.right 1000) (H * (1 - δ)) := by
    convert! (rep_C (1000000 - 1000 * f.lo)).add
      ((rep_C (1000000 - 1000 * f.hi)).mul rep_X) using 1
    rw [Nat.cast_sub (by omega : 1000 * f.lo ≤ 1000000),
      Nat.cast_sub (by omega : 1000 * f.hi ≤ 1000000)]
    push_cast
    linear_combination h.hu - h.hv
  have hH := h.hh
  have ht (a : Packed) (v : ℝ) (ha : Rep x 0 a (H * v)) (hv : 0 < r.x δ + v) :
      Frac.Valid x 0 ⟨C (1969920 * r.pos), C (1969920 * r.neg), z + a⟩
        (1000000000000 / H * (1.96992 * (r.w * (1 / (r.x δ + v))))) := by
    refine ⟨_, _, _, rep_C _, rep_C _, hz.add ha, by rw [← mul_add]; positivity, ?_⟩
    rw [Row.w, ← mul_add]
    push_cast
    field_simp
    ring
  have ht' : Frac.Valid x 0 ⟨C (1146444 * r.neg), C (1146444 * r.pos), z⟩
      (1000000000000 / H * (-(1.146444 * (r.w / r.x δ)))) := by
    refine ⟨_, _, _, rep_C _, rep_C _, hz, by positivity, ?_⟩
    rw [Row.w]; push_cast; field_simp; ring
  have hk (v : ℝ) (hv : 0 < v) : v / (v ^ 2 + 0 ^ 2) = 1 / v := by
    norm_num; field_simp
  convert! ((ht _ δ h.delta (by linarith)).plus (ht _ (1 - δ) hy (by linarith))).plus ht' using 1
  rw [term, K, show 1 + r.x δ - (1 - δ) = r.x δ + δ by ring,
    show 1 + r.x δ - 1 + (1 - δ) = r.x δ + (1 - δ) by ring,
    hk _ (by linarith), hk _ (by linarith)]
  ring

private theorem pole_bound (f : Band) (m n : ℕ) (hc : f.pole m n)
    (hl : f.lo ≤ 1000) (hu : f.hi ≤ 1000) (hlo : f.ratio * f.lo ≤ 1000000)
    (hhi : f.ratio * f.hi ≤ 1000000) (hd : 0 < δ) (hd' : δ < 1)
    (hδ : f.lo ≤ 1000 * δ) (hδ' : 1000 * δ < f.hi) (hp : ∀ r ∈ f.rows, 0 < r.x δ) :
    m / 1000000 / δ + n / 1000000 ≤ (f.rows.map (term δ)).sum := by
  let x := (1000 * δ - f.lo) / (f.hi - 1000 * δ)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hxe : x * (f.hi - 1000 * δ) = 1000 * δ - f.lo := div_mul_cancel₀ _ (by linarith)
  let H := 1000000 * (1 + x)
  have h : Fit f x δ H := ⟨hx, by dsimp [H]; positivity, rfl, by dsimp [H]; linarith, hlo, hhi, hp⟩
  have hH := h.hh
  have hv (l : List Row) (hp : ∀ r ∈ l, 0 < r.x δ) : Frac.Valid x 0 (f.total m n l)
      (1000000000000 / H * ((l.map (term δ)).sum - (m / 1000000 / δ + n / 1000000))) := by
    induction l with
    | nil =>
      have h₁ : Frac.Valid x 0 ⟨C 0, C (m * 1000000), f.d⟩
          (-(1000000000000 / H * (m / 1000000 / δ))) := by
        refine ⟨_, _, _, rep_C _, rep_C _, h.delta, by positivity, ?_⟩
        push_cast; field_simp; ring
      have h₂ : Frac.Valid x 0 ⟨C 0, C (n * 1000000), C 1000 * unitScale⟩
          (-(1000000000000 / H * (n / 1000000))) := by
        refine ⟨_, _, _, rep_C _, rep_C _, (rep_C _).mul h.unit, by positivity, ?_⟩
        push_cast; field_simp; ring
      convert! h₁.plus h₂ using 1
      simp only [List.map_nil, List.sum_nil]; ring
    | cons r rs ih =>
      convert! (valid_part h hd hd' hl hu r (hp r (by simp))).plus
        (ih (fun s hs => hp s (by simp [hs]))) using 1
      simp only [List.map_cons, List.sum_cons]; ring
  obtain ⟨A, B, D, hA, hB, _, hD, he⟩ := hv f.rows hp
  have h' := sub_nonneg.mpr (hB.le hA hx le_rfl hc)
  rw [he] at h'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h' hD)
    (by positivity))

end KernelCheck

open KernelCheck in
/-- Let `0 < δ ≤ 0.095`, `0 < b < 1` and let `y` be real. If `|y| ≤ 10`, suppose also that
`ratio δ * δ ≤ b` and `ratio δ * δ ≤ 1 - b`. Then the sum over the nine indices `i` of
`weights δ i * K (1 + offsets δ i) b y` is nonnegative. -/
theorem paired_weight {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.095) (b y : ℝ)
    (hb : 0 < b) (hb' : b < 1)
    (hy : |y| ≤ 10 → ratio δ * δ ≤ b ∧ ratio δ * δ ≤ 1 - b) :
    0 ≤ ∑ i, weights δ i * K (1 + offsets δ i) b y := by
  have hp := offsets_pos hδ
  unfold offsets at hp
  unfold ratio at hy
  unfold offsets weights
  split_ifs at hp hy ⊢
  · refine bound (δ := δ) _ _ firstCheck (by decide) (by decide) ?_ ?_ ?_ _ _ hp ?_ ?_ ?_ hb hb' ?_
    · norm_num [first]; linarith
    · norm_num [first]; linarith
    · norm_num [first, Row.x]; positivity
    · intro u t
      norm_num [first, value, Row.x, Row.w, Fin.sum_univ_succ]
    · norm_num [first]; linarith
    · norm_num [first]; linarith
    · norm_num [first] at hy ⊢; exact hy
  · refine bound (δ := δ) _ _ secondCheck (by decide) (by decide) ?_ ?_ ?_ _ _ hp ?_ ?_ ?_ hb hb' ?_
    · norm_num [second]; linarith
    · norm_num [second]; linarith
    · norm_num [second, Row.x]; positivity
    · intro u t
      norm_num [second, value, Row.x, Row.w, Fin.sum_univ_succ]
    · norm_num [second]; linarith
    · norm_num [second]; linarith
    · norm_num [second] at hy ⊢; exact hy
  · refine bound (δ := δ) _ _ thirdCheck (by decide) (by decide) ?_ ?_ ?_ _ _ hp ?_ ?_ ?_ hb hb' ?_
    · norm_num [third]; linarith
    · norm_num [third]; linarith
    · norm_num [third, Row.x]; positivity
    · intro u t
      norm_num [third, value, Row.x, Row.w, Fin.sum_univ_succ]
    · norm_num [third]; linarith
    · norm_num [third]; linarith
    · norm_num [third] at hy ⊢; exact hy
  · refine bound (δ := δ) _ _ fourthCheck (by decide) (by decide) ?_ ?_ ?_ _ _ hp ?_ ?_ ?_ hb hb' ?_
    · norm_num [fourth]; linarith
    · norm_num [fourth]; linarith
    · norm_num [fourth, Row.x]; positivity
    · intro u t
      norm_num [fourth, value, Row.x, Row.w, Fin.sum_univ_succ]
    · norm_num [fourth]; linarith
    · norm_num [fourth]; linarith
    · norm_num [fourth] at hy ⊢; exact hy

/-- The real number `0.34718` if `δ < 0.01`, `0.31641` if `0.01 ≤ δ < 0.03`, `0.27016` if
`0.03 ≤ δ < 0.06`, and `0.1866` if `0.06 ≤ δ`. -/
noncomputable def poleRate (δ : ℝ) : ℝ :=
  if δ < 0.01 then 0.34718 else if δ < 0.03 then 0.31641 else
    if δ < 0.06 then 0.27016 else 0.1866

/-- The real number `1.5` if `δ < 0.06`, and `1.2` if `0.06 ≤ δ`. -/
noncomputable def poleConstant (δ : ℝ) : ℝ := if δ < 0.06 then 1.5 else 1.2

open KernelCheck in
/-- For `0 < δ ≤ 0.095`, `poleRate δ / δ + poleConstant δ ≤ 1.96992 A - 1.146444 B`, where `A` is
the sum of `weights δ i * K (1 + offsets δ i) (1 - δ) 0` and `B` is the sum of
`weights δ i / offsets δ i`, both over the nine indices `i`. -/
theorem weighted_pole {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.095) :
    poleRate δ / δ + poleConstant δ ≤
      1.96992 * (∑ i, weights δ i * K (1 + offsets δ i) (1 - δ) 0) -
      1.146444 * ∑ i, weights δ i / offsets δ i := by
  unfold poleRate offsets weights
  split_ifs
  · have h := pole_bound first 347180 1500000 (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) hδ (by linarith) (by norm_num [first]; linarith)
      (by norm_num [first]; linarith) (by norm_num [first, Row.x]; positivity)
    rw [poleConstant, ite_eq_left (by linarith)]
    norm_num [first, term, Row.x, Row.w, Fin.sum_univ_succ] at h ⊢
    linarith only [h]
  · have h := pole_bound second 316410 1500000 (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) hδ (by linarith) (by norm_num [second]; linarith)
      (by norm_num [second]; linarith) (by norm_num [second, Row.x]; positivity)
    rw [poleConstant, ite_eq_left (by linarith)]
    norm_num [second, term, Row.x, Row.w, Fin.sum_univ_succ] at h ⊢
    linarith only [h]
  · have h := pole_bound third 270160 1500000 (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) hδ (by linarith) (by norm_num [third]; linarith)
      (by norm_num [third]; linarith) (by norm_num [third, Row.x]; positivity)
    rw [poleConstant, ite_eq_left (by linarith)]
    norm_num [third, term, Row.x, Row.w, Fin.sum_univ_succ] at h ⊢
    linarith only [h]
  · have h := pole_bound fourth 186600 1200000 (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) hδ (by linarith) (by norm_num [fourth]; linarith)
      (by norm_num [fourth]; linarith) (by norm_num [fourth, Row.x]; positivity)
    rw [poleConstant, ite_eq_right (by linarith)]
    norm_num [fourth, term, Row.x, Row.w, Fin.sum_univ_succ] at h ⊢
    linarith only [h]

end MetaMathlibExt.KadiriZeroFreeRegionRefined
