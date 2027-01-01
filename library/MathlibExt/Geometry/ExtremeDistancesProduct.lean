/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-!
# Extreme distance multiplicities in the plane

Write `m` and `M` for the minimum- and maximum-distance multiplicities. Each diameter can be
charged to a distinct endpoint by taking the last diameter ray in counterclockwise order.

For the short edges, remove one sparse row and column class from a grid measured in units
of the minimum distance. Edges between the remaining vertices stay within a cell. Orient them
using one direction per cell, pointing away from the center of the bounding square. Any vertex
has at most three outgoing short edges, one in each sixty-degree sector. For a diameter endpoint,
all outgoing edges must also point into its diameter partner's disk; when the cell is small
relative to the diameter this leaves only one sector. Counting the discarded vertices gives
`m + 2 M ≤ (3 + 12/K) n` for each fixed grid period `K` and all sufficiently large `n`.
Completing the square gives the stated asymptotic product bound.
-/

namespace MathlibExt.Geometry.ExtremeDistancesProductErdosProblem957Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #957, https://www.erdosproblems.com/957 (status
PROVED). UnsolvedMath record UM-30007099 (`EP-957`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`f(d)` counts unordered pairs (MathlibExt's `distanceMultiplicity`); `d_1` and `d_k` are the minimum
and maximum of `distanceSet A`, which is nonempty when `n ≥ 2`. `o(1)` is quantified as: for every
`ε > 0` and all large `n`. The follow-up remarks on `f(d_1) + f(d_k)` are commentary and not stated.
formal-conjectures has no statement of this problem.
-/

/-- Erdős Problem 957: `f(d₁) f(d_k) ≤ (9/8 + o(1)) n²` for `n`-point sets `A` of the plane, where
`d₁` and `d_k` are the smallest and the largest distance determined by `A` and `f(d)` counts the
unordered pairs at distance `d` (`distanceSet`, `distanceMultiplicity`, MathlibExt): for every
`ε > 0` and all large `n`, every such `A` with `|A| = n` has `f(d₁) f(d_k) ≤ (9/8 + ε) n²`. -/
def extremeDistanceMultiplicityProduct : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n → ∀ h : (distanceSet A).Nonempty,
      (distanceMultiplicity A ((distanceSet A).min' h) : ℝ) *
          distanceMultiplicity A ((distanceSet A).max' h) ≤ (9 / 8 + ε) * (n : ℝ) ^ 2

end

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def turn (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def proj (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)

private theorem dist_sq_coords (a b : Plane) :
    dist a b ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = _
  ring

private theorem cosine_identity (a b r : Plane) :
    2 * proj a b r = dist a b ^ 2 + dist a r ^ 2 - dist b r ^ 2 := by
  simp only [proj, dist_sq_coords]
  ring

private theorem projection_sq (a b r : Plane) :
    proj a b r ^ 2 + turn a b r ^ 2 = dist a b ^ 2 * dist a r ^ 2 := by
  simp only [proj, turn, dist_sq_coords]
  ring

/- In a diameter star, distinct rays from its center are not collinear. -/
private theorem eq_of_flat {a b c : Plane} {D : ℝ} (hab : dist a b = D)
    (hac : dist a c = D) (hbc : dist b c ≤ D) (h : turn a b c = 0) : b = c := by
  have hle := pow_le_pow_left₀ dist_nonneg hbc 2
  have hc := cosine_identity a b c
  have hp := projection_sq a b c
  rw [hab, hac] at hc hp
  rw [h, zero_pow (by decide : 2 ≠ 0), add_zero] at hp
  have hproj : 0 ≤ proj a b c := by nlinarith only [hc, hle, sq_nonneg D]
  have H : proj a b c = D ^ 2 := by
    apply (sq_eq_sq₀ hproj (sq_nonneg D)).mp
    nlinarith only [hp]
  apply dist_eq_zero.mp
  nlinarith only [H, hc, dist_nonneg (x := b) (y := c)]

/- Both ends of a diameter cannot have a diameter ray strictly counterclockwise
from the given edge: the two other tips would be farther apart than the diameter. -/
private theorem not_two_left {a b r s : Plane} {D : ℝ} (hab : dist a b = D)
    (har : dist a r = D) (hbs : dist b s = D) (hrs : dist r s ≤ D)
    (hr : 0 < turn a b r) (hs : 0 < turn b a s) : False := by
  have hba : dist b a = D := (dist_comm ..).trans hab
  have ha := cosine_identity a b r
  have hb := cosine_identity b a s
  rw [hab, har] at ha
  rw [hba, hbs] at hb
  have hp : 0 ≤ D ^ 2 - proj a b r := by nlinarith only [ha, sq_nonneg (dist b r)]
  have hq : 0 ≤ D ^ 2 - proj b a s := by nlinarith only [hb, sq_nonneg (dist a s)]
  have hi : dist a b ^ 2 * (dist r s ^ 2 - dist a b ^ 2) =
      2 * ((dist a b ^ 2 - proj a b r) * (dist a b ^ 2 - proj b a s) +
        turn a b r * turn b a s) +
      dist a b ^ 2 * ((dist a r ^ 2 - dist a b ^ 2) + (dist b s ^ 2 - dist a b ^ 2)) := by
    simp only [dist_sq_coords, proj, turn]
    ring
  rw [hab, har, hbs] at hi
  have hle := pow_le_pow_left₀ dist_nonneg hrs 2
  nlinarith only [hi, mul_nonneg hp hq, mul_pos hr hs,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) (sub_nonpos.mpr hle)]

private def lastRay (A : Finset Plane) (D : ℝ) (a b : Plane) : Prop :=
  ∀ r ∈ A, dist a r = D → turn a b r ≤ 0

private theorem lastRay_unique {A : Finset Plane} {D : ℝ}
    (hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) {a b c : Plane} (hb : b ∈ A) (hc : c ∈ A)
    (hab : dist a b = D) (hac : dist a c = D)
    (lb : lastRay A D a b) (lc : lastRay A D a c) : b = c := by
  have h₁ := lb c hc hac
  have h₂ := lc b hb hab
  have ht : turn a c b = -turn a b c := by unfold turn; ring
  rw [ht] at h₂
  exact eq_of_flat hab hac (hD b hb c hc) (by linarith)

private theorem lastRay_or_rev {A : Finset Plane} {D : ℝ}
    (hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) {a b : Plane} (hab : dist a b = D) :
    lastRay A D a b ∨ lastRay A D b a := by
  by_contra! h
  unfold lastRay at h
  push Not at h
  obtain ⟨⟨r, hr, har, htr⟩, s, hs, hbs, hts⟩ := h
  exact not_two_left hab har hbs (hD r hr s hs) htr hts

/- Hopf–Pannwitz: charge a diameter to an endpoint where it is the last ray. -/
open Classical in
/-- If the distances in a finite planar set `A` are bounded above by `D`, then the number
of unordered pairs of distinct points at distance `D` is at most the number of points of `A`
at distance `D` from some point of `A`. -/
public theorem diameter_count {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    (hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    distanceMultiplicity A D ≤ (A.filter fun a ↦ ∃ b ∈ A, dist a b = D).card := by
  classical
  let E := A.offDiag.filter fun p ↦ dist p.1 p.2 = D
  let G := E.filter fun p ↦ lastRay A D p.1 p.2
  have memE {a b : Plane} : (a, b) ∈ E ↔ (a ∈ A ∧ b ∈ A ∧ a ≠ b) ∧ dist a b = D := by
    simp only [E, Finset.mem_filter, Finset.mem_offDiag]
  have covered : E ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨a, b⟩ he
    obtain ⟨⟨ha, hb, hne⟩, hd⟩ := memE.mp he
    rcases lastRay_or_rev hD hd with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨?_, h⟩, rfl⟩
      exact memE.mpr ⟨⟨hb, ha, hne.symm⟩, (dist_comm ..).trans hd⟩
  have hcount : E.card ≤ G.card + G.card := (Finset.card_le_card covered).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hinj : Set.InjOn Prod.fst (↑G : Set (Plane × Plane)) := by
    rintro ⟨a, b⟩ h₁ ⟨c, d⟩ h₂ (rfl : a = c)
    obtain ⟨he₁, hr₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨he₂, hr₂⟩ := Finset.mem_filter.mp h₂
    obtain ⟨⟨_, hb, _⟩, hab⟩ := memE.mp he₁
    obtain ⟨⟨_, hd, _⟩, had⟩ := memE.mp he₂
    exact Prod.ext rfl (lastRay_unique hD hb hd hab had hr₁ hr₂)
  have hsub : G.image Prod.fst ⊆ A.filter fun a ↦ ∃ b ∈ A, dist a b = D := by
    intro a ha
    obtain ⟨⟨x, y⟩, hg, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨hx, hy, _⟩, hxy⟩ := memE.mp (Finset.mem_filter.mp hg).1
    exact Finset.mem_filter.mpr ⟨hx, y, hy, hxy⟩
  have hG := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hG
  change E.card / 2 ≤ _
  omega

private abbrev Vec := ℝ × ℝ

private def qform (v : Vec) : ℝ := v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2

/- Coordinates in axes meeting at sixty degrees; the overall scale does not matter. -/
private def ray (o : Vec) (a b : Plane) : Vec :=
  let h := o.1 * (b 0 - a 0) + o.2 * (b 1 - a 1)
  let k := o.1 * (b 1 - a 1) - o.2 * (b 0 - a 0)
  (√3 * k - h, 2 * h)

private def scale (o : Vec) : ℝ := 3 * (o.1 ^ 2 + o.2 ^ 2)

private theorem qform_ray (o : Vec) (a b : Plane) :
    qform (ray o a b) = scale o * dist a b ^ 2 := by
  simp only [qform, ray, scale, dist_sq_coords]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  ring_nf
  simp [h]
  ring

private theorem ray_sub (o : Vec) (a b c : Plane) : ray o a b - ray o a c = ray o c b := by
  apply Prod.ext <;> simp [ray] <;> ring

private def forward (v : Vec) : Prop := 0 < v.2 ∨ v.2 = 0 ∧ 0 < v.1

private def sector (v : Vec) : Fin 3 := if 0 < v.1 then 0 else if 0 < v.1 + v.2 then 1 else 2

/- Two different separated tips cannot fit in one half-open sixty-degree sector. -/
private theorem wedge {x y z w : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z) (hw : 0 ≤ w)
    (he : qform (x, y) = qform (z, w)) :
    qform (x - z, y - w) < qform (x, y) := by
  simp only [qform] at he ⊢
  have hprod : x ^ 2 + x * y + y ^ 2 ≤ (x + y) * (z + w) := by
    rcases le_total (x + y) (z + w) with h | h
    · nlinarith only [mul_nonneg (show 0 ≤ x + y by linarith) (sub_nonneg.mpr h),
        mul_nonneg hx.le hy]
    · nlinarith only [he, mul_nonneg (show 0 ≤ z + w by linarith) (sub_nonneg.mpr h),
        mul_nonneg hz.le hw]
  nlinarith only [he, hprod, mul_pos hx hz, mul_nonneg hy hw]

private theorem separated_sector {v u : Vec} (hv : forward v) (hu : forward u)
    (he : qform v = qform u) (hs : sector v = sector u) : qform (v - u) < qform v := by
  obtain ⟨x, y⟩ := v
  obtain ⟨z, w⟩ := u
  change 0 < y ∨ y = 0 ∧ 0 < x at hv
  change 0 < w ∨ w = 0 ∧ 0 < z at hu
  have hy : 0 ≤ y := hv.elim le_of_lt fun h ↦ h.1.ge
  have hw : 0 ≤ w := hu.elim le_of_lt fun h ↦ h.1.ge
  change (if 0 < x then (0 : Fin 3) else if 0 < x + y then 1 else 2) =
    (if 0 < z then 0 else if 0 < z + w then 1 else 2) at hs
  split_ifs at hs with h₁ h₂ h₃ h₄ <;> try contradiction
  · exact wedge h₁ hy h₂ hw he
  · have h := wedge (x := x + y) (y := -x) (z := z + w) (w := -z)
        (by assumption) (by linarith) (by assumption) (by linarith) (by
          simp only [qform] at he ⊢
          nlinarith only [he])
    change qform (x - z, y - w) < qform (x, y)
    simp only [qform] at h ⊢
    nlinarith only [h]
  · have hy' : 0 < y := by rcases hv with h | ⟨h, h'⟩ <;> first | assumption | linarith
    have hw' : 0 < w := by rcases hu with h | ⟨h, h'⟩ <;> first | assumption | linarith
    have h := wedge (x := y) (y := -(x + y)) (z := w) (w := -(z + w))
        hy' (by linarith) hw' (by linarith) (by simp only [qform] at he ⊢; nlinarith only [he])
    change qform (x - z, y - w) < qform (x, y)
    simp only [qform] at h ⊢
    nlinarith only [h]

private theorem sector_injective {A : Finset Plane} {r : ℝ} {o : Vec} (ho : 0 < scale o)
    (hmin : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q) (a : Plane) {b c : Plane}
    (hb : b ∈ A) (hc : c ∈ A) (hab : dist a b = r) (hac : dist a c = r)
    (fb : forward (ray o a b)) (fc : forward (ray o a c))
    (hs : sector (ray o a b) = sector (ray o a c)) : b = c := by
  by_contra hne
  have h := separated_sector fb fc (by rw [qform_ray, qform_ray, hab, hac]) hs
  rw [ray_sub, qform_ray, qform_ray, hab] at h
  have hle := hmin c hc b hb (Ne.symm hne)
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hab ▸ dist_nonneg) hle 2) ho.le)) h

private def sectorAt (v : Vec) : Fin 3 := if 0 ≤ 2 * v.1 + v.2 then 0 else 2

private theorem tight_sector {v u : Vec} (hv : forward v) (hl : u.1 + 2 * u.2 ≤ 0)
    (hr : u.2 - u.1 ≤ 0) (hs : 0 < (2 * u.1 + u.2) * v.1 + (u.1 + 2 * u.2) * v.2) :
    sector v = sectorAt u := by
  have h : 0 ≤ v.2 := hv.elim le_of_lt fun h ↦ h.1.ge
  by_cases hsign : 0 ≤ 2 * u.1 + u.2
  · have hx : 0 < v.1 := by
      by_contra! hn
      linarith only [hs, mul_nonpos_of_nonneg_of_nonpos hsign hn,
        mul_nonpos_of_nonpos_of_nonneg hl h]
    simp [sector, sectorAt, hsign, hx]
  · have hx : v.1 + v.2 ≤ 0 := by
      by_contra! hn
      nlinarith only [hs, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hn.le,
        mul_nonpos_of_nonpos_of_nonneg hr h]
    simp [sector, sectorAt, hsign, not_lt.mpr hx, show ¬ 0 < v.1 by linarith]

private theorem support_color {o : Vec} {a b q : Plane} {r D : ℝ} (ho : 0 < scale o)
    (hr : 0 < r) (hab : dist a b = r) (haq : dist a q = D) (hbq : dist b q ≤ D)
    (hf : forward (ray o a b))
    (hclose : (o.1 + (q 0 - a 0)) ^ 2 + (o.2 + (q 1 - a 1)) ^ 2 < 3 / 4 * D ^ 2) :
    sector (ray o a b) = sectorAt (ray o a q) := by
  let u := ray o a q
  let v := ray o a b
  have hq := qform_ray o a q
  have hb := qform_ray o a b
  have hsub := qform_ray o b q
  rw [← ray_sub o a q b] at hsub
  rw [haq] at hq
  rw [hab] at hb
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hbq 2) ho.le
  have hdot : 0 < (2 * u.1 + u.2) * v.1 + (u.1 + 2 * u.2) * v.2 := by
    change qform u = _ at hq
    change qform v = _ at hb
    change qform (u - v) = _ at hsub
    simp only [qform, Prod.fst_sub, Prod.snd_sub] at hq hb hsub
    nlinarith only [hq, hb, hsub, hd, mul_pos ho (sq_pos_of_pos hr)]
  let k := o.1 * (q 0 - a 0) + o.2 * (q 1 - a 1)
  let l := √3 * (o.1 * (q 1 - a 1) - o.2 * (q 0 - a 0))
  let S := o.1 ^ 2 + o.2 ^ 2
  have hD : (q 0 - a 0) ^ 2 + (q 1 - a 1) ^ 2 = D ^ 2 :=
    (dist_sq_coords a q).symm.trans (congrArg (· ^ 2) haq)
  have hnear : S + D ^ 2 / 4 < -2 * k := by dsimp [S, k]; nlinarith only [hclose, hD]
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hbnd := mul_self_lt_mul_self (show 0 ≤ S + D ^ 2 / 4 by positivity) hnear
  have hi : l ^ 2 + 3 * k ^ 2 = 3 * S * D ^ 2 := by
    rw [← hD]
    dsimp [l, k, S]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hj : l ^ 2 < (3 * k) ^ 2 := by nlinarith only [hi, hbnd, sq_nonneg (S - D ^ 2 / 4)]
  have hlt : |l| < -(3 * k) := by
    apply (sq_lt_sq₀ (abs_nonneg l) (by nlinarith only [hnear, hS, sq_nonneg D])).mp
    simpa only [sq_abs, neg_sq] using hj
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hlt
  apply tight_sector hf _ _ hdot
  · change l - k + 2 * (2 * k) ≤ 0
    linarith
  · change 2 * k - (l - k) ≤ 0
    linarith

private theorem ray_flip (o : Vec) (a b : Plane) : ray o b a = -(ray o a b) := by
  apply Prod.ext <;> simp [ray] <;> ring

private theorem forward_cases {o : Vec} (ho : 0 < scale o) {a b : Plane} (hne : a ≠ b) :
    forward (ray o a b) ∨ forward (ray o b a) := by
  have H := qform_ray o a b
  rw [ray_flip o a b]
  generalize ray o a b = v at H ⊢
  obtain ⟨x, y⟩ := v
  change (0 < y ∨ y = 0 ∧ 0 < x) ∨ 0 < -y ∨ -y = 0 ∧ 0 < -x
  rcases lt_trichotomy y 0 with h | rfl | h
  · exact Or.inr (Or.inl (neg_pos.mpr h))
  · rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inr (Or.inr ⟨neg_zero, neg_pos.mpr h⟩)
    · simp [qform, ho.ne', hne] at H
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
  · exact Or.inl (Or.inl h)

open Finset
open scoped Finset

private theorem oriented_card {A S : Finset Plane} {r : ℝ} {o : Vec} (ho : 0 < scale o)
    (hm : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q) {a : Plane}
    (hS : ∀ b ∈ S, b ∈ A ∧ dist a b = r ∧ forward (ray o a b)) : S.card ≤ 3 := by
  classical
  refine (card_le_card_of_injOn (t := univ) (fun b ↦ sector (ray o a b))
    (fun _ _ ↦ mem_univ _) ?_).trans (by simp)
  intro b hb c hc he
  obtain ⟨hbA, hab, fb⟩ := hS b hb
  obtain ⟨hcA, hac, fc⟩ := hS c hc
  exact sector_injective ho hm a hbA hcA hab hac fb fc he

private theorem neighbor_card {A S : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q) {a : Plane}
    (hS : ∀ b ∈ S, b ∈ A ∧ dist a b = r) : S.card ≤ 6 := by
  classical
  let o : Vec := (1, 0)
  have hpos : 0 < scale o := by norm_num [scale, o]
  have hneg : 0 < scale (-o) := by norm_num [scale, o]
  let T := S.filter fun b ↦ forward (ray o a b)
  have hT : T.card ≤ 3 := oriented_card hpos hm fun b hb ↦ by
    obtain ⟨hb, h⟩ := mem_filter.mp hb
    exact ⟨(hS b hb).1, (hS b hb).2, h⟩
  have hU : (S \ T).card ≤ 3 := oriented_card hneg hm fun b hb ↦ by
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
    obtain ⟨hbA, hd⟩ := hS b hb
    have hh : a ≠ b := dist_pos.mp (hd ▸ hr)
    have hf := (forward_cases hpos hh).resolve_left fun h ↦ hn (mem_filter.mpr ⟨hb, h⟩)
    have he : ray (-o) a b = ray o b a := by apply Prod.ext <;> simp [o, ray]
    exact ⟨hbA, hd, he ▸ hf⟩
  have hc := card_sdiff_add_card_eq_card (filter_subset (fun b ↦ forward (ray o a b)) S)
  change (S \ T).card + T.card = S.card at hc
  omega

open Classical in
private def ends (A : Finset Plane) (D : ℝ) := A.filter fun a ↦ ∃ b ∈ A, dist a b = D

/- Off the exceptional strips, both endpoints of a short edge use the same orientation.
Thus every edge is charged at least once, with at most three sectors per ordinary vertex
and at most one at a diameter endpoint. -/
private theorem counted {A B : Finset Plane} {r D : ℝ} (hr : 0 < r)
    (hm : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q)
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (o : Plane → Vec)
    (ho : ∀ p ∈ A, 0 < scale (o p))
    (hsame : ∀ p ∈ A, ∀ q ∈ A, p ∉ B → q ∉ B → dist p q = r → o p = o q)
    (hnear : ∀ p ∈ A, ∀ q ∈ A, dist p q = D →
      ((o p).1 + (q 0 - p 0)) ^ 2 + ((o p).2 + (q 1 - p 1)) ^ 2 < 3 / 4 * D ^ 2) :
    distanceMultiplicity A r + 2 * distanceMultiplicity A D ≤ 3 * A.card + 6 * B.card := by
  classical
  let E := A.offDiag.filter fun p ↦ dist p.1 p.2 = r
  let S (a : Plane) := A.filter fun b ↦ dist a b = r ∧ (a ∈ B ∨ forward (ray (o a) a b))
  let G := A.biUnion fun a ↦ (S a).image fun b ↦ (a, b)
  have mg {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hd : dist a b = r)
      (h : a ∈ B ∨ forward (ray (o a) a b)) : (a, b) ∈ G :=
    mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hd, h⟩, rfl⟩⟩
  have cover : E ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨a, b⟩ he
    obtain ⟨hab, hd⟩ := mem_filter.mp he
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hab
    by_cases haB : a ∈ B
    · exact mem_union_left _ (mg ha hb hd (.inl haB))
    by_cases hbf : b ∈ B ∨ forward (ray (o b) b a)
    · exact mem_union_right _ (mem_image.mpr ⟨(b, a), mg hb ha ((dist_comm ..).trans hd) hbf, rfl⟩)
    have heq := hsame a ha b hb haB (fun h ↦ hbf (.inl h)) hd
    apply mem_union_left _ (mg ha hb hd (.inr ?_))
    exact (forward_cases (ho a ha) hn).resolve_right fun h ↦ hbf (.inr (heq ▸ h))
  have hc : E.card ≤ G.card + G.card := (card_le_card cover).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have he : distanceMultiplicity A r ≤ G.card := by change E.card / 2 ≤ _; omega
  have hG : G.card ≤ ∑ a ∈ A, (S a).card := card_biUnion_le.trans
    (sum_le_sum fun _ _ ↦ card_image_le)
  have hd : distanceMultiplicity A D ≤ (ends A D).card := diameter_count hD
  have hlocal (a : Plane) (ha : a ∈ A) :
      (S a).card + (if a ∈ ends A D then 2 else 0) ≤ 3 + (if a ∈ B then 6 else 0) := by
    have hmem (b : Plane) (hb : b ∈ S a) := mem_filter.mp hb
    by_cases haB : a ∈ B
    · have h6 : (S a).card ≤ 6 := neighbor_card hr hm fun b hb ↦
        ⟨(hmem b hb).1, (hmem b hb).2.1⟩
      split_ifs <;> omega
    have spec (b : Plane) (hb : b ∈ S a) : b ∈ A ∧ dist a b = r ∧ forward (ray (o a) a b) :=
      ⟨(hmem b hb).1, (hmem b hb).2.1, (hmem b hb).2.2.resolve_left haB⟩
    by_cases hV : a ∈ ends A D
    · obtain ⟨_, q, hq, haq⟩ := mem_filter.mp hV
      have H (b : Plane) (hb : b ∈ S a) := support_color (ho a ha) hr (spec b hb).2.1 haq
        (hD b (spec b hb).1 q hq) (spec b hb).2.2 (hnear a ha q hq haq)
      have h1 : (S a).card ≤ 1 := card_le_one.mpr fun b hb c hc ↦
        sector_injective (ho a ha) hm a (spec b hb).1 (spec c hc).1 (spec b hb).2.1
          (spec c hc).2.1 (spec b hb).2.2 (spec c hc).2.2 ((H b hb).trans (H c hc).symm)
      simpa [hV, haB] using (show (S a).card + 2 ≤ 3 by omega)
    · simpa [hV, haB] using oriented_card (ho a ha) hm spec
  have sumH := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib] at sumH
  have c₂ : (∑ a ∈ A, if a ∈ ends A D then 2 else 0) = (ends A D).card * 2 := by
    rw [← sum_filter]; simp only [sum_const, smul_eq_mul]
    rw [show (A.filter fun a ↦ a ∈ ends A D) = ends A D by ext a; simp [ends]]
  have c₆ : (∑ a ∈ A, if a ∈ B then 6 else 0) ≤ B.card * 6 := by
    rw [← sum_filter]; simp only [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card fun a ha ↦ (mem_filter.mp ha).2)
  rw [c₂] at sumH
  simp only [sum_const, smul_eq_mul] at sumH
  omega

private def strip (K k : ℕ) (z : ℝ) : ℤ :=
  ⌊z⌋ / (K : ℤ) - (if ⌊z⌋ % (K : ℤ) < (k : ℤ) then 1 else 0)

private def bottom (K k : ℕ) (z : ℝ) : ℝ := (K : ℝ) * strip K k z + k

private def residue (K : ℕ) (z : ℝ) : ℕ := (⌊z⌋ % (K : ℤ)).toNat

/- A discarded row separates consecutive strips by one full unit. -/
private theorem strip_interval {K k : ℕ} (hK : 0 < K) (hk : k < K) (z : ℝ) :
    bottom K k z ≤ z ∧ z < bottom K k z + K ∧
    (residue K z ≠ k → bottom K k z + 1 ≤ z) := by
  let i := ⌊z⌋
  let l := (K : ℤ) * strip K k z + k
  have hm := Int.emod_add_mul_ediv i (K : ℤ)
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have h₀ := Int.emod_nonneg i (ne_of_gt hK')
  have h₁ := Int.emod_lt_of_pos i hK'
  have hg : l ≤ i ∧ i + 1 ≤ l + K ∧ ((i % K).toNat ≠ k → l + 1 ≤ i) := by
    dsimp only [l, strip]
    by_cases h : i % (K : ℤ) < k
    · simp only [show ⌊z⌋ % (K : ℤ) < k from h, ite_true, mul_sub, mul_one]
      change _ ≤ ⌊z⌋ ∧ ⌊z⌋ + 1 ≤ _ ∧ _
      dsimp only [i] at *
      omega
    · simp only [show ¬ ⌊z⌋ % (K : ℤ) < k from h, ite_false, sub_zero]
      dsimp only [i] at *
      omega
  have hfl : (i : ℝ) ≤ z := Int.floor_le z
  have hfu : z < (i : ℝ) + 1 := Int.lt_floor_add_one z
  have he : bottom K k z = (l : ℝ) := by simp [bottom, l]
  rw [he]
  refine ⟨le_trans (by exact_mod_cast hg.1) hfl, hfu.trans_le (by exact_mod_cast hg.2.1), ?_⟩
  intro hn
  exact le_trans (by exact_mod_cast hg.2.2 hn) hfl

private theorem same_strip {K k : ℕ} (hK : 0 < K) (hk : k < K) {x y : ℝ}
    (hxy : |x - y| ≤ 1) (hx : residue K x ≠ k) (hy : residue K y ≠ k) :
    strip K k x = strip K k y := by
  have aux (v w : ℝ) (hvw : w - v ≤ 1) (hw : residue K w ≠ k) : strip K k v ≥ strip K k w := by
    by_contra! h
    have hc : (strip K k v : ℝ) + 1 ≤ strip K k w := by exact_mod_cast (show
      strip K k v + 1 ≤ strip K k w by omega)
    have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    have h₁ := (strip_interval hK hk v).2.1
    have h₂ := (strip_interval hK hk w).2.2 hw
    unfold bottom at h₁ h₂
    nlinarith only [hmul, h₁, h₂, hvw]
  obtain ⟨hl, hr⟩ := abs_le.mp hxy
  exact le_antisymm (aux y x hr hx) (aux x y (by linarith) hy)

open Classical in
private theorem sparse_residue {A : Finset Plane} {K : ℕ} (hK : 0 < K) (z : Plane → ℝ) :
    ∃ k < K, K * (A.filter fun a ↦ residue K (z a) = k).card ≤ A.card := by
  let f (k : ℕ) := (A.filter fun a ↦ residue K (z a) = k).card
  obtain ⟨k, hk, hmin⟩ := exists_min_image (range K) f (nonempty_range_iff.mpr hK.ne')
  refine ⟨k, mem_range.mp hk, ?_⟩
  change K * f k ≤ _
  calc
    _ = ∑ _ ∈ range K, f k := by simp
    _ ≤ ∑ j ∈ range K, f j := sum_le_sum fun j hj ↦ hmin j hj
    _ ≤ A.card := by
      dsimp only [f]
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le ..

private theorem coord_le (a b : Plane) (i : Fin 2) : |a i - b i| ≤ dist a b := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le a b i

private theorem enclosing_box {A : Finset Plane} (hA : A.Nonempty) {D : ℝ}
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) :
    ∃ lo : Fin 2 → ℝ, ∀ p ∈ A, ∀ i, lo i ≤ p i ∧ p i ≤ lo i + D := by
  classical
  have h (i : Fin 2) := exists_min_image A (fun p ↦ p i) hA
  choose b hb hmin using h
  refine ⟨fun i ↦ b i i, fun p hp i ↦ ⟨hmin i p hp, ?_⟩⟩
  linarith [(abs_le.mp ((coord_le p (b i) i).trans (hD p hp (b i) (hb i)))).2]

/- Packing into squares of side r/2 forces D/r to diverge uniformly with the cardinality. -/
private theorem large_ratio {A : Finset Plane} {r D : ℝ} (hr : 0 < r)
    (hm : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q) (lo : Fin 2 → ℝ)
    (hbox : ∀ p ∈ A, ∀ i, lo i ≤ p i ∧ p i ≤ lo i + D) {K : ℕ}
    (hcard : (24 * (K + 1) + 1) ^ 2 < A.card) : 12 * ((K : ℝ) + 1) * r < D := by
  classical
  by_contra! hD
  let L := 24 * (K + 1) + 1
  let z (a : Plane) (i : Fin 2) := 2 * (a i - lo i) / r
  let g (a : Plane) (i : Fin 2) := ⌊z a i⌋₊
  have hfloor (a : Plane) (ha : a ∈ A) (i : Fin 2) :
      (g a i : ℝ) ≤ z a i ∧ z a i < (g a i : ℝ) + 1 :=
    ⟨Nat.floor_le (div_nonneg (by linarith [(hbox a ha i).1]) hr.le), Nat.lt_floor_add_one _⟩
  have hL (a : Plane) (ha : a ∈ A) (i : Fin 2) : g a i < L := by
    apply Nat.lt_succ_of_le
    have hz : z a i ≤ 24 * ((K : ℝ) + 1) :=
      (div_le_iff₀ hr).mpr (by nlinarith only [hD, (hbox a ha i).2])
    exact_mod_cast (hfloor a ha i).1.trans hz
  have inj : Set.InjOn (fun a : Plane ↦ (g a 0, g a 1)) A := by
    intro a ha b hb he
    by_contra hn
    have hcoord (i : Fin 2) (eq : g a i = g b i) : (a i - b i) ^ 2 < (r / 2) ^ 2 := by
      obtain ⟨h₁, h₂⟩ := hfloor a ha i
      obtain ⟨h₃, h₄⟩ := hfloor b hb i
      rw [eq] at h₁ h₂
      have u : z a i - z b i < 1 := by linarith
      have v : z b i - z a i < 1 := by linarith
      simp only [z, ← sub_div, div_lt_iff₀ hr, one_mul] at u v
      have hab : |a i - b i| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr hab
    have h₀ := hcoord 0 (congrArg Prod.fst he)
    have h₁ := hcoord 1 (congrArg Prod.snd he)
    have hl := pow_le_pow_left₀ hr.le (hm a ha b hb hn) 2
    rw [dist_comm, dist_sq_coords] at hl
    nlinarith only [hl, h₀, h₁, sq_nonneg r]
  have H := card_le_card_of_injOn (t := range L ×ˢ range L)
    (fun a : Plane ↦ (g a 0, g a 1)) (fun a ha ↦ mem_product.mpr
      ⟨mem_range.mpr (hL a ha 0), mem_range.mpr (hL a ha 1)⟩) inj
  rw [card_product, card_range, ← pow_two] at H
  exact hcard.not_ge H

private def offset (x r : ℝ) : ℝ := if x < 0 then x - r else x + r

private theorem offset_ne (x : ℝ) {r : ℝ} (hr : 0 < r) : offset x r ≠ 0 := by
  unfold offset; split <;> linarith

/- Give each small grid cell a single orientation pointing away from the center of the
bounding square. Every diameter endpoint in that cell then has only one outgoing sector. -/
private theorem grid_count {A : Finset Plane} {r D : ℝ} (hr : 0 < r) (hA : A.Nonempty)
    (hm : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q)
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) {K : ℕ} (hK : 0 < K)
    (hcard : (24 * (K + 1) + 1) ^ 2 < A.card) :
    K * (distanceMultiplicity A r + 2 * distanceMultiplicity A D) ≤
      K * (3 * A.card) + 12 * A.card := by
  classical
  obtain ⟨lo, hbox⟩ := enclosing_box hA hD
  have hratio := large_ratio hr hm lo hbox hcard
  obtain ⟨j, hj, hjcard⟩ := sparse_residue (A := A) hK (fun p ↦ p 0 / r)
  obtain ⟨k, hk, hkcard⟩ := sparse_residue (A := A) hK (fun p ↦ p 1 / r)
  let Bx := A.filter fun p ↦ residue K (p 0 / r) = j
  let By := A.filter fun p ↦ residue K (p 1 / r) = k
  let B := Bx ∪ By
  let axis (i : Fin 2) (s : ℕ) (p : Plane) :=
    offset (r * bottom K s (p i / r) - (lo i + D / 2)) r
  let o (p : Plane) : Vec := (axis 0 j p, axis 1 k p)
  have ho (p : Plane) : 0 < scale (o p) := by
    have hn : axis 0 j p ≠ 0 := offset_ne _ hr
    change 0 < 3 * (axis 0 j p ^ 2 + axis 1 k p ^ 2)
    positivity
  have stable (i : Fin 2) (s : ℕ) (hs : s < K) (p q : Plane)
      (hp : residue K (p i / r) ≠ s) (hq : residue K (q i / r) ≠ s) (hd : dist p q = r) :
      axis i s p = axis i s q := by
    have hh : |p i / r - q i / r| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
      exact (coord_le p q i).trans hd.le
    simp only [axis, bottom, same_strip hK hs hh hp hq]
  have near (p : Plane) (q : Plane) (hq : q ∈ A) (i : Fin 2) (s : ℕ) (hs : s < K) :
      (axis i s p + (q i - p i)) ^ 2 ≤ (3 * D / 5) ^ 2 := by
    obtain ⟨hl, hu, _⟩ := strip_interval hK hs (p i / r)
    have hl' := (le_div_iff₀ hr).mp hl
    have hu' := (div_lt_iff₀ hr).mp hu
    have ha : |axis i s p + (q i - p i)| ≤ 3 * D / 5 := by
      obtain ⟨hlo, hhi⟩ := hbox q hq i
      unfold axis offset
      split <;> apply abs_le.mpr <;> constructor <;>
        nlinarith only [hl', hu', hlo, hhi, hr, hratio,
          mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hr.le]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have H := counted (A := A) (B := B) hr hm hD o (fun p _ ↦ ho p) (by
    intro p hp q hq hpB hqB hd
    have Hx (p : Plane) (hA : p ∈ A) (h : p ∉ B) : residue K (p 0 / r) ≠ j :=
      fun he ↦ h (mem_union_left _ (mem_filter.mpr ⟨hA, he⟩ : p ∈ Bx))
    have Hy (p : Plane) (hA : p ∈ A) (h : p ∉ B) : residue K (p 1 / r) ≠ k :=
      fun he ↦ h (mem_union_right _ (mem_filter.mpr ⟨hA, he⟩ : p ∈ By))
    exact Prod.ext (stable 0 j hj p q (Hx _ hp hpB) (Hx _ hq hqB) hd)
      (stable 1 k hk p q (Hy _ hp hpB) (Hy _ hq hqB) hd)) (by
    intro p _ q hq _
    have hpos : 0 < D := lt_trans (by positivity) hratio
    change (axis 0 j p + _) ^ 2 + (axis 1 k p + _) ^ 2 < _
    nlinarith only [near p q hq 0 j hj, near p q hq 1 k hk, sq_pos_of_pos hpos])
  have hB := Nat.mul_le_mul_left K (card_union_le Bx By)
  rw [Nat.mul_add] at hB
  change K * B.card ≤ K * Bx.card + K * By.card at hB
  change K * Bx.card ≤ A.card at hjcard
  change K * By.card ≤ A.card at hkcard
  have HH := Nat.mul_le_mul_left K H
  nlinarith only [HH, hB, hjcard, hkcard]

end

open Finset

/--
Resolved true: Dumitrescu proved (Theorem 1) that the multiplicities of the minimum and the maximum
distance of `n` points of the plane satisfy `f(d_1) f(d_k) ≤ (9/8) n² + O(n)`; erdosproblems.com/957
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #957,
https://www.erdosproblems.com/957 (status PROVED); resolution: A. Dumitrescu, A product inequality
for extreme distances, Comput. Geom. (2019), 101577; conference version in SoCG 2019, LIPIcs 129,
Paper 30, Theorem 1: for n distinct points in the plane the multiplicities s_min and s_max of the
minimum and maximum distance satisfy s_min · s_max ≤ (9/8) n² + O(n),
https://drops.dagstuhl.de/storage/00lipics/lipics-vol129-socg2019/LIPIcs.SoCG.2019.30/LIPIcs.SoCG.2019.30.pdf.
-/
public theorem extremeDistanceMultiplicityProduct_holds : extremeDistanceMultiplicityProduct := by
  classical
  intro ε hε
  obtain ⟨K, hKε⟩ := exists_nat_gt (12 / ε)
  have hKpos : 0 < (K : ℝ) := lt_trans (by positivity) hKε
  have hK : 0 < K := by exact_mod_cast hKpos
  have hεK : 12 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hKε
  filter_upwards [Filter.eventually_ge_atTop ((24 * (K + 1) + 1) ^ 2 + 1)] with n hn
  intro A hAn h
  subst n
  let r := (distanceSet A).min' h
  let D := (distanceSet A).max' h
  have mem {p q : Plane} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : dist p q ∈ distanceSet A :=
    mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩, rfl⟩
  obtain ⟨⟨a, b⟩, hab, hd⟩ := mem_image.mp ((distanceSet A).min'_mem h)
  obtain ⟨ha, _, hne⟩ := mem_offDiag.mp hab
  have hr : 0 < r := (dist_pos.mpr hne).trans_eq hd
  have hm (p) (hp : p ∈ A) (q) (hq : q ∈ A) (hne : p ≠ q) : r ≤ dist p q :=
    min'_le _ _ (mem hp hq hne)
  have hD0 : 0 < D := hr.trans_le (le_max' _ _ ((distanceSet A).min'_mem h))
  have hD (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D := by
    by_cases he : p = q
    · simpa [he] using hD0.le
    · exact le_max' _ _ (mem hp hq he)
  have hlin := grid_count hr ⟨a, ha⟩ hm hD hK (by omega)
  let m : ℝ := distanceMultiplicity A r
  let M : ℝ := distanceMultiplicity A D
  let N : ℝ := A.card
  have hl : (K : ℝ) * (m + 2 * M) ≤ K * (3 * N) + 12 * N := by
    dsimp only [m, M, N]
    exact_mod_cast hlin
  have hM : M ≤ N := by
    dsimp only [M, N]
    exact_mod_cast (diameter_count hD).trans (card_filter_le ..)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM₀ : 0 ≤ M := Nat.cast_nonneg _
  have hsum : m + 2 * M ≤ 3 * N + ε * N := by
    apply le_of_mul_le_mul_left _ hKpos
    nlinarith only [hl, mul_le_mul_of_nonneg_right hεK.le hN]
  change m * M ≤ (9 / 8 + ε) * N ^ 2
  nlinarith only [mul_le_mul_of_nonneg_right hsum hM₀, sq_nonneg (4 * M - 3 * N),
    mul_nonneg (mul_nonneg hε.le hN) (sub_nonneg.mpr hM)]

end MathlibExt.Geometry.ExtremeDistancesProductErdosProblem957Wanted
