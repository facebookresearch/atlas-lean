/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.ContinuousAffineMap
import MathlibExt.Combinatorics.Enumerative.TwoFanIntersections
import MathlibExt.Combinatorics.Enumerative.TwoFanIntersectionsDiag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regions cut out by two equal fans

Two regular fans of `n ≥ 3` rays, with outward horizontal rays based at `(-1, 0)` and `(1, 0)`,
cut the interior of their enclosing polygon into A338041(`n`) regions for all sufficiently large
radii.

## References

* [S. Fried, *Proofs of Ten Conjectures From the OEIS*
  (Corollary 21, p. 22)][fried2026tenconjectures]
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace MetaMathlibExt

namespace FanRegions

open TwoFan (angle angle_mem_Ioo angle_complement)

private abbrev Pt := ℝ × ℝ

private def depth (n : ℕ) := (n - 1) / 2

private def slope (n i : ℕ) : ℝ := -cos (angle n (i + 1)) / sin (angle n (i + 1))
-- At either center, z is horizontal displacement toward the other center.

private def spoke (n : ℕ) (z y : ℝ) : Prop :=
  ∃ s < n, ∃ r : ℝ, 0 ≤ r ∧ z = -r * cos (angle n s) ∧ y = r * sin (angle n s)

private theorem ang_half {n s : ℕ} (hn : 0 < n) (hs : 2 * s = n) : angle n s = π := by
  have h : (n : ℝ) ≠ 0 := by positivity
  have hs' : 2 * (s : ℝ) = n := by exact_mod_cast hs
  apply (div_eq_iff h).mpr
  rw [← hs']; ring

private theorem sin_cut {n i : ℕ} (hi : i < depth n) : 0 < sin (angle n (i + 1)) := by
  obtain ⟨ha, hb⟩ := angle_mem_Ioo (n := n) (Finset.mem_Icc.mpr ⟨Nat.zero_lt_succ i, hi⟩)
  exact sin_pos_of_pos_of_lt_pi ha hb

private theorem slope_lt {n i j : ℕ} (hij : i < j) (hj : j < depth n) : slope n i < slope n j := by
  have hi := hij.trans hj
  have ha := angle_mem_Ioo (n := n) (Finset.mem_Icc.mpr ⟨Nat.zero_lt_succ i, hi⟩)
  have hb := angle_mem_Ioo (n := n) (Finset.mem_Icc.mpr ⟨Nat.zero_lt_succ j, hj⟩)
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by unfold depth at hj; omega)
  have hab : angle n (i + 1) < angle n (j + 1) := by
    apply (div_lt_div_iff_of_pos_right hn).mpr
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact_mod_cast Nat.succ_lt_succ hij
  have e := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab)
    (show angle n (j + 1) - angle n (i + 1) < π by linarith only [ha.1, hb.2])
  rw [sin_sub] at e
  exact (div_lt_div_iff₀ (sin_cut hi) (sin_cut hj)).mpr (by linarith)

private theorem top_slope_nonneg {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    0 ≤ slope n (depth n - 1) := by
  obtain ⟨k, hk⟩ := ho
  have hd : depth n = k := by unfold depth; omega
  have hk' : 0 < k := by omega
  have he : k - 1 + 1 = k := by omega
  have hnk : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (show n = 2 * k + 1 by omega)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  have hn' : (0 : ℝ) < n := by positivity
  have ha := angle_mem_Ioo (n := n) (Finset.mem_Icc.mpr ⟨hk', by omega⟩)
  have hcos : cos (angle n k) < 0 := cos_neg_of_pi_div_two_lt_of_lt
    ((lt_div_iff₀ hn').mpr (by
      rw [hnk]
      nlinarith [mul_le_mul_of_nonneg_left hkr pi_pos.le, pi_pos]))
    (by linarith only [ha.2, pi_pos])
  unfold slope
  rw [hd, he]
  exact div_nonneg (neg_nonneg.mpr hcos.le) (sin_pos_of_pos_of_lt_pi ha.1 ha.2).le

private theorem spoke_cut {n i : ℕ} (hi : i < depth n) (z y : ℝ)
    (hz : z = slope n i * |y|) : spoke n z y := by
  have hn : 0 < n := by unfold depth at hi; omega
  have his : i + 1 < n := by unfold depth at hi; omega
  have hp := sin_cut hi
  let r := |y| / sin (angle n (i + 1))
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) hp.le
  have hys : r * sin (angle n (i + 1)) = |y| := div_mul_cancel₀ _ hp.ne'
  have hzs : z = -r * cos (angle n (i + 1)) := by rw [hz]; unfold slope r; ring
  by_cases hy : 0 ≤ y
  · exact ⟨i + 1, his, r, hr, hzs, (hys.trans (abs_of_nonneg hy)).symm⟩
  · refine ⟨n - (i + 1), by omega, r, hr, ?_, ?_⟩ <;>
      rw [angle_complement his.le hn]
    · simpa only [cos_two_pi_sub] using hzs
    · rw [sin_two_pi_sub, mul_neg, hys, abs_of_neg (lt_of_not_ge hy), neg_neg]

private theorem spoke_iff {n : ℕ} (hn : 3 ≤ n) (z y : ℝ) :
    spoke n z y ↔ (y = 0 ∧ (z ≤ 0 ∨ ¬ Odd n)) ∨ ∃ i < depth n, z = slope n i * |y| := by
  constructor
  · rintro ⟨s, hs, r, hr, hz, hy⟩
    by_cases hs0 : s = 0
    · subst s
      simp only [angle, Nat.cast_zero, mul_zero, zero_div, cos_zero, mul_one, sin_zero] at hz hy
      exact Or.inl ⟨hy, Or.inl (by linarith)⟩
    by_cases he : 2 * s = n
    · rw [ang_half (by omega) he, sin_pi, mul_zero] at hy
      exact Or.inl ⟨hy, Or.inr (by rintro ⟨k, hk⟩; omega)⟩
    let j := if 2 * s < n then s else n - s
    have hj : 0 < j := by dsimp [j]; split <;> omega
    have hjn : 2 * j < n := by dsimp [j]; split <;> omega
    have hji : j - 1 + 1 = j := by omega
    have ha := angle_mem_Ioo (n := n) (Finset.mem_Icc.mpr ⟨hj, by omega⟩)
    have hp := sin_pos_of_pos_of_lt_pi ha.1 ha.2
    have hpar : cos (angle n s) = cos (angle n j) ∧ |sin (angle n s)| = sin (angle n j) := by
      by_cases h : 2 * s < n
      · have ej : j = s := ite_eq_left h
        rw [ej] at hp ⊢
        exact ⟨rfl, abs_of_nonneg hp.le⟩
      · have ej : j = n - s := ite_eq_right h
        rw [ej, angle_complement hs.le (by omega), sin_two_pi_sub] at hp
        rw [ej, angle_complement hs.le (by omega), sin_two_pi_sub, cos_two_pi_sub]
        exact ⟨rfl, abs_of_neg (neg_pos.mp hp)⟩
    refine Or.inr ⟨j - 1, by unfold depth; omega, ?_⟩
    rw [slope, hji, hz, hy, abs_mul, abs_of_nonneg hr, hpar.1, hpar.2]
    field_simp
  · rintro (⟨rfl, hz | he⟩ | ⟨i, hi, hz⟩)
    · exact ⟨0, by omega, -z, by linarith, by simp [angle], by simp [angle]⟩
    · by_cases hz : z ≤ 0
      · exact ⟨0, by omega, -z, by linarith, by simp [angle], by simp [angle]⟩
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp he
      refine ⟨k, by omega, z, by linarith, ?_, ?_⟩ <;>
        rw [ang_half (by omega) (show 2 * k = n by omega)] <;> simp
    · exact spoke_cut hi z y hz

private def walls (n : ℕ) : Set Pt := {X | spoke n (X.1 + 1) X.2 ∨ spoke n (1 - X.1) X.2}

private def corners (n : ℕ) : Set Pt :=
  {(-1, 0), (1, 0)} ∪ {X | X.2 ≠ 0 ∧ spoke n (X.1 + 1) X.2 ∧ spoke n (1 - X.1) X.2}

private theorem left_spoke (n : ℕ) (X : Pt) :
    (∃ s < n, ∃ r : ℝ, 0 ≤ r ∧ X = (-1 + r * cos (π - angle n s), r * sin (π - angle n s))) ↔
    spoke n (X.1 + 1) X.2 := by
  simp only [spoke, cos_pi_sub, sin_pi_sub, Prod.ext_iff, mul_neg, neg_mul]
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor <;> intro h <;> linarith

private theorem right_spoke (n : ℕ) (X : Pt) :
    (∃ s < n, ∃ r : ℝ, 0 ≤ r ∧ X = (1 + r * cos (angle n s), r * sin (angle n s))) ↔
    spoke n (1 - X.1) X.2 := by
  simp only [spoke, Prod.ext_iff, neg_mul]
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor <;> intro h <;> linarith

-- In each open half-plane, divide horizontal displacement by height. The increasing
-- ray slopes partition this coordinate into open intervals numbered from zero.

private def bin (n k : ℕ) (z y : ℝ) : Prop :=
  ∀ t : Fin (depth n), if t.val < k then slope n t * y < z else z < slope n t * y

private theorem bin_lo {n k t : ℕ} {z y : ℝ} (h : bin n k z y) (ht : t < depth n) (hk : t < k) :
    slope n t * y < z := by simpa only [ite_eq_left hk] using h ⟨t, ht⟩

private theorem bin_hi {n k t : ℕ} {z y : ℝ} (h : bin n k z y) (ht : t < depth n) (hk : k ≤ t) :
    z < slope n t * y := by simpa only [ite_eq_right hk.not_gt] using h ⟨t, ht⟩

private theorem bin_unique {n i j : ℕ} {z y : ℝ} (hi : i ≤ depth n) (hj : j ≤ depth n)
    (h₁ : bin n i z y) (h₂ : bin n j z y) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((bin_hi h₁ (h.trans_le hj) le_rfl).not_gt (bin_lo h₂ (h.trans_le hj) h)).elim
  · exact h
  · exact ((bin_hi h₂ (h.trans_le hi) le_rfl).not_gt (bin_lo h₁ (h.trans_le hi) h)).elim

private theorem exists_bin {n : ℕ} {z y : ℝ} (hy : 0 < y)
    (hz : ∀ t < depth n, z ≠ slope n t * y) : ∃ k ≤ depth n, bin n k z y := by
  classical
  let P := fun i => i = depth n ∨ z < slope n i * y
  have hex : ∃ i, P i := ⟨depth n, Or.inl rfl⟩
  let k := Nat.find hex
  have hle : k ≤ depth n := Nat.find_min' hex (Or.inl rfl)
  refine ⟨k, hle, fun t => ?_⟩
  split_ifs with ht
  · have hlt : ¬ P t := Nat.find_min hex ht
    exact lt_of_le_of_ne (le_of_not_gt (fun e => hlt (Or.inr e))) (hz t t.isLt).symm
  · obtain e | e := Nat.find_spec hex
    · change k = depth n at e
      omega
    change z < slope n k * y at e
    rcases eq_or_lt_of_le (le_of_not_gt ht) with he | hl
    · rwa [← he]
    · exact e.trans (mul_lt_mul_of_pos_right (slope_lt hl t.isLt) hy)

private theorem bin_scale {n k : ℕ} {z y : ℝ} (hy : 0 < y) (h : bin n k z 1) :
    bin n k (z * y) y := by
  intro t
  specialize h t
  split_ifs at h ⊢ <;> simpa only [mul_one, mul_lt_mul_iff_left₀ hy] using h

private theorem bin_below {n k : ℕ} {b : ℝ} (hk : k ≤ depth n)
    (hb : k < depth n → b < slope n k) : ∃ z, b < z ∧ bin n k z 1 := by
  let l := if k = 0 then b else max b (slope n (k - 1))
  have hbl : b ≤ l := by dsimp only [l]; split <;> simp
  have hsl (t : Fin (depth n)) (ht : t.val < k) : slope n t ≤ l := by
    rw [show l = max b (slope n (k - 1)) by simp [l, show k ≠ 0 by omega]]
    apply le_trans _ (le_max_right ..)
    rcases eq_or_lt_of_le (show t.val ≤ k - 1 by omega) with he | hlt
    · rw [he]
    · exact (slope_lt hlt (by omega)).le
  by_cases hi : k < depth n
  · have hl : l < slope n k := by
      dsimp only [l]; split
      · exact hb hi
      · exact max_lt (hb hi) (slope_lt (by omega) hi)
    obtain ⟨z, hz, hz'⟩ := exists_between hl
    refine ⟨z, hbl.trans_lt hz, fun t => ?_⟩
    simp only [mul_one]; split_ifs with ht
    · exact (hsl t ht).trans_lt hz
    · rcases eq_or_lt_of_le (le_of_not_gt ht) with he | hlt
      · rwa [← he]
      · exact hz'.trans (slope_lt hlt t.isLt)
  · refine ⟨l + 1, by linarith, fun t => ?_⟩
    have ht : t.val < k := by have := t.isLt; omega
    simp only [ht, ite_true, mul_one]
    linarith [hsl t ht]

private def signY (b : Bool) (y : ℝ) : ℝ := if b then y else -y

private def column (l : Bool) (x : ℝ) : ℝ := if l then x + 1 else 1 - x

private abbrev Tag := Bool × ℕ × ℕ

private def top (n : ℕ) := slope n (depth n - 1)

private def middle (n : ℕ) : Set Pt := {X | ∀ l b : Bool, top n * signY b X.2 < column l X.1}

private def tile (n : ℕ) (q : Tag) : Set Pt :=
  if Odd n ∧ q.2 = (depth n, depth n) then middle n else
    {X | 0 < signY q.1 X.2 ∧ bin n q.2.1 (X.1 + 1) (signY q.1 X.2) ∧
      bin n q.2.2 (1 - X.1) (signY q.1 X.2)}

-- A pair with two finite upper endpoints is feasible exactly when those endpoints
-- define a crossing. The rim has just one finite endpoint; the center has neither.

private def cross (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (depth n) ×ˢ Finset.range (depth n)).filter fun p =>
    0 < slope n p.1 + slope n p.2

private def rim (n : ℕ) :=
  (Finset.range (depth n) ×ˢ {depth n}) ∪ ({depth n} ×ˢ Finset.range (depth n))

private def centerSigns (n : ℕ) : Finset Bool := if Odd n then {true} else Finset.univ

private def tags (n : ℕ) : Finset Tag :=
  Finset.univ ×ˢ cross n ∪ (Finset.univ ×ˢ rim n ∪ centerSigns n ×ˢ {(depth n, depth n)})

private theorem mem_tags (n i j : ℕ) (b : Bool) : (b, i, j) ∈ tags n ↔
    i ≤ depth n ∧ j ≤ depth n ∧ (i < depth n → j < depth n → 0 < slope n i + slope n j) ∧
      (Odd n → i = depth n → j = depth n → b = true) := by
  simp only [tags, cross, rim, Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
  unfold centerSigns
  split_ifs <;> simp only [Finset.mem_singleton, Finset.mem_univ, true_and] <;> grind

private theorem mid_iff {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (X : Pt) : X ∈ middle n ↔
    bin n (depth n) (X.1 + 1) |X.2| ∧ bin n (depth n) (1 - X.1) |X.2| := by
  have hd : 0 < depth n := by unfold depth; omega
  have ht : 0 ≤ top n := top_slope_nonneg hn ho
  have eqv (z : ℝ) : (∀ b, top n * signY b X.2 < z) ↔ bin n (depth n) z |X.2| := by
    constructor
    · intro h t
      simp only [t.isLt, ite_true]
      have hle : slope n t ≤ top n := by
        rcases eq_or_lt_of_le (show t.val ≤ depth n - 1 by have := t.isLt; omega) with e | e
        · rw [e]; rfl
        · exact (slope_lt e (by omega)).le
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
      rcases le_total 0 X.2 with hy | hy
      · simpa [signY, abs_of_nonneg hy] using h true
      · simpa [signY, abs_of_nonpos hy] using h false
    · intro h b
      have he := bin_lo h (t := depth n - 1) (by omega) (by omega)
      apply lt_of_le_of_lt _ he
      apply mul_le_mul_of_nonneg_left _ ht
      cases b <;> simp [signY, le_abs_self, neg_le_abs]
  change (∀ l b, top n * signY b X.2 < column l X.1) ↔ _
  rw [← eqv, ← eqv]
  refine ⟨fun h => ⟨h true, h false⟩, fun h l => ?_⟩
  cases l
  · exact h.2
  · exact h.1

private theorem signY_sq (b : Bool) (y : ℝ) : signY b (signY b y) = y := by cases b <;> simp [signY]

private theorem sgn_abs {b : Bool} {y : ℝ} (hy : 0 < signY b y) : signY b y = |y| := by
  cases b
  · exact (abs_of_neg (neg_pos.mp hy)).symm
  · exact (abs_of_pos hy).symm

private theorem bins_exist {n i j : ℕ} (hi : i ≤ depth n) (hj : j ≤ depth n)
    (hs : i < depth n → j < depth n → 0 < slope n i + slope n j) :
    ∃ x y : ℝ, 0 < y ∧ bin n i (x + 1) y ∧ bin n j (1 - x) y := by
  let b := if j < depth n then -slope n j else slope n i - 1
  have hb : i < depth n → b < slope n i := by
    intro h; unfold b; split_ifs with h'
    · linarith [hs h h']
    · linarith
  obtain ⟨u, hu, hU⟩ := bin_below hi hb
  have hu' : j < depth n → -u < slope n j := by
    intro e; simp only [b, ite_eq_left e] at hu; linarith
  obtain ⟨v, hv, hV⟩ := bin_below hj hu'
  let y := 2 / (u + v)
  have hsum : 0 < u + v := by linarith
  have hy : 0 < y := div_pos (by norm_num) hsum
  have hxy : (u + v) * y = 2 := mul_div_cancel₀ _ hsum.ne'
  refine ⟨u * y - 1, y, hy, ?_, ?_⟩
  · simpa only [sub_add_cancel] using bin_scale hy hU
  · rw [show 1 - (u * y - 1) = v * y by linarith only [show u * y + v * y = 2 by rwa [← add_mul]]]
    exact bin_scale hy hV

-- Strict affine inequalities make each tile open and convex, including the odd middle tile.

private def openConvex (U : Set Pt) := IsOpen U ∧ Convex ℝ U

private theorem openConvex_lt (f g : Pt →ᴬ[ℝ] ℝ) : openConvex {X | f X < g X} := by
  refine ⟨isOpen_lt f.continuous g.continuous, ?_⟩
  convert (convex_Iio (0 : ℝ)).affine_preimage (f.toAffineMap - g.toAffineMap) using 1
  ext X
  exact (sub_neg (a := f X) (b := g X)).symm

private theorem openConvex_all {ι : Type} [Finite ι] {P : ι → Pt → Prop}
    (h : ∀ t, openConvex {X | P t X}) :
    openConvex {X | ∀ t, P t X} := by
  rw [show {X | ∀ t, P t X} = ⋂ t, {X | P t X} by ext; simp]
  exact ⟨isOpen_iInter_of_finite (fun i => (h i).1), convex_iInter (fun i => (h i).2)⟩

private theorem openConvex_and {P Q : Pt → Prop}
    (hp : openConvex {X | P X}) (hq : openConvex {X | Q X}) :
    openConvex {X | P X ∧ Q X} := ⟨hp.1.inter hq.1, hp.2.inter hq.2⟩

private def signedHeight (b : Bool) : Pt →ᴬ[ℝ] ℝ :=
  let y : Pt →ᴬ[ℝ] ℝ := ⟨.snd, continuous_snd⟩
  if b then y else -y

private theorem openConvex_side (b l : Bool) (a : ℝ) :
    openConvex {X : Pt | a * signY b X.2 < column l X.1} ∧
      openConvex {X : Pt | column l X.1 < a * signY b X.2} := by
  let x : Pt →ᴬ[ℝ] ℝ := ⟨.fst, continuous_fst⟩
  let one := ContinuousAffineMap.const ℝ Pt (1 : ℝ)
  let f := a • signedHeight b
  let g := if l then x + one else one - x
  have h := And.intro (openConvex_lt f g) (openConvex_lt g f)
  cases b <;> cases l <;> exact h

private theorem openConvex_bin (n k : ℕ) (b l : Bool) :
    openConvex {X : Pt | bin n k (column l X.1) (signY b X.2)} := by
  apply openConvex_all
  intro t
  by_cases h : t.val < k
  · simpa only [ite_eq_left h] using (openConvex_side b l (slope n t)).1
  · simpa only [ite_eq_right h] using (openConvex_side b l (slope n t)).2

private theorem openConvex_tile (n : ℕ) (q : Tag) : openConvex (tile n q) := by
  unfold tile
  split
  · apply openConvex_all; intro l; apply openConvex_all; intro b; exact (openConvex_side b l _).1
  · apply openConvex_and _ (openConvex_and (openConvex_bin n q.2.1 q.1 true)
      (openConvex_bin n q.2.2 q.1 false))
    cases q.1
    · exact openConvex_lt 0 (signedHeight false)
    · exact openConvex_lt 0 (signedHeight true)

-- Only the middle tile of an odd fan can pass through the horizontal axis.

private theorem tile_iff {n : ℕ} (hn : 3 ≤ n) (b : Bool) (i j : ℕ) (X : Pt) :
    X ∈ tile n (b, i, j) ↔ bin n i (X.1 + 1) |X.2| ∧ bin n j (1 - X.1) |X.2| ∧
      ((Odd n ∧ i = depth n ∧ j = depth n) ∨ 0 < signY b X.2) := by
  simp only [tile, Prod.mk.injEq]
  split_ifs with h
  · simp [mid_iff hn h.1, h.2.1, h.2.2, h.1]
  · simp only [Set.mem_ofPred_eq, h, false_or]
    exact ⟨fun ⟨hy, hl, hr⟩ => ⟨sgn_abs hy ▸ hl, sgn_abs hy ▸ hr, hy⟩,
      fun ⟨hl, hr, hy⟩ => ⟨hy, (sgn_abs hy).symm ▸ hl, (sgn_abs hy).symm ▸ hr⟩⟩

private theorem tile_nonempty {n : ℕ} (hn : 3 ≤ n) (q : tags n) : (tile n q).Nonempty := by
  obtain ⟨⟨b, i, j⟩, hq⟩ := q
  obtain ⟨hi, hj, hs, -⟩ := (mem_tags ..).mp hq
  obtain ⟨x, y, hy, hl, hr⟩ := bins_exist hi hj hs
  have hy' : 0 < signY b (signY b y) := by rwa [signY_sq]
  refine ⟨(x, signY b y), (tile_iff hn ..).mpr ⟨?_, ?_, Or.inr hy'⟩⟩ <;>
    simpa only [← sgn_abs hy', signY_sq] using ‹bin _ _ _ y›

private theorem bin_avoids {n k : ℕ} {z y : ℝ} (hb : bin n k z y) :
    ∀ i < depth n, z ≠ slope n i * y := by
  intro i hi
  by_cases h : i < k
  · exact (bin_lo hb hi h).ne'
  · exact (bin_hi hb hi (le_of_not_gt h)).ne

private theorem tile_avoids {n : ℕ} (hn : 3 ≤ n) (q : tags n) : tile n q ⊆ (walls n)ᶜ := by
  obtain ⟨⟨b, i, j⟩, -⟩ := q
  intro X hX
  obtain ⟨hl, hr, h⟩ := (tile_iff hn ..).mp hX
  have hz : X.2 = 0 → Odd n ∧ 0 < X.1 + 1 ∧ 0 < 1 - X.1 := by
    intro h0
    rcases h with ⟨ho, rfl, rfl⟩ | hy
    · have hd : 0 < depth n := by unfold depth; omega
      refine ⟨ho, ?_, ?_⟩
      · simpa only [h0, abs_zero, mul_zero] using bin_lo hl hd hd
      · simpa only [h0, abs_zero, mul_zero] using bin_lo hr hd hd
    · cases b <;> simp [signY, h0] at hy
  rintro (hP | hQ)
  · rcases (spoke_iff hn ..).mp hP with ⟨h0, hz'⟩ | ⟨t, ht, e⟩
    · have := hz h0; grind
    · exact bin_avoids hl t ht e
  · rcases (spoke_iff hn ..).mp hQ with ⟨h0, hz'⟩ | ⟨t, ht, e⟩
    · have := hz h0; grind
    · exact bin_avoids hr t ht e

private theorem tile_cover {n : ℕ} (hn : 3 ≤ n) {X : Pt} (hx : X ∉ walls n) :
    ∃ q : tags n, X ∈ tile n q := by
  change ¬ (_ ∨ _) at hx
  rw [spoke_iff hn, spoke_iff hn] at hx
  by_cases hy : X.2 = 0
  · have hax : Odd n ∧ 0 < X.1 + 1 ∧ 0 < 1 - X.1 := by grind
    refine ⟨⟨(true, depth n, depth n), (mem_tags ..).mpr (by simp)⟩,
      (tile_iff hn ..).mpr ⟨?_, ?_, Or.inl ⟨hax.1, rfl, rfl⟩⟩⟩ <;>
      intro t <;> simp [t.isLt, hy, hax.2.1, hax.2.2]
  have ha := abs_pos.mpr hy
  obtain ⟨i, hi, hl⟩ := exists_bin ha (z := X.1 + 1) (n := n) (by grind)
  obtain ⟨j, hj, hr⟩ := exists_bin ha (z := 1 - X.1) (n := n) (by grind)
  have hs (h : i < depth n) (h' : j < depth n) : 0 < slope n i + slope n j := by
    apply pos_of_mul_pos_left (b := |X.2|) _ ha.le
    rw [add_mul]; linarith [bin_hi hl h le_rfl, bin_hi hr h' le_rfl]
  by_cases hc : Odd n ∧ i = depth n ∧ j = depth n
  · exact ⟨⟨(true, i, j), (mem_tags ..).mpr ⟨hi, hj, hs, by simp⟩⟩,
      (tile_iff hn ..).mpr ⟨hl, hr, .inl hc⟩⟩
  let b := decide (0 < X.2)
  have hb : 0 < signY b X.2 := by
    rcases lt_or_gt_of_ne hy with h | h <;> simp [b, signY, h, not_lt.mpr (le_of_lt h)]
  exact ⟨⟨(b, i, j), (mem_tags ..).mpr ⟨hi, hj, hs, by grind⟩⟩,
    (tile_iff hn ..).mpr ⟨hl, hr, Or.inr hb⟩⟩

private theorem tile_unique {n : ℕ} (hn : 3 ≤ n) {q q' : tags n} {X : Pt}
    (hx : X ∈ tile n q) (hx' : X ∈ tile n q') : q = q' := by
  obtain ⟨⟨b, i, j⟩, hq⟩ := q
  obtain ⟨⟨c, i', j'⟩, hq'⟩ := q'
  obtain ⟨hi, hj, -, hb⟩ := (mem_tags ..).mp hq
  obtain ⟨hi', hj', -, hc⟩ := (mem_tags ..).mp hq'
  obtain ⟨hl, hr, h⟩ := (tile_iff hn ..).mp hx
  obtain ⟨hl', hr', h'⟩ := (tile_iff hn ..).mp hx'
  obtain rfl := bin_unique hi hi' hl hl'
  obtain rfl := bin_unique hj hj' hr hr'
  have e : b = c := by
    by_cases he : Odd n ∧ i = depth n ∧ j = depth n
    · exact (hb he.1 he.2.1 he.2.2).trans (hc he.1 he.2.1 he.2.2).symm
    · have h₁ := h.resolve_left he; have h₂ := h'.resolve_left he
      cases b <;> cases c <;> simp_all [signY] <;> linarith
  subst c; rfl

-- A crossing at height y has (slope i + slope j) * |y| = 2, the distance between the centers.

private def vertex (n : ℕ) (q : Tag) : Pt :=
  let y := 2 / (slope n q.2.1 + slope n q.2.2)
  (slope n q.2.1 * y - 1, signY q.1 y)

private theorem vertex_spec {n i j : ℕ} {b : Bool} (hs : 0 < slope n i + slope n j) (X : Pt) :
    X = vertex n (b, i, j) ↔ 0 < signY b X.2 ∧ X.1 + 1 = slope n i * |X.2| ∧
      1 - X.1 = slope n j * |X.2| := by
  let y := 2 / (slope n i + slope n j)
  have hy : 0 < y := div_pos (by norm_num) hs
  have he : (slope n i + slope n j) * y = 2 := mul_div_cancel₀ _ hs.ne'
  constructor
  · rintro rfl
    change 0 < signY b (signY b y) ∧ _
    have hp : 0 < signY b (signY b y) := by rwa [signY_sq]
    change _ ∧ slope n i * y - 1 + 1 = _ * |signY b y| ∧ 1 - (slope n i * y - 1) = _ * |signY b y|
    rw [← sgn_abs hp, signY_sq]
    exact ⟨hy, by ring, by
      linarith only [show slope n i * y + slope n j * y = 2 by rwa [← add_mul]]⟩
  · rintro ⟨hb, hl, hr⟩
    have e : |X.2| = y := (eq_div_iff hs.ne').mpr (by
      rw [mul_add, mul_comm |X.2|, mul_comm |X.2|, ← hl, ← hr]
      ring)
    apply Prod.ext
    · change X.1 = slope n i * y - 1; linarith [e ▸ hl]
    · change X.2 = signY b y
      rw [← e, ← sgn_abs hb, signY_sq]

private theorem corner_count (n : ℕ) (hn : 3 ≤ n) :
    (corners n).ncard = 2 + 2 * (cross n).card := by
  classical
  let C : Finset Tag := Finset.univ ×ˢ cross n
  have memC (b : Bool) (i j : ℕ) : (b, i, j) ∈ C ↔
      (i < depth n ∧ j < depth n) ∧ 0 < slope n i + slope n j := by simp [C, cross]
  let off : Set Pt := {X | X.2 ≠ 0 ∧ spoke n (X.1 + 1) X.2 ∧ spoke n (1 - X.1) X.2}
  have im : (↑(C.image (vertex n)) : Set Pt) = off := by
    ext X
    simp only [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, i, j⟩, hq, e⟩
      obtain ⟨⟨hi, hj⟩, hs⟩ := (memC ..).mp hq
      obtain ⟨hb, hl, hr⟩ := (vertex_spec hs X).mp e.symm
      exact ⟨by intro h; cases b <;> simp [signY, h] at hb,
        spoke_cut hi _ _ hl, spoke_cut hj _ _ hr⟩
    · rintro ⟨hy, hL, hR⟩
      obtain ⟨i, hi, hl⟩ := ((spoke_iff hn ..).mp hL).resolve_left (by grind)
      obtain ⟨j, hj, hr⟩ := ((spoke_iff hn ..).mp hR).resolve_left (by grind)
      have hs : 0 < slope n i + slope n j := by
        apply pos_of_mul_pos_left (b := |X.2|) _ (abs_nonneg _)
        rw [add_mul, ← hl, ← hr]; linarith
      obtain ⟨b, hb⟩ : ∃ b, 0 < signY b X.2 := by
        rcases lt_or_gt_of_ne hy with h | h
        · exact ⟨false, neg_pos.mpr h⟩
        · exact ⟨true, h⟩
      exact ⟨(b, i, j), (memC ..).mpr ⟨⟨hi, hj⟩, hs⟩, ((vertex_spec hs X).mpr ⟨hb, hl, hr⟩).symm⟩
  have inj : Set.InjOn (vertex n) (C : Set Tag) := by
    rintro ⟨b, i, j⟩ h ⟨c, k, l⟩ h' e
    obtain ⟨⟨hi, hj⟩, hs⟩ := (memC ..).mp h
    obtain ⟨⟨hk, hl⟩, hs'⟩ := (memC ..).mp h'
    let X := vertex n (b, i, j)
    obtain ⟨hb, hi', hj'⟩ := (vertex_spec hs X).mp rfl
    obtain ⟨hc, hk', hl'⟩ := (vertex_spec hs' X).mp e
    have hpos : 0 < |X.2| := by rwa [← sgn_abs hb]
    have idx (r s : ℕ) (hr : r < depth n) (hss : s < depth n)
        (he : slope n r * |X.2| = slope n s * |X.2|) : r = s := by
      have eq := mul_right_cancel₀ hpos.ne' he
      rcases lt_trichotomy r s with lt | eq | lt
      · exact ((slope_lt lt hss).ne eq).elim
      · exact eq
      · exact ((slope_lt lt hr).ne' eq).elim
    obtain rfl := idx i k hi hk (hi'.symm.trans hk')
    obtain rfl := idx j l hj hl (hj'.symm.trans hl')
    cases b <;> cases c <;> simp_all [signY] <;> linarith
  have hd : Disjoint ({(-1, 0), (1, 0)} : Set Pt) off := by
    rw [Set.disjoint_left]; intro X hX h
    have hy := h.1
    rcases hX with e | e <;> simp_all
  change (({(-1, 0), (1, 0)} : Set Pt) ∪ off).ncard = _
  rw [Set.ncard_union_eq hd (by simp) (im ▸ Finset.finite_toSet _), ← im, Set.ncard_coe_finset,
    Finset.card_image_of_injOn inj, Set.ncard_pair (by norm_num)]
  simp [C]

private theorem tags_card (n : ℕ) :
    (tags n).card = 2 * (cross n).card + 4 * depth n + (if Odd n then 1 else 2) := by
  classical
  have hdis : Disjoint (Finset.range (depth n) ×ˢ {depth n})
      ({depth n} ×ˢ Finset.range (depth n)) := by
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩; simp; omega
  have hr : (rim n).card = 2 * depth n := by
    rw [rim, Finset.card_union_of_disjoint hdis]; simp; omega
  have h₁ : Disjoint (Finset.univ ×ˢ cross n) (Finset.univ ×ˢ rim n ∪
      centerSigns n ×ˢ {(depth n, depth n)}) := by
    rw [Finset.disjoint_left]; rintro ⟨b, i, j⟩; simp [cross, rim]; grind
  have h₂ : Disjoint (Finset.univ ×ˢ rim n) (centerSigns n ×ˢ {(depth n, depth n)}) := by
    rw [Finset.disjoint_left]; rintro ⟨b, i, j⟩; simp [rim]; grind
  rw [tags, Finset.card_union_of_disjoint h₁, Finset.card_union_of_disjoint h₂]
  simp only [Finset.card_product, Finset.card_singleton, mul_one, hr]
  by_cases ho : Odd n <;> simp [centerSigns, ho] <;> omega

private def rayP (n s : ℕ) : Set Pt :=
  {X | ∃ r : ℝ, 0 ≤ r ∧ X = (-1 + r * cos (π - angle n s), r * sin (π - angle n s))}

private def rayQ (n s : ℕ) : Set Pt :=
  {X | ∃ r : ℝ, 0 ≤ r ∧ X = (1 + r * cos (angle n s), r * sin (angle n s))}

private theorem diag_card (n : ℕ) (hn : 3 ≤ n) :
    ((tags n).card : ℚ) =
      if Odd n then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4 := by
  have h := two_fan_ray_intersection_count_diag n (by omega)
  change ((({(-1, 0), (1, 0)} : Set Pt) ∪ {X | X.2 ≠ 0 ∧ ∃ s < n, ∃ t < n,
    X ∈ rayP n s ∧ X ∈ rayQ n t}).ncard : ℚ) = _ at h
  have eq : ({(-1, 0), (1, 0)} : Set Pt) ∪ {X | X.2 ≠ 0 ∧ ∃ s < n, ∃ t < n,
      X ∈ rayP n s ∧ X ∈ rayQ n t} = corners n := by
    apply congrArg (fun s : Set Pt => ({(-1, 0), (1, 0)} : Set Pt) ∪ s)
    ext X
    change (_ ∧ _) ↔ _ ∧ spoke n (X.1 + 1) X.2 ∧ spoke n (1 - X.1) X.2
    rw [← left_spoke, ← right_spoke]
    constructor
    · rintro ⟨hy, s, hs, t, ht, hP, hQ⟩
      exact ⟨hy, ⟨s, hs, hP⟩, t, ht, hQ⟩
    · rintro ⟨hy, ⟨s, hs, hP⟩, t, ht, hQ⟩
      exact ⟨hy, s, hs, t, ht, hP, hQ⟩
  rw [eq, corner_count n hn] at h
  rw [tags_card]
  by_cases ho : Odd n
  · have ho' := ho
    obtain ⟨k, hk⟩ := ho'
    have hd : depth n = k := by unfold depth; omega
    have e : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast (show n = 2 * k + 1 by omega)
    simp only [ho, ite_true, hd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, e] at h ⊢
    push_cast; linarith
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
    have hd : depth n + 1 = k := by unfold depth; omega
    have e : (n : ℚ) = 2 * ((depth n : ℚ) + 1) := by
      exact_mod_cast (show n = 2 * (depth n + 1) by omega)
    simp only [ho, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, e] at h ⊢
    linarith

private def polygon (n : ℕ) (R : ℝ) : Set Pt :=
  convexHull ℝ {X : Pt | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ walls n}

private theorem average_mem {K : Set Pt} (hc : Convex ℝ K) {x u y v : ℝ}
    (h : (x, y) ∈ K) (h' : (u, v) ∈ K) : ((x + u) / 2, (y + v) / 2) ∈ K := by
  have hm := hc.midpoint_mem h h'
  rw [midpoint_eq_smul_add] at hm
  convert hm using 1; ext <;> simp [invOf_eq_inv, smul_eq_mul] <;> ring

private theorem interior_of_axes {K : Set Pt} (hc : Convex ℝ K) {R Y : ℝ}
    (hx : (-R, 0) ∈ K) (hx' : (R, 0) ∈ K) (hy : (0, -Y) ∈ K) (hy' : (0, Y) ∈ K)
    {X : Pt} (hxR : 2 * |X.1| < R) (hyY : 2 * |X.2| < Y) : X ∈ interior K := by
  let U : Set Pt := {p | 2 * |p.1| < R ∧ 2 * |p.2| < Y}
  have hop : IsOpen U :=
    (isOpen_lt (by fun_prop : Continuous (fun p : Pt => 2 * |p.1|)) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous (fun p : Pt => 2 * |p.2|)) continuous_const)
  apply interior_maximal (t := U) _ hop ⟨hxR, hyY⟩
  intro p hp
  obtain ⟨h₁, h₂⟩ := hp
  change 2 * |p.1| < R at h₁; change 2 * |p.2| < Y at h₂
  have hm {a b : ℝ} (h : 2 * |a| < b) : 2 * a ∈ segment ℝ (-b) b := by
    rw [segment_eq_Icc (by linarith [abs_nonneg a])]
    exact ⟨by linarith [neg_le_abs a], by linarith [le_abs_self a]⟩
  have hP := (hc.linear_preimage (LinearMap.inl ℝ ℝ ℝ)).segment_subset hx hx' (hm h₁)
  have hQ := (hc.linear_preimage (LinearMap.inr ℝ ℝ ℝ)).segment_subset hy hy' (hm h₂)
  have h := average_mem hc (show (2 * p.1, 0) ∈ K from hP) (show (0, 2 * p.2) ∈ K from hQ)
  simpa using h

-- Horizontal circle hits and a symmetric pair at each of two opposite heights
-- enclose an open rectangle. Its side lengths eventually dominate any fixed point.

private theorem eventually_mem_polygon {n : ℕ} (hn : 3 ≤ n) (X : Pt) :
    ∀ᶠ R : ℝ in atTop, X ∈ interior (polygon n R) := by
  let B := 2 * |X.2| + 1
  let a := slope n 0
  let f := fun y : ℝ => (1 - a * y) ^ 2 + y ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hfB : 0 ≤ f B := by dsimp [f]; positivity
  filter_upwards [eventually_ge_atTop (2 * |X.1| + 2), eventually_ge_atTop B,
    eventually_ge_atTop (f B + 1)] with R hR hBR hfR
  have hR1 : 1 ≤ R := by linarith [abs_nonneg X.1]
  have hstart : f B ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have hstop : R ^ 2 ≤ f R := by dsimp [f]; nlinarith [sq_nonneg (1 - a * R)]
  obtain ⟨Y, hY, hf⟩ := intermediate_value_Icc hBR (by fun_prop : ContinuousOn f (Icc B R))
    (show R ^ 2 ∈ Icc (f B) (f R) from ⟨hstart, hstop⟩)
  have hY0 : 0 < Y := hB.trans_le hY.1
  let K := polygon n R
  have hc : Convex ℝ K := convex_convexHull ..
  have incl {x y : ℝ} (h : x ^ 2 + y ^ 2 = R ^ 2) (hw : (x, y) ∈ walls n) : (x, y) ∈ K :=
    subset_convexHull ℝ _ ⟨h, hw⟩
  have hd : 0 < depth n := by unfold depth; omega
  have vert (v : ℝ) (hv : |v| = Y) (hv' : v ^ 2 = Y ^ 2) : (0, v) ∈ K := by
    have hr : (1 - a * Y, v) ∈ K := incl (by rw [hv']; exact hf)
      (Or.inr (spoke_cut hd _ _ (by dsimp; rw [hv]; ring)))
    have hl : (-(1 - a * Y), v) ∈ K := incl (by rw [hv', neg_sq]; exact hf)
      (Or.inl (spoke_cut hd _ _ (by dsimp; rw [hv]; ring)))
    simpa using average_mem hc hr hl
  apply interior_of_axes hc (R := R) (Y := Y)
  · exact incl (by ring) (Or.inl ((spoke_iff hn ..).mpr (.inl ⟨rfl, .inl (by dsimp; linarith)⟩)))
  · exact incl (by ring) (Or.inr ((spoke_iff hn ..).mpr (.inl ⟨rfl, .inl (by dsimp; linarith)⟩)))
  · exact vert (-Y) (by simp [abs_of_pos hY0]) (by ring)
  · exact vert Y (abs_of_pos hY0) rfl
  · linarith
  · have := hY.1; dsimp [B] at this; linarith

-- Intersect the tiles with the polygon interior. A disjoint open cover is relatively clopen;
-- each nonempty member is connected by convexity.

private theorem components_of_polygon {n : ℕ} (hn : 3 ≤ n) {R : ℝ}
    (hR : ∀ q : tags n, (interior (polygon n R) ∩ tile n q).Nonempty) :
    Nat.card (ConnectedComponents ↥(interior (polygon n R) \ walls n)) = (tags n).card := by
  classical
  let D := interior (polygon n R) \ walls n
  let U := fun q : tags n => (Subtype.val : D → Pt) ⁻¹' tile n q
  have hop q : IsOpen (U q) := (openConvex_tile n _).1.preimage continuous_subtype_val
  have cover (x : D) : ∃ q, x ∈ U q := tile_cover hn x.2.2
  have hcl (q : tags n) : IsClopen (U q) := by
    refine ⟨isOpen_compl_iff.mp ?_, hop q⟩
    have e : (U q)ᶜ = ⋃ j : {j : tags n // j ≠ q}, U j.val := by
      ext x
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro h; obtain ⟨j, hj⟩ := cover x
        exact ⟨⟨j, fun e => h (e ▸ hj)⟩, hj⟩
      · rintro ⟨j, hj⟩ hx
        exact j.2 (tile_unique hn hj hx)
    rw [e]; exact isOpen_iUnion fun j => hop j.val
  have hconn (q : tags n) : IsConnected (U q) := by
    obtain ⟨x, hk, ht⟩ := hR q
    refine ⟨⟨⟨x, hk, tile_avoids hn q ht⟩, ht⟩,
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    have e : (Subtype.val : D → Pt) '' U q = interior (polygon n R) ∩ tile n q := by
      ext p; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2.1, hz⟩
      · rintro ⟨hp, hp'⟩; exact ⟨⟨p, hp, tile_avoids hn q hp'⟩, hp', rfl⟩
    rw [e]
    exact ((convex_convexHull ℝ _).interior.inter (openConvex_tile n _).2).isPreconnected
  have E := ConnectedComponents.equivOfIsClopenOfIsConnected hcl
    (fun i j hij => Set.disjoint_left.mpr fun _ hi hj => hij (tile_unique hn hi hj))
    (iUnion_eq_univ_iff.mpr cover) hconn
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr E

private theorem eventually_components (n : ℕ) (hn : 3 ≤ n) :
    ∀ᶠ R : ℝ in atTop,
      Nat.card (ConnectedComponents ↥(interior (polygon n R) \ walls n)) = (tags n).card := by
  have h : ∀ᶠ R : ℝ in atTop, ∀ q : tags n, (interior (polygon n R) ∩ tile n q).Nonempty := by
    apply Filter.eventually_all.mpr
    intro q
    obtain ⟨x, hx⟩ := tile_nonempty hn q
    filter_upwards [eventually_mem_polygon hn x] with R hR using ⟨x, hR, hx⟩
  exact h.mono fun _ => components_of_polygon hn

private theorem walls_eq (n : ℕ) :
    (⋃ s ∈ Finset.range n, rayP n s) ∪ (⋃ t ∈ Finset.range n, rayQ n t) = walls n := by
  ext X
  simp only [walls, mem_union, mem_iUnion, Finset.mem_range, exists_prop, mem_ofPred_eq]
  exact or_congr (left_spoke n X) (right_spoke n X)

end FanRegions

/-- **Blomberg's conjecture on regions cut out by two equal fans.** Let $n \ge 3$, $P = (-1, 0)$
and $Q = (1, 0)$. From $P$ draw the $n$ closed rays at angles $\pi - 2\pi s/n$ for $0 \le s < n$,
and from $Q$ the $n$ closed rays at angles $2\pi t/n$ for $0 \le t < n$, and let $U$ be the union
of these rays. Then there is a real $R_0$ such that for every real $R \ge R_0$, if $K_R$ is the
convex hull of the points of $U$ on the circle $x^2 + y^2 = R^2$, the interior of $K_R$ minus $U$
has $(n^2 + 8n - 5)/4$ connected components for odd $n$ and $(n^2 + 2n)/4$ for even $n$
(A338041).

The points lie on the circle, so $K_R$ is the polygon joining consecutive points, and the
connected components are the regions into which the rays cut it.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 21 (`jis-2026-26.1.8-cor-21`). -/
public theorem two_fan_region_count_diag (n : ℕ) (hn : 3 ≤ n) :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n),
        r * Real.sin (Real.pi - 2 * Real.pi * s / n))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
    let rays : Set (ℝ × ℝ) := (⋃ s ∈ Finset.range n, rayP s) ∪ ⋃ t ∈ Finset.range n, rayQ t
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      (Nat.card (ConnectedComponents
          ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays}) \ rays)) : ℚ) =
        if Odd n then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4 := by
  dsimp only
  have hw := FanRegions.walls_eq n
  dsimp only [FanRegions.rayP, FanRegions.rayQ, TwoFan.angle] at hw
  rw [hw]
  apply Filter.eventually_atTop.mp
  filter_upwards [FanRegions.eventually_components n hn] with R hR
  exact (congrArg (Nat.cast : ℕ → ℚ) hR).trans (FanRegions.diag_card n hn)

end MetaMathlibExt

end
