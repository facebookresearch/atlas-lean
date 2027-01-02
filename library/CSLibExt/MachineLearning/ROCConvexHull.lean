/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic

/-!
# The classifiers worth using lie on the convex hull of the ROC points

A binary classifier has a ROC point $(x, y)$: its false positive rate $x$ and its true positive rate
$y$. Its expected cost is $a x + b (1 - y)$, with $a$ the cost of a false positive times the
proportion of negatives and $b$ the cost of a false negative times the proportion of positives. For
finitely many classifiers, using classifier $i$ with probability $w_i$ reaches every point of the
convex hull of their ROC points, at the mixed cost. So, when there is at least one classifier, one
of them has the least cost over the hull. A classifier minimizes the expected cost for some positive
weights $a$ and $b$ exactly when no point of the hull other than its own point has a false positive
rate at most and a true positive rate at least its own: the classifiers worth using are those that
no point of the hull dominates.

* `cost`: the expected cost of a ROC point.
* `exists_weights`: mixtures reach every point of the hull, at the mixed cost.
* `exists_isMinOn`: for a nonempty family, one classifier has the least cost over the hull.
* `exists_isMinOn_iff`: the classifiers optimal for some positive weights are those that no point
  of the hull dominates.

**Reading.** For the ROC points $(0, 0)$, $(0.2, 0.6)$, $(0.4, 0.7)$ and $(1, 1)$ and the weights
$a = 1$, $b = 2$, every point of the hull costs at least $1$, the cost of the last three points. A
classifier at $(0.4, 0.65)$ is optimal for no positive weights: the mixture $(0.4, 0.7)$ of
$(0.2, 0.6)$ and $(1, 1)$ dominates it (tests).

## References

* F. Provost and T. Fawcett, *Robust classification for imprecise environments*, Machine Learning
  42 (2001), 203–231.
* T. Fawcett, *An introduction to ROC analysis*, Pattern Recognition Letters 27 (2006), 861–874.
-/

@[expose] public section

namespace Cslib.MachineLearning.ROCConvexHull

/-- **The expected cost of a ROC point.** For real weights $a$ and $b$ and a point $q = (x, y)$, the
number $a x + b (1 - y)$. With $x$ the false positive rate, $y$ the true positive rate, $a$ the cost
of a false positive times the proportion of negatives and $b$ the cost of a false negative times the
proportion of positives, it is the expected cost of a classifier with ROC point $q$.

Source: in substance, F. Provost and T. Fawcett, *Robust classification for imprecise environments*,
Machine Learning 42 (2001), 203–231. -/
def cost (a b : ℝ) (q : ℝ × ℝ) : ℝ := a * q.1 + b * (1 - q.2)

variable {ι : Type*} (p : ι → ℝ × ℝ)

-- A point of the range is in the convex hull.
private theorem mem_hull (j : ι) : p j ∈ convexHull ℝ (Set.range p) :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

/-- **Mixing classifiers reaches every point of the convex hull, at the mixed cost.** For finitely
many classifiers with ROC points $p_i = (x_i, y_i)$, the false positive rate and the true positive
rate, every point $q$ of the convex hull of these points is $\sum_i w_i p_i$ for some weights
$w_i \ge 0$ of sum $1$, the ROC point of the classifier that uses classifier $i$ with probability
$w_i$, and for all real $a$ and $b$ its cost is $\sum_i w_i \, \mathrm{cost}_{a,b}(p_i)$. Here
$\mathrm{cost}_{a,b}(x, y) = a x + b (1 - y)$ is the expected cost of the ROC point $(x, y)$: with
positive weights $a$ and $b$, read as the cost of a false positive times the proportion of negatives
and the cost of a false negative times the proportion of positives.

Source: in substance, F. Provost and T. Fawcett, *Robust classification for imprecise environments*,
Machine Learning 42 (2001), 203–231. -/
theorem exists_weights [Fintype ι] {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (Set.range p)) (a b : ℝ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = q ∧
      cost a b q = ∑ i, w i * cost a b (p i) := by
  classical
  -- the mixtures form a convex set containing every point
  set S : Set (ℝ × ℝ) := {q | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = q}
  have hS : convexHull ℝ (Set.range p) ⊆ S := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, fun i => ?_, by simp, by simp⟩
      by_cases h : i = j <;> simp [h]
    · rintro x ⟨w₁, hw₁, hs₁, rfl⟩ y ⟨w₂, hw₂, hs₂, rfl⟩ s t hs ht hst
      refine ⟨fun i => s * w₁ i + t * w₂ i, fun i => by have := hw₁ i; have := hw₂ i; positivity,
        ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂, mul_one,
          mul_one, hst]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  obtain ⟨w, hw, hsum, rfl⟩ := hS hq
  refine ⟨w, hw, hsum, rfl, ?_⟩
  have e1 : (∑ i, w i • p i).1 = ∑ i, w i * (p i).1 := by
    simp [Prod.fst_sum]
  have e2 : (∑ i, w i • p i).2 = ∑ i, w i * (p i).2 := by
    simp [Prod.snd_sum]
  have e3 : ∀ i, w i * cost a b (p i) =
      a * (w i * (p i).1) + b * w i - b * (w i * (p i).2) := fun i => by
    simp only [cost]; ring
  rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum, cost, e1, e2]
  ring

-- A point that is optimal among the classifiers is optimal over the convex hull.
private theorem isMinOn_of_forall [Finite ι] (a b : ℝ) (i : ι)
    (h : ∀ j, cost a b (p i) ≤ cost a b (p j)) :
    IsMinOn (cost a b) (convexHull ℝ (Set.range p)) (p i) := by
  have := Fintype.ofFinite ι
  intro q hq
  obtain ⟨w, hw, hsum, -, hc⟩ := exists_weights p hq a b
  change cost a b (p i) ≤ cost a b q
  rw [hc]
  calc cost a b (p i) = ∑ j, w j * cost a b (p i) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ j, w j * cost a b (p j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j)

/-- **For a nonempty finite family of classifiers and all real weights $a$ and $b$, one of the
classifiers has the least cost over the whole convex hull of the ROC points.** For a nonempty finite
family of classifiers with ROC points $p_i = (x_i, y_i)$, the false positive rate and the true
positive rate, and for all real $a$ and $b$, there is a classifier $i$ with
$\mathrm{cost}_{a,b}(p_i) \le \mathrm{cost}_{a,b}(q)$ for every point $q$ of the convex hull of
these points. Here $\mathrm{cost}_{a,b}(x, y) = a x + b (1 - y)$ is the expected cost of the ROC
point $(x, y)$: with positive weights $a$ and $b$, read as the cost of a false positive times the
proportion of negatives and the cost of a false negative times the proportion of positives.

Source: in substance, F. Provost and T. Fawcett, *Robust classification for imprecise environments*,
Machine Learning 42 (2001), 203–231. -/
theorem exists_isMinOn [Finite ι] [Nonempty ι] (a b : ℝ) :
    ∃ i, IsMinOn (cost a b) (convexHull ℝ (Set.range p)) (p i) := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun j => cost a b (p j)
  exact ⟨i, isMinOn_of_forall p a b i hi⟩

/-- **A classifier minimizes the expected cost for some positive weights $a$ and $b$, read as costs
times class proportions, exactly when no point of the convex hull other than its own point dominates
it.** For finitely many classifiers with ROC points $p_i = (x_i, y_i)$, the false positive rate and
the true positive rate, a classifier $i$ minimizes $\mathrm{cost}_{a,b}$ over the convex hull for
some $a > 0$ and $b > 0$ if and only if every point $q$ of the hull with $q_1 \le x_i$ and
$y_i \le q_2$ is $p_i$ itself. Two classifiers may share a point. Here
$\mathrm{cost}_{a,b}(x, y) = a x + b (1 - y)$ is the expected cost of the ROC point $(x, y)$: with
positive weights $a$ and $b$, read as the cost of a false positive times the proportion of negatives
and the cost of a false negative times the proportion of positives.

Source: in substance, F. Provost and T. Fawcett, *Robust classification for imprecise environments*,
Machine Learning 42 (2001), 203–231, and T. Fawcett, *An introduction to ROC analysis*, Pattern
Recognition Letters 27 (2006), 861–874. -/
theorem exists_isMinOn_iff [Finite ι] (i : ι) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ IsMinOn (cost a b) (convexHull ℝ (Set.range p)) (p i)) ↔
      ∀ q ∈ convexHull ℝ (Set.range p), q.1 ≤ (p i).1 → (p i).2 ≤ q.2 → q = p i := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨a, b, ha, hb, hmin⟩ q hq h1 h2
    have hle : cost a b (p i) ≤ cost a b q := hmin hq
    simp only [cost] at hle
    have e1 : q.1 = (p i).1 := by nlinarith
    have e2 : q.2 = (p i).2 := by nlinarith
    exact Prod.ext e1 e2
  · intro hnd
    -- the differences of the coordinates of `p i` and `p j`
    set X : ι → ℝ := fun j => (p i).1 - (p j).1 with hX
    set Y : ι → ℝ := fun j => (p i).2 - (p j).2 with hY
    -- no classifier dominates `p i` from the left or from below
    have hdom : ∀ j, ¬ (0 < X j ∧ Y j ≤ 0) ∧ ¬ (X j = 0 ∧ Y j < 0) := by
      intro j
      have h := hnd (p j) (mem_hull p j)
      constructor
      · rintro ⟨hx, hy⟩
        have := h (by simp only [hX] at hx; linarith) (by simp only [hY] at hy; linarith)
        have : X j = 0 := by simp only [hX, this, sub_self]
        linarith
      · rintro ⟨hx, hy⟩
        have := h (by simp only [hX] at hx; linarith) (by simp only [hY] at hy; linarith)
        have : Y j = 0 := by simp only [hY, this, sub_self]
        linarith
    -- the classifiers to the right and above, and to the left and below
    set L := Finset.univ.filter fun j => X j < 0 ∧ Y j < 0 with hL
    set U := Finset.univ.filter fun j => 0 < X j ∧ 0 < Y j with hU
    set r : ι → ℝ := fun j => Y j / (X j + Y j) with hr
    -- every bound from the right is at most every bound from the left
    have hLU : ∀ j ∈ L, ∀ k ∈ U, r j ≤ r k := by
      intro j hj k hk
      simp only [hL, hU, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      have hrj : r j = (-Y j) / (-(X j + Y j)) := by simp only [hr, neg_div_neg_eq]
      rw [hrj, div_le_div_iff₀ (by linarith) (by linarith)]
      by_contra hlt
      push Not at hlt
      have hpos : 0 < X j * Y k - X k * Y j := by nlinarith
      -- the segment from `p k` to `p j` passes strictly above `p i`
      set t := X k / (X k - X j) with ht
      have hden : 0 < X k - X j := by linarith
      have ht0 : 0 < t := div_pos hk.1 hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      have hmem : (1 - t) • p k + t • p j ∈ convexHull ℝ (Set.range p) :=
        convex_convexHull ℝ _ (mem_hull p k) (mem_hull p j) (by linarith) ht0.le (by ring)
      have heq := hnd _ hmem
      have hx : ((1 - t) • p k + t • p j).1 = (p i).1 := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have : (p k).1 = (p i).1 - X k := by simp [hX]
        have h' : (p j).1 = (p i).1 - X j := by simp [hX]
        rw [this, h', ht]
        field_simp
        ring
      have hy : (p i).2 < ((1 - t) • p k + t • p j).2 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have : (p k).2 = (p i).2 - Y k := by simp [hY]
        have h' : (p j).2 = (p i).2 - Y j := by simp [hY]
        rw [this, h', ht]
        rw [← sub_pos]
        have : (1 - X k / (X k - X j)) * ((p i).2 - Y k) + X k / (X k - X j) * ((p i).2 - Y j) -
            (p i).2 = (X j * Y k - X k * Y j) / (X k - X j) := by
          field_simp
          ring
        rw [this]
        exact div_pos hpos hden
      rw [heq hx.le hy.le] at hy
      exact lt_irrefl _ hy
    -- the bounds lie strictly between `0` and `1`
    have hrL : ∀ j ∈ L, 0 < r j ∧ r j < 1 := by
      intro j hj
      simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [hr]
      constructor
      · exact div_pos_of_neg_of_neg hj.2 (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    have hrU : ∀ k ∈ U, 0 < r k ∧ r k < 1 := by
      intro k hk
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hr]
      exact ⟨div_pos hk.2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    -- a slope between all the bounds
    obtain ⟨θ, hθ0, hθ1, hθL, hθU⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (∀ j ∈ L, r j ≤ θ) ∧
        ∀ k ∈ U, θ ≤ r k := by
      by_cases hLn : L.Nonempty
      · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image L r hLn
        exact ⟨r j₀, (hrL j₀ hj₀).1, (hrL j₀ hj₀).2, hmax, fun k hk => hLU j₀ hj₀ k hk⟩
      · by_cases hUn : U.Nonempty
        · obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image U r hUn
          refine ⟨r k₀, (hrU k₀ hk₀).1, (hrU k₀ hk₀).2, fun j hj => absurd ⟨j, hj⟩ hLn, hmin⟩
        · exact ⟨1 / 2, by norm_num, by norm_num, fun j hj => absurd ⟨j, hj⟩ hLn,
            fun k hk => absurd ⟨k, hk⟩ hUn⟩
    refine ⟨θ, 1 - θ, hθ0, by linarith, isMinOn_of_forall p θ (1 - θ) i fun j => ?_⟩
    -- the cost comparison is `θ X ≤ (1 - θ) Y`
    suffices h : θ * X j ≤ (1 - θ) * Y j by
      simp only [cost, hX, hY] at h ⊢
      linarith
    obtain ⟨hd1, hd2⟩ := hdom j
    by_cases hj : X j < 0 ∧ Y j < 0
    · have h := hθL j (by simp [hL, hj])
      simp only [hr] at h
      rw [div_le_iff_of_neg (by linarith)] at h
      linarith
    · by_cases hk : 0 < X j ∧ 0 < Y j
      · have h := hθU j (by simp [hU, hk])
        simp only [hr] at h
        rw [le_div_iff₀ (by linarith)] at h
        linarith
      · -- every other classifier lies to the left and above
        have hx : X j ≤ 0 := by
          by_contra hx; push Not at hx
          exact hk ⟨hx, lt_of_not_ge fun hy => hd1 ⟨hx, hy⟩⟩
        have hy : 0 ≤ Y j := by
          by_contra hy; push Not at hy
          rcases lt_or_eq_of_le hx with hx | hx
          · exact hj ⟨hx, hy⟩
          · exact hd2 ⟨hx, hy⟩
        nlinarith

end Cslib.MachineLearning.ROCConvexHull
