/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# For d ≥ 1 and c > 0, a gradient g ≠ 0 and its clipping by value have cosine at least 1/√d

A gradient $g \in \mathbb{R}^d$, $d \ge 1$, is clipped by value at $c > 0$ when each coordinate
$g_i$ is replaced by $\max(-c, \min(c, g_i))$. Clipping by norm rescales $g$ and keeps its
direction; clipping by value can change the direction (tests). For every nonzero $g$, the cosine of
the angle between $g$ and its clipping is at least $1/\sqrt d$, strictly when $d \ge 2$, and this
constant is the best possible.

* `clipValue`: clipping by value at $c \ge 0$.
* `one_div_sqrt_le_cos_angle_clipValue`: for $d \ge 1$, $c > 0$ and $g \ne 0$, the cosine of the
  angle between $g$ and its clipping is at least $1/\sqrt d$, strictly for $d \ge 2$, with equality
  for $d = 1$.
* `tendsto_cos_angle_clipValue`: for $d \ge 1$ and $c > 0$, at $g = (M, c, \dots, c)$ this cosine
  tends to $1/\sqrt d$ as $M \to \infty$.
* `clipValue_eq_self_iff`: for $c \ge 0$, clipping by value leaves $g$ unchanged exactly when
  $|g_i| \le c$ for every $i$.

**Reading.** For $d \ge 1$ and $c > 0$, clipping a nonzero gradient by value keeps it within the
angle $\arccos(1/\sqrt d)$ of the gradient, and no smaller angle holds for all gradients: with one
coordinate $M \ge c$ and all others at the clipping level, the clipping is $(c, \dots, c)$, and the
cosine tends to $1/\sqrt d$ as $M$ grows. For $d = 1$ the cosine is $1$.

## References

Related, in substance: clipping by norm and by value in R. Pascanu, T. Mikolov and Y. Bengio, *On
the difficulty of training recurrent neural networks*, ICML 2013.
-/

@[expose] public section

namespace Cslib.MachineLearning.GradientClipping

open Filter Topology InnerProductGeometry

variable {ι : Type*}

/-- **Clipping by value.** For $c \ge 0$ and a vector $g$ of the Euclidean space $\mathbb{R}^\iota$,
the vector whose coordinate $i$ is $\max(-c, \min(c, g_i))$, the projection of $g_i$ onto the
interval $[-c, c]$.

Source: introduced here as notation; related, in substance, to clipping by value in R. Pascanu, T.
Mikolov and Y. Bengio, *On the difficulty of training recurrent neural networks*, ICML 2013. -/
noncomputable def clipValue (c : ℝ) (hc : 0 ≤ c) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k => (Set.projIcc (-c) c (by linarith) (g k) : ℝ)

-- the coordinates of the clipping
private lemma clipValue_apply {c : ℝ} (hc : 0 ≤ c) (g : EuclideanSpace ℝ ι) (i : ι) :
    clipValue c hc g i = max (-c) (min c (g i)) := rfl

-- a coordinate times its clipping, and the square of the clipping
private lemma mul_clip {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    x * max (-c) (min c x) = |x| * min |x| c ∧ (max (-c) (min c x)) ^ 2 = (min |x| c) ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total x c with hxc | hxc
    · rw [min_eq_right hxc, max_eq_right (by linarith), min_eq_left hxc]
      exact ⟨rfl, rfl⟩
    · rw [min_eq_left hxc, max_eq_right (by linarith), min_eq_right hxc]
      exact ⟨rfl, rfl⟩
  · rw [abs_of_nonpos hx]
    rcases le_total (-x) c with hxc | hxc
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left hxc]
      constructor <;> ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right hxc]
      constructor <;> ring

-- the inequality between sums behind the bound on the cosine
private lemma sum_le_card_mul [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hne : ∃ i, a i ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    (∑ i, a i ^ 2) * (∑ i, (min (a i) c) ^ 2) ≤
        Fintype.card ι * (∑ i, a i * min (a i) c) ^ 2 ∧
      (2 ≤ Fintype.card ι → (∑ i, a i ^ 2) * (∑ i, (min (a i) c) ^ 2) <
        Fintype.card ι * (∑ i, a i * min (a i) c) ^ 2) := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hne' : Nonempty ι := ⟨j₀⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  set m := a i₀ with hm
  have hmax : ∀ i, a i ≤ m := fun i => hi₀ i (Finset.mem_univ i)
  have hA : 0 < ∑ i, a i ^ 2 :=
    lt_of_lt_of_le (by have := ha j₀; positivity) (Finset.single_le_sum (f := fun i => a i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j₀))
  have hm0 : 0 < m := lt_of_lt_of_le (lt_of_le_of_ne (ha j₀) (Ne.symm hj₀)) (hmax j₀)
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set S := ∑ i, a i * min (a i) c with hS
  set A := ∑ i, a i ^ 2 with hAdef
  set B := ∑ i, (min (a i) c) ^ 2 with hB
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (le_min (ha i) hc.le)
  rcases le_total m c with hmc | hmc
  · -- every coordinate is below the clipping level
    have hu : ∀ i, min (a i) c = a i := fun i => min_eq_left ((hmax i).trans hmc)
    have hSA : S = A := by simp only [hS, hAdef, hu, sq]
    have hBA : B = A := by simp only [hB, hAdef, hu]
    rw [hSA, hBA]
    constructor
    · nlinarith
    · intro hd
      have hd2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
      nlinarith
  · -- the largest coordinate is clipped
    have h1 : c * m ≤ S := by
      have := Finset.single_le_sum (f := fun i => a i * min (a i) c)
        (fun i _ => mul_nonneg (ha i) (le_min (ha i) hc.le)) (Finset.mem_univ i₀)
      simp only [← hm, min_eq_right hmc] at this
      linarith
    have h2 : c / m * A ≤ S := by
      rw [hAdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases le_total (a i) c with hic | hic
      · rw [min_eq_left hic]
        have : c / m ≤ 1 := (div_le_one hm0).2 hmc
        nlinarith [sq_nonneg (a i)]
      · rw [min_eq_right hic, div_mul_eq_mul_div, div_le_iff₀ hm0]
        nlinarith [mul_nonneg (mul_nonneg hc.le (ha i)) (sub_nonneg.2 (hmax i))]
    have h3 : B ≤ Fintype.card ι * c ^ 2 := by
      have : ∀ i, (min (a i) c) ^ 2 ≤ c ^ 2 := fun i =>
        pow_le_pow_left₀ (le_min (ha i) hc.le) (min_le_right _ _) 2
      calc B ≤ ∑ _i : ι, c ^ 2 := Finset.sum_le_sum fun i _ => this i
        _ = Fintype.card ι * c ^ 2 := by simp
    have hsq : c ^ 2 * A ≤ S ^ 2 := by
      have : (c * m) * (c / m * A) ≤ S * S := mul_le_mul h1 h2 (by positivity) hS0
      have e : (c * m) * (c / m * A) = c ^ 2 * A := by field_simp
      nlinarith
    constructor
    · nlinarith
    · intro hd
      classical
      by_cases hall : ∀ j, c ≤ a j
      · -- every coordinate is clipped: two of them give more than `c m`
        obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ := by
          obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
          by_cases hx : x = i₀
          · exact ⟨y, fun h => hxy (hx.trans h.symm)⟩
          · exact ⟨x, hx⟩
        have h1' : c * m + c * c ≤ S := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => a i * min (a i) c)
            (Finset.subset_univ {i₀, j})
            (fun i _ _ => mul_nonneg (ha i) (le_min (ha i) hc.le))
          rw [Finset.sum_pair (Ne.symm hj)] at hsub
          simp only [← hm, min_eq_right hmc, min_eq_right (hall j)] at hsub
          nlinarith [hall j]
        have hlt : c ^ 2 * A < S ^ 2 := by
          have hpos : 0 < c / m * A := by positivity
          have : (c * m) * (c / m * A) < S * S := by
            calc (c * m) * (c / m * A) < S * (c / m * A) :=
                  mul_lt_mul_of_pos_right (by nlinarith) hpos
              _ ≤ S * S := mul_le_mul_of_nonneg_left h2 hS0
          have e : (c * m) * (c / m * A) = c ^ 2 * A := by field_simp
          nlinarith
        nlinarith
      · -- some coordinate is below the clipping level
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        have h3' : B < Fintype.card ι * c ^ 2 := by
          have hle : ∀ i ∈ Finset.univ, (min (a i) c) ^ 2 ≤ c ^ 2 := fun i _ =>
            pow_le_pow_left₀ (le_min (ha i) hc.le) (min_le_right _ _) 2
          have hlt : (min (a j) c) ^ 2 < c ^ 2 := by
            rw [min_eq_left hj.le]
            exact pow_lt_pow_left₀ hj (ha j) (by norm_num)
          calc B < ∑ _i : ι, c ^ 2 := Finset.sum_lt_sum hle ⟨j, Finset.mem_univ j, hlt⟩
            _ = Fintype.card ι * c ^ 2 := by simp
        nlinarith

/-- **For $d \ge 1$, $c > 0$ and a nonzero gradient $g$, the cosine of the angle between $g$ and its
clipping by value at $c$ is at least $1/\sqrt d$, strictly for $d \ge 2$, with equality for
$d = 1$.** Let $\iota$ be a finite set of $d$ coordinates, $c > 0$ and $g \in \mathbb{R}^\iota$
nonzero, so that $d \ge 1$. Then the cosine of the angle between $g$ and its clipping is at least
$1/\sqrt d$; if $d \ge 2$, it is larger than $1/\sqrt d$; if $d = 1$, it equals $1$.

Source: derived here, with its proof. -/
theorem one_div_sqrt_le_cos_angle_clipValue [Fintype ι] {c : ℝ} (hc : 0 < c)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    1 / √(Fintype.card ι) ≤ Real.cos (angle g (clipValue c hc.le g)) ∧
      (2 ≤ Fintype.card ι →
        1 / √(Fintype.card ι) < Real.cos (angle g (clipValue c hc.le g))) ∧
      (Fintype.card ι = 1 → Real.cos (angle g (clipValue c hc.le g)) = 1) := by
  have hne : ∃ i, |g i| ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (PiLp.ext fun i => by simpa using h i)
  obtain ⟨hle, hlt⟩ := sum_le_card_mul (fun i => |g i|) (fun i => abs_nonneg _) hne hc
  have hinner : inner ℝ g (clipValue c hc.le g) = ∑ i, |g i| * min |g i| c := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clipValue_apply, Real.inner_apply, (mul_clip hc.le _).1]
  have hng : ‖g‖ = √(∑ i, |g i| ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  have hnb : ‖clipValue c hc.le g‖ = √(∑ i, (min |g i| c) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, clipValue_apply, (mul_clip hc.le _).2]
  set S := ∑ i, |g i| * min |g i| c
  set A := ∑ i, |g i| ^ 2
  set B := ∑ i, (min |g i| c) ^ 2
  have hA : 0 < A := by
    obtain ⟨j, hj⟩ := hne
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => |g i| ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hB : 0 < B := by
    obtain ⟨j, hj⟩ := hne
    have : 0 < min |g j| c := lt_min (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj)) hc
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => (min |g i| c) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hd : (0 : ℝ) < Fintype.card ι := by
    obtain ⟨j, -⟩ := hne
    exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
    (le_min (abs_nonneg _) hc.le)
  rw [cos_angle, hinner, hng, hnb]
  have hden : 0 < √A * √B := by positivity
  have key : A * B ≤ Fintype.card ι * S ^ 2 → 1 / √(Fintype.card ι) ≤ S / (√A * √B) := by
    intro h
    rw [div_le_div_iff₀ (by positivity) hden, one_mul, ← Real.sqrt_mul hA.le,
      show S * √(Fintype.card ι) = √(Fintype.card ι * S ^ 2) by
        rw [Real.sqrt_mul hd.le, Real.sqrt_sq hS, mul_comm]]
    exact Real.sqrt_le_sqrt h
  have hge := key hle
  refine ⟨hge, fun h2 => ?_, fun h1 => ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hden, one_mul, ← Real.sqrt_mul hA.le,
      show S * √(Fintype.card ι) = √(Fintype.card ι * S ^ 2) by
        rw [Real.sqrt_mul hd.le, Real.sqrt_sq hS, mul_comm]]
    exact Real.sqrt_lt_sqrt (by positivity) (hlt h2)
  · have hcos := Real.cos_le_one (angle g (clipValue c hc.le g))
    rw [cos_angle, hinner, hng, hnb] at hcos
    rw [h1, Nat.cast_one, Real.sqrt_one, div_one] at hge
    linarith

/-- **For every $d \ge 1$ and $c > 0$, at $g = (M, c, \dots, c)$ the cosine of the angle between $g$
and its clipping tends to $1/\sqrt d$ as $M \to \infty$.** For $d = n + 1$ coordinates, $c > 0$ and
$M \in \mathbb{R}$, let $g_M = (M, c, \dots, c)$. Then the cosine of the angle between $g_M$ and its
clipping by value at $c$ tends to $1/\sqrt d$ as $M \to \infty$.

Source: derived here, with its proof. -/
theorem tendsto_cos_angle_clipValue (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℝ => Real.cos (angle
        (WithLp.toLp 2 fun k : Fin (n + 1) => if k = 0 then M else c)
        (clipValue c hc.le (WithLp.toLp 2 fun k : Fin (n + 1) => if k = 0 then M else c))))
      atTop (𝓝 (1 / √(n + 1))) := by
  -- the cosine as a function of `1 / M`
  set F : ℝ → ℝ := fun t => (c + n * c ^ 2 * t) / (√(1 + n * c ^ 2 * t ^ 2) * √((n + 1) * c ^ 2))
    with hF
  have hF0 : F 0 = 1 / √(n + 1) := by
    simp only [hF, mul_zero, add_zero, zero_pow two_ne_zero, Real.sqrt_one, one_mul,
      Real.sqrt_mul' _ (sq_nonneg c), Real.sqrt_sq hc.le]
    field_simp
  have hFc : Tendsto F (𝓝 0) (𝓝 (F 0)) := by
    have hnum : Continuous fun t : ℝ => c + n * c ^ 2 * t := by fun_prop
    have hden : Continuous fun t : ℝ => √(1 + n * c ^ 2 * t ^ 2) * √((n + 1) * c ^ 2) := by
      fun_prop
    have hden0 : √(1 + n * c ^ 2 * (0 : ℝ) ^ 2) * √((n + 1) * c ^ 2) ≠ 0 := by
      have : 0 < (n + 1 : ℝ) * c ^ 2 := by positivity
      simp only [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_one, one_mul]
      exact (Real.sqrt_pos.2 this).ne'
    exact (hnum.tendsto 0).div (hden.tendsto 0) hden0
  rw [← hF0]
  refine (hFc.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_ge_atTop c] with M hM
  have hM0 : 0 < M := lt_of_lt_of_le hc hM
  have hclip : clipValue c hc.le (WithLp.toLp 2 fun k : Fin (n + 1) => if k = 0 then M else c) =
      WithLp.toLp 2 fun _ : Fin (n + 1) => c := by
    refine PiLp.ext fun i => ?_
    rw [clipValue_apply]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      rw [min_eq_left hM, max_eq_right (by linarith)]
    · simp only [hi, ↓reduceIte, min_self]
      exact max_eq_right (by linarith)
  rw [Function.comp_apply, hclip, cos_angle]
  have hinner : inner ℝ (WithLp.toLp 2 fun k : Fin (n + 1) => if k = 0 then M else c)
      (WithLp.toLp 2 fun _ : Fin (n + 1) => c) = c * M + n * c ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [Real.inner_apply, ↓reduceIte,
      Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hn1 : ‖(WithLp.toLp 2 fun k : Fin (n + 1) => if k = 0 then M else c :
      EuclideanSpace ℝ (Fin (n + 1)))‖ = √(M ^ 2 + n * c ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn2 : ‖(WithLp.toLp 2 fun _ : Fin (n + 1) => c : EuclideanSpace ℝ (Fin (n + 1)))‖ =
      √((n + 1) * c ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring_nf
  rw [hinner, hn1, hn2]
  have hsq : √(M ^ 2 + n * c ^ 2) = M * √(1 + n * c ^ 2 * M⁻¹ ^ 2) := by
    rw [show M ^ 2 + n * c ^ 2 = M ^ 2 * (1 + n * c ^ 2 * M⁻¹ ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0.le]
  rw [hsq, hF]
  simp only
  have hpos : 0 < √(1 + n * c ^ 2 * M⁻¹ ^ 2) * √((n + 1) * c ^ 2) := by positivity
  field_simp

/-- **For $c \ge 0$, clipping by value leaves $g$ unchanged exactly when $|g_i| \le c$ for every
$i$.** Let $\iota$ be a finite set of coordinates, $c \ge 0$ and $g \in \mathbb{R}^\iota$. Then the
clipping of $g$ by value at $c$ equals $g$ if and only if $|g_i| \le c$ for every $i$.

Source: derived here, with its proof. -/
theorem clipValue_eq_self_iff {c : ℝ} (hc : 0 ≤ c) (g : EuclideanSpace ℝ ι) :
    clipValue c hc g = g ↔ ∀ i, |g i| ≤ c := by
  constructor
  · intro h i
    have hi : clipValue c hc g i = g i := by rw [h]
    rw [clipValue_apply] at hi
    rw [abs_le]
    constructor
    · rw [← hi]; exact le_max_left _ _
    · rw [← hi]; exact (max_le (by linarith) (min_le_left _ _))
  · intro h
    refine PiLp.ext fun i => ?_
    rw [clipValue_apply, min_eq_right (abs_le.1 (h i)).2, max_eq_right (abs_le.1 (h i)).1]

end Cslib.MachineLearning.GradientClipping
