/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic

/-!
# How often n random points on a circle lie in one half circle

Put $n \ge 1$ independent uniform points on a circle of length $1$. What is the probability of the
event that some half circle $[y, y + 1/2)$, half open, contains all of them? It is $n/2^{n-1}$. The
circle is the real line modulo $1$, and the position of a point $z$ counted from $y$ is the number
in $[0, 1)$ that represents $z - y$; the half circle $[y, y + 1/2)$ is the set of points at a
position less than $1/2$ from $y$.

* `volume_exists_halfCircle`: for $n \ge 1$ independent uniform points on a circle of length $1$,
  some half circle $[y, y + 1/2)$ contains all of them with probability $n/2^{n-1}$.

**Reading.** $1$ point and $2$ points lie in one half circle with probability $1$; $3$ points do so
with probability $3/4$ and $4$ points with probability $1/2$ (tests).

## References

* J. G. Wendel, *A problem in geometric probability*, Mathematica Scandinavica 11 (1962).
-/

@[expose] public section

namespace MathlibExt.Probability.PointsInHalfCircle

open MeasureTheory Set AddCircle

-- The position of a point `z` counted from `0`, in `[0, 1)`.
private noncomputable def pos (z : UnitAddCircle) : ℝ := (equivIco 1 0 z : ℝ)

-- A position lies in `[0, 1)`.
private lemma pos_mem (z : UnitAddCircle) : pos z ∈ Ico (0 : ℝ) 1 := by
  have := (equivIco 1 0 z).2
  simpa [pos] using this

-- A point is the image of its position.
private lemma coe_pos (z : UnitAddCircle) : ((pos z : ℝ) : UnitAddCircle) = z := coe_equivIco

-- The position of the image of a number in `[0, 1)` is that number.
private lemma pos_coe {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) : pos (a : UnitAddCircle) = a :=
  equivIco_coe_of_mem (by simpa using ha)

-- The position is measurable.
private lemma measurable_pos : Measurable pos :=
  measurable_subtype_coe.comp (measurableEquivIco 1 0).measurable

-- The half circle `[0, 1/2)`.
private def H : Set UnitAddCircle := {z | pos z < 1 / 2}

private lemma measurableSet_H : MeasurableSet H := measurableSet_lt measurable_pos measurable_const

-- The half circle `[0, 1/2)` has measure `1/2`.
private lemma volume_H : volume H = 1 / 2 := by
  rw [add_projection_respects_measure 1 0 measurableSet_H, zero_add]
  have hset : (QuotientAddGroup.mk ⁻¹' H ∩ Ioc (0 : ℝ) 1) = Ioo 0 (1 / 2) ∪ {1} := by
    ext a
    simp only [H, pos, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioc, mem_union, mem_Ioo,
      mem_singleton_iff]
    have hc := coe_equivIco_mk_apply (p := (1 : ℝ)) a
    simp only [div_one, mul_one] at hc
    change ((equivIco 1 0 (a : UnitAddCircle) : ℝ) < 1 / 2 ∧ _) ↔ _
    rw [hc]
    constructor
    · rintro ⟨hf, h0, h1⟩
      rcases h1.lt_or_eq with h1 | h1
      · left
        rw [Int.fract_eq_self.2 ⟨h0.le, h1⟩] at hf
        exact ⟨h0, hf⟩
      · right
        exact h1
    · rintro (⟨h0, h1⟩ | rfl)
      · refine ⟨?_, h0, by linarith⟩
        rw [Int.fract_eq_self.2 ⟨h0.le, by linarith⟩]
        exact h1
      · simp
  rw [hset, measure_union (by norm_num) (measurableSet_singleton 1), Real.volume_Ioo,
    Real.volume_singleton, add_zero, sub_zero, ENNReal.ofReal_div_of_pos two_pos]
  norm_num

-- Every translate of the half circle has measure `1/2`.
private lemma volume_translate (t : UnitAddCircle) : volume {z | z - t ∈ H} = 1 / 2 := by
  have : {z | z - t ∈ H} = (fun z => z + -t) ⁻¹' H := by
    ext z
    simp [sub_eq_add_neg]
  rw [this, measure_preimage_add_right, volume_H]

-- A point has measure `0`.
private lemma volume_singleton (z : UnitAddCircle) : volume ({z} : Set UnitAddCircle) = 0 := by
  have hle : ∀ ε > 0, (volume ({z} : Set UnitAddCircle)).toReal ≤ 2 * ε := by
    intro ε hε
    have h := measure_mono (μ := (volume : Measure UnitAddCircle))
      (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (x := z) hε.le))
    rw [volume_closedBall] at h
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    exact this.trans (min_le_right _ _)
  have h0 : (volume ({z} : Set UnitAddCircle)).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (volume ({z} : Set UnitAddCircle)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    have := hle _ (by positivity : (0 : ℝ) < (volume ({z} : Set UnitAddCircle)).toReal / 4)
    linarith
  rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

variable {m : ℕ}

-- All points in the half circle starting at the point `i`.
private def A (i : Fin (m + 1)) : Set (Fin (m + 1) → UnitAddCircle) := {x | ∀ j, x j - x i ∈ H}

private lemma measurableSet_A (i : Fin (m + 1)) : MeasurableSet (A i) := by
  have : A i = ⋂ j, (fun x : Fin (m + 1) → UnitAddCircle => x j - x i) ⁻¹' H := by
    ext x
    simp [A]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    (show Measurable fun x : Fin (m + 1) → UnitAddCircle => x j - x i by fun_prop) measurableSet_H

-- The point `i` and the half circle starting at it hold all points with probability `2^(-m)`.
private lemma volume_A (i : Fin (m + 1)) : volume (A i) = (1 / 2) ^ m := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) i
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) i
  set B : Set (UnitAddCircle × (Fin m → UnitAddCircle)) := {p | ∀ k, p.2 k - p.1 ∈ H}
  have hB : MeasurableSet B := by
    have : B = ⋂ k, (fun p : UnitAddCircle × (Fin m → UnitAddCircle) => p.2 k - p.1) ⁻¹' H := by
      ext p
      simp [B]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      (show Measurable fun p : UnitAddCircle × (Fin m → UnitAddCircle) => p.2 k - p.1 by
        fun_prop) measurableSet_H
  have hpre : A i = e ⁻¹' B := by
    ext x
    simp only [A, B, mem_ofPred_eq, mem_preimage, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth]
    constructor
    · intro h k
      exact h _
    · intro h j
      rcases eq_or_ne j i with rfl | hji
      · simp [H, show pos 0 = 0 from by simpa using pos_coe (show (0 : ℝ) ∈ Ico 0 1 by simp)]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        exact h k
  rw [hpre, hmp.measure_preimage hB.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hB]
  have hsec : ∀ t : UnitAddCircle, (volume : Measure (Fin m → UnitAddCircle))
      (Prod.mk t ⁻¹' B) = (1 / 2) ^ m := by
    intro t
    have : Prod.mk t ⁻¹' B = Set.pi univ fun _ : Fin m => {z | z - t ∈ H} := by
      ext r
      simp [B]
    rw [this, volume_pi, Measure.pi_pi]
    simp [volume_translate]
  simp_rw [hsec]
  rw [lintegral_const]
  simp

-- Two half circles starting at two different points that hold all points force the two points to
-- coincide.
private lemma A_inter_subset {i j : Fin (m + 1)} :
    A i ∩ A j ⊆ {x | x i = x j} := by
  rintro x ⟨hi, hj⟩
  have ha : pos (x j - x i) < 1 / 2 := hi j
  have hb : pos (x i - x j) < 1 / 2 := hj i
  have h0a := (pos_mem (x j - x i)).1
  have h0b := (pos_mem (x i - x j)).1
  have hsum : ((pos (x j - x i) + pos (x i - x j) : ℝ) : UnitAddCircle) =
      ((0 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_pos, coe_pos]
    simp
  have hab : pos (x j - x i) + pos (x i - x j) = 0 :=
    (coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
      ⟨by linarith, by linarith⟩ (by simp)).1 hsum
  have ha0 : pos (x j - x i) = 0 := by linarith
  have h' : x j - x i = 0 := by
    rw [← coe_pos (x j - x i), ha0]
    simp
  exact (sub_eq_zero.1 h').symm

-- Two given points coincide with probability `0`.
private lemma volume_eq_coord {i j : Fin (m + 1)} (hij : i ≠ j) :
    volume {x : Fin (m + 1) → UnitAddCircle | x i = x j} = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) i
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) i
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  set B : Set (UnitAddCircle × (Fin m → UnitAddCircle)) := {p | p.1 = p.2 k}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
  have hpre : {x : Fin (m + 1) → UnitAddCircle | x i = x (i.succAbove k)} = e ⁻¹' B := by
    ext x
    simp [B, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth]
  rw [hpre, hmp.measure_preimage hB.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hB]
  have : ∀ r : Fin m → UnitAddCircle,
      (volume : Measure UnitAddCircle) ((fun t => (t, r)) ⁻¹' B) = 0 := by
    intro r
    have : (fun t => (t, r)) ⁻¹' B = {r k} := by
      ext t
      simp [B]
    rw [this, volume_singleton]
  simp [this]

-- Some half circle holds all points exactly when the half circle starting at one of them does.
private lemma exists_eq_iUnion :
    {x : Fin (m + 1) → UnitAddCircle | ∃ y : UnitAddCircle, ∀ i, pos (x i - y) < 1 / 2} =
      ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), A i := by
  ext x
  simp only [mem_ofPred_eq, Finset.mem_univ, iUnion_true, mem_iUnion]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => pos (x j - y))
      Finset.univ_nonempty
    refine ⟨i, fun j => ?_⟩
    have hmem : pos (x j - y) - pos (x i - y) ∈ Ico (0 : ℝ) 1 := by
      have := hi j (Finset.mem_univ j)
      constructor
      · linarith
      · linarith [hy j, (pos_mem (x i - y)).1]
    have hx : x j - x i = ((pos (x j - y) - pos (x i - y) : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, coe_pos, coe_pos]
      abel
    simp only [H, mem_ofPred_eq]
    rw [hx, pos_coe hmem]
    linarith [hy j, (pos_mem (x i - y)).1]
  · rintro ⟨i, hi⟩
    exact ⟨x i, hi⟩

/-- **For $n \ge 1$ independent uniform points on a circle of length $1$, some half circle
$[y, y + 1/2)$ contains all of them with probability $n/2^{n-1}$.** Let the points $x_1, \dots, x_n$
of the circle $\mathbb{R}/\mathbb{Z}$ be independent and uniform, and for points $z$ and $y$ let the
position of $z$ from $y$ be the number in $[0, 1)$ that represents $z - y$. Then the event that some
point $y$ has every $x_i$ at a position less than $1/2$ from $y$ has probability $n/2^{n-1}$.

Source: in substance, J. G. Wendel, *A problem in geometric probability*, Mathematica Scandinavica
11 (1962), the case of the circle. Derived here: the statement in this form. -/
theorem volume_exists_halfCircle {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (Fin n → UnitAddCircle)).real
      {x | ∃ y : UnitAddCircle, ∀ i, (equivIco 1 0 (x i - y) : ℝ) < 1 / 2} =
        n / 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change (volume : Measure (Fin (m + 1) → UnitAddCircle)).real
    {x | ∃ y : UnitAddCircle, ∀ i, pos (x i - y) < 1 / 2} = _
  rw [measureReal_def, exists_eq_iUnion, measure_biUnion_finset₀ ?_
    fun i _ => (measurableSet_A i).nullMeasurableSet]
  · simp_rw [volume_A]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow]
    have hc : ((m + 1 : ℕ) : ENNReal).toReal = (m + 1 : ℕ) := ENNReal.toReal_natCast _
    rw [hc]
    simp [div_eq_mul_inv]
  · intro i _ j _ hij
    exact measure_mono_null A_inter_subset (volume_eq_coord hij)

end MathlibExt.Probability.PointsInHalfCircle
