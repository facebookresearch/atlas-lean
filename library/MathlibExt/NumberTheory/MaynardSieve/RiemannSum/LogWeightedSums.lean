/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sums of logarithmic profiles weighted by a sequence with logarithmic partial sums

Let `a : ℕ → ℝ` be a weight sequence whose partial sums `A x = ∑_{1 ≤ u ≤ x} a u` satisfy
`|A x - c log x| ≤ E` for `1 ≤ x ≤ e^{T L}`. Partial summation turns sums of a smooth profile
evaluated at `log u / L` into integrals:

* `abs_sum_mul_log_div_sub_integral_le`: for a `C¹` function `G : ℝ → ℝ` vanishing on
  `[T, ∞)`,
  `|∑_{1 ≤ u ≤ e^{TL}} a u G(log u / L) - c L ∫₀ᵀ G| ≤ E ∫₀ᵀ |G'|`;
* `exists_abs_sum_prod_mul_sub_integral_le`: the `k`-dimensional version for the product
  weight `∏ᵢ a (uᵢ)` and a `C¹` function on `ℝᵏ` vanishing once some coordinate is at least `T`,
  with error `K E (c L + E)^{k-1}` for a constant `K` depending only on `G`, `T` and `k`;
* `tendsto_sum_prod_mul_div_pow`: the resulting limit
  `(c L)^{-k} ∑ ∏ᵢ a (uᵢ) G(log u / L) → ∫_{[0,T]^k} G` along sequences with `E / (c L) → 0`;
* `exists_abs_sum_prod_mul_sub_integral_le_of_fintype` and
  `tendsto_sum_prod_mul_div_pow_of_fintype`: the same over an arbitrary finite index type.

The `k`-dimensional estimate is proved by induction on `k`, applying the one-dimensional bound
in the last coordinate and Fubini's theorem on the box `[0, T]^k`.

These estimates, derived here, take the place of Maynard's Lemma 6.1, which he applies once in
each variable to evaluate the sums (6.6), (6.10) and (6.18).

## References

* [J. Maynard, *Small gaps between primes* (Lemma 6.1, (6.6), (6.10), (6.18))][maynard2015smallgaps]
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.NumberTheory.MaynardSieve
private theorem integral_deriv_mul_id {T : ℝ} {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hGT : G T = 0) :
    ∫ t in (0)..T, deriv G t * t = -∫ t in (0)..T, G t := by
  have hc : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hG0 : Continuous G := hG.continuous
  have hd : ∀ x, HasDerivAt (fun t => t * G t) (1 * G x + x * deriv G x) x := fun x =>
    (hasDerivAt_id' x).mul (hG.differentiable one_ne_zero x).hasDerivAt
  have hc2 : Continuous fun t => t * deriv G t := by fun_prop
  have hint : ∫ t in (0)..T, (1 * G t + t * deriv G t) = T * G T - 0 * G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous fun t => 1 * G t + t * deriv G t).intervalIntegrable _ _)
  simp only [one_mul] at hint
  rw [intervalIntegral.integral_add (hG0.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), hGT] at hint
  simp only [mul_zero, zero_mul, sub_zero] at hint
  simp_rw [mul_comm (deriv G _)]
  linarith

private theorem integral_indicator_deriv {T s : ℝ} {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hGT : G T = 0) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    ∫ t in (0)..T, (Ici s).indicator (deriv G) t = -G s := by
  have hc : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hT : 0 ≤ T := hs0.trans hsT
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ici]
  have hftc : ∫ t in s..T, deriv G t = G T - G s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hG.differentiable one_ne_zero x).hasDerivAt) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hsT, hGT, zero_sub] at hftc
  rw [← hftc]
  rcases hs0.eq_or_lt with h | h
  · subst h
    rw [Set.inter_eq_left.2 fun t (ht : t ∈ Ioc 0 T) => (mem_Ici.2 (le_of_lt ht.1))]
  · have : Ioc 0 T ∩ Ici s = Icc s T := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h' => ⟨⟨h.trans_le h'.1, h'.2⟩, h'.1⟩
    rw [this, integral_Icc_eq_integral_Ioc]

/-- **Partial summation against a logarithmic profile.** Let `a : ℕ → ℝ`, `L > 0`, `T ≥ 0`, and
suppose the partial sums `A x = ∑_{u = 1}^{⌊x⌋} a u` satisfy `|A x - c log x| ≤ E` for
`1 ≤ x ≤ e^{T L}`. If `G : ℝ → ℝ` is `C¹` and vanishes on `[T, ∞)`, then
$$\Bigl|\sum_{1 \le u \le e^{TL}} a_u\, G\Bigl(\frac{\log u}{L}\Bigr)
  - c L \int_0^T G(t)\,dt\Bigr| \le E \int_0^T |G'(t)|\,dt.$$

The proof writes `G(log u / L) = -∫_{log u / L}^T G'`, exchanges the sum and the integral to get
`-∫₀ᵀ G'(t) A(e^{L t}) dt`, replaces `A(e^{L t})` by `c L t` and integrates by parts.

Source: derived here; it plays the role of the applications of
[J. Maynard, *Small gaps between primes* (Lemma 6.1)][maynard2015smallgaps] in Section 6 of that
paper. -/
theorem abs_sum_mul_log_div_sub_integral_le {a : ℕ → ℝ} {c L T E : ℝ} (hL : 0 < L)
    (hT : 0 ≤ T)
    (hA : ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L) →
      |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a u) - c * Real.log x| ≤ E)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hGT : ∀ t, T ≤ t → G t = 0) :
    |∑ u ∈ Finset.Icc 1 ⌊Real.exp (T * L)⌋₊, a u * G (Real.log u / L)
        - c * L * ∫ t in (0)..T, G t| ≤ E * ∫ t in (0)..T, |deriv G t| := by
  set N := ⌊Real.exp (T * L)⌋₊ with hN
  have hc : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hs : ∀ u ∈ Finset.Icc 1 N, 0 ≤ Real.log u / L ∧ Real.log u / L ≤ T := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu.1
    have huN : (u : ℝ) ≤ Real.exp (T * L) := (Nat.le_floor_iff (Real.exp_pos _).le).1 hu.2
    refine ⟨div_nonneg (Real.log_nonneg hu1) hL.le, ?_⟩
    rw [div_le_iff₀ hL]
    calc Real.log u ≤ Real.log (Real.exp (T * L)) := Real.log_le_log (by linarith) huN
      _ = T * L := Real.log_exp _
  set F : ℝ → ℝ := fun t =>
    ∑ u ∈ Finset.Icc 1 N, a u * (Ici (Real.log u / L)).indicator (deriv G) t with hF
  have hFi : ∀ u, IntervalIntegrable
      (fun t => a u * (Ici (Real.log u / L)).indicator (deriv G) t) volume 0 T := by
    intro u
    refine IntervalIntegrable.const_mul ?_ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (hc.intervalIntegrable 0 T).1.indicator measurableSet_Ici
  have hFint : IntervalIntegrable F volume 0 T := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 N) fun u _ => hFi u
    rw [Finset.sum_fn] at h
    exact h
  have h1 : ∑ u ∈ Finset.Icc 1 N, a u * G (Real.log u / L) = -∫ t in (0)..T, F t := by
    rw [hF, intervalIntegral.integral_finsetSum fun u _ => hFi u, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [intervalIntegral.integral_const_mul,
      integral_indicator_deriv hG (hGT T le_rfl) (hs u hu).1 (hs u hu).2]
    ring
  have h2 : ∀ t, t ≤ T → F t = deriv G t * ∑ u ∈ Finset.Icc 1 ⌊Real.exp (L * t)⌋₊, a u := by
    intro t ht
    rw [hF, Finset.mul_sum]
    have hsub : Finset.Icc 1 ⌊Real.exp (L * t)⌋₊ =
        (Finset.Icc 1 N).filter (fun u : ℕ => Real.log (u : ℝ) / L ≤ t) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨hu1, hu⟩
        have hu1' : (0 : ℝ) < u := by exact_mod_cast hu1
        have hle : (u : ℝ) ≤ Real.exp (L * t) := (Nat.le_floor_iff (Real.exp_pos _).le).1 hu
        refine ⟨⟨hu1, hu.trans (Nat.floor_mono (Real.exp_le_exp.2 (by nlinarith)))⟩, ?_⟩
        rw [div_le_iff₀ hL, mul_comm t L]
        exact (Real.log_le_iff_le_exp hu1').2 hle
      · rintro ⟨⟨hu1, _⟩, h⟩
        refine ⟨hu1, (Nat.le_floor_iff (Real.exp_pos _).le).2 ?_⟩
        have hu1' : (0 : ℝ) < u := by exact_mod_cast hu1
        rw [div_le_iff₀ hL, mul_comm t L] at h
        exact (Real.log_le_iff_le_exp hu1').1 h
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Set.indicator, mem_Ici]
    split_ifs <;> ring
  have hlin : IntervalIntegrable (fun t => deriv G t * (c * L * t)) volume 0 T :=
    (by fun_prop : Continuous fun t => deriv G t * (c * L * t)).intervalIntegrable _ _
  have hmain : c * L * ∫ t in (0)..T, G t = -∫ t in (0)..T, deriv G t * (c * L * t) := by
    have h := integral_deriv_mul_id hG (hGT T le_rfl)
    have h' : ∫ t in (0)..T, deriv G t * (c * L * t) =
        c * L * ∫ t in (0)..T, deriv G t * t := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      ext t
      ring
    rw [h', h]
    ring
  rw [h1, hmain, show ∀ x y : ℝ, -x - -y = -(x - y) from fun x y => by ring, abs_neg,
    ← intervalIntegral.integral_sub hFint hlin, ← intervalIntegral.integral_const_mul,
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hT
    (Filter.Eventually.of_forall fun t ht => ?_) ((hc.abs.intervalIntegrable _ _).const_mul _)
  rw [mem_Ioc] at ht
  rw [h2 t ht.2, Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm E]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hx1 : 1 ≤ Real.exp (L * t) := Real.one_le_exp (by nlinarith)
  have hxX : Real.exp (L * t) ≤ Real.exp (T * L) := Real.exp_le_exp.2 (by nlinarith)
  have := hA _ hx1 hxX
  rwa [Real.log_exp, ← mul_assoc] at this


private theorem mem_box_iff {ι : Type*} {T : ℝ} (x : ι → ℝ) :
    x ∈ Icc (0 : ι → ℝ) (fun _ => T) ↔ ∀ i, 0 ≤ x i ∧ x i ≤ T := by
  simp [Pi.le_def, forall_and]

private theorem snoc_mem_box {k : ℕ} {T t : ℝ} {y : Fin k → ℝ}
    (hy : y ∈ Icc (0 : Fin k → ℝ) (fun _ => T)) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (Fin.snoc y t : Fin (k + 1) → ℝ) ∈ Icc (0 : Fin (k + 1) → ℝ) (fun _ => T) := by
  rw [mem_box_iff] at hy ⊢
  intro i
  induction i using Fin.lastCases with
  | last => simpa using ⟨ht0, htT⟩
  | cast j => simpa using hy j

private theorem sum_piFinset_snoc {k : ℕ} (s : Finset ℕ) (f : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => s), f u =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin k => s), ∑ v ∈ s, f (Fin.snoc u v) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun u => (Fin.init u, u (Fin.last k))) (fun p => Fin.snoc p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hu ⊢
    exact ⟨fun i => hu _, hu _⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    induction i using Fin.lastCases with
    | last => simpa using hp.2
    | cast j => simpa using hp.1 j
  · intro u _
    simp
  · intro p _
    simp
  · intro u _
    simp

private theorem box_integral_eq_integral_snoc {k : ℕ} {T : ℝ} {G : (Fin (k + 1) → ℝ) → ℝ}
    (hT : 0 ≤ T) (hG : Continuous G) :
    (∫ x in Icc (0 : Fin (k + 1) → ℝ) (fun _ => T), G x) =
        ∫ t in (0)..T, ∫ y in Icc (0 : Fin k → ℝ) (fun _ => T), G (Fin.snoc y t) ∧
      IntervalIntegrable (fun t => ∫ y in Icc (0 : Fin k → ℝ) (fun _ => T), G (Fin.snoc y t))
        volume 0 T := by
  set μ : Measure ℝ := volume.restrict (Icc 0 T) with hμ
  have hbox : ∀ n : ℕ, volume.restrict (Icc (0 : Fin n → ℝ) (fun _ => T)) =
      Measure.pi fun _ : Fin n => μ := by
    intro n
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)).symm
  have hint : Integrable G (Measure.pi fun _ : Fin (k + 1) => μ) := by
    rw [← hbox]
    exact hG.continuousOn.integrableOn_compact isCompact_Icc
  have hint' : Integrable (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm)
      (μ.prod (Measure.pi fun _ : Fin k => μ)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  have hsymm : ∀ p : ℝ × (Fin k → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm p = Fin.snoc p.2 p.1 := by
    intro p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hcomp : (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm) =
      fun p => G (Fin.snoc p.2 p.1) := by
    funext p
    simp
  rw [hcomp] at hint'
  refine ⟨?_, ?_⟩
  · rw [hbox, ← mp.integral_comp' G]
    simp_rw [hsymm]
    rw [integral_prod _ hint']
    simp_rw [← hbox k]
    rw [hμ, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  · have h := hint'.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    simp_rw [hbox k]
    exact (h.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))


private theorem contDiff_snoc_left {k : ℕ} (t : ℝ) :
    ContDiff ℝ 1 (fun y : Fin k → ℝ => (Fin.snoc y t : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using contDiff_const
  | cast j => simpa using (by fun_prop : ContDiff ℝ 1 fun f : Fin k → ℝ => f j)

private theorem contDiff_snoc_right {k : ℕ} (y : Fin k → ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => (Fin.snoc y t : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact contDiff_id
  | cast j => simpa using contDiff_const

/-- The constant in the `k`-dimensional error bound, defined by `C 0 = 0` and
`C (k + 1) = T * (max T 1 ^ k + C k)`. -/
private def boxConst : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, T => T * (max T 1 ^ k + boxConst k T)

private theorem boxConst_nonneg {T : ℝ} (hT : 0 ≤ T) : ∀ k, 0 ≤ boxConst k T
  | 0 => le_rfl
  | k + 1 => mul_nonneg hT (add_nonneg (pow_nonneg (le_max_of_le_right zero_le_one) _)
      (boxConst_nonneg hT k))

private theorem abs_sum_sub_integral_le_aux {T : ℝ} (hT : 0 ≤ T) {a : ℕ → ℝ} {c L E B : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hc : 0 ≤ c) (hL : 0 < L)
    (hA : ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L) →
      |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a u) - c * Real.log x| ≤ E) :
    ∀ (k : ℕ) (G : (Fin k → ℝ) → ℝ), ContDiff ℝ 1 G → (∀ x, (∃ i, T ≤ x i) → G x = 0) →
      (∀ x ∈ Icc (0 : Fin k → ℝ) (fun _ => T), ∀ i,
        |deriv (fun s => G (Function.update x i s)) (x i)| ≤ B) →
      |∑ u ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 ⌊Real.exp (T * L)⌋₊),
          (∏ i, a (u i)) * G (fun i => Real.log (u i) / L)
        - (c * L) ^ k * ∫ x in Icc (0 : Fin k → ℝ) (fun _ => T), G x|
        ≤ boxConst k T * B * E * (c * L + E) ^ (k - 1) := by
  set N := ⌊Real.exp (T * L)⌋₊ with hN
  have hX1 : 1 ≤ Real.exp (T * L) := Real.one_le_exp (mul_nonneg hT hL.le)
  have hE : 0 ≤ E := by
    have h := hA 1 le_rfl hX1
    exact (abs_nonneg _).trans h
  have hcL : 0 ≤ c * L := mul_nonneg hc hL.le
  -- the total mass `A(X)`
  have hAX : ∑ v ∈ Finset.Icc 1 N, a v ≤ c * L * T + E := by
    have h := (abs_le.1 (hA _ hX1 le_rfl)).2
    rw [Real.log_exp] at h
    linarith
  have hAX0 : 0 ≤ ∑ v ∈ Finset.Icc 1 N, a v := Finset.sum_nonneg fun v _ => ha v
  have hlogbox : ∀ {n : ℕ} (u : Fin n → ℕ), u ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 N) →
      (fun i => Real.log (u i) / L) ∈ Icc (0 : Fin n → ℝ) (fun _ => T) := by
    intro n u hu
    rw [mem_box_iff]
    intro i
    have hu' := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hu i)
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast hu'.1
    have huN : (u i : ℝ) ≤ Real.exp (T * L) := (Nat.le_floor_iff (Real.exp_pos _).le).1 hu'.2
    refine ⟨div_nonneg (Real.log_nonneg hu1) hL.le, ?_⟩
    rw [div_le_iff₀ hL]
    calc Real.log (u i) ≤ Real.log (Real.exp (T * L)) := Real.log_le_log (by linarith) huN
      _ = T * L := Real.log_exp _
  intro k
  induction k with
  | zero =>
    intro G _ _ _
    have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 N) = {fun i => i.elim0} := by
      rw [Fintype.piFinset_of_isEmpty]
      rfl
    have hIcc : Icc (0 : Fin 0 → ℝ) (fun _ => T) = univ :=
      Set.eq_univ_of_forall fun x => (mem_box_iff x).2 fun i => i.elim0
    rw [hpi, Finset.sum_singleton, hIcc, Measure.restrict_univ, volume_pi,
      Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)), integral_dirac]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero]
    have : (fun i : Fin 0 => Real.log ((fun i : Fin 0 => i.elim0 : Fin 0 → ℕ) i) / L) =
        fun i => i.elim0 := funext fun i => i.elim0
    have h' : (fun a : Fin 0 => (isEmptyElim a : ℝ)) = fun i => i.elim0 := Subsingleton.elim _ _
    rw [this, h', sub_self, abs_zero]
    simp [boxConst]
  | succ k ih =>
    intro G hG hGT hGB
    have hGc : Continuous G := hG.continuous
    have hB : 0 ≤ B := (abs_nonneg _).trans (hGB 0 ((mem_box_iff _).2 fun _ => ⟨le_rfl, hT⟩) 0)
    -- the slices
    set g : (Fin k → ℝ) → ℝ → ℝ := fun y t => G (Fin.snoc y t) with hg
    -- one-dimensional estimate for each slice
    have hslice : ∀ y ∈ Icc (0 : Fin k → ℝ) (fun _ => T),
        |∑ v ∈ Finset.Icc 1 N, a v * g y (Real.log v / L) - c * L * ∫ t in (0)..T, g y t|
          ≤ E * T * B := by
      intro y hy
      have h1 := abs_sum_mul_log_div_sub_integral_le hL hT hA (G := g y)
        (hG.comp (contDiff_snoc_right y))
        (fun t ht => hGT _ ⟨Fin.last k, by simpa using ht⟩)
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hE
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := T) (f := fun t => |deriv (g y) t|) (C := B) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hT
          fun _ _ => abs_nonneg _), sub_zero, abs_of_nonneg hT] at h2
        linarith
      · intro t ht
        rw [uIoc_of_le hT, mem_Ioc] at ht
        rw [Real.norm_eq_abs, abs_abs]
        have hmem := snoc_mem_box hy ht.1.le ht.2
        have h3 := hGB _ hmem (Fin.last k)
        have h4 : g y = fun s => G (Function.update (Fin.snoc y t : Fin (k + 1) → ℝ)
            (Fin.last k) s) := by
          funext s
          simp [hg, Fin.update_snoc_last]
        rw [h4]
        simpa using h3
    -- rewrite the `(k + 1)`-dimensional sum by peeling off the last coordinate
    set P := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N) with hP
    have hS : ∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 N),
        (∏ i, a (u i)) * G (fun i => Real.log (u i) / L) =
        ∑ u ∈ P, (∏ i, a (u i)) *
          ∑ v ∈ Finset.Icc 1 N, a v * g (fun i => Real.log (u i) / L) (Real.log v / L) := by
      rw [sum_piFinset_snoc]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have h : (fun i : Fin (k + 1) => Real.log ((Fin.snoc u v : Fin (k + 1) → ℕ) i : ℝ) / L) =
          Fin.snoc (fun i => Real.log (u i) / L) (Real.log v / L) := by
        funext i
        induction i using Fin.lastCases <;> simp
      rw [h, hg]
      ring
    set Φ : ℝ → ℝ := fun t => ∑ u ∈ P, (∏ i, a (u i)) * g (fun i => Real.log (u i) / L) t
      with hΦdef
    have hgc : ∀ y, Continuous (g y) := fun y => hGc.comp (contDiff_snoc_right y).continuous
    have hΦc : Continuous Φ :=
      continuous_finsetSum _ fun u _ => continuous_const.mul (hgc _)
    have hΦ : ∑ u ∈ P, (∏ i, a (u i)) * ∫ t in (0)..T, g (fun i => Real.log (u i) / L) t =
        ∫ t in (0)..T, Φ t := by
      simp only [hΦdef]
      rw [intervalIntegral.integral_finsetSum
        (f := fun (u : Fin k → ℕ) t => (∏ i, a (u i)) * g (fun i => Real.log (u i) / L) t)
        (s := P) fun u _ =>
        ((continuous_const.mul (hgc _)).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [intervalIntegral.integral_const_mul]
    obtain ⟨hF, hJ⟩ := box_integral_eq_integral_snoc (k := k) hT hGc
    set J : ℝ → ℝ := fun t => ∫ y in Icc (0 : Fin k → ℝ) (fun _ => T), G (Fin.snoc y t) with hJdef
    -- the inductive hypothesis, applied to each slice in the last variable
    have hIH : ∀ t ∈ Set.uIoc 0 T,
        ‖Φ t - (c * L) ^ k * J t‖ ≤ boxConst k T * B * E * (c * L + E) ^ (k - 1) := by
      intro t ht
      rw [uIoc_of_le hT, mem_Ioc] at ht
      rw [Real.norm_eq_abs]
      refine ih (fun x => G (Fin.snoc x t)) (hG.comp (contDiff_snoc_left t)) ?_ ?_
      · rintro x ⟨i, hi⟩
        exact hGT _ ⟨i.castSucc, by simpa using hi⟩
      · intro x hx i
        have h := hGB (Fin.snoc x t) (snoc_mem_box hx ht.1.le ht.2) i.castSucc
        simpa [Fin.snoc_update] using h
    have hD : |(∫ t in (0)..T, Φ t) - (c * L) ^ k * ∫ t in (0)..T, J t|
        ≤ boxConst k T * B * E * (c * L + E) ^ (k - 1) * T := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hΦc.intervalIntegrable _ _) (hJ.const_mul _), ← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hIH
      rwa [sub_zero, abs_of_nonneg hT] at h
    -- the error from the last variable
    set R1 := ∑ u ∈ P, (∏ i, a (u i)) *
      ((∑ v ∈ Finset.Icc 1 N, a v * g (fun i => Real.log (u i) / L) (Real.log v / L))
        - c * L * ∫ t in (0)..T, g (fun i => Real.log (u i) / L) t) with hR1
    have hmass : ∑ u ∈ P, ∏ i, a (u i) = (∑ v ∈ Finset.Icc 1 N, a v) ^ k := by
      rw [hP, ← Finset.prod_univ_sum (fun _ : Fin k => Finset.Icc 1 N) (fun _ v => a v),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR1b : |R1| ≤ (∑ v ∈ Finset.Icc 1 N, a v) ^ k * (E * T * B) := by
      rw [← hmass, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => ha _)]
      exact mul_le_mul_of_nonneg_left (hslice _ (hlogbox u hu))
        (Finset.prod_nonneg fun i _ => ha _)
    have hsplit : ∑ u ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 N),
        (∏ i, a (u i)) * G (fun i => Real.log (u i) / L)
          - (c * L) ^ (k + 1) * ∫ x in Icc (0 : Fin (k + 1) → ℝ) (fun _ => T), G x =
        R1 + c * L * ((∫ t in (0)..T, Φ t) - (c * L) ^ k * ∫ t in (0)..T, J t) := by
      have h : ∑ u ∈ P, (∏ i, a (u i)) *
            ∑ v ∈ Finset.Icc 1 N, a v * g (fun i => Real.log (u i) / L) (Real.log v / L) =
          R1 + c * L * ∑ u ∈ P, (∏ i, a (u i)) *
            ∫ t in (0)..T, g (fun i => Real.log (u i) / L) t := by
        rw [hR1, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hS, hF, h, hΦ, pow_succ']
      ring
    rw [hsplit]
    have hCk := boxConst_nonneg hT k
    have hmax : 0 ≤ max T 1 := le_max_of_le_right zero_le_one
    have hpow : (∑ v ∈ Finset.Icc 1 N, a v) ^ k ≤ max T 1 ^ k * (c * L + E) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hAX0 (hAX.trans ?_) _
      nlinarith [le_max_left T 1, le_max_right T 1]
    have hkey : c * L * (boxConst k T * (c * L + E) ^ (k - 1)) ≤
        boxConst k T * (c * L + E) ^ k := by
      rcases k with _ | m
      · simp [boxConst]
      · rw [Nat.add_sub_cancel, pow_succ]
        have h := mul_nonneg (mul_nonneg hCk (pow_nonneg (add_nonneg hcL hE) m)) hE
        nlinarith [h]
    have hETB : 0 ≤ E * T * B := mul_nonneg (mul_nonneg hE hT) hB
    have h1 := mul_le_mul_of_nonneg_right hpow hETB
    have h2 := mul_le_mul_of_nonneg_right hkey (mul_nonneg (mul_nonneg hB hE) hT)
    have h3 : |c * L * ((∫ t in (0)..T, Φ t) - (c * L) ^ k * ∫ t in (0)..T, J t)| ≤
        c * L * (boxConst k T * B * E * (c * L + E) ^ (k - 1) * T) := by
      rw [abs_mul, abs_of_nonneg hcL]
      exact mul_le_mul_of_nonneg_left hD hcL
    rw [Nat.add_sub_cancel]
    simp only [boxConst]
    calc |R1 + c * L * ((∫ t in (0)..T, Φ t) - (c * L) ^ k * ∫ t in (0)..T, J t)|
        ≤ |R1| + |c * L * ((∫ t in (0)..T, Φ t) - (c * L) ^ k * ∫ t in (0)..T, J t)| :=
          abs_add_le _ _
      _ ≤ T * (max T 1 ^ k + boxConst k T) * B * E * (c * L + E) ^ k := by
          nlinarith


private theorem exists_slice_deriv_bound {k : ℕ} {T : ℝ} {G : (Fin k → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ Icc (0 : Fin k → ℝ) (fun _ => T), ∀ i,
      |deriv (fun s => G (Function.update x i s)) (x i)| ≤ B := by
  have hK := isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun _ => T)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx i => ?_⟩
  have hd : HasDerivAt (fun s => G (Function.update x i s))
      (fderiv ℝ G x (Pi.single i 1)) (x i) := by
    have h1 : HasFDerivAt G (fderiv ℝ G x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact (hG.differentiable one_ne_zero x).hasFDerivAt
    have h2 := hasDerivAt_update x i (x i)
    exact h1.comp_hasDerivAt (x i) h2
  rw [hd.deriv, ← Real.norm_eq_abs]
  have hs : ‖(Pi.single i (1 : ℝ) : Fin k → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  calc ‖fderiv ℝ G x (Pi.single i 1)‖ ≤ ‖fderiv ℝ G x‖ * ‖(Pi.single i (1 : ℝ) : Fin k → ℝ)‖ :=
        (fderiv ℝ G x).le_opNorm _
    _ ≤ max C 0 * 1 := mul_le_mul (hC x hx |>.trans (le_max_left _ _)) hs (norm_nonneg _)
        (le_max_right _ _)
    _ = max C 0 := mul_one _

/-- **Partial summation in `k` variables.** Let `T ≥ 0` and let `G : ℝᵏ → ℝ` be `C¹` with
`G x = 0` whenever some coordinate `x i ≥ T`. There is a constant `K ≥ 0`, depending only on
`G`, `T` and `k`, such that for every nonnegative `a : ℕ → ℝ`, every `c ≥ 0`, `L > 0` and every
`E` with `|∑_{u = 1}^{⌊x⌋} a u - c log x| ≤ E` for `1 ≤ x ≤ e^{T L}`,
$$\Bigl|\sum_{u \in [1, e^{TL}]^k} \Bigl(\prod_i a_{u_i}\Bigr)
  G\Bigl(\frac{\log u_1}{L}, \dots, \frac{\log u_k}{L}\Bigr)
  - (cL)^k \int_{[0,T]^k} G\Bigr| \le K E (cL + E)^{k-1}.$$

Source: derived here; it plays the role of the applications of
[J. Maynard, *Small gaps between primes* (Lemma 6.1)][maynard2015smallgaps] in Section 6 of that
paper. -/
private theorem exists_abs_sum_prod_mul_sub_integral_le (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (hGT : ∀ x, (∃ i, T ≤ x i) → G x = 0) :
    ∃ K, 0 ≤ K ∧ ∀ (a : ℕ → ℝ) (c L E : ℝ), (∀ n, 0 ≤ a n) → 0 ≤ c → 0 < L →
      (∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L) →
        |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a u) - c * Real.log x| ≤ E) →
      |∑ u ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 ⌊Real.exp (T * L)⌋₊),
          (∏ i, a (u i)) * G (fun i => Real.log (u i) / L)
        - (c * L) ^ k * ∫ x in Icc (0 : Fin k → ℝ) (fun _ => T), G x|
        ≤ K * E * (c * L + E) ^ (k - 1) := by
  obtain ⟨B, hB0, hB⟩ := exists_slice_deriv_bound (T := T) hG
  exact ⟨boxConst k T * B, mul_nonneg (boxConst_nonneg hT k) hB0,
    fun a c L E ha hc hL hA => abs_sum_sub_integral_le_aux hT ha hc hL hA k G hG hGT hB⟩

/-- The bound of `exists_abs_sum_prod_mul_sub_integral_le` in the weaker form
`K E (c L + E + 1)^{k-1}`, for `E ≥ 0`.

Source: derived here; it plays the role of the applications of
[J. Maynard, *Small gaps between primes* (Lemma 6.1)][maynard2015smallgaps] in Section 6 of that
paper. -/
private theorem exists_abs_sum_prod_mul_sub_integral_le_add_one (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (hGT : ∀ x, (∃ i, T ≤ x i) → G x = 0) :
    ∃ K, ∀ (a : ℕ → ℝ) (c L E : ℝ), (∀ n, 0 ≤ a n) → 0 ≤ c → 0 < L → 0 ≤ E →
      (∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L) →
        |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a u) - c * Real.log x| ≤ E) →
      |∑ u ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 ⌊Real.exp (T * L)⌋₊),
          (∏ i, a (u i)) * G (fun i => Real.log (u i) / L)
        - (c * L) ^ k * ∫ x in Icc (0 : Fin k → ℝ) (fun _ => T), G x|
        ≤ K * E * (c * L + E + 1) ^ (k - 1) := by
  obtain ⟨K, hK, h⟩ := exists_abs_sum_prod_mul_sub_integral_le k hT hG hGT
  refine ⟨K, fun a c L E ha hc hL hE hA => (h a c L E ha hc hL hA).trans ?_⟩
  have hcL : 0 ≤ c * L := mul_nonneg hc hL.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hcL hE) (by linarith) _)
    (mul_nonneg hK hE)

/-- **Limit form of partial summation in `k` variables.** Let `T ≥ 0` and let `G : ℝᵏ → ℝ` be
`C¹` with `G x = 0` whenever some coordinate `x i ≥ T`. For every `N` let `a N : ℕ → ℝ` be
nonnegative, `c N > 0` and `L N > 0`, and suppose the uniform partial-sum estimate
`|∑_{u = 1}^{⌊x⌋} a N u - c N log x| ≤ E N` for all `1 ≤ x ≤ e^{T L N}`. If
`E N / (c N L N) → 0`, then, with `u` running over `{1, …, ⌊e^{T L_N}⌋}^k`,
$$\frac{1}{(c_N L_N)^k} \sum_{u} \Bigl(\prod_i a_N(u_i)\Bigr)
  G\Bigl(\frac{\log u_1}{L_N}, \dots, \frac{\log u_k}{L_N}\Bigr)
  \longrightarrow \int_{[0,T]^k} G.$$

Source: derived here; it plays the role of the applications of
[J. Maynard, *Small gaps between primes* (Lemma 6.1)][maynard2015smallgaps] in Section 6 of that
paper. -/
theorem tendsto_sum_prod_mul_div_pow (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (hGT : ∀ x, (∃ i, T ≤ x i) → G x = 0)
    {a : ℕ → ℕ → ℝ} {c L E : ℕ → ℝ} (ha : ∀ N n, 0 ≤ a N n) (hc : ∀ N, 0 < c N)
    (hL : ∀ N, 0 < L N)
    (hA : ∀ N, ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L N) →
      |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a N u) - c N * Real.log x| ≤ E N)
    (hE : Tendsto (fun N => E N / (c N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ u ∈ Fintype.piFinset
        (fun _ : Fin k => Finset.Icc 1 ⌊Real.exp (T * L N)⌋₊),
          (∏ i, a N (u i)) * G (fun i => Real.log (u i) / L N)) / (c N * L N) ^ k)
      atTop (𝓝 (∫ x in Icc (0 : Fin k → ℝ) (fun _ => T), G x)) := by
  obtain ⟨B, hB0, hB⟩ := exists_slice_deriv_bound (T := T) hG
  set I := ∫ x in Icc (0 : Fin k → ℝ) (fun _ => T), G x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine tendsto_const_nhds.congr fun N => ?_
    have h := abs_sum_sub_integral_le_aux hT (ha N) (hc N).le (hL N) (hA N) 0 G hG hGT hB
    simp only [boxConst, zero_mul, pow_zero, one_mul, div_one] at h ⊢
    rw [Real.norm_eq_abs]
    exact (le_antisymm h (abs_nonneg _)).symm
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    set K := boxConst (m + 1) T * B
    have hlim : Tendsto (fun N => K * (E N / (c N * L N)) * (1 + E N / (c N * L N)) ^ m)
        atTop (𝓝 (K * 0 * (1 + 0) ^ m)) :=
      ((tendsto_const_nhds.mul hE).mul ((tendsto_const_nhds.add hE).pow _))
    rw [mul_zero, zero_mul] at hlim
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
    have hcL : 0 < c N * L N := mul_pos (hc N) (hL N)
    have hc0 := (hc N).ne'
    have hL0 := (hL N).ne'
    have h := abs_sum_sub_integral_le_aux hT (ha N) (hc N).le (hL N) (hA N) (m + 1) G hG hGT hB
    set S := ∑ u ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Icc 1 ⌊Real.exp (T * L N)⌋₊),
      (∏ i, a N (u i)) * G (fun i => Real.log (u i) / L N)
    have hdiv : S / (c N * L N) ^ (m + 1) - I =
        (S - (c N * L N) ^ (m + 1) * I) / (c N * L N) ^ (m + 1) := by
      field_simp
    rw [Real.norm_eq_abs, hdiv, abs_div,
      abs_of_pos (pow_pos hcL _), div_le_iff₀ (pow_pos hcL _)]
    refine h.trans (le_of_eq ?_)
    rw [Nat.add_sub_cancel, show 1 + E N / (c N * L N) = (c N * L N + E N) / (c N * L N) by
      field_simp, div_pow]
    simp only [K]
    field_simp
    ring


private theorem sum_piFinset_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (s : Finset ℕ) (f : (ι → ℕ) → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : ι => s), f u =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin n => s), f (fun i => w (e i)) := by
  refine Finset.sum_nbij' (fun u j => u (e.symm j)) (fun w i => w (e i)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Fintype.mem_piFinset] at hu ⊢
    exact fun j => hu _
  · intro w hw
    simp only [Fintype.mem_piFinset] at hw ⊢
    exact fun i => hw _
  · intro u _
    simp
  · intro w _
    simp
  · intro u _
    simp

private theorem box_integral_comp_equiv {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (T : ℝ) (G : (ι → ℝ) → ℝ) :
    ∫ x in Icc (0 : ι → ℝ) (fun _ => T), G x =
      ∫ y in Icc (0 : Fin n → ℝ) (fun _ => T), G (fun i => y (e i)) := by
  have mp := volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  have happ : ∀ y : Fin n → ℝ,
      MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ) y = fun i => y (e i) := by
    intro y
    funext i
    simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  have hpre : MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ) ⁻¹'
      Icc (0 : ι → ℝ) (fun _ => T) = Icc (0 : Fin n → ℝ) (fun _ => T) := by
    ext y
    rw [Set.mem_preimage, happ, mem_box_iff, mem_box_iff]
    constructor
    · intro h j
      simpa using h (e.symm j)
    · intro h i
      exact h (e i)
  rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) G, hpre]
  simp_rw [happ]

private theorem contDiff_comp_equiv {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => G (fun i => y (e i))) :=
  hG.comp (contDiff_pi.2 fun i => (by fun_prop : ContDiff ℝ 1 fun y : Fin n → ℝ => y (e i)))

private theorem vanish_comp_equiv {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {T : ℝ}
    {G : (ι → ℝ) → ℝ} (hGT : ∀ x, (∃ i, T ≤ x i) → G x = 0) :
    ∀ y : Fin n → ℝ, (∃ j, T ≤ y j) → G (fun i => y (e i)) = 0 := by
  rintro y ⟨j, hj⟩
  exact hGT _ ⟨e.symm j, by simpa using hj⟩

/-- `exists_abs_sum_prod_mul_sub_integral_le` for coordinates indexed by a finite type `ι`. Let
`T ≥ 0` and let `G : ℝ^ι → ℝ` be `C¹` with `G x = 0` whenever some coordinate `x i ≥ T`. There
is `K ≥ 0`, depending only on `G` and `T`, such that for every nonnegative `a : ℕ → ℝ`, `c ≥ 0`,
`L > 0` and every `E` with `|∑_{u = 1}^{⌊x⌋} a u - c log x| ≤ E` for `1 ≤ x ≤ e^{T L}`, the sum
of `∏ᵢ a (u i) G(log u / L)` over `u ∈ {1, …, ⌊e^{TL}⌋}^ι` differs from
`(c L)^{card ι} ∫_{[0,T]^ι} G` by at most `K E (c L + E)^{card ι - 1}`.

Source: derived here; it plays the role of the applications of
[J. Maynard, *Small gaps between primes* (Lemma 6.1)][maynard2015smallgaps] in Section 6 of that
paper. -/
private theorem exists_abs_sum_prod_mul_sub_integral_le_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ℝ} (hT : 0 ≤ T) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hGT : ∀ x, (∃ i, T ≤ x i) → G x = 0) :
    ∃ K, 0 ≤ K ∧ ∀ (a : ℕ → ℝ) (c L E : ℝ), (∀ n, 0 ≤ a n) → 0 ≤ c → 0 < L →
      (∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L) →
        |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a u) - c * Real.log x| ≤ E) →
      |∑ u ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Real.exp (T * L)⌋₊),
          (∏ i, a (u i)) * G (fun i => Real.log (u i) / L)
        - (c * L) ^ Fintype.card ι * ∫ x in Icc (0 : ι → ℝ) (fun _ => T), G x|
        ≤ K * E * (c * L + E) ^ (Fintype.card ι - 1) := by
  set e := Fintype.equivFin ι
  obtain ⟨K, hK, h⟩ := exists_abs_sum_prod_mul_sub_integral_le (Fintype.card ι) hT
    (contDiff_comp_equiv e hG) (vanish_comp_equiv e hGT)
  refine ⟨K, hK, fun a c L E ha hc hL hA => ?_⟩
  rw [sum_piFinset_comp_equiv e, box_integral_comp_equiv e]
  have hprod : ∀ w : Fin (Fintype.card ι) → ℕ, ∏ i, a (w (e i)) = ∏ j, a (w j) :=
    fun w => e.prod_comp (fun j => a (w j))
  simp_rw [hprod]
  exact h a c L E ha hc hL hA

/-- **Limit form of partial summation over a finite index type.** Let `ι` be a finite type,
`T ≥ 0`, and let `G : ℝ^ι → ℝ` be `C¹` with `G x = 0` whenever some coordinate `x i ≥ T`. For
every `N` let `a N : ℕ → ℝ` be nonnegative, `c N > 0` and `L N > 0`, and suppose the uniform
partial-sum estimate `|∑_{u = 1}^{⌊x⌋} a N u - c N log x| ≤ E N` for all `1 ≤ x ≤ e^{T L N}`.
If `E N / (c N L N) → 0`, then, with `u` running over `{1, …, ⌊e^{T L_N}⌋}^ι`,
$$\frac{1}{(c_N L_N)^{|\iota|}} \sum_{u} \Bigl(\prod_{i \in \iota} a_N(u_i)\Bigr)
  G\Bigl(\Bigl(\frac{\log u_i}{L_N}\Bigr)_{i \in \iota}\Bigr)
  \longrightarrow \int_{[0,T]^\iota} G.$$
This is `tendsto_sum_prod_mul_div_pow` with the coordinates indexed by `ι`.

Source: derived here; it plays the role of the applications of
[J. Maynard, *Small gaps between primes* (Lemma 6.1)][maynard2015smallgaps] in Section 6 of that
paper. -/
theorem tendsto_sum_prod_mul_div_pow_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 ≤ T) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hGT : ∀ x, (∃ i, T ≤ x i) → G x = 0)
    {a : ℕ → ℕ → ℝ} {c L E : ℕ → ℝ} (ha : ∀ N n, 0 ≤ a N n) (hc : ∀ N, 0 < c N)
    (hL : ∀ N, 0 < L N)
    (hA : ∀ N, ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (T * L N) →
      |(∑ u ∈ Finset.Icc 1 ⌊x⌋₊, a N u) - c N * Real.log x| ≤ E N)
    (hE : Tendsto (fun N => E N / (c N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ u ∈ Fintype.piFinset
        (fun _ : ι => Finset.Icc 1 ⌊Real.exp (T * L N)⌋₊),
          (∏ i, a N (u i)) * G (fun i => Real.log (u i) / L N)) / (c N * L N) ^ Fintype.card ι)
      atTop (𝓝 (∫ x in Icc (0 : ι → ℝ) (fun _ => T), G x)) := by
  set e := Fintype.equivFin ι
  have h := tendsto_sum_prod_mul_div_pow (Fintype.card ι) hT (contDiff_comp_equiv e hG)
    (vanish_comp_equiv e hGT) ha hc hL hA hE
  rw [box_integral_comp_equiv e]
  refine h.congr fun N => ?_
  rw [sum_piFinset_comp_equiv e]
  have hprod : ∀ w : Fin (Fintype.card ι) → ℕ, ∏ i, a N (w (e i)) = ∏ j, a N (w j) :=
    fun w => e.prod_comp (fun j => a N (w j))
  simp_rw [hprod]

end MathlibExt.NumberTheory.MaynardSieve
