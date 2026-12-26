/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.BirkhoffSum.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Kesten's length criterion for intervals of bounded remainder

For irrational `α` and `0 ≤ u < v ≤ 1`, the proposition `boundedRemainderIntervalLength` says that
uniformly bounded discrepancy for `[u, v)` forces `v - u ∈ ℤα + ℤ`.
The theorem `boundedRemainderIntervalLength_holds` proves it by rewriting counts as Birkhoff sums,
extending their bound to almost every point using density and continuity away from endpoints,
constructing a measurable transfer function by a limsup, and identifying its eigenvalue using
Fourier coefficients on the circle.
This is not Erdős Problem 998: erdosproblems.com/998 records the problem with a
different conclusion, `u = {αk}` and `v = {αℓ}` for some integers `k` and `ℓ`, which this module
does not state.

Source: H. Kesten, On a conjecture of Erdős and Szüsz related to uniform distribution mod 1, Acta
Arith. 12 (1966/67), 193-212, confirming the Erdős-Szüsz conjecture (P. Erdős, Problems and results
on Diophantine approximations, Compositio Math. 16 (1964)), as stated in S. Grepstad and N. Lev,
arXiv:1404.0165, Section 1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.KestenBoundedRemainderIntervalWanted

open MeasureTheory AddCircle Filter Set
open scoped Topology

/-- Kesten's theorem, the Erdős–Szüsz conjecture in the form Kesten proved (not Erdős Problem 998,
whose endpoint conclusion is not stated here): if `α` is irrational, `0 ≤ u < v ≤ 1` and
`#{1 ≤ m ≤ n : {α m} ∈ [u, v)} = n (v - u) + O(1)`, then `v - u ≡ k α (mod 1)` for some integer
`k`. -/
def boundedRemainderIntervalLength : Prop :=
  ∀ α u v : ℝ, Irrational α → 0 ≤ u → u < v → v ≤ 1 →
    (∃ C : ℝ, ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) - n * (v - u)| ≤ C) →
      ∃ k j : ℤ, v - u = k * α + j

private noncomputable def observable (u v : ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  (Set.Ico u v).indicator (fun _ ↦ 1) (equivIco (1 : ℝ) 0 x) - (v - u)

private theorem observable_measurable (u v : ℝ) : Measurable (observable u v) :=
  ((measurable_const.indicator measurableSet_Ico).comp
    (measurable_subtype_coe.comp (measurableEquivIco (1 : ℝ) 0).measurable)).sub
      measurable_const

private theorem observable_continuousAt (u v : ℝ) (huv : u < v)
    (x : AddCircle (1 : ℝ)) (hx0 : x ≠ 0)
    (hxu : x ≠ (u : AddCircle (1 : ℝ)))
    (hxv : x ≠ (v : AddCircle (1 : ℝ))) : ContinuousAt (observable u v) x := by
  have hr : (equivIco (1 : ℝ) 0 x : ℝ) ∉ frontier (Ico u v) := by
    rw [frontier_Ico huv]
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h
      apply hxu
      rw [← coe_equivIco (y := x), h]
    · intro h
      apply hxv
      rw [← coe_equivIco (y := x), h]
  have hrep : ContinuousAt
      (fun y : AddCircle (1 : ℝ) ↦ (equivIco (1 : ℝ) 0 y : ℝ)) x :=
    continuous_subtype_val.continuousAt.comp (continuousAt_equivIco (1 : ℝ) 0 hx0)
  have hi : ContinuousAt ((Ico u v).indicator (fun _ ↦ (1 : ℝ)))
      (equivIco (1 : ℝ) 0 x : ℝ) := continuousOn_const.continuousAt_indicator hr
  exact (hi.comp (f := fun y : AddCircle (1 : ℝ) ↦ (equivIco (1 : ℝ) 0 y : ℝ))
    hrep).sub continuousAt_const

private theorem observable_ae_continuous (u v : ℝ) (huv : u < v) :
    ∀ᵐ x ∂haarAddCircle, ContinuousAt (observable u v) x := by
  filter_upwards [haarAddCircle.ae_ne (0 : AddCircle (1 : ℝ)),
    haarAddCircle.ae_ne (u : AddCircle (1 : ℝ)),
    haarAddCircle.ae_ne (v : AddCircle (1 : ℝ))] with x hx0 hxu hxv
  exact observable_continuousAt u v huv x hx0 hxu hxv

private theorem observable_coe (u v t : ℝ) :
    observable u v (t : AddCircle (1 : ℝ)) =
      (Ico u v).indicator (fun _ ↦ 1) (Int.fract t) - (v - u) := by
  simp only [observable, coe_equivIco_mk_apply, div_one, mul_one]

private theorem count_eq_sum (α u v : ℝ) (n : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Ico u v}.ncard : ℝ) =
      ∑ i ∈ Finset.range n,
        (Ico u v).indicator (fun _ ↦ (1 : ℝ)) (Int.fract (α * (i + 1))) := by
  classical
  have hs : {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Ico u v} =
      ↑((Finset.Ico 1 (n + 1)).filter fun m : ℕ ↦ Int.fract (α * m) ∈ Ico u v) := by
    ext m
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, mem_ofPred_eq]
    simp only [Nat.lt_add_one_iff, and_assoc]
  rw [hs, Set.ncard_coe_finset, ← Finset.sum_boole,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Set.indicator_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]

private theorem orbit_sum_eq_count (α u v : ℝ) (n : ℕ) :
    birkhoffSum (· + (α : AddCircle (1 : ℝ))) (observable u v) n
      (α : AddCircle (1 : ℝ)) =
      ({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Ico u v}.ncard : ℝ) -
        n * (v - u) := by
  classical
  have hpoint (i : ℕ) : (α : AddCircle (1 : ℝ)) + i • (α : AddCircle (1 : ℝ)) =
      ((α * (i + 1) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, ← coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  calc
    _ = ∑ i ∈ Finset.range n,
        ((Ico u v).indicator (fun _ ↦ (1 : ℝ)) (Int.fract (α * (i + 1))) - (v - u)) := by
      unfold birkhoffSum
      apply Finset.sum_congr rfl
      intro i _
      simp only [add_right_iterate, hpoint, observable_coe]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← count_eq_sum]
      simp [mul_sub]

private theorem ae_bounded_sums_of_orbit (α C : ℝ) (hα : Irrational α)
    (g : AddCircle (1 : ℝ) → ℝ)
    (hc : ∀ᵐ x ∂haarAddCircle, ContinuousAt g x)
    (hb : ∀ n : ℕ, |birkhoffSum (· + (α : AddCircle (1 : ℝ))) g n
      (α : AddCircle (1 : ℝ))| ≤ C) :
    ∀ᵐ x ∂haarAddCircle, ∀ n : ℕ,
      |birkhoffSum (· + (α : AddCircle (1 : ℝ))) g n x| ≤ 2 * C := by
  let a : AddCircle (1 : ℝ) := α
  let T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := (· + a)
  have ht : Continuous T := continuous_id.add continuous_const
  have hd0 : DenseRange (fun m : ℕ ↦ m • a) :=
    denseRange_zsmul_iff_nsmul.mp (denseRange_zsmul_coe_iff.mpr (by simpa using hα))
  have hd : DenseRange (fun m : ℕ ↦ T^[m] a) := by
    have hh := (Homeomorph.addLeft a).surjective.denseRange.comp hd0
      (Homeomorph.addLeft a).continuous_toFun
    change DenseRange (fun m : ℕ ↦ a + m • a) at hh
    simpa only [T, add_right_iterate] using hh
  have hshift (m n : ℕ) : |birkhoffSum T g n (T^[m] a)| ≤ 2 * C := by
    calc
      _ = |birkhoffSum T g (m + n) a - birkhoffSum T g m a| := by
        rw [birkhoffSum_add_right_apply, add_sub_cancel_left]
      _ ≤ |birkhoffSum T g (m + n) a| + |birkhoffSum T g m a| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (birkhoffSum T g (m + n) a) (birkhoffSum T g m a)
      _ ≤ C + C := add_le_add (hb (m + n)) (hb m)
      _ = 2 * C := by ring
  have hcae : ∀ᵐ x ∂haarAddCircle, ∀ i : ℕ, ContinuousAt g (T^[i] x) :=
    ae_all_iff.mpr fun i ↦
      ((measurePreserving_add_right haarAddCircle a).iterate i).quasiMeasurePreserving.ae hc
  filter_upwards [hcae] with x hx
  intro n
  have hcs : ContinuousAt (birkhoffSum T g n) x := by
    unfold birkhoffSum
    exact tendsto_finsetSum _ fun i _ ↦
      (hx i).comp (f := T^[i]) (ht.iterate i).continuousAt
  by_contra! hn
  have hev : {y | 2 * C < |birkhoffSum T g n y|} ∈ 𝓝 x :=
    hcs.abs.preimage_mem_nhds (Ioi_mem_nhds hn)
  obtain ⟨s, hsub, hs, hxs⟩ := mem_nhds_iff.mp hev
  obtain ⟨m, hm⟩ := hd.exists_mem_open hs ⟨x, hxs⟩
  exact not_lt_of_ge (hshift m n) (hsub hm)

private theorem eigenfunction_of_bounded_sums (α β D : ℝ)
    (g : AddCircle (1 : ℝ) → ℝ) (hg : Measurable g)
    (hbound : ∀ᵐ x ∂haarAddCircle, ∀ n : ℕ,
      |birkhoffSum (· + (α : AddCircle (1 : ℝ))) g n x| ≤ D)
    (hinteger : ∀ x, ∃ z : ℤ, g x + β = z) :
    ∃ f : AddCircle (1 : ℝ) → ℂ, MemLp f 2 haarAddCircle ∧
      (∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1) ∧
      ∀ᵐ x ∂haarAddCircle,
        f (x + (α : AddCircle (1 : ℝ))) =
          (toCircle (β : AddCircle (1 : ℝ)) : ℂ) * f x := by
  let T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := (· + (α : AddCircle (1 : ℝ)))
  let b (x : AddCircle (1 : ℝ)) := limsup (fun n ↦ birkhoffSum T g n x) atTop
  have hbm : Measurable b := Measurable.limsup fun _ ↦
    measurable_birkhoffSum (continuous_id.add continuous_const).measurable hg
  have hshift : ∀ᵐ x ∂haarAddCircle, b (T x) = b x - g x := by
    filter_upwards [hbound] with x hx
    have hba : IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ birkhoffSum T g (n + 1) x) :=
      isBoundedUnder_of ⟨D, fun n ↦ (abs_le.mp (hx (n + 1))).2⟩
    have hbb : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ birkhoffSum T g (n + 1) x) :=
      isBoundedUnder_of ⟨-D, fun n ↦ (abs_le.mp (hx (n + 1))).1⟩
    calc
      b (T x) = limsup (fun n ↦ birkhoffSum T g (n + 1) x + -g x) atTop := by
        change limsup (fun n ↦ birkhoffSum T g n (T x)) atTop = _
        congr 1
        funext n
        rw [birkhoffSum_succ_apply']
        simp
      _ = limsup (fun n ↦ birkhoffSum T g (n + 1) x) atTop + -g x :=
        limsup_add_const atTop _ _ hba hbb.isCoboundedUnder_le
      _ = b x - g x := by
        rw [limsup_nat_add (fun n ↦ birkhoffSum T g n x) 1]
        rfl
  let f (x : AddCircle (1 : ℝ)) : ℂ := toCircle (b x : AddCircle (1 : ℝ))
  have hfm : Measurable f :=
    (continuous_subtype_val.comp continuous_toCircle).measurable.comp
      (QuotientAddGroup.continuous_mk.measurable.comp hbm)
  have hnorm : ∀ x, ‖f x‖ = 1 := fun _ ↦ Circle.norm_coe _
  refine ⟨f, MemLp.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (hnorm x).le), Eventually.of_forall hnorm, ?_⟩
  filter_upwards [hshift] with x hx
  obtain ⟨z, hz⟩ := hinteger x
  have hzq : ((g x + β : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [hz]
    exact (coe_eq_zero_iff (1 : ℝ)).2 ⟨z, by simp [zsmul_eq_mul]⟩
  have hgq : (g x : AddCircle (1 : ℝ)) = -(β : AddCircle (1 : ℝ)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [coe_add] using hzq
  have hbq : (b (T x) : AddCircle (1 : ℝ)) =
      (b x : AddCircle (1 : ℝ)) + (β : AddCircle (1 : ℝ)) := by
    rw [hx, coe_sub, hgq, sub_neg_eq_add]
  change (toCircle (b (T x) : AddCircle (1 : ℝ)) : ℂ) = _
  rw [hbq, toCircle_add, Circle.coe_mul, mul_comm]

private theorem nonzero_coefficient (f : AddCircle (1 : ℝ) → ℂ)
    (hf : MemLp f 2 haarAddCircle) (hnorm : ∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1) :
    ∃ n : ℤ, AddCircle.fourierCoeff f n ≠ 0 := by
  by_contra! h
  have hcoeff : AddCircle.fourierCoeff hf.toLp = AddCircle.fourierCoeff f :=
    AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp
  have hparseval := AddCircle.hasSum_sq_fourierCoeff hf.toLp
  have hint : (∫ x : AddCircle (1 : ℝ), ‖(hf.toLp f) x‖ ^ 2 ∂haarAddCircle) = 1 := by
    calc
      _ = ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp, hnorm] with x hx hn
        simp [hx, hn]
      _ = 1 := by simp
  simp only [hcoeff, h, norm_zero, zero_pow (by decide : 2 ≠ 0), hint] at hparseval
  have := hparseval.unique (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : ℝ)) 0)
  norm_num at this

private theorem coefficient_translate (f : AddCircle (1 : ℝ) → ℂ)
    (a : AddCircle (1 : ℝ)) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ f (x + a)) n = AddCircle.fourier n a * AddCircle.fourierCoeff f n := by
  have hchar (x : AddCircle (1 : ℝ)) :
      AddCircle.fourier n a * AddCircle.fourier (-n) (x + a) = AddCircle.fourier (-n) x := by
    have hmul : AddCircle.fourier n a * AddCircle.fourier (-n) a = 1 := by
      rw [← AddCircle.fourier_add]
      simp
    have hadd : AddCircle.fourier (-n) (x + a) = AddCircle.fourier (-n) x * AddCircle.fourier (-n) a := by
      simp only [AddCircle.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    rw [hadd, mul_left_comm, hmul, mul_one]
  calc
    _ = ∫ x : AddCircle (1 : ℝ),
        AddCircle.fourier n a * (AddCircle.fourier (-n) (x + a) * f (x + a)) ∂haarAddCircle := by
      simp only [AddCircle.fourierCoeff, smul_eq_mul]
      congr 1
      funext x
      rw [← mul_assoc, hchar]
    _ = AddCircle.fourier n a * ∫ x : AddCircle (1 : ℝ),
        AddCircle.fourier (-n) (x + a) * f (x + a) ∂haarAddCircle := integral_const_mul _ _
    _ = AddCircle.fourier n a * AddCircle.fourierCoeff f n := by
      congr 1
      exact integral_add_right_eq_self (fun x ↦ AddCircle.fourier (-n) x * f x) a

private theorem length_mem_of_eigenfunction (α β : ℝ)
    (f : AddCircle (1 : ℝ) → ℂ) (hf : MemLp f 2 haarAddCircle)
    (hnorm : ∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1)
    (hrotate : ∀ᵐ x ∂haarAddCircle,
      f (x + (α : AddCircle (1 : ℝ))) =
        (toCircle (β : AddCircle (1 : ℝ)) : ℂ) * f x) :
    ∃ k j : ℤ, β = k * α + j := by
  obtain ⟨k, hk⟩ := nonzero_coefficient f hf hnorm
  have heq : AddCircle.fourier k (α : AddCircle (1 : ℝ)) * AddCircle.fourierCoeff f k =
      (toCircle (β : AddCircle (1 : ℝ)) : ℂ) * AddCircle.fourierCoeff f k := by
    rw [← coefficient_translate]
    exact (congrFun (AddCircle.fourierCoeff_congr_ae hrotate) k).trans
      (AddCircle.fourierCoeff_const_mul _ _ _)
  have hcircle : toCircle (k • (α : AddCircle (1 : ℝ))) =
      toCircle (β : AddCircle (1 : ℝ)) :=
    Subtype.coe_injective (mul_right_cancel₀ hk heq)
  have hquot : k • (α : AddCircle (1 : ℝ)) = (β : AddCircle (1 : ℝ)) := by
    apply (homeomorphCircle (T := (1 : ℝ)) (by norm_num)).injective
    simpa only [homeomorphCircle_apply] using hcircle
  have hzero : ((β - k * α : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [coe_sub, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, hquot, sub_self]
  obtain ⟨j, hj⟩ := (coe_eq_zero_iff (1 : ℝ)).mp hzero
  refine ⟨k, j, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hj
  linarith

/--
Resolved true (Kesten): bounded remainder for `[u, v)` forces `v - u ∈ ℤα + ℤ`, the Erdős-Szüsz
conjecture as Grepstad and Lev state it. This is not Erdős Problem 998, whose endpoint statement on
erdosproblems.com/998 is not asserted (module doc). Source: H. Kesten, On a conjecture of Erdős and
Szüsz related to uniform distribution mod 1, Acta Arith. 12 (1966/67), 193-212; the Erdős-Szüsz
conjecture, P. Erdős, Problems and results on Diophantine approximations, Compositio Math. 16
(1964), as stated in S. Grepstad and N. Lev, Sets of bounded discrepancy for multi-dimensional
irrational rotation, arXiv:1404.0165, Section 1: 'Hecke and Ostrowski showed that if I ⊂ T is an
interval with length in Zα + Z then D_n(I, x) remains bounded as n → ∞. The converse to this
result, conjectured by Erdős and Szüsz in [5], was confirmed by Kesten, who proved that the
discrepancy D_n(I, x) is bounded only if the length of I is in Zα + Z',
https://arxiv.org/abs/1404.0165.
-/
public theorem boundedRemainderIntervalLength_holds : boundedRemainderIntervalLength := by
  intro α u v hα _hu huv _hv hbound
  obtain ⟨C, hC⟩ := hbound
  have hb (n : ℕ) :
      |birkhoffSum (· + (α : AddCircle (1 : ℝ))) (observable u v) n
        (α : AddCircle (1 : ℝ))| ≤ C := by
    simpa only [orbit_sum_eq_count] using hC n
  have hba := ae_bounded_sums_of_orbit α C hα (observable u v)
    (observable_ae_continuous u v huv) hb
  have hi (x : AddCircle (1 : ℝ)) : ∃ z : ℤ, observable u v x + (v - u) = z := by
    classical
    by_cases hx : (equivIco (1 : ℝ) 0 x : ℝ) ∈ Set.Ico u v
    · exact ⟨1, by simp [observable, hx]⟩
    · exact ⟨0, by simp [observable, hx]⟩
  obtain ⟨f, hf, hnorm, hrotate⟩ := eigenfunction_of_bounded_sums α (v - u) (2 * C)
    (observable u v) (observable_measurable u v) hba hi
  exact length_mem_of_eigenfunction α (v - u) f hf hnorm hrotate

end MathlibExt.NumberTheory.KestenBoundedRemainderIntervalWanted
