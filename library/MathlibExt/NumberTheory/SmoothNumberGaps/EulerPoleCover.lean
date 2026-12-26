/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Over
import Mathlib.Topology.Algebra.InfiniteSum.Field
import MathlibExt.NumberTheory.NumberField.DedekindZetaNeZero

/-!
# Comparing Euler products for a family of number fields

For each base prime with at least `m` norm-preserving lifts in one of the
extensions we can charge its Euler factor, to the power `m`, to that field's
Euler product. If these primes were cofinite, the product of the zeta functions
of the extensions would have a pole of order at least `m`.
-/

open NumberField Filter Topology Finset

namespace MathlibExt.NumberTheory.SmoothNumberGaps

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {m : ℕ} {s : ℝ}

/-- For a number field extension `L/K`, a nonzero prime ideal of the integers
of `K` has at least `m` distinct nonzero prime ideals above it in the integers
of `L`, each of the same absolute norm as the original prime. -/
@[expose] public def HasNormLifts (L : Type) [Field L] [NumberField L] [Algebra K L]
    (m : ℕ) (P : {P : Ideal (𝓞 K) // Prime P}) : Prop :=
  ∃ f : Fin m ↪ {Q : Ideal (𝓞 L) // Prime Q}, ∀ i,
    (f i).val.LiesOver P.val ∧ Ideal.absNorm (f i).val = Ideal.absNorm P.val

private noncomputable def factor (s : ℝ) (P : {P : Ideal (𝓞 K) // Prime P}) : ℝ :=
  ‖(1 - (Ideal.absNorm P.val : ℂ) ^ (-(s : ℂ)))⁻¹‖

private theorem factor_bounds (hs : 1 < s) (P : {P : Ideal (𝓞 K) // Prime P}) :
    1 ≤ factor s P ∧ factor s P ≤ 2 := by
  have hN : 2 ≤ Ideal.absNorm P.val := by
    apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    exact ⟨fun h => P.property.ne_zero (Ideal.absNorm_eq_zero_iff.mp h),
      fun h => P.property.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))⟩
  have hn : (2 : ℝ) ≤ Ideal.absNorm P.val := by exact_mod_cast hN
  have hb : (Ideal.absNorm P.val : ℝ) ^ (-s) ≤ (2 : ℝ)⁻¹ := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Ideal.absNorm P.val)
      (neg_le_neg hs.le)).trans ?_
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by norm_num) hn
  have hp : 0 < 1 - (Ideal.absNorm P.val : ℝ) ^ (-s) := by linarith
  have hcast : (Ideal.absNorm P.val : ℂ) ^ (-(s : ℂ)) =
      ((Ideal.absNorm P.val : ℝ) ^ (-s) : ℝ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [factor, hcast, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), one_le_inv₀ hp,
    inv_le_comm₀ hp (by norm_num : (0 : ℝ) < 2)]
  exact ⟨sub_le_self _ (by positivity), by linarith⟩

/-- Apply `HasProd.norm` to `NumberField.dedekindZeta_eulerProduct_hasProd`
for a number field at a real argument greater than one. -/
private theorem factor_product (K : Type) [Field K] [NumberField K] (hs : 1 < s) :
    Tendsto (fun T : Finset {P : Ideal (𝓞 K) // Prime P} => ∏ P ∈ T, factor s P)
      atTop (𝓝 ‖dedekindZeta K s‖) :=
  (dedekindZeta_eulerProduct_hasProd K (s := (s : ℂ)) hs).norm

private theorem lift_bound [Algebra K L] (hs : 1 < s)
    (T : Finset {P : Ideal (𝓞 K) // Prime P}) (hT : ∀ P ∈ T, HasNormLifts L m P) :
    (∏ P ∈ T, factor s P ^ m) ≤ ‖dedekindZeta L s‖ := by
  classical
  choose f hf using fun P : T => hT P P.property
  let g (x : T × Fin m) := f x.1 x.2
  have hinj : Function.Injective g := by
    rintro ⟨P, i⟩ ⟨Q, j⟩ (e : f P i = f Q j)
    have := (hf P i).1
    have := (hf Q j).1
    have hPQ : P = Q := by
      apply Subtype.ext
      apply Subtype.ext
      exact ((f P i).val.over_def P.val.val).trans
        ((congrArg (fun a => Ideal.under (𝓞 K) a.val) e).trans
          ((f Q j).val.over_def Q.val.val).symm)
    subst Q
    rw [(f P).injective e]
  have he : (∏ P ∈ T, factor s P ^ m) = ∏ Q ∈ univ.image g, factor s Q := by
    rw [prod_image hinj.injOn, Fintype.prod_prod_type, ← prod_attach T]
    apply prod_congr rfl
    intro P _
    have h (i : Fin m) : factor s (g (P, i)) = factor s P.val := by
      simp only [factor, g, (hf P i).2]
    simp only [h, prod_const, card_univ, Fintype.card_fin]
  rw [he]
  apply ge_of_tendsto (factor_product L hs)
  filter_upwards [eventually_ge_atTop (univ.image g)] with S hS
  exact prod_mono_set_of_one_le₀ (fun Q => (factor_bounds hs Q).1) hS

variable {ι : Type} [Fintype ι]

-- A product with one simple pole for each index cannot dominate a higher pole.
private theorem pole_gap (hm : Fintype.card ι < m)
    {f : ℝ → ℝ} {g : ι → ℝ → ℝ} {a : ℝ} {b : ι → ℝ} (ha : 0 < a)
    (hf : Tendsto (fun s => (s - 1) * f s) (𝓝[>] 1) (𝓝 a))
    (hg : ∀ i, Tendsto (fun s => (s - 1) * g i s) (𝓝[>] 1) (𝓝 (b i))) (C : ℝ) :
    ¬ ∀ᶠ s in 𝓝[>] (1 : ℝ), f s ^ m ≤ C * ∏ i, g i s := by
  intro he
  have hpow : Tendsto (fun s : ℝ => (s - 1) ^ (m - Fintype.card ι)) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 (1 - 1)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const 1
    simpa [zero_pow (Nat.sub_pos_of_lt hm).ne'] using h.pow (m - Fintype.card ι)
  have lim := (hpow.mul_const C).mul (tendsto_finsetProd univ (fun i _ => hg i))
  have le : a ^ m ≤ (0 : ℝ) * C * ∏ i, b i := by
    refine le_of_tendsto_of_tendsto (hf.pow m) lim ?_
    filter_upwards [he, self_mem_nhdsWithin] with s hs hs1
    have hs' : 0 < s - 1 := sub_pos.mpr hs1
    change ((s - 1) * f s) ^ m ≤ (s - 1) ^ (m - Fintype.card ι) * C * ∏ i, (s - 1) * g i s
    rw [mul_pow, prod_mul_distrib, prod_const, card_univ]
    calc
      _ ≤ (s - 1) ^ m * (C * ∏ i, g i s) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hm.le, pow_add]
        ring
  exact (pow_pos ha m).not_ge (by simpa using le)

/-- The norm version of `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`
for number fields, using positivity of the residue and the limit from above. -/
private theorem norm_residue (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => (s - 1) * ‖dedekindZeta K s‖) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
  have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dedekindZeta_residue_pos K)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs)]

variable (L : ι → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra K (L i)]

private theorem cover_bound (hs : 1 < s)
    (T : Finset {P : Ideal (𝓞 K) // Prime P}) (hT : ∀ P ∈ T, ∃ i, HasNormLifts (L i) m P) :
    (∏ P ∈ T, factor s P ^ m) ≤ ∏ i, ‖dedekindZeta (L i) s‖ := by
  classical
  let F (i : ι) (P : {P : Ideal (𝓞 K) // Prime P}) :=
    if HasNormLifts (L i) m P then factor s P ^ m else 1
  have hF (i P) : 1 ≤ F i P := by
    unfold F
    split
    · exact one_le_pow₀ (factor_bounds hs P).1
    · exact le_rfl
  calc
    _ ≤ ∏ P ∈ T, ∏ i, F i P := by
      refine prod_le_prod₀ (fun P _ => pow_nonneg (zero_le_one.trans (factor_bounds hs P).1) m) ?_
      intro P hP
      obtain ⟨i, hi⟩ := hT P hP
      have h := prod_mono_set_of_one_le₀ (fun j => hF j P) (subset_univ {i})
      simpa only [prod_singleton, F, ite_eq_left hi] using h
    _ ≤ _ := by
      rw [Finset.prod_comm]
      refine prod_le_prod₀ (fun i _ => prod_nonneg fun P _ => zero_le_one.trans (hF i P)) ?_
      intro i _
      unfold F
      rw [← prod_filter]
      exact lift_bound hs _ (fun P hP => (mem_filter.mp hP).2)

/-- For a finite family of number field extensions of `K` indexed by `ι` and
a natural number `m` greater than the number of indices, infinitely many
nonzero prime ideals of the integers of `K` have fewer than `m` prime lifts
of the same absolute norm in each extension. -/
public theorem infinite_few_lifts (hm : Fintype.card ι < m) :
    {P : {P : Ideal (𝓞 K) // Prime P} | ∀ i, ¬ HasNormLifts (L i) m P}.Infinite := by
  classical
  intro h
  let E := h.toFinset
  apply pole_gap hm (dedekindZeta_residue_pos K) (norm_residue K)
    (fun i => norm_residue (L i)) ((2 ^ m : ℝ) ^ E.card)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := hs
  refine le_of_tendsto ((factor_product K hs').pow m) (Eventually.of_forall ?_)
  intro T
  change (∏ P ∈ T, factor s P) ^ m ≤ _
  rw [← prod_pow, ← prod_filter_mul_prod_filter_not T (· ∈ E)]
  have hE : ((T.filter (· ∈ E)).card) ≤ E.card :=
    card_le_card (fun _ hP => (mem_filter.mp hP).2)
  refine mul_le_mul ?_ (cover_bound L hs' _ ?_) ?_ (by positivity)
  · calc
      _ ≤ ∏ _P ∈ T.filter (· ∈ E), (2 : ℝ) ^ m :=
        prod_le_prod₀ (fun P _ => pow_nonneg (zero_le_one.trans (factor_bounds hs' P).1) _)
          (fun P _ => pow_le_pow_left₀ (zero_le_one.trans (factor_bounds hs' P).1)
            (factor_bounds hs' P).2 _)
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hE
  · intro P hP
    by_contra! hnone
    exact (mem_filter.mp hP).2 (h.mem_toFinset.mpr hnone)
  · exact prod_nonneg fun P _ => pow_nonneg (zero_le_one.trans (factor_bounds hs' P).1) _

end MathlibExt.NumberTheory.SmoothNumberGaps
