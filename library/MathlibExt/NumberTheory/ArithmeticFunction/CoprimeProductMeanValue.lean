/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.WintnerMeanValueMultivariable
public import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Euler products under coprimality of the coordinate products

We sum the normalised Möbius convolution first over tuples supported on a finite set of
primes. Adjoining a prime splits off a whole vector of exponents, rather than one coordinate
at a time. The same calculation for norms bounds the full series, so the multivariable
Wintner theorem applies. At a single prime, Möbius inversion gives the local factor by
convolution with a product of geometric series.
-/

open Finset Filter

namespace MetaMathlibExt
namespace CoprimeProductMeanValue

variable {k : ℕ}

private def Factors (s : Finset {p : ℕ // p.Prime}) : Set ℕ :=
  Nat.factoredNumbers (s.image Subtype.val)

-- Separate the new prime in every coordinate simultaneously.
private lemma finite_factors {R : Type} [NormedCommRing R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] [CompleteSpace R] (g : (Fin k → ℕ) → R) (h₁ : g 1 = 1)
    (hm : ∀ a b, Nat.Coprime (∏ i, a i) (∏ i, b i) → g (a * b) = g a * g b)
    (hs : ∀ p : {p : ℕ // p.Prime}, Summable fun ν : Fin k → ℕ => g (fun i => p.val ^ ν i))
    (s : Finset {p : ℕ // p.Prime}) :
    HasSum (fun n : Fin k → Factors s => g (fun i => n i))
      (∏ p ∈ s, ∑' ν : Fin k → ℕ, g (fun i => p.val ^ ν i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show Factors ∅ = {1} by unfold Factors; rw [image_empty, Nat.factoredNumbers_empty],
      prod_empty]
    rw [← h₁]
    have h := hasSum_fintype (fun n : Fin k → ({1} : Set ℕ) => g (fun i => n i))
    simpa [Fintype.sum_unique, show (fun _ : Fin k => (1 : ℕ)) = 1 from rfl] using h
  | @insert p s hp ih =>
    have hps : p.val ∉ s.image Subtype.val := by simp [hp]
    unfold Factors at *
    rw [image_insert, prod_insert hp]
    let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => ℕ)
      (fun _ => Nat.factoredNumbers (s.image Subtype.val))).symm.trans
        (Equiv.piCongrRight fun _ => Nat.equivProdNatFactoredNumbers p.prop hps)
    rw [← e.hasSum_iff]
    refine ((hs p).hasSum.mul ih (summable_mul_of_summable_norm (hs p).norm
      ih.summable.norm)).congr_fun ?_
    rintro ⟨ν, m⟩
    exact (hm (fun i => p.val ^ ν i) (fun i => m i) (Nat.Coprime.prod_left fun i _ =>
      Nat.Coprime.prod_right fun j _ =>
        (p.prop.factoredNumbers_coprime hps (m j).prop).pow_left _))

private lemma eventual_factors (n : Fin k → ℕ) :
    ∀ᶠ s : Finset {p : ℕ // p.Prime} in atTop, ∀ i, n i + 1 ∈ Factors s := by
  refine eventually_all.mpr fun i => ?_
  have h := (eventually_all_finite (n i + 1).primeFactors.finite_toSet
    (l := (atTop : Filter (Finset {p : ℕ // p.Prime})))
    (p := fun p s => p ∈ s.image Subtype.val)).mpr (fun p hp => ?_)
  · exact h.mono fun s hs => Nat.mem_factoredNumbers_of_primeFactors_subset
      (Nat.succ_ne_zero _) (fun p hp => hs p hp)
  · let q : {p : ℕ // p.Prime} := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    exact (eventually_ge_atTop {q}).mono fun s hs => mem_image_of_mem _ (hs (mem_singleton_self _))

private lemma cutoff_sum {R : Type} [NormedCommRing R] (g : (Fin k → ℕ) → R)
    (s : Finset {p : ℕ // p.Prime}) {z : R}
    (h : HasSum (fun n : Fin k → Factors s => g (fun i => n i)) z) :
    HasSum (fun n : Fin k → ℕ => if ∀ i, n i + 1 ∈ Nat.factoredNumbers (s.image Subtype.val)
      then g (fun i => n i + 1) else 0) z := by
  let j := fun (m : Fin k → Factors s) (i : Fin k) => (m i).val - 1
  have hj (m : Fin k → Factors s) (i : Fin k) : j m i + 1 = (m i).val :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers (m i).prop))
  have hinj : Function.Injective j := by
    intro a b hab
    exact funext fun i => Subtype.ext (by rw [← hj, ← hj, hab])
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    exact ite_eq_right fun hmem => hn ⟨fun i => ⟨n i + 1, hmem i⟩, by ext; simp [j]⟩
  · refine h.congr_fun fun m => ?_
    simp only [Function.comp_apply, hj]
    exact ite_eq_left fun i => (m i).prop

-- The absolute local masses away from the origin control all finite products at once.
private lemma global_series (g : (Fin k → ℕ) → ℂ) (h₁ : g 1 = 1)
    (hm : ∀ a b, Nat.Coprime (∏ i, a i) (∏ i, b i) → g (a * b) = g a * g b)
    (hs : Summable (fun q : {q : {p : ℕ // p.Prime} × (Fin k → ℕ) // q.2 ≠ 0} =>
      ‖g (fun i => q.val.1.val ^ q.val.2 i)‖)) :
    (∀ p : {p : ℕ // p.Prime}, Summable fun ν : Fin k → ℕ => g (fun i => p.val ^ ν i)) ∧
    Summable (fun n : Fin k → ℕ => ‖g (fun i => n i + 1)‖) ∧
    HasProd (fun p : {p : ℕ // p.Prime} => ∑' ν : Fin k → ℕ, g (fun i => p.val ^ ν i))
      (∑' n : Fin k → ℕ, g (fun i => n i + 1)) := by
  let w (q : {p : ℕ // p.Prime} × (Fin k → ℕ)) :=
    if q.2 = 0 then 0 else ‖g (fun i => q.1.val ^ q.2 i)‖
  have hw : Summable w := by
    let j : {q : {p : ℕ // p.Prime} × (Fin k → ℕ) // q.2 ≠ 0} →
        {p : ℕ // p.Prime} × (Fin k → ℕ) := Subtype.val
    have hinj : Function.Injective j := Subtype.val_injective
    refine (hinj.hasSum_iff (f := w) ?_ |>.mp (hs.hasSum.congr_fun ?_)).summable
    · intro x hx
      exact ite_eq_left (by by_contra h; exact hx ⟨⟨x, h⟩, rfl⟩)
    · intro q
      exact ite_eq_right q.prop
  have hloc (p : {p : ℕ // p.Prime}) :
      Summable (fun ν : Fin k → ℕ => ‖g (fun i => p.val ^ ν i)‖) := by
    refine ((hw.prod_factor p).add (hasSum_ite_eq (0 : Fin k → ℕ) (1 : ℝ)).summable).congr ?_
    intro ν
    by_cases hν : ν = 0
    · simp [w, hν, show (fun _ : Fin k => (1 : ℕ)) = 1 from rfl, h₁]
    · simp [w, hν]
  have hnn (p : {p : ℕ // p.Prime}) : 0 ≤ ∑' ν, w (p, ν) :=
    tsum_nonneg fun ν => by unfold w; split <;> simp
  have hbound (s : Finset {p : ℕ // p.Prime}) :
      (∏ p ∈ s, ∑' ν : Fin k → ℕ, ‖g (fun i => p.val ^ ν i)‖) ≤
        Real.exp (∑' p, ∑' ν, w (p, ν)) := by
    refine le_trans (b := ∏ p ∈ s, Real.exp (∑' ν, w (p, ν)))
      (prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => norm_nonneg _) (fun p _ => ?_)) ?_
    · rw [(hloc p).tsum_eq_add_tsum_ite 0]
      simpa only [Pi.zero_apply, pow_zero, show (fun _ : Fin k => (1 : ℕ)) = 1 from rfl,
        h₁, norm_one, w, add_comm] using Real.add_one_le_exp (∑' ν, w (p, ν))
    · rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hw.prod.sum_le_tsum s (fun p _ => hnn p))
  have hsum : Summable (fun n : Fin k → ℕ => ‖g (fun i => n i + 1)‖) := by
    refine summable_of_sum_le (c := Real.exp (∑' p, ∑' ν, w (p, ν)))
      (fun _ => norm_nonneg _) fun u => ?_
    obtain ⟨s, hs⟩ := ((eventually_all_finite u.finite_toSet).mpr
      (fun n _ => eventual_factors n)).exists
    have h := cutoff_sum (fun n => ‖g n‖) s (finite_factors (fun n => ‖g n‖) (by simp [h₁])
      (fun a b hab => by rw [hm a b hab, norm_mul]) hloc s)
    refine le_trans ?_ (hbound s)
    rw [← h.tsum_eq]
    refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_))
      (h.summable.sum_le_tsum u (by intros; split <;> simp))
    exact (ite_eq_left (hs n hn)).symm
  refine ⟨fun p => (hloc p).of_norm, hsum, ?_⟩
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (s : Finset {p : ℕ // p.Prime}) (n : Fin k → ℕ) =>
      if ∀ i, n i + 1 ∈ Nat.factoredNumbers (s.image Subtype.val)
      then g (fun i => n i + 1) else 0)
    (g := fun n => g (fun i => n i + 1)) hsum
    (fun n => tendsto_const_nhds.congr' ((eventual_factors n).mono fun s hs =>
      (ite_eq_left hs).symm)) (Eventually.of_forall fun s n => by split <;> simp)
  exact ht.congr fun s => (cutoff_sum g s
    (finite_factors g h₁ hm (fun p => (hloc p).of_norm) s)).tsum_eq

private noncomputable def transform (f : (Fin k → ℕ) → ℂ) (n : Fin k → ℕ) : ℂ :=
  ∑ d ∈ Fintype.piFinset (fun i => (n i).divisors),
    (∏ i, (ArithmeticFunction.moebius (d i) : ℂ)) * f (fun i => n i / d i)

private noncomputable def term (f : (Fin k → ℕ) → ℂ) (n : Fin k → ℕ) : ℂ :=
  transform f n / ∏ i, (n i : ℂ)

-- Divisors of a product split by taking the gcd with each factor, coordinate by coordinate.
-- This is the complex-valued version of the argument for the coprimality indicator in
-- `TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv`.
private lemma term_mul (f : (Fin k → ℕ) → ℂ)
    (hm : ∀ a b, Nat.Coprime (∏ i, a i) (∏ i, b i) → f (a * b) = f a * f b)
    (a b : Fin k → ℕ) (hab : Nat.Coprime (∏ i, a i) (∏ i, b i)) :
    term f (a * b) = term f a * term f b := by
  have hc (i : Fin k) := Nat.Coprime.of_dvd (dvd_prod_of_mem a (mem_univ i))
    (dvd_prod_of_mem b (mem_univ i)) hab
  unfold term transform
  simp only [Pi.mul_apply, Nat.cast_mul, prod_mul_distrib, div_mul_div_comm]
  congr 1
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun x => x.1 * x.2)
    (fun d => (fun i => (d i).gcd (a i), fun i => (d i).gcd (b i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ h
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at h ⊢
    exact fun i => ⟨mul_dvd_mul (h.1 i).1 (h.2 i).1, mul_ne_zero (h.1 i).2 (h.2 i).2⟩
  · intro d hd
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at hd ⊢
    exact ⟨fun i => ⟨Nat.gcd_dvd_right _ _, left_ne_zero_of_mul (hd i).2⟩,
      fun i => ⟨Nat.gcd_dvd_right _ _, right_ne_zero_of_mul (hd i).2⟩⟩
  · rintro ⟨d, e⟩ h
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact (Nat.Coprime.gcd_mul_right_cancel _
        ((hc i).symm.coprime_dvd_left (h.2 i).1)).trans (Nat.gcd_eq_left (h.1 i).1)
    · exact (Nat.Coprime.gcd_mul_left_cancel _
        ((hc i).coprime_dvd_left (h.1 i).1)).trans (Nat.gcd_eq_left (h.2 i).1)
  · intro d hd
    funext i
    exact (Nat.Coprime.gcd_mul (d i) (hc i)).symm.trans
      (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd i)))
  · rintro ⟨d, e⟩ h
    simp only [mem_product, Fintype.mem_piFinset, Nat.mem_divisors] at h
    have hdiv : Nat.Coprime (∏ i, a i / d i) (∏ i, b i / e i) :=
      Nat.Coprime.of_dvd (prod_dvd_prod_of_dvd _ _ fun i _ => Nat.div_dvd_of_dvd (h.1 i).1)
        (prod_dvd_prod_of_dvd _ _ fun i _ => Nat.div_dvd_of_dvd (h.2 i).1) hab
    have hμ (i : Fin k) := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.Coprime.of_dvd (h.1 i).1 (h.2 i).1 (hc i))
    simp only [Pi.mul_apply, hμ, Int.cast_mul, prod_mul_distrib,
      show ∀ i, a i * b i / (d i * e i) = a i / d i * (b i / e i) from
        fun i => Nat.mul_div_mul_comm (h.1 i).1 (h.2 i).1]
    rw [mul_mul_mul_comm, ← hm _ _ hdiv]
    rfl

private lemma sum_box (n : Fin k → ℕ) (F : (Fin k → ℕ) → ℂ) :
    (∑ d : (i : Fin k) → Fin (n i), F (fun i => (d i : ℕ) + 1)) =
      ∑ d ∈ Fintype.piFinset (fun i => Icc 1 (n i)), F d := by
  refine sum_bij (fun d _ i => (d i : ℕ) + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun d _ => Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨Nat.succ_pos _, (d i).isLt⟩
  · intro d _ e _ h
    exact funext fun i => Fin.ext (Nat.succ.inj (congrFun h i))
  · intro d hd
    have h (i) := mem_Icc.mp (Fintype.mem_piFinset.mp hd i)
    refine ⟨fun i => ⟨d i - 1, by have := h i; omega⟩, mem_univ _, ?_⟩
    exact funext fun i => Nat.sub_add_cancel (h i).1

private lemma sum_divisor_box (n : Fin k → ℕ) (F : (Fin k → ℕ) → ℂ) :
    (∑ d : (i : Fin k) → Fin (n i), if ∀ i, (d i : ℕ) + 1 ∣ n i then
      F (fun i => (d i : ℕ) + 1) else 0) =
      ∑ d ∈ Fintype.piFinset (fun i => (n i).divisors), F d := by
  rw [sum_box n (fun d => if ∀ i, d i ∣ n i then F d else 0), ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h i => ⟨h.2 i, Nat.ne_of_gt (le_trans (h.1 i).1 (h.1 i).2)⟩
  · intro h
    exact ⟨fun i => ⟨Nat.pos_of_dvd_of_pos (h i).1 (Nat.pos_of_ne_zero (h i).2),
      Nat.le_of_dvd (Nat.pos_of_ne_zero (h i).2) (h i).1⟩, fun i => (h i).1⟩

private lemma inversion (f : (Fin k → ℕ) → ℂ) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) :
    f n = ∑ d ∈ Fintype.piFinset (fun i => (n i).divisors), transform f d := by
  rw [← sum_divisor_box, moebius_inversion_multivariable k f n hn]
  refine sum_congr rfl fun d _ => ?_
  split
  · exact sum_divisor_box _ (fun e => (∏ i, (ArithmeticFunction.moebius (e i) : ℂ)) *
      f (fun i => ((d i : ℕ) + 1) / e i))
  · rfl

private lemma mul_series {α β : Type} {a b : ℂ} {u : α → ℂ} {v : β → ℂ}
    (hu : HasSum u a) (hv : HasSum v b) :
    HasSum (fun x : α × β => u x.1 * v x.2) (a * b) := by
  apply hu.mul hv
  exact summable_mul_of_summable_norm hu.summable.norm hv.summable.norm

private lemma geometric_vectors (z : ℂ) (hz : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun ν : Fin k → ℕ => z ^ (∑ i, ν i)) ((1 - z)⁻¹ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := hasSum_geometric_of_norm_lt_one hz
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).hasSum_iff]
    refine (mul_series hg ih).congr_fun fun x => ?_
    simp [Fin.sum_univ_succ, pow_add]

-- A decomposition of ν into two exponent vectors amounts to choosing a divisor of p^ν.
private lemma sum_fiber (f : (Fin k → ℕ) → ℂ) {p : ℕ} (hp : p.Prime) (ν : Fin k → ℕ) :
    let add := fun x : (Fin k → ℕ) × (Fin k → ℕ) => x.1 + x.2
    (∑' x : ↑(add ⁻¹' {ν}), term f (fun i => p ^ x.val.1 i) *
      (1 / (p : ℂ)) ^ (∑ i, x.val.2 i)) = f (fun i => p ^ ν i) / (p : ℂ) ^ (∑ i, ν i) := by
  intro add
  let D := Fintype.piFinset (fun i => (p ^ ν i).divisors)
  let j : ↑(add ⁻¹' {ν}) → D := fun x => ⟨fun i => p ^ x.val.1 i, by
    have hx : x.val.1 + x.val.2 = ν := x.prop
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, pow_ne_zero _ hp.ne_zero⟩
    rw [← congrFun hx i, Pi.add_apply, pow_add]
    exact dvd_mul_right _ _⟩
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      have h₁ : x.val.1 = y.val.1 := funext fun i => Nat.pow_right_injective hp.two_le
        (congrFun (congrArg Subtype.val h) i)
      have h₂ : x.val.1 + x.val.2 = y.val.1 + y.val.2 :=
        (show x.val.1 + x.val.2 = ν from x.prop).trans (Eq.symm y.prop)
      rw [h₁] at h₂
      exact Subtype.ext (Prod.ext h₁ (add_left_cancel h₂))
    · intro d
      choose a ha hd using fun i => (Nat.dvd_prime_pow hp).mp
        (Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp d.prop i))
      have he : a + (ν - a) = ν := funext fun i => Nat.add_sub_of_le (ha i)
      exact ⟨⟨(a, ν - a), he⟩, Subtype.ext (funext fun i => (hd i).symm)⟩
  rw [inversion f _ (fun i => pow_pos hp.pos (ν i)), sum_div,
    ← Finset.tsum_subtype D (fun d => transform f d / (p : ℂ) ^ (∑ i, ν i)),
    ← (Equiv.ofBijective j hj).tsum_eq]
  refine tsum_congr fun x => ?_
  change _ = transform f (fun i => p ^ x.val.1 i) / (p : ℂ) ^ (∑ i, ν i)
  have hx : x.val.1 + x.val.2 = ν := x.prop
  have hsum := congrArg (fun a : Fin k → ℕ => ∑ i, a i) hx
  simp only [Pi.add_apply, sum_add_distrib] at hsum
  simp only [term, Nat.cast_pow, prod_pow_eq_pow_sum, ← hsum, pow_add, one_div_pow,
    div_mul_div_comm, mul_one]

private lemma local_factor (f : (Fin k → ℕ) → ℂ) {p : ℕ} (hp : p.Prime)
    (hs : Summable fun ν : Fin k → ℕ => term f (fun i => p ^ ν i)) :
    (∑' ν : Fin k → ℕ, term f (fun i => p ^ ν i)) = (1 - 1 / (p : ℂ)) ^ k *
      ∑' ν : Fin k → ℕ, f (fun i => p ^ ν i) / (p : ℂ) ^ (∑ i, ν i) := by
  have hz : ‖1 / (p : ℂ)‖ < 1 := by
    rw [one_div, norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hg := geometric_vectors _ hz k
  have h := (mul_series hs.hasSum hg).tsum_fiberwise (fun x => x.1 + x.2)
  have hne : 1 - 1 / (p : ℂ) ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (by
    rw [norm_one]; exact hz.ne'))
  have he := h.congr_fun (g := fun ν => f (fun i => p ^ ν i) / (p : ℂ) ^ (∑ i, ν i))
    (fun ν => (sum_fiber f hp ν).symm)
  rw [he.tsum_eq, inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hne), mul_one]

private lemma mean_limit (hk : 0 < k) (f : (Fin k → ℕ) → ℂ)
    (hs : Summable fun n : Fin k → ℕ => ‖term f (fun i => n i + 1)‖) :
    Tendsto (fun x : Fin k → ℕ =>
      (∑ n ∈ Fintype.piFinset (fun i => Icc 1 (x i)), f n) / ∏ i, (x i : ℂ))
      atTop (nhds (∑' n : Fin k → ℕ, term f (fun i => n i + 1))) := by
  have h := wintner_mean_value_multivariable k hk f
  have hc (n : Fin k → ℕ) :
      (∑ d : (i : Fin k) → Fin (n i), if ∀ i, (d i : ℕ) + 1 ∣ n i then
        (∏ i, (ArithmeticFunction.moebius ((d i : ℕ) + 1) : ℂ)) *
          f (fun i => n i / ((d i : ℕ) + 1)) else 0) = transform f n :=
    sum_divisor_box n (fun d => (∏ i, (ArithmeticFunction.moebius (d i) : ℂ)) *
      f (fun i => n i / d i))
  simp only [hc, sum_box] at h
  simp only [term, norm_div, norm_prod, Complex.norm_natCast] at hs
  simp only [term, Nat.cast_add, Nat.cast_one] at hs ⊢
  exact h hs

end CoprimeProductMeanValue

open CoprimeProductMeanValue

/-- **Euler product for the mean value of a multiplicative function of several variables.**
Let $f : \mathbb{N}^k \to \mathbb{C}$ satisfy $f(a_0 b_0, \dots, a_{k-1} b_{k-1}) = f(a) f(b)$
for all $a, b \in \mathbb{N}^k$ with $\gcd(a_0 \cdots a_{k-1}, b_0 \cdots b_{k-1}) = 1$. Let $\mu$
be the Möbius function, and for $n \in \mathbb{N}^k$ with every $n_i \ge 1$ put
$(\mu * f)(n) = \sum_{d} \mu(d_0) \cdots \mu(d_{k-1}) f(n_0/d_0, \dots, n_{k-1}/d_{k-1})$, the
sum over all $d \in \mathbb{N}^k$ with each $d_i$ a positive divisor of $n_i$. For a prime $p$
and $\nu \in \mathbb{N}^k$ write $p^\nu = (p^{\nu_0}, \dots, p^{\nu_{k-1}})$ and
$|\nu| = \nu_0 + \dots + \nu_{k-1}$. Assume that the family $|(\mu * f)(p^\nu)| / p^{|\nu|}$,
indexed by the pairs of a prime $p$ and a nonzero $\nu \in \mathbb{N}^k$, is summable. Then there
is a complex number $M$ such that the averages
$$\frac{1}{x_0 \cdots x_{k-1}} \sum_{1 \le n_i \le x_i} f(n)$$
(the sum over all $n \in \mathbb{N}^k$ with $1 \le n_i \le x_i$ for every $i$) tend to $M$ as
$x \in \mathbb{N}^k$ tends to infinity in every coordinate jointly, and
$$M = \prod_p \Bigl(1 - \frac{1}{p}\Bigr)^k \sum_{\nu} \frac{f(p^\nu)}{p^{|\nu|}},$$
the product running over all primes $p$ and the sum over all $\nu \in \mathbb{N}^k$.

The averages are taken over integer $x_i$; this is equivalent to real $x_i$, since only
$\lfloor x_i \rfloor$ enters the sum and $\lfloor x_i \rfloor / x_i \to 1$. The multiplicativity
hypothesis is the source's multivariable one, weaker than coordinatewise multiplicativity.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with
Pairwise Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5,
Theorem 3 (`jis-2024-24.8.5-thm-3`). -/
public theorem euler_product_mean_value_of_coprime_prod
    {k : ℕ} (f : (Fin k → ℕ) → ℂ)
    (hmult : ∀ a b : Fin k → ℕ, Nat.Coprime (∏ i, a i) (∏ i, b i) →
      f (fun i => a i * b i) = f a * f b)
    (hsumm : Summable (fun q : { q : { p : ℕ // p.Prime } × (Fin k → ℕ) // q.2 ≠ 0 } =>
      ‖(∑ d ∈ Fintype.piFinset (fun i => Nat.divisors ((q.1.1 : ℕ) ^ (q.1.2 i))),
          (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) *
          f (fun i => (q.1.1 : ℕ) ^ (q.1.2 i) / d i)) /
        (((q.1.1 : ℕ) : ℂ) ^ (∑ i, q.1.2 i))‖)) :
    ∃ M : ℂ, Filter.Tendsto (fun x : Fin k → ℕ =>
      (∑ n ∈ Fintype.piFinset (fun i => Finset.Icc 1 (x i)), f n) / ∏ i, (x i : ℂ))
      Filter.atTop (nhds M) ∧
      M = ∏' (p : { p : ℕ // p.Prime }),
        ((1 - 1 / ((p : ℕ) : ℂ)) ^ k *
        (∑' (ν : Fin k → ℕ),
          f (fun i => (p : ℕ) ^ (ν i)) / (((p : ℕ) : ℂ) ^ (∑ i, ν i)))) := by
  by_cases hz : ∀ n, f n = 0
  · refine ⟨0, by simp [hz], ?_⟩
    exact (tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, by simp [hz]⟩).symm
  push Not at hz
  obtain ⟨n, hn⟩ := hz
  have h₁ : f 1 = 1 := by
    apply mul_left_cancel₀ hn
    simpa using (hmult n 1 (by simp)).symm
  have ht : term f 1 = 1 := by
    simp [term, transform, Fintype.piFinset_singleton,
      show (fun _ : Fin k => (1 : ℕ)) = 1 from rfl, h₁]
  have hs : Summable (fun q : {q : {p : ℕ // p.Prime} × (Fin k → ℕ) // q.2 ≠ 0} =>
      ‖term f (fun i => q.val.1.val ^ q.val.2 i)‖) := by
    refine hsumm.congr fun q => ?_
    simp only [term, transform, Nat.cast_pow, prod_pow_eq_pow_sum]
  obtain ⟨hloc, hsum, hprod⟩ := global_series (term f) ht (term_mul f hmult) hs
  refine ⟨_, ?_, hprod.tprod_eq.symm.trans (tprod_congr fun p => local_factor f p.prop (hloc p))⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [term, transform, Subsingleton.elim _ (1 : Fin 0 → ℕ)]
  · exact mean_limit hk f hsum

end MetaMathlibExt
