/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Two-horizon compression of repeated-discovery counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan analyzes independent observations. The universal unbiasedness
criterion for a coarsened Poisson discovery count is local.
-/

@[expose] public section

namespace MathlibExt.Probability.DoubleDiscoveryCountCompression
open Real Finset

private def payout (t : ℝ) (k : ℕ) : ℝ := if k=0 then 0 else ((k:ℝ)-1)*(-t)^k

private theorem series (t r : ℝ) : HasSum (fun k ↦ r^k/k.factorial*payout t k)
    (1-exp (-(t*r))*(1+t*r)) := by
  let z := -(t*r)
  have ex : HasSum (fun k : ℕ ↦ z^k/(k.factorial:ℝ)) (exp z) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
  have lin : HasSum (fun k : ℕ ↦ (k:ℝ)*(z^k/k.factorial)) (z*exp z) := by
    apply (hasSum_nat_add_iff' 1).1
    have shift := ex.mul_left z
    convert shift using 1
    · funext k; simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
    · simp
  have atom : HasSum (fun k : ℕ ↦ if k=0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  convert (atom.add lin).sub ex using 1
  · funext k; by_cases h : k=0
    · simp [h,payout]
    · simp only [payout,ite_eq_right h,zero_add,z]; rw [show -(t*r) = r*(-t) by ring,mul_pow]; ring
  · dsimp [z]; ring

private theorem uniqueSeries (d : ℕ → ℝ) (all : ∀ r : ℝ,0<r → r≤1 → HasSum (fun k ↦ d k*r^k) 0) :
    ∀ n,d n=0 := by
  have sum : Summable (fun k ↦ |d k|) := by simpa using (all 1 zero_lt_one le_rfl).summable.abs
  intro n; induction n using Nat.strong_induction_on with
  | ind n prev =>
    by_contra ne
    let M := ∑' k : ℕ, |d (k+(n+1))|
    have MM : 0≤M := tsum_nonneg (fun _ ↦ abs_nonneg _)
    obtain ⟨s,sp,small⟩ := exists_pos_mul_lt (abs_pos.mpr ne) M
    let r := min s 1; have rp : 0<r := lt_min sp zero_lt_one
    have r1 : r≤1 := min_le_right ..
    have close : M*r < |d n| := (mul_le_mul_of_nonneg_left (min_le_left ..) MM).trans_lt small
    have tail := (hasSum_nat_add_iff' (n+1)).2 (all r rp r1)
    rw [sum_range_succ,sum_eq_zero (fun i hi ↦ by rw [prev i (mem_range.mp hi),zero_mul])] at tail
    simp only [zero_add,zero_sub] at tail
    have dominate (k : ℕ) : |d (k+(n+1))*r^(k+(n+1))| ≤ |d (k+(n+1))| * r^(n+1) := by
      rw [abs_mul,abs_of_pos (pow_pos rp _)]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply pow_le_pow_of_le_one rp.le r1; omega
    have sm := ((summable_nat_add_iff (n+1)).2 sum).mul_right (r^(n+1))
    have st := tail.summable.abs
    have h := st.tsum_le_tsum dominate sm
    have bd := norm_tsum_le_tsum_norm (f:=fun k : ℕ ↦ d (k+(n+1))*r^(k+(n+1))) st
    rw [tail.tsum_eq,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (pow_pos rp _)] at bd
    simp only [Real.norm_eq_abs] at bd
    rw [tsum_mul_right] at h
    have result : |d n| * r^n ≤ (M*r)*r^n := by
      simpa only [M,pow_succ,mul_right_comm,mul_assoc,mul_comm r _] using bd.trans h
    exact close.not_ge ((mul_le_mul_iff_left₀ (pow_pos rp n)).1 result)

private theorem identifies (obs : ℕ → ℝ) (t : ℝ)
    (h : ∀ r : ℝ,0<r → r≤1 → HasSum (fun k ↦ r^k/k.factorial*obs k) (1-exp (-(t*r))*(1+t*r))) :
    ∀ k,obs k=payout t k := by
  let d := fun k : ℕ ↦ (obs k-payout t k)/k.factorial
  have zero := uniqueSeries d (fun r pos le ↦ by
    have sub := (h r pos le).sub (series t r)
    rw [sub_self] at sub; apply sub.congr_fun; intro k; dsimp [d]; ring)
  intro k
  have v := zero k
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right (by positivity))

private theorem separated {t s : ℝ} (ht : 0 < t) (hs : t < s) {i j : ℕ}
    (a : payout t i = payout t j) (b : payout s i = payout s j) : i = j ∨ (i ≤ 1 ∧ j ≤ 1) := by
  have zero (x : ℝ) (xp : 0<x) (k : ℕ) : payout x k=0 ↔ k≤1 := by
    rcases k with _ | k
    · simp [payout]
    rcases k with _ | k
    · simp [payout]
    suffices h : ¬(k:ℝ)+1=0 by simpa [payout,xp.ne'] using h
    positivity
  by_cases one : i≤1
  · exact Or.inr ⟨one,(zero t ht j).1 (a ▸ (zero t ht i).2 one)⟩
  have two : 1 < i := by omega
  have twoj : 1 < j := by
    by_contra! small
    exact one ((zero t ht i).1 (a.trans ((zero t ht j).2 small)))
  have coeff (x : ℝ) (xp : 0<x) (k : ℕ) (big : 1 < k) : |payout x k|=((k:ℝ)-1)*x^k := by
    have nn : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast big.le)
    simp [payout,show k≠0 by omega,abs_mul,abs_pow,abs_of_nonneg nn,abs_of_pos xp]
  have A := congrArg abs a; have B := congrArg abs b
  rw [coeff t ht i two,coeff t ht j twoj] at A
  rw [coeff s (ht.trans hs) i two,coeff s (ht.trans hs) j twoj] at B
  have I : 0 < (i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast two)
  have ratio : (s/t)^i=(s/t)^j := by
    rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero i ht.ne') (pow_ne_zero j ht.ne')]
    apply mul_left_cancel₀ I.ne'
    calc
      _ = ((i:ℝ)-1)*s^i*t^j := by ring
      _ = ((j:ℝ)-1)*s^j*t^j := by rw [B]
      _ = ((j:ℝ)-1)*t^j*s^j := by ring
      _ = _ := by rw [←A]; ring
  exact Or.inl ((pow_right_injective₀ (div_pos (ht.trans hs) ht) (ne_of_gt ((one_lt_div ht).2
      hs))) ratio)

/-- **Two future horizons determine exactly how far a discovery count can be compressed.**
Observe only a deterministic report of a Poisson count of mean $r$. The target at
relative duration $t$ is the event that the present count is zero and an independent
future count of mean $tr$ reaches at least two. Ask for an unbiased real estimator at
each of two distinct positive horizons, for every unknown $0<r≤1$. This is possible
exactly when the report identifies every count from two onwards; zero and one may be
merged. In the mean equation the common factor $e^{-r}$ has been cancelled. A separate
estimator is allowed at each horizon, not a separate reporting device or rate estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent observations to analyze events. This
two-horizon compression criterion for repeated discoveries is derived here. -/
theorem compression {A : Type*} (f : ℕ → A) (t s : ℝ) (ht : 0 < t) (hs : t < s) :
    let fit := fun x ↦ ∃ g : A → ℝ, ∀ r : ℝ, 0<r → r≤1 →
      HasSum (fun k : ℕ ↦ r^k/k.factorial*g (f k)) (1-exp (-(x*r))*(1+x*r))
    (fit t ∧ fit s) ↔ ∀ i j, f i=f j → i=j ∨ (i≤1 ∧ j≤1) := by
  classical
  intro fit; constructor
  · rintro ⟨⟨g,h⟩,⟨l,m⟩⟩ i j eq
    apply separated ht hs
    · rw [←identifies _ t h i,←identifies _ t h j,eq]
    · rw [←identifies _ s m i,←identifies _ s m j,eq]
  · intro fiber; suffices every : ∀ x : ℝ,fit x from ⟨every t,every s⟩
    intro x; let g := fun a ↦ if e : ∃ k,f k=a then payout x e.choose else 0
    have e (k) : g (f k)=payout x k := by
      dsimp only [g]; rw [dite_eq_left (show ∃ i,f i=f k from ⟨k,rfl⟩)]
      let h : ∃ i,f i=f k := ⟨k,rfl⟩; rcases fiber _ _ h.choose_spec with eq|⟨p,q⟩
      · rw [eq]
      · interval_cases k <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.mp p with z|z <;> simp
          [z,payout]
    exact ⟨g,fun r _ _ ↦ (series x r).congr_fun (fun k ↦ by rw [e])⟩

end MathlibExt.Probability.DoubleDiscoveryCountCompression
