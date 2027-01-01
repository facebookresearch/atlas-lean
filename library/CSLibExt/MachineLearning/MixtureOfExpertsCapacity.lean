/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.Distributions.BinomialTail
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Data.Finset.PowersetCardOverlap
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tokens dropped by the capacity of experts

How many tokens does a mixture-of-experts layer drop when every expert has a fixed capacity, even if
the routing is balanced on average? Each of $T \ge 1$ tokens is routed to $k$ of $E$ experts,
$1 \le k \le E$; the sets of experts of the tokens are independent and each is uniform on the sets
of $k$ experts; an expert to which $L$ tokens are routed processes exactly $\min(L, C)$ of them, in
any order or priority, and drops the rest. With $p = k/E$, the expected share of dropped assignments
among the $kT$ assignments of tokens to experts, the share of dropped tokens for $k = 1$, is
$P(\mathrm{Bin}(T - 1, p) \ge C) - \frac{CE}{kT} P(\mathrm{Bin}(T, p) \ge C + 1)$; it does not
increase with $C$ and is zero exactly when $C \ge T$.

* `dropped`: the number of dropped assignments at the capacity $C$.
* `integral_dropped_div`: for $T \ge 1$, $1 \le k \le E$, independent routes uniform on the sets of
  $k$ experts and a capacity $C$, the mean over all outcomes of the share of dropped assignments is
  $P(\mathrm{Bin}(T - 1, k/E) \ge C) - \frac{CE}{kT} P(\mathrm{Bin}(T, k/E) \ge C + 1)$.
* `antitone_integral_dropped_div`: for routes uniform on the sets of $k$ experts, the expected share
  of dropped assignments is nonincreasing in the capacity.
* `integral_dropped_div_eq_zero_iff`: for $T \ge 1$, $1 \le k \le E$ and independent uniform routes,
  the expected share of dropped assignments is zero exactly when $C \ge T$.

**Reading.** For $T \ge 1$ tokens routed independently and uniformly to $k$ of $E \ge k \ge 1$
experts of capacity $C$, the expected dropped share is the mean overflow of one expert divided by
its mean load $kT/E$, and it is positive for every capacity below $T$: routing balanced on average
does not prevent dropping. For $k = 1$ it is the expected share of dropped tokens.

## References

* D. Lepikhin, H. Lee, Y. Xu, D. Chen, O. Firat, Y. Huang, M. Krikun, N. Shazeer and Z. Chen,
  *GShard: Scaling giant models with conditional computation and automatic sharding*, International
  Conference on Learning Representations (ICLR) 2021.
* W. Fedus, B. Zoph and N. Shazeer, *Switch Transformers: Scaling to trillion parameter models with
  simple and efficient sparsity*, J. Mach. Learn. Res. 23 (2022).
-/

@[expose] public section

namespace Cslib.MachineLearning.MixtureOfExpertsCapacity

open MeasureTheory ProbabilityTheory Finset

/-- **Dropped assignments.** For $T$ tokens, $E$ experts, the set $r_t$ of experts of each token $t$
and a capacity $C$, the number $\sum_e (\#\{t : e \in r_t\} - C)^+$ of assignments of tokens to
experts that exceed the capacity: an expert to which $L$ tokens are routed processes exactly
$\min(L, C)$ of them, in any order or priority, and drops the rest.

Source: dropping the tokens beyond the capacity of an expert is the rule of D. Lepikhin, H. Lee,
Y. Xu, D. Chen, O. Firat, Y. Huang, M. Krikun, N. Shazeer and Z. Chen, *GShard: Scaling giant models
with conditional computation and automatic sharding*, International Conference on Learning
Representations (ICLR) 2021; written here as notation. -/
def dropped {T E : ℕ} (C : ℕ) (r : Fin T → Finset (Fin E)) : ℕ := ∑ e, (#{t | e ∈ r t} - C)

section Proofs

-- the number of tokens routed to an expert
private def load {T E : ℕ} (r : Fin T → Finset (Fin E)) (e : Fin E) : ℕ := #{t | e ∈ r t}

private lemma dropped_eq {T E : ℕ} (C : ℕ) (r : Fin T → Finset (Fin E)) :
    dropped C r = ∑ e, (load r e - C) := rfl

-- the stop-loss of a binomial law: the mean of `(X - C)⁺` as a difference of two upper tails
private lemma sum_binomial_sub (n C : ℕ) (q : ℝ) :
    ∑ x ∈ Iic n, (n.choose x * q ^ x * (1 - q) ^ (n - x)) * ((x - C : ℕ) : ℝ) =
      n * q * binomTail (n - 1) C q - C * binomTail n (C + 1) q := by
  have hsplit : ∀ x ∈ Iic n, (n.choose x * q ^ x * (1 - q) ^ (n - x)) * ((x - C : ℕ) : ℝ) =
      (if C + 1 ≤ x then (n.choose x * q ^ x * (1 - q) ^ (n - x)) * x else 0) -
        C * (if C + 1 ≤ x then n.choose x * q ^ x * (1 - q) ^ (n - x) else 0) := by
    intro x _
    by_cases h : C + 1 ≤ x
    · simp only [h, ↓reduceIte]
      rw [Nat.cast_sub (by omega)]
      ring
    · simp only [h, ↓reduceIte, mul_zero, sub_zero]
      rw [show x - C = 0 by omega]
      simp
  have hfil : (Iic n).filter (fun x => C + 1 ≤ x) = Icc (C + 1) n := by
    ext x
    simp only [mem_filter, mem_Iic, mem_Icc]
    omega
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← mul_sum, ← sum_filter, ← sum_filter, hfil]
  congr 1
  rcases n with _ | m
  · simp
  · -- `x C(m + 1, x) = (m + 1) C(m, x - 1)` and a shift of the index
    rw [show Icc (C + 1) (m + 1) = (Icc C m).map (addRightEmbedding 1) by
      rw [map_add_right_Icc]]
    rw [sum_map, binomTail, mul_sum, Nat.add_sub_cancel]
    refine sum_congr rfl fun y hy => ?_
    have hym : y ≤ m := (mem_Icc.1 hy).2
    simp only [addRightEmbedding_apply]
    have hc : ((m + 1).choose (y + 1) : ℝ) * (y + 1 : ℕ) = (m + 1 : ℕ) * m.choose y := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m y).symm
    rw [show m + 1 - (y + 1) = m - y by omega, pow_succ]
    push_cast at hc ⊢
    linear_combination (q ^ y * q * (1 - q) ^ (m - y)) * hc

-- a uniform set of `k` experts contains a given expert with probability `k / E`
private lemma uniformOfFinset_real_mem {E k : ℕ} (hk : 1 ≤ k) (hkE : k ≤ E) (e : Fin E) :
    (Measure.uniformOfFinset (univ.powersetCard k : Finset (Finset (Fin E)))).real
      {S | e ∈ S} = k / E := by
  have hcount : #{S ∈ (univ : Finset (Fin E)).powersetCard k | S ∈ {S : Finset (Fin E) | e ∈ S}}
      = (E - 1).choose (k - 1) := by
    have h := card_filter_powersetCard_inter_eq_choose (U := (univ : Finset (Fin E)))
      (A := {e}) (subset_univ _) (n := k) (k := 1) hk
    simp only [card_singleton, Nat.choose_self, one_mul, card_univ, Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext S
    simp only [mem_filter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hS, he⟩
      refine ⟨hS, ?_⟩
      rw [show S ∩ {e} = {e} from inter_singleton_of_mem he, card_singleton]
    · rintro ⟨hS, he⟩
      refine ⟨hS, ?_⟩
      by_contra hne
      rw [inter_singleton_of_notMem hne, card_empty] at he
      exact zero_ne_one he
  have hreal : (Measure.uniformOfFinset (univ.powersetCard k : Finset (Finset (Fin E)))).real
      {S | e ∈ S} = ((E - 1).choose (k - 1) : ℝ) / E.choose k := by
    rw [measureReal_def, Measure.uniformOfFinset_apply, card_powersetCard, card_univ,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    congr 2
    rw [← hcount]
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  rw [hreal]
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hc := Nat.add_one_mul_choose_eq E' k'
  have hpos : (0 : ℝ) < (E' + 1).choose (k' + 1) := by exact_mod_cast Nat.choose_pos hkE
  simp only [Nat.add_sub_cancel]
  have hc' : ((E' + 1 : ℕ) : ℝ) * E'.choose k' = (E' + 1).choose (k' + 1) * (k' + 1 : ℕ) := by
    exact_mod_cast hc
  field_simp
  push_cast at hc' ⊢
  linarith

end Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T E k : ℕ}
  {R : Fin T → Ω → Finset (Fin E)}

section Proofs

-- every function of the routes is integrable
private lemma integrable_routes
    (hR : ∀ t, HasLaw (R t) (Measure.uniformOfFinset (univ.powersetCard k)) P)
    (g : (Fin T → Finset (Fin E)) → ℝ) : Integrable (fun ω => g (fun t => R t ω)) P := by
  have hRv : AEMeasurable (fun ω t => R t ω) P :=
    AEMeasurable.of_eval fun t => (hR t).aemeasurable
  exact (Integrable.of_finite (μ := P.map (fun ω t => R t ω))).comp_aemeasurable hRv

-- the load of an expert has the binomial law, so a function of it has a binomial mean
omit [IsProbabilityMeasure P] in
private lemma integral_load (hind : iIndepFun R P)
    (hR : ∀ t, HasLaw (R t) (Measure.uniformOfFinset (univ.powersetCard k)) P)
    (hk : 1 ≤ k) (hkE : k ≤ E) (e : Fin E) (f : ℕ → ℝ) :
    ∫ ω, f (load (fun t => R t ω) e) ∂P =
      ∑ x ∈ Iic T, (T.choose x * ((k : ℝ) / E) ^ x * (1 - (k : ℝ) / E) ^ (T - x)) * f x := by
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  let q : unitInterval := ⟨(k : ℝ) / E, div_nonneg (Nat.cast_nonneg _) hE0.le,
    (div_le_one hE0).2 (by exact_mod_cast hkE)⟩
  -- measurable versions of the routes, almost surely equal to them
  set R' : Fin T → Ω → Finset (Fin E) := fun t => (hR t).aemeasurable.mk (R t)
  have hR'm : ∀ t, Measurable (R' t) := fun t => (hR t).aemeasurable.measurable_mk
  have hRR' : ∀ t, R t =ᵐ[P] R' t := fun t => (hR t).aemeasurable.ae_eq_mk
  have hind' : iIndepFun R' P := hind.congr hRR'
  have hC : MeasurableSet {S : Finset (Fin E) | e ∈ S} := (Set.toFinite _).measurableSet
  set Ev : Fin T → Set Ω := fun t => R' t ⁻¹' {S | e ∈ S} with hEv_def
  have hEv : ∀ t, MeasurableSet (Ev t) := fun t => hR'm t hC
  have hIndE : iIndepSet Ev P :=
    (iIndepSet_iff_meas_biInter hEv).2 fun S => hind'.measure_inter_preimage_eq_mul S fun _ _ => hC
  have hPE : ∀ t, P.real (Ev t) = q := fun t => by
    change P.real (R' t ⁻¹' {S | e ∈ S}) = (k : ℝ) / E
    have h := ((hR t).congr (hRR' t).symm).measureReal_eq (p := (e ∈ ·)) hC
    exact h.trans (uniformOfFinset_real_mem hk hkE e)
  have hlaw := hIndE.hasLaw_ncard_binomial hEv hPE
  have hae : ∀ᵐ ω ∂P, load (fun t => R t ω) e = {t | ω ∈ Ev t}.ncard := by
    filter_upwards [ae_all_iff.2 hRR'] with ω hω
    have hset : {t | ω ∈ Ev t} = ↑(univ.filter fun t => e ∈ R t ω) := by
      ext t
      simp [hEv_def, hω t]
    rw [hset, Set.ncard_coe_finset, load]
  rw [integral_congr_ae (hae.mono fun ω hω => by rw [hω])]
  have h := hlaw.integral_comp (f := f) (measurable_of_countable f).aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h, integral_binomial]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul]

-- the mean number of dropped assignments
private lemma integral_dropped (hind : iIndepFun R P)
    (hR : ∀ t, HasLaw (R t) (Measure.uniformOfFinset (univ.powersetCard k)) P)
    (hk : 1 ≤ k) (hkE : k ≤ E) (C : ℕ) :
    ∫ ω, (dropped C (fun t => R t ω) : ℝ) ∂P =
      E * ∑ x ∈ Iic T, (T.choose x * ((k : ℝ) / E) ^ x * (1 - (k : ℝ) / E) ^ (T - x)) *
        ((x - C : ℕ) : ℝ) := by
  simp only [dropped_eq, Nat.cast_sum]
  rw [integral_finsetSum _ fun e _ => integrable_routes hR (fun r => ((load r e - C : ℕ) : ℝ))]
  simp_rw [integral_load hind hR hk hkE _ (fun x => ((x - C : ℕ) : ℝ))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Proofs

/-- **For $T \ge 1$ tokens each routed to $k$ of $E$ experts, $1 \le k \le E$, with independent
routes uniform on the sets of $k$ experts, and experts that process exactly $\min(L, C)$ of the $L$
tokens routed to them, the expected share of dropped assignments among the $kT$ assignments is
$P(\mathrm{Bin}(T - 1, k/E) \ge C) - \frac{CE}{kT} P(\mathrm{Bin}(T, k/E) \ge C + 1)$.**
Let $R_t$, for $t < T$, be independent random sets of experts, each uniform on the sets of $k$
experts among $E$, with $1 \le k \le E$ and $T \ge 1$, and let $C$ be a natural number. Then the
mean over all outcomes of the number of dropped assignments at the capacity $C$ divided by $kT$ is
$B(T - 1, C) - \frac{CE}{kT} B(T, C + 1)$, where
$B(n, j) = \sum_{i = j}^{n} \binom{n}{i} p^i (1 - p)^{n - i}$ is the binomial upper tail with
$p = k/E$. For $k = 1$ it is the expected share of dropped tokens; for $k = E$ almost surely every
expert receives every token, and the share is $(T - C)/T$ for $C < T$.

Source: capacity factors and the dropping of tokens are those of D. Lepikhin, H. Lee, Y. Xu, D.
Chen, O. Firat, Y. Huang, M. Krikun, N. Shazeer and Z. Chen, *GShard: Scaling giant models with
conditional computation and automatic sharding*, International Conference on Learning
Representations (ICLR) 2021 and W. Fedus, B. Zoph and N. Shazeer, *Switch Transformers: Scaling to
trillion parameter models with simple and efficient sparsity*, J. Mach. Learn. Res. 23 (2022).
Derived here: this expected share for every capacity, and its proof. -/
theorem integral_dropped_div (hind : iIndepFun R P)
    (hR : ∀ t, HasLaw (R t) (Measure.uniformOfFinset (univ.powersetCard k)) P)
    (hk : 1 ≤ k) (hkE : k ≤ E) (hT : 1 ≤ T) (C : ℕ) :
    ∫ ω, (dropped C (fun t => R t ω) : ℝ) / (k * T) ∂P =
      binomTail (T - 1) C (k / E) - C * E / (k * T) * binomTail T (C + 1) (k / E) := by
  rw [integral_div, integral_dropped hind hR hk hkE C, sum_binomial_sub]
  have hE0 : (E : ℝ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  field_simp

/-- **For tokens whose routes are uniform on the sets of $k$ experts, the expected share of dropped
assignments does not increase with the capacity $C$.** Let $R_t$, for $t < T$, be random sets of
experts, each uniform on the sets of $k$ experts among $E$. Then the mean over all outcomes of the
number of dropped assignments at the capacity $C$ divided by $kT$ is a nonincreasing function of
$C$.

Source: derived here. -/
theorem antitone_integral_dropped_div
    (hR : ∀ t, HasLaw (R t) (Measure.uniformOfFinset (univ.powersetCard k)) P) :
    Antitone fun C : ℕ => ∫ ω, (dropped C (fun t => R t ω) : ℝ) / (k * T) ∂P := by
  intro C D hCD
  refine integral_mono (integrable_routes hR (fun r => (dropped D r : ℝ) / (k * T)))
    (integrable_routes hR (fun r => (dropped C r : ℝ) / (k * T))) fun ω => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast sum_le_sum fun e _ => Nat.sub_le_sub_left hCD _

/-- **For $T \ge 1$ tokens each routed to $k$ of $E$ experts, $1 \le k \le E$, with independent
routes uniform on the sets of $k$ experts, the expected share of dropped assignments is zero exactly
when the capacity $C$ is at least $T$.** Let $R_t$, for $t < T$, be independent random sets of
experts, each uniform on the sets of $k$ experts among $E$, with $1 \le k \le E$ and $T \ge 1$, and
let $C$ be a natural number. Then the mean over all outcomes of the number of dropped assignments at
the capacity $C$ divided by $kT$ is $0$ if and only if $T \le C$.

Source: derived here. -/
theorem integral_dropped_div_eq_zero_iff (hind : iIndepFun R P)
    (hR : ∀ t, HasLaw (R t) (Measure.uniformOfFinset (univ.powersetCard k)) P)
    (hk : 1 ≤ k) (hkE : k ≤ E) (hT : 1 ≤ T) (C : ℕ) :
    ∫ ω, (dropped C (fun t => R t ω) : ℝ) / (k * T) ∂P = 0 ↔ T ≤ C := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    rw [integral_div, integral_dropped hind hR hk hkE C] at h
    have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hq : (0 : ℝ) < (k : ℝ) / E := div_pos hk0 hE0
    have hq1 : (k : ℝ) / E ≤ 1 := (div_le_one hE0).2 (by exact_mod_cast hkE)
    have hterm : ∀ x ∈ Iic T, 0 ≤ (T.choose x * ((k : ℝ) / E) ^ x * (1 - (k : ℝ) / E) ^ (T - x)) *
        ((x - C : ℕ) : ℝ) := fun x _ => by
      have : 0 ≤ 1 - (k : ℝ) / E := by linarith
      positivity
    have hlast := single_le_sum hterm (mem_Iic.2 (le_refl T))
    have hpos : 0 < (T.choose T * ((k : ℝ) / E) ^ T * (1 - (k : ℝ) / E) ^ (T - T)) *
        ((T - C : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((T - C : ℕ) : ℝ) := by exact_mod_cast (show 0 < T - C by omega)
      rw [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul]
      positivity
    have hsum : 0 < E * ∑ x ∈ Iic T, (T.choose x * ((k : ℝ) / E) ^ x *
        (1 - (k : ℝ) / E) ^ (T - x)) * ((x - C : ℕ) : ℝ) := mul_pos hE0 (by linarith)
    have := div_pos hsum (mul_pos hk0 hT0)
    linarith
  · intro hTC
    have h0 : ∀ ω, (dropped C (fun t => R t ω) : ℝ) / (k * T) = 0 := fun ω => by
      have hd : dropped C (fun t => R t ω) = 0 := by
        rw [dropped_eq]
        refine sum_eq_zero fun e _ => ?_
        have hl : load (fun t => R t ω) e ≤ T := (card_filter_le _ _).trans (by simp)
        omega
      rw [hd, Nat.cast_zero, zero_div]
    simp only [h0, integral_zero]

end Cslib.MachineLearning.MixtureOfExpertsCapacity
