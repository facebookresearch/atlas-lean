/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Quasispecies
public import Domains.Biology.Dynamics.QuasispeciesLongGenome
public import Domains.Biology.Dynamics.QuasispeciesSharpPeak
public import Domains.Biology.Dynamics.ReplicatorMutatorEquilibria
public import Domains.Biology.Ecology.QuasispeciesExcursion
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The quasispecies distribution in the long-chain limit

Genotypes are words of length $\ell$ over an alphabet of $\kappa \ge 2$ letters; the master
sequence $w^*$ has fitness $\sigma > 1$ and every other genotype fitness $1$ (the sharp peak
landscape), and each site mutates independently with probability $q$, into each of the other
$\kappa - 1$ letters with probability $q/(\kappa - 1)$. Lumping the genotypes by their Hamming
distance to $w^*$ gives Eigen's class system. The infinite class system below uses the Poisson
mutation weights $e^{-a} a^{c-b}/(c-b)!$ of the long-chain regime ($\ell \to \infty$,
$q \to 0$, $\ell q \to a$); the convergence of the class mutation weights to them is
`Domains.Biology.Dynamics.QuasispeciesLongGenome.tendsto_mutationMatrix`.

* `sum_mutationKernel_hammingClass` and `isQuasispeciesStationary_lump`: for $\kappa \ge 2$, the
  mutation kernel of a genotype at distance $i$ from $w^*$, summed over the offspring at
  distance $k$, is the class mutation weight $M_H(i, k)$; the class concentrations of a
  stationary solution of Eigen's genotype system form a stationary solution of the class
  system.
* `exists_isStationaryProb_pos_iff`: for $\sigma > 1$ and $a \ge 0$, the infinite class system has
  a stationary probability vector with positive master concentration exactly when
  $\sigma e^{-a} > 1$ (the error threshold).
* `isStationaryProb_quasispeciesLimit`: for $\sigma > 1$, $a \ge 0$ and $\sigma e^{-a} > 1$, that
  vector is the quasispecies distribution
  $y(k) = (\sigma e^{-a} - 1) \frac{a^k}{k!} \sum_{h \ge 1} h^k \sigma^{-h}$, with
  $y(0) = (\sigma e^{-a} - 1)/(\sigma - 1)$.
* `hasSum_quasispeciesLimit_mul_pow`: for $\sigma > 1$, its generating function is
  $\sum_k y(k) X^k = (\sigma e^{-a} - 1) e^{aX} / (\sigma - e^{aX})$ when $e^{|aX|} < \sigma$.
* `quasispeciesLimit_eq_sum_stirlingSecond`: for $\sigma > 1$ and $k \ge 1$, the finite form of
  $y(k)$ with the Stirling numbers of the second kind.
-/

public section

open Filter Topology Polynomial
open Domains.Biology.Dynamics.QuasispeciesSharpPeak
  (Genotype fitness mutationProb mutationKernel hammingClass quasispeciesLimit)
open Domains.Biology.Dynamics.QuasispeciesLongGenome
  (mutationMatrix infiniteField IsStationaryProb recordSet existsUnique_isStationaryProb)
open WantedExt.Biology.QuasispeciesExcursionWanted (IsQuasispeciesStationary)

namespace Domains.Biology.Dynamics.QuasispeciesDistribution

/-- **Sharp-peak fitness of the Hamming classes.** For a real number $\sigma$ and a class index
$k \in \{0, 1, 2, \dots\}$, the fitness is $f(k) = \sigma$ if $k = 0$ and $f(k) = 1$ otherwise.
Class $k$ collects the genotypes at Hamming distance $k$ from the master sequence; class $0$ is
the master sequence alone. On the sharp peak landscape $\sigma > 1$.

Allowing every real $\sigma$ is introduced here.

Source: as defined in [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Section 5, p. 4)][cerf2016quasispecies] (not read; unverified). -/
noncomputable abbrev sharpPeakFitness (σ : ℝ) (k : ℕ) : ℝ := ReplicatorMutator.dilemmaRow σ k

/-- **Values of the sharp-peak class fitness.** Let $\sigma$ be a real number, and let $f(k)$ be the
sharp-peak fitness of class $k \in \{0, 1, 2, \dots\}$, where class $k$ collects the genotypes at
Hamming distance $k$ from the master sequence. Then $f(0) = \sigma$, and $f(k) = 1$ for every
$k \ne 0$.

This is the definition of $f$, unfolded. -/
theorem sharpPeakFitness_def (σ : ℝ) (k : ℕ) :
    sharpPeakFitness σ k = if k = 0 then σ else 1 := rfl

/-! ### Lumping by Hamming classes -/

variable {κ ℓ : ℕ}

private lemma sum_mutationProb (hκ : 2 ≤ κ) (q : ℝ) (a : Fin κ) :
    ∑ x, mutationProb κ q a x = 1 := by
  have hκ' : ((κ : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have h : ∀ x, mutationProb κ q a x =
      q / ((κ : ℝ) - 1) + if a = x then 1 - q - q / ((κ : ℝ) - 1) else 0 := fun x => by
    unfold mutationProb
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp
  ring

private lemma site_sum (hκ : 2 ≤ κ) (q : ℝ) (a w : Fin κ) :
    ∑ x, C (mutationProb κ q a x) * (if x ≠ w then X else 1 : ℝ[X]) =
      C (mutationProb κ q a w) + C (1 - mutationProb κ q a w) * X := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  simp only [ne_eq, not_true_eq_false, ite_false, mul_one]
  congr 1
  rw [Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (Finset.ne_of_mem_erase hx)],
    ← Finset.sum_mul, ← map_sum]
  congr 2
  have h := sum_mutationProb hκ q a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at h
  linarith

private lemma sum_mutationKernel_mul_X_pow (hκ : 2 ≤ κ) (q : ℝ) (wstar u : Genotype κ ℓ) :
    ∑ v, C (mutationKernel κ ℓ q u v) * X ^ hammingDist v wstar =
      (C (q / ((κ : ℝ) - 1)) + C (1 - q / ((κ : ℝ) - 1)) * X) ^ hammingDist u wstar *
        (C (1 - q) + C q * X) ^ (ℓ - hammingDist u wstar) := by
  classical
  have hterm : ∀ v : Genotype κ ℓ, C (mutationKernel κ ℓ q u v) * X ^ hammingDist v wstar =
      ∏ i, (C (mutationProb κ q (u i) (v i)) * (if v i ≠ wstar i then X else 1)) := fun v => by
    rw [Finset.prod_mul_distrib, mutationKernel, map_prod, hammingDist, ← Finset.prod_const,
      Finset.prod_filter]
  have hprod := Finset.sum_prod_piFinset (Finset.univ : Finset (Fin κ))
    (fun i x => C (mutationProb κ q (u i) x) * (if x ≠ wstar i then X else 1 : ℝ[X]))
  rw [Fintype.piFinset_univ] at hprod
  have hsite : ∀ i, ∑ x, C (mutationProb κ q (u i) x) * (if x ≠ wstar i then X else 1 : ℝ[X]) =
      if u i = wstar i then C (1 - q) + C q * X
      else C (q / ((κ : ℝ) - 1)) + C (1 - q / ((κ : ℝ) - 1)) * X := fun i => by
    rw [site_sum hκ]
    unfold mutationProb
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => hterm v, hprod]
  simp only [hsite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin ℓ => u i = wstar i)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hb : (Finset.univ.filter fun i => ¬ u i = wstar i).card = hammingDist u wstar := rfl
  rw [hb, show (Finset.univ.filter fun i => u i = wstar i).card = ℓ - hammingDist u wstar by
    omega]
  ring

/-- **Hamming-class lumping of the mutation kernel.** Let $\kappa \ge 2$ and $\ell \ge 0$ be
integers and $q$ a real number, and let the mutation kernel on words of length $\ell$ over
$\kappa$ letters be
$M(u, v) = \prod_{j=1}^{\ell} m(u_j, v_j)$, with $m(x, y) = 1 - q$ if $x = y$ and
$m(x, y) = q/(\kappa - 1)$ otherwise. Fix a master sequence $w^*$, write $\mathcal H_k$ for the set
of words at Hamming distance $k$ from $w^*$, and put $p = q/(\kappa - 1)$. If $u$ is at Hamming
distance $i$ from $w^*$, then for every $k \in \{0, \dots, \ell\}$

$$\sum_{v \in \mathcal H_k} M(u, v) = M_H(i, k) = \sum \binom{i}{b} p^b (1 - p)^{i - b}
\binom{\ell - i}{c} q^c (1 - q)^{\ell - i - c},$$

the sum running over the pairs $0 \le b \le i$, $0 \le c \le \ell - i$ with $i - b + c = k$.

Allowing $\kappa \ge 2$ letters is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Lemma 5.1, p. 5)][cerf2016quasispecies] (not read; unverified). -/
theorem sum_mutationKernel_hammingClass (hκ : 2 ≤ κ) (q : ℝ) {wstar u : Genotype κ ℓ}
    {i : Fin (ℓ + 1)} (hu : hammingDist u wstar = i) (k : Fin (ℓ + 1)) :
    ∑ v ∈ hammingClass κ ℓ wstar k, mutationKernel κ ℓ q u v = mutationMatrix κ ℓ q i k := by
  classical
  have h := congrArg (fun P : ℝ[X] => P.coeff k) (sum_mutationKernel_mul_X_pow hκ q wstar u)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at h
  have hL : ∑ v ∈ hammingClass κ ℓ wstar k, mutationKernel κ ℓ q u v =
      ∑ v, if (k : ℕ) = hammingDist v wstar then mutationKernel κ ℓ q u v else 0 := by
    rw [hammingClass, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)
  rw [hL, h, hu, add_pow, add_comm (C (1 - q)), add_pow, Finset.sum_mul_sum, finsetSum_coeff]
  simp only [mutationMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hmon : C (q / ((κ : ℝ) - 1)) ^ b * (C (1 - q / ((κ : ℝ) - 1)) * X) ^ ((i : ℕ) - b) *
      (((i : ℕ).choose b : ℕ) : ℝ[X]) *
      ((C q * X) ^ c * C (1 - q) ^ (ℓ - i - c) * (((ℓ - i).choose c : ℕ) : ℝ[X])) =
      C ((((i : ℕ).choose b : ℝ) * (q / ((κ : ℝ) - 1)) ^ b *
          (1 - q / ((κ : ℝ) - 1)) ^ ((i : ℕ) - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c))) * X ^ ((i : ℕ) - b + c) := by
    simp only [map_mul, map_pow, map_natCast, mul_pow, pow_add]
    ring
  rw [hmon, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- **Class concentrations of Eigen's sharp-peak system.** Let $\kappa \ge 2$ and $\ell \ge 0$ be
integers and $\sigma, q$ real numbers, let $w^*$ be a master sequence among the words of length
$\ell$ over $\kappa$ letters, with fitness $f(w^*) = \sigma$ and $f(u) = 1$ for $u \ne w^*$, and
let $M(u, v) = \prod_{j=1}^{\ell} m(u_j, v_j)$ with $m(x, y) = 1 - q$ if $x = y$ and
$m(x, y) = q/(\kappa - 1)$ otherwise. Suppose $x$ is a stationary solution of Eigen's system: the
numbers $x(u)$ are nonnegative, sum to $1$, and satisfy
$x(u) \sum_v x(v) f(v) = \sum_v x(v) f(v) M(v, u)$ for every word $u$. Then the class
concentrations $y(k) = \sum_{u \in \mathcal H_k} x(u)$, $k = 0, \dots, \ell$, where
$\mathcal H_k$ is the set of words at Hamming distance $k$ from $w^*$, are nonnegative, sum to
$1$, and satisfy

$$y(k) \sum_{i=0}^{\ell} y(i) f_H(i) = \sum_{i=0}^{\ell} y(i) f_H(i) M_H(i, k)$$

for every $k$, where $f_H(0) = \sigma$, $f_H(i) = 1$ for $i \ge 1$, and $M_H(i, k)$ is the sum of
$\binom{i}{b} p^b (1 - p)^{i - b} \binom{\ell - i}{c} q^c (1 - q)^{\ell - i - c}$ over the pairs
$0 \le b \le i$, $0 \le c \le \ell - i$ with $i - b + c = k$, for $p = q/(\kappa - 1)$.

Allowing $\kappa \ge 2$ letters and every real $\sigma$ is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(p. 5)][cerf2016quasispecies] (not read; unverified). -/
theorem isQuasispeciesStationary_lump (hκ : 2 ≤ κ) {σ q : ℝ} {wstar : Genotype κ ℓ}
    {x : Genotype κ ℓ → ℝ}
    (hx : IsQuasispeciesStationary (Genotype κ ℓ) (fitness σ wstar)
      (Matrix.of (mutationKernel κ ℓ q)) x) :
    IsQuasispeciesStationary (Fin (ℓ + 1)) (fun i => sharpPeakFitness σ i)
      (mutationMatrix κ ℓ q) (fun i => ∑ v ∈ hammingClass κ ℓ wstar i, x v) := by
  classical
  obtain ⟨hx0, hx1, hxs⟩ := hx
  set cls : Genotype κ ℓ → Fin (ℓ + 1) := fun u =>
    ⟨hammingDist u wstar, Nat.lt_succ_of_le (hammingDist_le_card_fintype.trans_eq
      (Fintype.card_fin ℓ))⟩ with hcls
  have hclass : ∀ i : Fin (ℓ + 1),
      hammingClass κ ℓ wstar i = Finset.univ.filter (fun u => cls u = i) := fun i => by
    ext u
    simp [hammingClass, hcls, Fin.ext_iff]
  have hmem : ∀ (i : Fin (ℓ + 1)) (u : Genotype κ ℓ), u ∈ hammingClass κ ℓ wstar i →
      cls u = i := fun i u hu => by
    rw [hclass] at hu
    exact (Finset.mem_filter.1 hu).2
  have hfib : ∀ g : Genotype κ ℓ → ℝ,
      ∑ i : Fin (ℓ + 1), ∑ v ∈ hammingClass κ ℓ wstar i, g v = ∑ v, g v := fun g => by
    simp only [hclass]
    exact Finset.sum_fiberwise Finset.univ cls g
  have hfit : ∀ u, fitness σ wstar u = sharpPeakFitness σ (cls u) := fun u => by
    simp [fitness, sharpPeakFitness_def, hcls, hammingDist_eq_zero]
  refine ⟨fun i => Finset.sum_nonneg fun v _ => hx0 v, by rw [hfib]; exact hx1, fun k => ?_⟩
  have hmean : ∑ i : Fin (ℓ + 1), (∑ v ∈ hammingClass κ ℓ wstar i, x v) * sharpPeakFitness σ i =
      ∑ u, x u * fitness σ wstar u := by
    rw [← hfib (fun u => x u * fitness σ wstar u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hfit, hmem i v hv]
  have hright : ∑ i : Fin (ℓ + 1), (∑ v ∈ hammingClass κ ℓ wstar i, x v) *
        sharpPeakFitness σ i * mutationMatrix κ ℓ q i k =
      ∑ v ∈ hammingClass κ ℓ wstar k, ∑ u,
        x u * fitness σ wstar u * Matrix.of (mutationKernel κ ℓ q) u v := by
    rw [Finset.sum_comm]
    simp only [Matrix.of_apply, ← Finset.mul_sum]
    rw [← hfib (fun u => x u * fitness σ wstar u *
      ∑ v ∈ hammingClass κ ℓ wstar k, mutationKernel κ ℓ q u v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hui : hammingDist u wstar = i := by
      have := hmem i u hu
      rw [Fin.ext_iff] at this
      exact this
    rw [sum_mutationKernel_hammingClass hκ q hui k, hfit, hmem i u hu]
  rw [hmean, hright, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => hxs v

/-! ### The infinite class system on the sharp peak -/

variable {σ a : ℝ}

/-- The series `∑_{h ≥ 1} h^k / σ^h` of the quasispecies weights. -/
private noncomputable def peakSeries (σ : ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, if 1 ≤ i then (i : ℝ) ^ k / σ ^ i else 0

private lemma quasispeciesLimit_eq (σ a : ℝ) (k : ℕ) :
    quasispeciesLimit σ a k = (σ * Real.exp (-a) - 1) * (a ^ k / k.factorial) * peakSeries σ k :=
  rfl

private lemma hasSum_peakSeries (hσ : 1 < σ) (k : ℕ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ k / σ ^ (n + 1)) (peakSeries σ k) := by
  have hr : ‖σ⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hσ
  have hs : Summable (fun i : ℕ => (i : ℝ) ^ k * σ⁻¹ ^ i) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hf : Summable (fun i : ℕ => if 1 ≤ i then (i : ℝ) ^ k / σ ^ i else 0) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine ((summable_nat_add_iff 1).2 hs).congr fun n => ?_
    simp [div_eq_mul_inv, inv_pow]
  have h := hf.hasSum
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext n
    simp
  · simp [peakSeries]

private lemma peakSeries_nonneg (hσ : 1 < σ) (k : ℕ) : 0 ≤ peakSeries σ k :=
  (hasSum_peakSeries hσ k).nonneg fun n => by positivity

private lemma peakSeries_zero (hσ : 1 < σ) : peakSeries σ 0 = 1 / (σ - 1) := by
  have hσ0 : 0 < σ := by linarith
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.2 hσ0.le) (inv_lt_one_of_one_lt₀ hσ)).mul_left
    σ⁻¹
  refine (hasSum_peakSeries hσ 0).unique ?_
  convert h using 1
  · funext n
    rw [pow_zero, pow_succ, inv_pow]
    field_simp
  · field_simp

private lemma sum_choose_mul_peakSeries (hσ : 1 < σ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * peakSeries σ i = σ * peakSeries σ k - 1 := by
  have hσ0 : 0 < σ := by linarith
  have h1 : HasSum (fun n : ℕ => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (((n : ℝ) + 1) ^ i / σ ^ (n + 1)))
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * peakSeries σ i) :=
    hasSum_sum fun i _ => (hasSum_peakSeries hσ i).mul_left _
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_peakSeries hσ k)
  have h3 := h2.mul_left σ
  refine h1.unique ?_
  convert h3 using 1
  · funext n
    have hb : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((n : ℝ) + 1) ^ i =
        ((n : ℝ) + 1 + 1) ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, mul_comm]
    have hdiv : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (((n : ℝ) + 1) ^ i / σ ^ (n + 1)) =
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((n : ℝ) + 1) ^ i) / σ ^ (n + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiv, hb]
    push_cast
    rw [pow_succ σ (n + 1)]
    field_simp
  · simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, one_pow,
      pow_one, one_div]
    rw [mul_sub, mul_inv_cancel₀ hσ0.ne']

/-- For a probability sequence `ρ`, the series `∑ ρᵢ f(i)` with the sharp-peak fitness. -/
private lemma hasSum_mul_sharpPeakFitness {ρ : ℕ → ℝ} (hρ : HasSum ρ 1) (σ : ℝ) :
    HasSum (fun i => ρ i * sharpPeakFitness σ i) (1 + (σ - 1) * ρ 0) := by
  convert hρ.add (hasSum_ite_eq 0 ((σ - 1) * ρ 0)) using 1
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [sharpPeakFitness_def]
    ring
  · simp [sharpPeakFitness_def, hi.ne']

private lemma hasSum_geom_fiber (hσ : 0 < σ) (c t : ℝ) (ht : Real.exp t < σ) :
    HasSum (fun n : ℕ => c * Real.exp (t * (n + 1)) / σ ^ (n + 1))
      (c * Real.exp t / (σ - Real.exp t)) := by
  set r := Real.exp t / σ with hr
  have hr0 : 0 ≤ r := div_nonneg (Real.exp_pos t).le hσ.le
  have hr1 : r < 1 := (div_lt_one hσ).2 ht
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (c * r)
  have hne : σ - Real.exp t ≠ 0 := by linarith
  convert h using 1
  · funext n
    have hσ' : σ ≠ 0 := hσ.ne'
    rw [show t * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * t by push_cast; ring, Real.exp_nat_mul, hr,
      div_pow]
    field_simp
    ring
  · rw [hr]
    field_simp

/-- **Generating function of the quasispecies distribution.** Let $\sigma > 1$, and let $a$ and
$X$ be real numbers with $e^{|aX|} < \sigma$. Write
$y(k) = (\sigma e^{-a} - 1) \frac{a^k}{k!} \sum_{h \ge 1} h^k \sigma^{-h}$ for
$k = 0, 1, 2, \dots$. Then the series $\sum_{k \ge 0} y(k) X^k$ converges, and

$$\sum_{k \ge 0} y(k) X^k = \frac{(\sigma e^{-a} - 1)\, e^{aX}}{\sigma - e^{aX}}.$$

Allowing every real $a$ is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Section 7, pp. 7–8)][cerf2016quasispecies] (not read; unverified). -/
theorem hasSum_quasispeciesLimit_mul_pow (hσ : 1 < σ) (a : ℝ) {X : ℝ}
    (hX : Real.exp |a * X| < σ) :
    HasSum (fun k => quasispeciesLimit σ a k * X ^ k)
      ((σ * Real.exp (-a) - 1) * Real.exp (a * X) / (σ - Real.exp (a * X))) := by
  have hσ0 : 0 < σ := by linarith
  have hfiber : ∀ (c' t' : ℝ) (n : ℕ),
      HasSum (fun k : ℕ => c' * ((t' * (n + 1)) ^ k / k.factorial) / σ ^ (n + 1))
        (c' * Real.exp (t' * (n + 1)) / σ ^ (n + 1)) := fun c' t' n => by
    have h := NormedSpace.expSeries_div_hasSum_exp (t' * ((n : ℝ) + 1))
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (h.mul_left c').div_const _
  set c := σ * Real.exp (-a) - 1 with hc
  set t := a * X with ht
  let G : ℕ × ℕ → ℝ := fun p => c * ((t * (p.1 + 1)) ^ p.2 / p.2.factorial) / σ ^ (p.1 + 1)
  -- absolute summability of the double series
  have hnorm : (fun p => ‖G p‖) =
      fun p : ℕ × ℕ => |c| * ((|t| * (p.1 + 1)) ^ p.2 / p.2.factorial) / σ ^ (p.1 + 1) := by
    funext p
    simp only [G, norm_div, norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos hσ0]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) + 1)]
  have hG : Summable G := by
    refine Summable.of_norm ?_
    rw [hnorm]
    refine (summable_prod_of_nonneg fun p => by positivity).2 ⟨fun n => ?_, ?_⟩
    · exact (hfiber |c| |t| n).summable
    · simp only [fun n => (hfiber |c| |t| n).tsum_eq]
      exact (hasSum_geom_fiber hσ0 |c| |t| hX).summable
  have hval : HasSum G (c * Real.exp t / (σ - Real.exp t)) := by
    have hfib := hG.hasSum.prod_fiberwise fun n => hfiber c t n
    have ht' : Real.exp t < σ := (Real.exp_le_exp.2 (le_abs_self t)).trans_lt hX
    rw [(hasSum_geom_fiber hσ0 c t ht').unique hfib]
    exact hG.hasSum
  have hswap : HasSum (G ∘ Equiv.prodComm ℕ ℕ) (c * Real.exp t / (σ - Real.exp t)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hval
  refine hswap.prod_fiberwise fun k => ?_
  have h := ((hasSum_peakSeries hσ k).mul_left (c * (a ^ k / k.factorial) * X ^ k))
  convert h using 1
  · funext n
    simp only [G, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, ht]
    rw [mul_pow, mul_pow]
    field_simp
  · rw [quasispeciesLimit_eq]
    ring

/-- The sum, against the Poisson weights, of the quasispecies weights. -/
private lemma convolution_quasispeciesLimit (hσ : 1 < σ) (a : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        quasispeciesLimit σ a i * (a ^ (k - i) / (k - i).factorial) =
      (σ * Real.exp (-a) - 1) * (a ^ k / k.factorial) * (σ * peakSeries σ k - 1) := by
  rw [← sum_choose_mul_peakSeries hσ k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hch : (k.choose i : ℝ) * i.factorial * (k - i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hpow : a ^ i * a ^ (k - i) = a ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
  rw [quasispeciesLimit_eq, ← hpow, ← hch]
  have hi0 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hki0 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have hc0 : (k.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  field_simp

/-- **The quasispecies distribution of the long-chain sharp-peak system.** Let $\sigma > 1$ and
$a \ge 0$ with $\sigma e^{-a} > 1$, and let $f(0) = \sigma$ and $f(k) = 1$ for $k \ge 1$. Call a
sequence $(\rho_k)_{k \ge 0}$ a stationary probability vector of the infinite class system if
$\rho_k \ge 0$ for every $k$, $\sum_{k \ge 0} \rho_k = 1$, and for every $k \ge 0$

$$\sum_{i=0}^{k} \rho_i f(i)\, e^{-a} \frac{a^{k-i}}{(k-i)!} =
\rho_k \sum_{i \ge 0} \rho_i f(i).$$

Then the quasispecies weights

$$y(k) = (\sigma e^{-a} - 1) \frac{a^k}{k!} \sum_{h \ge 1} \frac{h^k}{\sigma^h}, \qquad k \ge 0,$$

form a stationary probability vector, $y(0) = (\sigma e^{-a} - 1)/(\sigma - 1)$, and every
stationary probability vector $\rho$ with $\rho_0 > 0$ equals $y$.

Allowing $a = 0$ is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Section 6, pp. 6–7, and Section 7, pp. 7–8)][cerf2016quasispecies] (not read; unverified). -/
theorem isStationaryProb_quasispeciesLimit (hσ : 1 < σ) (ha : 0 ≤ a)
    (hth : 1 < σ * Real.exp (-a)) :
    IsStationaryProb (sharpPeakFitness σ) a (quasispeciesLimit σ a) ∧
      quasispeciesLimit σ a 0 = (σ * Real.exp (-a) - 1) / (σ - 1) ∧
      ∀ ρ, IsStationaryProb (sharpPeakFitness σ) a ρ → 0 < ρ 0 → ρ = quasispeciesLimit σ a := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  set c := σ * Real.exp (-a) - 1 with hc
  have hc0 : 0 < c := by linarith
  have hea : Real.exp a < σ := by
    have h := mul_lt_mul_of_pos_right hth (Real.exp_pos a)
    rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  have hy0 : quasispeciesLimit σ a 0 = c / (σ - 1) := by
    rw [quasispeciesLimit_eq, peakSeries_zero hσ]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    ring
  have hsum : HasSum (quasispeciesLimit σ a) 1 := by
    have h := hasSum_quasispeciesLimit_mul_pow hσ a (X := 1) (by rwa [mul_one, abs_of_nonneg ha])
    simp only [one_pow, mul_one] at h
    convert h using 1
    have hne : σ - Real.exp a ≠ 0 := by linarith
    rw [eq_div_iff hne, one_mul, sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one, one_mul]
  have hnonneg : ∀ k, 0 ≤ quasispeciesLimit σ a k := fun k => by
    rw [quasispeciesLimit_eq]
    exact mul_nonneg (mul_nonneg hc0.le (div_nonneg (pow_nonneg ha k) (Nat.cast_nonneg _)))
      (peakSeries_nonneg hσ k)
  have hmean : ∑' i, quasispeciesLimit σ a i * sharpPeakFitness σ i = σ * Real.exp (-a) := by
    rw [(hasSum_mul_sharpPeakFitness hsum σ).tsum_eq, hy0]
    field_simp
    ring
  have hfield : ∀ k, infiniteField (sharpPeakFitness σ) a (quasispeciesLimit σ a) k = 0 := by
    intro k
    rw [infiniteField, hmean]
    have hsplit : ∑ i ∈ Finset.range (k + 1), quasispeciesLimit σ a i * sharpPeakFitness σ i *
          (Real.exp (-a) * a ^ (k - i) / (k - i).factorial) =
        Real.exp (-a) * ∑ i ∈ Finset.range (k + 1),
            quasispeciesLimit σ a i * (a ^ (k - i) / (k - i).factorial) +
          (σ - 1) * quasispeciesLimit σ a 0 * (Real.exp (-a) * (a ^ k / k.factorial)) := by
      have hterm : ∀ i ∈ Finset.range (k + 1),
          quasispeciesLimit σ a i * sharpPeakFitness σ i *
              (Real.exp (-a) * a ^ (k - i) / (k - i).factorial) =
            Real.exp (-a) * (quasispeciesLimit σ a i * (a ^ (k - i) / (k - i).factorial)) +
              if i = 0 then (σ - 1) * quasispeciesLimit σ a 0 *
                (Real.exp (-a) * (a ^ k / k.factorial)) else 0 := fun i _ => by
        rw [sharpPeakFitness_def]
        split_ifs with h0
        · subst h0
          simp only [Nat.sub_zero]
          ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' (Finset.range (k + 1)) 0, ite_eq_left (Finset.mem_range.2 k.succ_pos)]
    rw [hsplit, convolution_quasispeciesLimit hσ a k, hy0, quasispeciesLimit_eq]
    field_simp
    ring
  have hstat : IsStationaryProb (sharpPeakFitness σ) a (quasispeciesLimit σ a) :=
    ⟨hnonneg, hsum, hfield⟩
  refine ⟨hstat, hy0, fun ρ hρ hρ0 => ?_⟩
  have hpos : ∀ k, 0 < sharpPeakFitness σ k := fun k => by
    rw [sharpPeakFitness_def]
    split_ifs <;> linarith
  have hlim : Tendsto (sharpPeakFitness σ) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [sharpPeakFitness_def, ite_eq_right (by omega)]
  have hrec : 0 ∈ recordSet (sharpPeakFitness σ) a := by
    refine ⟨by rwa [sharpPeakFitness_def, ite_eq_left rfl], fun j hj => ?_⟩
    rw [sharpPeakFitness_def, sharpPeakFitness_def, ite_eq_right (by omega), ite_eq_left rfl]
    exact hσ
  obtain ⟨_, -, huniq⟩ := existsUnique_isStationaryProb ha hpos hlim hrec
  rw [huniq ρ ⟨hρ, fun k hk => absurd hk (Nat.not_lt_zero k), hρ0⟩,
    huniq (quasispeciesLimit σ a) ⟨hstat, fun k hk => absurd hk (Nat.not_lt_zero k),
      by rw [hy0]; exact div_pos hc0 (by linarith)⟩]

/-- **Master weight of the quasispecies and the two-class equilibrium.** Let $\sigma > 1$ and $a$
be real numbers, and let

$$y(0) = (\sigma e^{-a} - 1) \sum_{h \ge 1} \sigma^{-h}$$

be the weight of class $0$ in the quasispecies distribution
$y(k) = (\sigma e^{-a} - 1) \frac{a^k}{k!} \sum_{h \ge 1} h^k \sigma^{-h}$, $k = 0, 1, 2, \dots$
(with $a^0 = 1$). In Eigen's model with two classes, where the master sequence has fitness
$\sigma$, every other sequence has fitness $1$ and $Q$, with $1/\sigma < Q < 1$, is the
probability of an error-free copy, the master frequency has the interior equilibrium
$x^* = (\sigma Q - 1)/(\sigma - 1)$. For every real $a$, $y(0)$ is this formula at $Q = e^{-a}$:

$$y(0) = \frac{\sigma e^{-a} - 1}{\sigma - 1}.$$

Allowing every real $a$ is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Section 6, pp. 6–7)][cerf2016quasispecies] (not read; unverified). -/
theorem quasispeciesLimit_zero_eq_masterEquilibrium (hσ : 1 < σ) (a : ℝ) :
    quasispeciesLimit σ a 0 =
      MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium σ (Real.exp (-a)) := by
  rw [quasispeciesLimit_eq, peakSeries_zero hσ,
    MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  ring

/-- **Error threshold of the long-chain sharp-peak system.** Let $\sigma > 1$ and $a \ge 0$, and
let $f(0) = \sigma$ and $f(k) = 1$ for $k \ge 1$. Call a sequence $(\rho_k)_{k \ge 0}$ a
stationary probability vector of the infinite class system if $\rho_k \ge 0$ for every $k$,
$\sum_{k \ge 0} \rho_k = 1$, and for every $k \ge 0$

$$\sum_{i=0}^{k} \rho_i f(i)\, e^{-a} \frac{a^{k-i}}{(k-i)!} =
\rho_k \sum_{i \ge 0} \rho_i f(i).$$

Then a stationary probability vector with positive master concentration $\rho_0 > 0$ exists if
and only if $\sigma e^{-a} > 1$.

Allowing $a = 0$ is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Section 6, pp. 6–7)][cerf2016quasispecies] (not read; unverified). -/
theorem exists_isStationaryProb_pos_iff (hσ : 1 < σ) (ha : 0 ≤ a) :
    (∃ ρ, IsStationaryProb (sharpPeakFitness σ) a ρ ∧ 0 < ρ 0) ↔ 1 < σ * Real.exp (-a) := by
  constructor
  · rintro ⟨ρ, ⟨-, hρ1, hρf⟩, hρ0⟩
    have h0 := hρf 0
    rw [infiniteField, (hasSum_mul_sharpPeakFitness hρ1 σ).tsum_eq] at h0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, sharpPeakFitness_def, ↓reduceIte,
      Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h0
    have h1 : ρ 0 * (σ * Real.exp (-a)) = ρ 0 * (1 + (σ - 1) * ρ 0) := by linear_combination h0
    have h2 := mul_left_cancel₀ hρ0.ne' h1
    nlinarith [mul_pos (sub_pos.2 hσ) hρ0]
  · intro hth
    obtain ⟨hstat, hy0, -⟩ := isStationaryProb_quasispeciesLimit hσ ha hth
    exact ⟨_, hstat, by rw [hy0]; exact div_pos (by linarith) (by linarith)⟩

/-- **Stirling-number form of the quasispecies distribution.** Let $\sigma > 1$, let $a$ be real,
let $k \ge 1$, and write $\left\{ {k \atop h} \right\}$ for the number of partitions of a $k$-set
into $h$ nonempty blocks (the Stirling numbers of the second kind). Then

$$(\sigma e^{-a} - 1) \frac{a^k}{k!} \sum_{h \ge 1} \frac{h^k}{\sigma^h} =
(\sigma e^{-a} - 1) \frac{a^k}{k!} \frac{\sigma}{\sigma - 1}
\sum_{h=1}^{k} \frac{h!\, \left\{ {k \atop h} \right\}}{(\sigma - 1)^h}.$$

The left side is the weight $y(k)$ of class $k$ in the quasispecies distribution.

Allowing every real $a$ is introduced here.

Source: [Raphaël Cerf and Joseba Dalmau, *The quasispecies distribution*
(Section 9, p. 11)][cerf2016quasispecies] (not read; unverified). -/
theorem quasispeciesLimit_eq_sum_stirlingSecond (hσ : 1 < σ) (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    quasispeciesLimit σ a k = (σ * Real.exp (-a) - 1) * (a ^ k / k.factorial) * (σ / (σ - 1)) *
      ∑ h ∈ Finset.Icc 1 k, (h.factorial * Nat.stirlingSecond k h : ℝ) / (σ - 1) ^ h := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have h2 : peakSeries σ k = ∑' i : ℕ, (i : ℝ) ^ k * σ⁻¹ ^ i := by
    unfold peakSeries
    congr 1
    funext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [zero_pow (by omega : k ≠ 0)]
    · simp [Nat.one_le_iff_ne_zero.2 hi.ne', div_eq_mul_inv, inv_pow]
  have hr : ‖σ⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_of_nonneg hσ0.le]
    exact inv_lt_one_of_one_lt₀ hσ
  have hS : peakSeries σ k = σ / (σ - 1) *
      ∑ h ∈ Finset.Icc 1 k, (h.factorial * Nat.stirlingSecond k h : ℝ) / (σ - 1) ^ h := by
    rw [h2, (hasSum_pow_mul_geometric_of_norm_lt_one k hr).tsum_eq,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), zero_add,
      Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hS0 : Nat.stirlingSecond (k' + 1) 0 = 0 := Nat.stirlingSecond_succ_zero k'
    simp only [hS0, Nat.cast_zero, zero_mul, zero_div, zero_add]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hσ' : σ ≠ 0 := hσ0.ne'
    rw [show (1 - σ⁻¹) = (σ - 1) / σ by field_simp, div_pow, inv_pow]
    field_simp
    ring
  rw [quasispeciesLimit_eq, hS]
  ring

end Domains.Biology.Dynamics.QuasispeciesDistribution
