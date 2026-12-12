/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainConductance
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolving sets and mixing without reversibility

A stationary walk supplies a vector of incoming-flow thresholds, but each set update uses
just one uniform variable. Integrating the threshold cells gives a stochastic matrix on
subsets. A weighted membership identity recovers the original matrix powers; neither this
identity nor preservation of expected stationary volume needs reversibility or laziness.

For the mixing estimate we use laziness: the lower and upper halves of the threshold
interval have opposite volume drifts of equal magnitude. Applying Cauchy–Schwarz on each
half bounds the expected square root of the smaller side after one update. Centered membership
indicators give pointwise and total-variation bounds without a reversible spectral decomposition.

Reference: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed., §17.4, pp. 249–253. B. Morris and Y. Peres, *Evolving sets, mixing
and heat kernel bounds*, Probab. Theory Related Fields 133 (2005), 245–266.
-/

noncomputable section
namespace MathlibExt.Probability.EvolvingSet
open MeasureTheory Finset Matrix Real
open MathlibExt.Probability.MarkovChainConductance (conductance)
open MathlibExt.Probability.MarkovMixing (tvDist)

variable {N : ℕ} (P : StochasticMatrix N) (w : Fin (N + 1) → ℝ)
local notation "V" => Fin (N + 1)

private abbrev mass (w : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) := ∑ x ∈ S, w x

/-- **Inflow threshold for an evolving set.** Divide the weighted flow from $S$ into $y$
by the weight of $y$; when that weight is zero the quotient is $0$ by Lean's convention. With
strictly positive stationary weights this is the probability that the previous state was in $S$
given the current state $y$, not an outgoing transition from $y$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed.,
[§17.4, (17.13), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266),
after B. Morris and Y. Peres, *Evolving sets, mixing and heat kernel bounds* (2005). -/
@[expose] public def inflow (S : Finset V) (y : V) : ℝ := (∑ x ∈ S, w x * P.prob x y) / w y

/-- **Evolving set at a shared threshold.** Retain all vertices whose inflow threshold
is at least $u$. All membership tests use the same $u$; ties are retained together.

Source: Levin and Peres,
[§17.4, (17.13), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266). -/
@[expose] public def update (S : Finset V) (u : ℝ) : Finset V :=
  univ.filter fun y ↦ u ≤ inflow P w S y

/-- **Evolving-set transition.** The entry $K(S,T)$ is the length of the set of shared
thresholds in $(0,1]$ taking $S$ to $T$. Removing the zero endpoint does not change the
uniform law, including for the empty starting set.

Source: Levin and Peres,
[§17.4, (17.13)–(17.14), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266). -/
@[expose] public def kernel : Matrix (Finset V) (Finset V) ℝ := fun S T ↦
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (update P w S ⁻¹' {T})

private abbrev band (a b : ℝ) (S T : Finset V) :=
  (volume.restrict (Set.Ioc a b)).real (update P w S ⁻¹' {T})

private lemma meas_fiber (S T : Finset V) : MeasurableSet (update P w S ⁻¹' {T}) := by
  have e : update P w S ⁻¹' {T} =
      ⋂ y, (if y ∈ T then Set.Iic (inflow P w S y) else Set.Ioi (inflow P w S y)) := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, update,
      mem_filter, mem_univ, true_and, Set.mem_iInter]
    apply forall_congr'; intro y; by_cases h : y ∈ T <;> simp [h]
  rw [e]; exact MeasurableSet.iInter fun y ↦ by split_ifs <;> measurability

/-- **Length of an evolving-set transition cell.** Let $L$ be the maximum of zero and all
excluded thresholds, and $H$ the minimum of one and all included thresholds. The exact cell
is $(L,H]$ and has probability $\max(H-L,0)$. This clipping applies even when both groups
are nonempty. Tied thresholds cannot be split with positive probability.

Source: finite atom formula derived here from Levin and Peres,
[§17.4, (17.13), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266). -/
public theorem kernel_entry (S T : Finset V) :
    let lo := insert 0 (Tᶜ.image (inflow P w S))
    let hi := insert 1 (T.image (inflow P w S))
    kernel P w S T = max (hi.min' (insert_nonempty ..) - lo.max' (insert_nonempty ..)) 0 := by
  intro lo hi
  unfold kernel; rw [measureReal_restrict_apply (meas_fiber P w S T)]
  suffices cell : update P w S ⁻¹' {T} ∩ Set.Ioc 0 1 =
      Set.Ioc (lo.max' (insert_nonempty ..)) (hi.min' (insert_nonempty ..))
    by rw [cell, volume_real_Ioc]
  ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc,
    Finset.ext_iff, update, mem_filter, mem_univ, true_and]
  have upper : u ≤ hi.min' (insert_nonempty ..) ↔ u ≤ 1 ∧ ∀ y ∈ T, u ≤ inflow P w S y := by
    simp [hi, Finset.le_min'_iff]
  have lower : lo.max' (insert_nonempty ..) < u ↔ 0 < u ∧ ∀ y ∉ T, inflow P w S y < u := by
    simp [lo, Finset.max'_lt_iff]
  rw [upper, lower]; constructor
  · rintro ⟨mem, a, b⟩
    exact ⟨⟨a, fun y hy ↦ lt_of_not_ge (fun h ↦ hy ((mem y).mp h))⟩, b, fun y hy ↦ (mem y).mpr hy⟩
  · rintro ⟨⟨a, out⟩, b, inside⟩
    refine ⟨fun y ↦ ⟨fun h ↦ by_contra (fun bad ↦ (out y bad).not_ge h), inside y⟩, a, b⟩

private lemma band_sum {a b : ℝ} (ab : a ≤ b) (S : Finset V) : ∑ T, band P w a b S T = b - a := by
  have h := sum_measureReal_preimage_singleton (μ := volume.restrict (Set.Ioc a b)) univ
    (fun T _ ↦ meas_fiber P w S T) (fun _ _ ↦ measure_ne_top _ _)
  rw [coe_univ, Set.preimage_univ, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le ab] at h
  exact h
private lemma band_mem (a b : ℝ) (S : Finset V) (y : V) :
    ∑ T : Finset V, (if y ∈ T then band P w a b S T else 0) =
      max (min b (inflow P w S y) - a) 0 := by
  let μ := volume.restrict (Set.Ioc a b)
  rw [← sum_filter]
  have h := sum_measureReal_preimage_singleton (μ := μ)
    (univ.filter fun T : Finset V ↦ y ∈ T)
    (fun T _ ↦ meas_fiber P w S T) (fun _ _ ↦ measure_ne_top _ _)
  rw [show update P w S ⁻¹' ↑(univ.filter fun T : Finset V ↦ y ∈ T) = Set.Iic (inflow P w S y)
    by ext; simp [update]] at h
  change _ = (volume.restrict (Set.Ioc a b)).real _ at h
  rw [measureReal_restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioc_inter_Iic,
    Real.volume_real_Ioc] at h
  exact h
private lemma split_band (S T : Finset V) :
    kernel P w S T = band P w 0 (1 / 2) S T + band P w (1 / 2) 1 S T := by
  let E := update P w S ⁻¹' {T}; let I (a b : ℝ) := E ∩ Set.Ioc a b
  simp only [kernel, band, measureReal_restrict_apply (meas_fiber P w S T)]
  change volume.real (I 0 1) = _
  have eq : I 0 1 = I 0 (1 / 2) ∪ I (1 / 2) 1 := by
    unfold I; rw [← Set.inter_union_distrib_left,
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  have dis : Disjoint (I 0 (1 / 2)) (I (1 / 2) 1) :=
    (Set.Ioc_disjoint_Ioc_of_le le_rfl).mono Set.inter_subset_right Set.inter_subset_right
  rw [eq]; exact measureReal_union dis ((meas_fiber P w S T).inter measurableSet_Ioc)
    (ne_top_of_le_ne_top (measure_Ioc_lt_top.ne) (measure_mono Set.inter_subset_right))
    (ne_top_of_le_ne_top (measure_Ioc_lt_top.ne) (measure_mono Set.inter_subset_right))

variable (pos : ∀ x, 0 < w x) (stat : ∀ y, ∑ x, w x * P.prob x y = w y)
include pos stat in
private lemma bounds (S : Finset V) (y : V) : 0 ≤ inflow P w S y ∧ inflow P w S y ≤ 1 := by
  have nn x := mul_nonneg (pos x).le (P.nonneg x y)
  refine ⟨div_nonneg (sum_nonneg fun i _ ↦ nn i) (pos y).le, (div_le_one (pos y)).mpr ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ ↦ nn x)).trans_eq (stat y)

/-- **The evolving-set kernel is stochastic.** Its nonnegative entries sum to one in
every row since the shared threshold belongs to exactly one transition event.

Source: Levin and Peres,
[§17.4, (17.13), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266). -/
public theorem stochastic : kernel P w ∈ Matrix.rowStochastic ℝ (Finset V) :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ measureReal_nonneg,
    fun S ↦ by simpa only [kernel, band, sub_zero] using band_sum P w zero_le_one S⟩

include pos stat in
/-- **One-step membership law.** From an arbitrary starting set, the probability that
$y$ belongs to the next set is its incoming flow divided by its positive stationary
weight. This gives the marginals, not independent membership tests.

Source: Levin and Peres,
[§17.4, (17.14), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266). -/
public theorem membership_step (S : Finset V) (y : V) :
    ∑ T : Finset V, (if y ∈ T then kernel P w S T else 0) = inflow P w S y := by
  have h := band_mem P w 0 1 S y
  simpa only [kernel, band, min_eq_right (bounds P w pos stat S y).2, sub_zero,
    max_eq_left (bounds P w pos stat S y).1] using h

private def link (w : Fin (N + 1) → ℝ) : Matrix (Finset (Fin (N + 1))) (Fin (N + 1)) ℝ :=
  fun S y ↦ if y ∈ S then w y else 0
include pos stat in
private lemma intertwines : kernel P w * link w = link w * P.toMatrix := by
  ext S y; simp only [Matrix.mul_apply, link, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [← sum_filter, ← sum_mul]
  have h := membership_step P w pos stat S y; rw [← sum_filter] at h
  rw [h, inflow, div_mul_cancel₀ _ (pos y).ne', ← sum_filter]; simp [StochasticMatrix.toMatrix]
include pos stat in
private lemma powers (t : ℕ) : kernel P w ^ t * link w = link w * P.toMatrix ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_assoc, intertwines P w pos stat, ← Matrix.mul_assoc,
      ih, Matrix.mul_assoc, ← pow_succ]

include pos stat in
/-- **Vertex transition probabilities from evolving sets.** Starting the evolving set at
$\{x\}$, its probability of containing $y$ at time $t$, multiplied by $\pi(y)$, equals
$\pi(x)P^t(x,y)$. Strictly positive stationary weights suffice; no symmetry is assumed.

Source: Levin and Peres,
[Lemma 17.12, (17.15), p. 250](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266),
after Morris and Peres (2005). -/
public theorem membership_power (t : ℕ) (x y : V) :
    (∑ T : Finset V, if y ∈ T then (kernel P w ^ t) {x} T else 0) * w y =
      w x * (P.toMatrix ^ t) x y := by
  have h := congrFun (congrFun (powers P w pos stat t) {x}) y
  simpa [Matrix.mul_apply, link, mul_ite, ite_mul, sum_mul, mem_singleton] using h

private lemma weighted_mem (r : Finset V → ℝ) :
    ∑ T, r T * mass w T = ∑ y, w y * ∑ T : Finset V, if y ∈ T then r T else 0 := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun y (T : Finset V) ↦ if y ∈ T then w y * r T else 0)]
  apply sum_congr rfl; intro T _; rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [mul_comm]
private lemma sum_inflow (S : Finset V) (pos : ∀ x, 0 < w x) :
    ∑ y, w y * inflow P w S y = mass w S := by
  have e y : w y * inflow P w S y = ∑ x ∈ S, w x * P.prob x y := by
    unfold inflow; field_simp [(pos y).ne']
  simp_rw [e]; rw [sum_comm]; simp_rw [← Finset.mul_sum, P.row_sum, mul_one]
include pos stat in
private lemma mass_step (S : Finset V) : ∑ T, kernel P w S T * mass w T = mass w S := by
  rw [weighted_mem]; simp_rw [membership_step P w pos stat]; exact sum_inflow P w S pos

private abbrev flow (S : Finset V) := ∑ y ∈ Sᶜ, w y * inflow P w S y
include pos in
private lemma flow_cond (S : Finset V) : conductance P.prob w S = flow P w S / mass w S := by
  unfold conductance flow; congr 1; rw [sum_comm]; apply sum_congr rfl
  intro y _; unfold inflow; field_simp [(pos y).ne']
include pos stat in
private lemma complement_threshold (S : Finset V) (y : V) :
    inflow P w Sᶜ y = 1 - inflow P w S y := by
  have h := sum_add_sum_compl S (fun x ↦ w x * P.prob x y); rw [stat y] at h
  unfold inflow; field_simp [(pos y).ne']; linarith
include pos stat in
private lemma flow_compl (S : Finset V) : flow P w Sᶜ = flow P w S := by
  have h := sum_add_sum_compl S (fun y ↦ w y * inflow P w S y); rw [sum_inflow P w S pos] at h
  simp only [flow, compl_compl, complement_threshold P w pos stat, mul_sub, mul_one,
    sum_sub_distrib]
  exact sub_eq_of_eq_add (by linarith only [h])

variable (lazy : ∀ y, 1 / 2 ≤ P.prob y y)
include pos lazy in
private lemma half_mem {S : Finset V} {y : V} (hy : y ∈ S) : 1 / 2 ≤ inflow P w S y := by
  apply (le_div_iff₀ (pos y)).mpr
  exact (mul_le_mul_of_nonneg_right (lazy y) (pos y).le).trans
    ((mul_comm _ _).le.trans (single_le_sum (f := fun x ↦ w x * P.prob x y)
      (fun x _ ↦ mul_nonneg (pos x).le (P.nonneg _ _)) hy))
include pos stat lazy in
private lemma half_means (S : Finset V) :
    (∑ T, band P w 0 (1 / 2) S T * mass w T) = mass w S / 2 + flow P w S ∧
    (∑ T, band P w (1 / 2) 1 S T * mass w T) = mass w S / 2 - flow P w S := by
  have low : ∑ T, band P w 0 (1 / 2) S T * mass w T = mass w S / 2 + flow P w S := by
    rw [weighted_mem]; simp_rw [band_mem, sub_zero]
    rw [← sum_add_sum_compl S]; congr 1
    · simp_rw [div_eq_mul_inv, mass, sum_mul]; apply sum_congr rfl; intro y hy
      have h := half_mem P w pos lazy hy; rw [div_eq_mul_inv] at h
      rw [min_eq_left h, max_eq_left (by norm_num)]; norm_num
    · apply sum_congr rfl; intro y hy
      have half := half_mem P w pos lazy hy; rw [complement_threshold P w pos stat] at half
      rw [min_eq_right (by linarith), max_eq_left (bounds P w pos stat S y).1]
  have whole := mass_step P w pos stat S; simp_rw [split_band, add_mul, sum_add_distrib] at whole
  exact ⟨low, by linarith only [low, whole]⟩

include pos stat lazy in
/-- **Expected volume of an evolving set on each half of the threshold interval.** For strictly
positive stationary weights and a lazy chain the two unnormalized expectations over the lower and
upper halves of $(0,1]$ are respectively $\pi(S)/2+Q(S,S^c)$ and $\pi(S)/2-Q(S,S^c)$. Each half has
probability one half. In particular their sum is $\pi(S)$, not a function of the size of the state
space.

Source: Levin and Peres,
Lemma 17.14,
[(17.23)–(17.24), pp. 251–252](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=267). -/
public theorem lazy_half_volumes (S : Finset V) :
    let q := ∑ y ∈ Sᶜ, w y * inflow P w S y
    let H (a b : ℝ) := ∑ T : Finset V,
      (volume.restrict (Set.Ioc a b)).real (update P w S ⁻¹' {T}) * (∑ y ∈ T, w y)
    H 0 (1 / 2) = (∑ y ∈ S, w y) / 2 + q ∧ H (1 / 2) 1 = (∑ y ∈ S, w y) / 2 - q :=
    half_means P w pos stat lazy S

/-- **Square root of the smaller side.** Take the square root of the smaller of the masses
of a set and its complement. For positive weights the potential vanishes precisely at the
empty set and the whole space. With strictly positive *stationary* weights these sets are
absorbing for the evolving-set chain.

Source: Levin and Peres,
[§17.4, (17.25), p. 252](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=268). -/
@[expose] public def rootMass (S : Finset V) : ℝ := √(min (∑ y ∈ S, w y) (∑ y ∈ Sᶜ, w y))

private lemma sqrt_pair {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) :
    (√(1 + 2 * a)+√(1 - 2 * a)) / 2 ≤ 1 - a ^ 2 / 2 := by
  let u := √(1 + 2 * a); let v := √(1 - 2 * a)
  have hu : u ^ 2 = 1 + 2 * a := sq_sqrt (by linarith)
  have hv : v ^ 2 = 1 - 2 * a := sq_sqrt (by linarith)
  have p : (u * v) ^ 2 = 1 - 4 * a ^ 2 := by rw [mul_pow, hu, hv]; ring
  have q : u * v ≤ 1 - 2 * a ^ 2 := by
    have pos : 0 ≤ 1 - 2 * a ^ 2 := by nlinarith [mul_nonneg a0 (sub_nonneg.mpr a1)]
    apply le_of_sq_le_sq _ pos; rw [p]; nlinarith [sq_nonneg (a ^ 2)]
  change (u + v) / 2 ≤ _; apply le_of_sq_le_sq _ (by nlinarith [mul_nonneg a0 (sub_nonneg.mpr a1)])
  nlinarith [sq_nonneg (a ^ 2)]

private lemma half_sqrt {ι : Type*} [Fintype ι] (p g F : ι → ℝ) (pn : ∀ i, 0 ≤ p i)
    (gn : ∀ i, 0 ≤ g i)
    (le : ∀ i, F i ≤ √(g i)) (total : ∑ i, p i = 1 / 2) :
    ∑ i, p i * F i ≤ √((∑ i, p i * g i) / 2) := by
  have cs := Real.sum_sqrt_mul_sqrt_le (f := p) (g := fun i ↦ p i * g i) univ pn
    (fun i ↦ mul_nonneg (pn i) (gn i))
  have eq i : √(p i) * √(p i * g i) = p i * √(g i) := by
    rw [Real.sqrt_mul (pn i), ← mul_assoc, Real.mul_self_sqrt (pn i)]
  simp_rw [eq] at cs; rw [total, ← Real.sqrt_mul (by norm_num)] at cs
  exact (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (le i) (pn i))).trans
    (cs.trans_eq (by congr 1; ring))

private lemma shrink {d q phi : ℝ} (hd : 0 < d) (qpos : 0 ≤ q) (qcap : q ≤ d / 2)
    (hp : 0 ≤ phi) (cut : phi ≤ q / d) :
    √((d / 2 + q) / 2)+√((d / 2 - q) / 2) ≤ (1 - phi ^ 2 / 2) * √d := by
  let a := q / d
  have a0 : 0 ≤ a := div_nonneg qpos hd.le
  have a1 : a ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
  have za : d * a = q := by dsimp [a]; field_simp
  have e₁ : (d / 2 + q) / 2 = d * (1 + 2 * a) / 4 := by linarith only [za]
  have e₂ : (d / 2 - q) / 2 = d * (1 - 2 * a) / 4 := by linarith only [za]
  rw [e₁, e₂, Real.sqrt_div (mul_nonneg hd.le (by linarith)),
    Real.sqrt_div (mul_nonneg hd.le (by linarith)), Real.sqrt_mul hd.le, Real.sqrt_mul hd.le]
  norm_num
  have h := mul_le_mul_of_nonneg_right (sqrt_pair a0 a1) (Real.sqrt_nonneg d)
  have k := mul_le_mul_of_nonneg_right
    (show 1 - a ^ 2 / 2 ≤ 1 - phi ^ 2 / 2 by nlinarith [sq_le_sq' (by linarith : -a ≤ phi) cut])
    (Real.sqrt_nonneg d)
  nlinarith only [h, k]

variable (norm : ∑ x, w x = 1)
include norm in
private lemma complement_mass (S : Finset V) : mass w Sᶜ = 1 - mass w S := by
  have h := sum_add_sum_compl S w; rw [norm] at h; linarith only [h]
include pos in
private lemma mass_nn (S : Finset V) : 0 ≤ mass w S := sum_nonneg fun i _ ↦ (pos i).le
include pos norm in
private lemma mass_le (S : Finset V) : mass w S ≤ 1 := by
  have h := mass_nn w pos Sᶜ; rw [complement_mass w norm] at h; linarith

variable {phi : ℝ} (hp : 0 ≤ phi)
  (iso : ∀ S : Finset (Fin (N + 1)), 0 < ∑ x ∈ S, w x → (∑ x ∈ S, w x) ≤ 1 / 2 →
    phi ≤ conductance P.prob w S)

include pos stat lazy norm hp iso in
/-- **One-step contraction of the smaller-side potential.** Suppose $P$ is lazy with
positive stationary probability weights, and every set of positive mass at most one
half has conductance at least $\phi\ge0$. The expected next smaller-side potential is
at most $(1-\phi^2/2)$ times its current value, including at either absorbing set.

Source: Levin and Peres,
[Lemma 17.16, (17.26), p. 252](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=268),
using the half-threshold identities of Lemma 17.14. -/
public theorem root_contraction (S : Finset V) :
    ∑ T, kernel P w S T * rootMass w T ≤ (1 - phi ^ 2 / 2) * rootMass w S := by
  let L := band P w 0 (1 / 2) S
  let H := band P w (1 / 2) 1 S
  let q := flow P w S
  have halves := half_means P w pos stat lazy S
  have lsum : ∑ T, L T = 1 / 2 := by
    simpa [L] using band_sum P w (a := 0) (b := 1 / 2) (by norm_num) S
  have hsum : ∑ T, H T = 1 / 2 := by
    have e := band_sum P w (a := 1 / 2) (b := 1) (by norm_num) S
    exact e.trans (by norm_num)
  have qp : 0 ≤ q := sum_nonneg (fun y _ ↦ mul_nonneg (pos y).le (bounds P w pos stat S y).1)
  have base (A : Finset V) (small : mass w A ≤ 1 / 2) (same : flow P w A = q)
      (cap : q ≤ mass w A / 2) :
      √((mass w A / 2 + q) / 2)+√((mass w A / 2 - q) / 2) ≤ (1 - phi ^ 2 / 2) * √(mass w A) := by
    rcases (mass_nn w pos A).eq_or_lt with zero|h
    · rw [← zero] at cap ⊢
      have qz : q = 0 := by linarith
      simp [qz]
    · apply shrink h qp cap hp; rw [← same, ← flow_cond P w pos]; exact iso A h small
  have means (g : Finset V → ℝ) (nn : ∀ T, 0 ≤ g T) (dom : ∀ T, rootMass w T ≤ √(g T)) :
      ∑ T, kernel P w S T * rootMass w T ≤ √((∑ T, L T * g T) / 2)+√((∑ T, H T * g T) / 2) := by
    simp_rw [split_band, add_mul, sum_add_distrib]
    apply add_le_add (half_sqrt L g _ (fun _ ↦ measureReal_nonneg) nn dom lsum)
      (half_sqrt H g _ (fun _ ↦ measureReal_nonneg) nn dom hsum)
  by_cases small : mass w S ≤ mass w Sᶜ
  · have h := means (mass w) (mass_nn w pos) (fun T ↦ sqrt_le_sqrt (min_le_left ..))
    rw [show (∑ T, L T * mass w T) = mass w S / 2 + q from halves.1,
      show (∑ T, H T * mass w T) = mass w S / 2 - q from halves.2] at h
    change _ ≤ _ * √(min (mass w S) (mass w Sᶜ)); rw [min_eq_left small]
    have cap := sum_nonneg (s := univ) (fun T _ ↦ mul_nonneg (show 0 ≤ H T from measureReal_nonneg)
      (mass_nn w pos T))
    rw [show (∑ T, H T * mass w T) = _ from halves.2] at cap
    rw [complement_mass w norm] at small; exact h.trans (base S (by linarith) rfl (by linarith))
  · have flip (r : Finset V → ℝ) (sum : ∑ T, r T = 1 / 2) :
        ∑ T, r T * mass w Tᶜ = 1 / 2 - ∑ T, r T * mass w T := by
      simp_rw [complement_mass w norm, mul_sub, mul_one, sum_sub_distrib, sum]
    have low : ∑ T, L T * mass w Tᶜ = mass w Sᶜ / 2 - q := by
      rw [flip L lsum, show (∑ T, L T * mass w T) = _ from halves.1,
        complement_mass w norm]; ring
    have high : ∑ T, H T * mass w Tᶜ = mass w Sᶜ / 2 + q := by
      rw [flip H hsum, show (∑ T, H T * mass w T) = _ from halves.2,
        complement_mass w norm]; ring
    have h := means (fun T ↦ mass w Tᶜ) (fun T ↦ mass_nn w pos _)
      (fun T ↦ sqrt_le_sqrt (min_le_right ..))
    rw [low, high, add_comm (√((mass w Sᶜ / 2 - q) / 2))] at h
    change _ ≤ _ * √(min (mass w S) (mass w Sᶜ)); rw [min_eq_right (le_of_not_ge small)]
    have cap := sum_nonneg (s := univ) (fun T _ ↦ mul_nonneg (show 0 ≤ L T from measureReal_nonneg)
      (mass_nn w pos Tᶜ))
    rw [low] at cap
    apply h.trans (base Sᶜ _ (flow_compl P w pos stat S) (by linarith))
    rw [complement_mass w norm] at small ⊢; linarith

include pos stat in
/-- **Evolving-set volume is preserved in mean.** At every time the expected stationary
mass of the evolving set is its starting mass. The one-step case is the martingale
transition identity for this Markov chain on subsets. No laziness is needed.

Source: Levin and Peres,
[Lemma 17.13, pp. 250–251](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=266). -/
public theorem expected_volume (t : ℕ) (S : Finset V) :
    (∑ T, (kernel P w ^ t) S T * (∑ x ∈ T, w x)) = ∑ x ∈ S, w x := by
  have step : kernel P w *ᵥ mass w = mass w := funext (mass_step P w pos stat)
  have pow (k : ℕ) : (kernel P w ^ k) *ᵥ mass w = mass w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, step, ih]
  exact congrFun (pow t) S

include pos stat lazy norm hp iso in
private lemma root_power (small : phi ≤ 1 / 2) (t : ℕ) (S : Finset V) :
    ∑ T, (kernel P w ^ t) S T * rootMass w T ≤ (1 - phi ^ 2 / 2) ^ t * rootMass w S := by
  let K := kernel P w; let r := 1 - phi ^ 2 / 2
  induction t with
  | zero => simp [Matrix.one_apply, ite_mul]
  | succ t ih =>
    have non := (mem_rowStochastic_iff_sum.mp
      ((Matrix.rowStochastic ℝ (Finset V)).pow_mem (stochastic P w) t)).1
    have e : ∑ T, (K ^ (t + 1)) S T * rootMass w T =
        ∑ U, (K ^ t) S U * ∑ T, K U T * rootMass w T := by
      rw [pow_succ]; simp_rw [Matrix.mul_apply, sum_mul, Finset.mul_sum, mul_assoc]; rw [sum_comm]
    change _ ≤ r ^ (t + 1) * rootMass w S; rw [e]
    calc
      _ ≤ ∑ U, (K ^ t) S U * (r * rootMass w U) :=
        sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_left
          (root_contraction P w pos stat lazy norm hp iso U) (non _ _)
      _ = r * ∑ U, (K ^ t) S U * rootMass w U := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := by
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_left ih (show 0 ≤ r by
          dsimp [r]; nlinarith [mul_nonneg hp (sub_nonneg.mpr small)])).trans_eq (by ring)

private lemma weighted_side {p a b : ℝ} (pn : 0 ≤ p) (pa : p ≤ a) (a1 : a ≤ 1)
    (bn : 0 ≤ b) (b1 : b ≤ 1) :
    √p * b ≤ √(min a b) := by
  apply Real.le_sqrt_of_sq_le; rw [mul_pow, sq_sqrt pn]; apply le_min
  · exact (mul_le_of_le_one_right pn (by nlinarith [mul_nonneg bn (sub_nonneg.mpr b1)])).trans pa
  · exact (mul_le_of_le_one_left (sq_nonneg b) (pa.trans a1)).trans
      (by nlinarith [mul_nonneg bn (sub_nonneg.mpr b1)])
include pos norm in
private lemma score (T : Finset V) (y : V) :
    √(w y) * |(if y ∈ T then (1 : ℝ) else 0) - mass w T| ≤ rootMass w T := by
  by_cases hy : y ∈ T
  · rw [ite_eq_left hy, ← complement_mass w norm, abs_of_nonneg (mass_nn w pos _)]
    exact weighted_side (pos y).le (single_le_sum (fun i _ ↦ (pos i).le) hy)
      (mass_le w pos norm T) (mass_nn w pos Tᶜ) (mass_le w pos norm Tᶜ)
  · rw [ite_eq_right hy, zero_sub, abs_neg, abs_of_nonneg (mass_nn w pos _)]
    unfold rootMass; rw [min_comm]
    exact weighted_side (pos y).le (single_le_sum (fun i _ ↦ (pos i).le) (mem_compl.mpr hy))
      (mass_le w pos norm Tᶜ) (mass_nn w pos T) (mass_le w pos norm T)

include pos stat lazy norm hp iso in
/-- **Pointwise mixing by evolving sets.** For a lazy finite Markov chain with positive
stationary probability weights and a lower conductance bound $0\le\phi\le1/2$ on all
sets of mass in $(0,1/2]$, the relative error at $y$ from start $x$ after $t$ steps
is at most $(1-\phi^2/2)^t/\sqrt{\pi(x)\pi(y)}$. No reversibility is assumed.

Source: Levin and Peres,
Theorem 17.10 and
[(17.31), pp. 249–253](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=265),
crediting Morris and Peres (2005); the endpoint-dependent prefactor is derived here by
bounding the centered membership indicator before taking expectations. -/
public theorem relative_mixing (small : phi ≤ 1 / 2) (t : ℕ) (x y : V) :
    |(P.toMatrix ^ t) x y / w y - 1| ≤ (1 - phi ^ 2 / 2) ^ t / √(w x * w y) := by
  let p := fun T : Finset V ↦ (kernel P w ^ t) {x} T
  let F := fun T : Finset V ↦ (if y ∈ T then (1 : ℝ) else 0) - mass w T
  let E := ∑ T, p T * F T
  let r := (1 - phi ^ 2 / 2) ^ t
  have rn : 0 ≤ r := pow_nonneg (by nlinarith [mul_nonneg hp (sub_nonneg.mpr small)]) _
  have pn (T) : 0 ≤ p T := (Matrix.mem_rowStochastic_iff_sum.mp
    ((Matrix.rowStochastic ℝ (Finset V)).pow_mem (stochastic P w) t)).1 _ _
  have eq : E * w y = w x * ((P.toMatrix ^ t) x y - w y) := by
    dsimp only [E, p, F]
    simp_rw [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sub_mul,
      membership_power P w pos stat, expected_volume P w pos stat]
    simp
  have hx : rootMass w {x} ≤ √(w x) := sqrt_le_sqrt ((min_le_left ..).trans_eq (sum_singleton ..))
  have dom : √(w y) * |E| ≤ r * √(w x) := by
    calc
      _ ≤ √(w y) * ∑ T, |p T * F T| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (sqrt_nonneg _)
      _ ≤ ∑ T, p T * rootMass w T := by
        rw [Finset.mul_sum]; apply sum_le_sum; intro T _
        rw [abs_mul, abs_of_nonneg (pn T), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (score w pos norm T y) (pn T)
      _ ≤ _ := (root_power P w pos stat lazy norm hp iso small t {x}).trans
        (mul_le_mul_of_nonneg_left hx rn)
  have rx := sqrt_pos.mpr (pos x); have ry := sqrt_pos.mpr (pos y)
  have ae := congrArg abs eq; rw [abs_mul, abs_mul, abs_of_pos (pos y), abs_of_pos (pos x)] at ae
  have weighted : √(w x) * |(P.toMatrix ^ t) x y - w y| ≤ √(w y) * r := by
    apply le_of_mul_le_mul_left (a := √(w x)) _ rx
    calc
      _ = w x * |(P.toMatrix ^ t) x y - w y| := by rw [← mul_assoc, mul_self_sqrt (pos x).le]
      _ = |E| * w y := ae.symm
      _ = √(w y) * (√(w y) * |E|) := by rw [← mul_assoc, mul_self_sqrt (pos y).le, mul_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_left dom ry.le).trans_eq (by ring)
  rw [show (P.toMatrix ^ t) x y / w y - 1 = ((P.toMatrix ^ t) x y - w y) / w y
    by field_simp [(pos y).ne'], abs_div, abs_of_pos (pos y),
    sqrt_mul (pos x).le, div_le_div_iff₀ (pos y) (mul_pos rx ry)]
  calc
    _ = (√(w x) * |(P.toMatrix ^ t) x y - w y|) * √(w y) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right weighted ry.le).trans_eq
      (by rw [mul_comm (√(w y)) r, mul_assoc, mul_self_sqrt (pos y).le])

include pos stat lazy norm hp iso in
/-- **Total-variation mixing without detailed balance.** With a lower bound $m>0$ on
every stationary mass and conductance at least $\phi\in[0,1/2]$ for each nonempty set
of mass at most $1/2$, total variation from each start after $t$ steps is at most
$(1-\phi^2/2)^t/(2m)$. The chain need only be lazy and stationary, not reversible.

Source: Levin and Peres,
[§17.4, (17.31), p. 253](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=269);
the factor $1/2$ comes from summing the pointwise bound using the half-sum convention. -/
public theorem tv_mixing (small : phi ≤ 1 / 2) {m : ℝ} (hm : 0 < m) (lower : ∀ z, m ≤ w z)
    (t : ℕ) (x : V) :
    tvDist ((P.toMatrix ^ t) x) w ≤ (1 - phi ^ 2 / 2) ^ t / (2 * m) := by
  let r := (1 - phi ^ 2 / 2) ^ t
  have rn : 0 ≤ r := pow_nonneg (by nlinarith [mul_nonneg hp (sub_nonneg.mpr small)]) _
  have cmp y : |(P.toMatrix ^ t) x y - w y| ≤ r / m * w y := by
    have sqrtlo : m ≤ √(w x * w y) := by
      apply Real.le_sqrt_of_sq_le; rw [sq]
      exact mul_le_mul (lower x) (lower y) hm.le (pos x).le
    have h := (relative_mixing P w pos stat lazy norm hp iso small t x y).trans
      (div_le_div_of_nonneg_left rn hm sqrtlo)
    rw [show (P.toMatrix ^ t) x y / w y - 1 = ((P.toMatrix ^ t) x y - w y) / w y
      by field_simp [(pos y).ne'], abs_div, abs_of_pos (pos y)] at h
    exact (div_le_iff₀ (pos y)).mp h
  unfold tvDist; change _ ≤ r / (2 * m)
  calc
    _ ≤ 1 / 2 * ∑ y, r / m * w y :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ cmp y) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, norm]; ring

include pos stat lazy norm hp iso in
/-- **A time sufficient for mixing.** Let a finite lazy chain have stationary probability
weights at least $m>0$, and suppose each set of mass in $(0,1/2]$ has conductance at least
$\phi\in[0,1/2]$. For $\varepsilon>0$, every row at integer time $t$ is within $\varepsilon$ of
stationarity in total variation if $\log(1/(\varepsilon m))\le t\phi^2/2$.

Source: Levin and Peres,
[Theorem 17.10, pp. 249, 253](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=265),
after Morris and Peres (2005). -/
public theorem tv_le_of_time (small : phi ≤ 1 / 2) {m ε : ℝ} (hm : 0 < m) (lower : ∀ z, m ≤ w z)
    (he : 0 < ε) (t : ℕ) (ht : log (1 / (ε * m)) ≤ t * phi ^ 2 / 2) (x : V) :
    tvDist ((P.toMatrix ^ t) x) w ≤ ε := by
  refine (tv_mixing P w pos stat lazy norm hp iso small hm lower t x).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  have r : 0 ≤ 1 - phi ^ 2 / 2 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr small)]
  have pow := pow_le_pow_left₀ r
    (show 1 - phi ^ 2 / 2 ≤ exp (-(phi ^ 2 / 2)) by
      linarith [add_one_le_exp (-(phi ^ 2 / 2))]) t
  rw [← exp_nat_mul] at pow; apply pow.trans
  calc
    _ ≤ exp (-log (1 / (ε * m))) := exp_le_exp.mpr (by linarith)
    _ = ε * m := by rw [exp_neg, exp_log (by positivity)]; simp
    _ ≤ _ := by nlinarith [mul_pos he hm]

end MathlibExt.Probability.EvolvingSet
