/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import MathlibExt.Analysis.FunctionalAnalysis.BanachLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Attainable Banach limits from single moving blocks

For a bounded real sequence, take the arithmetic means of its consecutive blocks. At each
positive length, the infimum and supremum over starting indices bound all its Banach limits.
Intersecting these closed intervals gives exactly the attainable values. Moreover, each value
can be realized by a sequence of single blocks with any prescribed lengths tending to infinity
and any prescribed lower bounds on the starting indices. Agreement of all Banach limits is
equivalent to convergence of the block means uniformly over the starts.
-/

public section
noncomputable section

open Filter Set Finset Function BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction

namespace MathlibExt.BlockReadings

private abbrev Seq := ℕ →ᵇ ℝ

/-- **The set of values of Banach limits on one bounded sequence.**
For a bounded real sequence $x$, collect the values $L(x)$ of all positive, shift-invariant
continuous real-linear functionals on bounded sequences that extend the ordinary limit.
In particular each such functional gives a constant sequence its constant value.

Source: defined here. -/
@[expose] def readings (x : ℕ →ᵇ ℝ) : Set ℝ := {c | ∃ L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ, L x = c ∧
  (∀ f, (∀ n, 0 ≤ f n) → 0 ≤ L f) ∧
  (∀ f g, (∀ n, g n = f (n+1)) → L f = L g) ∧
  ∀ f l, Tendsto (fun n ↦ f n) atTop (𝓝 l) → L f = l}

private abbrev avg (x : Seq) (n k : ℕ) := birkhoffAverage ℝ Nat.succ x (n+1) k
private abbrev translate (x : Seq) (s : ℕ) := x.compContinuous
  (⟨fun i ↦ s+i, continuous_of_discreteTopology⟩ : C(ℕ, ℕ))

private lemma formula (x : Seq) (n k : ℕ) :
    avg x n k = ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n+1), x (k+i) := by
  have hs : Nat.succ = fun i ↦ i + 1 := rfl
  simp [avg, birkhoffAverage, birkhoffSum, hs, add_right_iterate]

private lemma bound (x : Seq) (n k : ℕ) : ‖avg x n k‖ ≤ ‖x‖ := by
  rw [formula, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ range (n+1), ‖x‖ := by
         gcongr; exact norm_sum_le_of_le _ fun i _ ↦ x.norm_coe_le_norm _
       _ = ‖x‖ := by simp [nsmul_eq_mul]; field_simp

private lemma step_bound (x : Seq) (n k : ℕ) :
    |avg x n (k+1) - avg x n k| ≤ 2*‖x‖ / (n+1 : ℕ) := by
  have H := dist_birkhoffAverage_apply_birkhoffAverage ℝ Nat.succ (x : ℕ → ℝ) (n+1) k
  rw [← Real.dist_eq]; change dist _ _ ≤ _; rw [H]; gcongr
  have hi := x.norm_coe_le_norm (Nat.succ^[n+1] k)
  exact (dist_le_norm_add_norm ..).trans (by linarith [x.norm_coe_le_norm k])

private abbrev Pos (L : Seq →L[ℝ] ℝ) := ∀ f : Seq, (∀ n, 0 ≤ f n) → 0 ≤ L f
private abbrev Inv (L : Seq →L[ℝ] ℝ) := ∀ f g : Seq, (∀ n, g n = f (n+1)) → L f = L g
private lemma mono_read {L : Seq →L[ℝ] ℝ} (pos : Pos L) {f g : Seq} (hle : ∀ n, f n ≤ g n) :
    L f ≤ L g := sub_nonneg.mp (by rw [← map_sub]; exact pos _ fun n ↦ sub_nonneg.mpr (hle n))

private lemma shift_read {L : Seq →L[ℝ] ℝ} (inv : Inv L) (f : Seq) (k : ℕ) :
    L (translate f k) = L f := by
  induction k with
  | zero => congr 1; ext i; change f (0+i) = f i; simp
  | succ k ih =>
    rw [← ih]; apply Eq.symm; apply inv; intro i
    change f (k + 1 + i) = f (k + (i + 1)); congr 1; omega

private lemma regular {L : Seq →L[ℝ] ℝ} (pos : Pos L) (inv : Inv L)
    (hc : ∀ c, L (BoundedContinuousFunction.const ℕ c) = c) (f : Seq) (l : ℝ)
    (lim : Tendsto (fun n ↦ f n) atTop (𝓝 l)) : L f = l := by
  apply eq_of_abs_sub_le_all; intro ε he
  obtain ⟨N, hn⟩ := Metric.tendsto_atTop.mp lim ε he
  have h n := abs_lt.mp (show |f (N+n) - l| < ε from hn _ (by omega))
  have lo := mono_read pos (f := BoundedContinuousFunction.const ℕ (l-ε)) (g := translate f N)
    (fun n ↦ by change l-ε ≤ f (N+n); linarith [(h n).1])
  have hi := mono_read pos (g := BoundedContinuousFunction.const ℕ (l+ε)) (f := translate f N)
    (fun n ↦ by change f (N+n) ≤ l+ε; linarith [(h n).2])
  rw [hc, shift_read inv] at lo; rw [hc, shift_read inv] at hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bracket {x : Seq} {c : ℝ} (hc : c ∈ readings x) (n s : ℕ) :
    c ∈ Set.Icc (⨅ k : ℕ, avg x n (s+k)) (⨆ k : ℕ, avg x n (s+k)) := by
  obtain ⟨L, val, pos, inv, reg⟩ := hc
  let y : Seq := ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n+1), translate x (s+i)
  have ey k : y k = avg x n (s+k) := by
    rw [formula]; dsimp only [y]; rw [smul_apply, sum_apply]; congr 1
    apply sum_congr rfl; intro i _; change x (s + i + k) = x (s + k + i); congr 1; omega
  have ly : L y = c := by
    simp [y, map_sum, shift_read inv, val, nsmul_eq_mul]; field_simp
  have b k : |avg x n (s+k)| ≤ ‖x‖ := bound x n (s+k)
  have lbd : BddBelow (Set.range fun k ↦ avg x n (s+k)) :=
    ⟨-‖x‖, fun _ ⟨k, e⟩ ↦ e ▸ (abs_le.mp (b k)).1⟩
  have ubd : BddAbove (Set.range fun k ↦ avg x n (s+k)) :=
    ⟨‖x‖, fun _ ⟨k, e⟩ ↦ e ▸ (abs_le.mp (b k)).2⟩
  have C v : L (BoundedContinuousFunction.const ℕ v) = v := reg _ _ tendsto_const_nhds
  constructor
  · rw [← ly, ← C (⨅ k, avg x n (s+k))]; apply mono_read pos; intro k; rw [ey]; exact ciInf_le lbd k
  · rw [← ly, ← C (⨆ k, avg x n (s+k))]; apply mono_read pos; intro k; rw [ey]; exact le_ciSup ubd k

private lemma near_value {g : ℕ → ℝ} {c d ε : ℝ} (he : 0 < ε) (hd : 0 ≤ d)
    (step : ∀ k, |g (k + 1) - g k| ≤ d) (low : ⨅ k, g k ≤ c) (high : c ≤ ⨆ k, g k) :
    ∃ k, |g k - c| ≤ d + ε := by
  by_contra! fail
  by_cases h : g 0 ≤ c
  · have H : ∀ k, g k ≤ c-ε := by
      intro k; induction k with
      | zero => have hx := fail 0; rw [abs_of_nonpos (by linarith)] at hx; linarith
      | succ k ih => rcases lt_abs.mp (fail (k+1)) with a | a <;> linarith [(abs_le.mp (step k)).2]
    linarith [ciSup_le H]
  · have H : ∀ k, c+ε ≤ g k := by
      intro k; induction k with
      | zero => have hx := fail 0; rw [abs_of_nonneg (by linarith)] at hx; linarith
      | succ k ih => rcases lt_abs.mp (fail (k+1)) with a | a <;> linarith [(abs_le.mp (step k)).1]
    linarith [le_ciInf H]

private def sample (len start : ℕ → ℕ) : Seq →L[ℝ] Seq := LinearMap.mkContinuous
  { toFun := fun x ↦ ofNormedAddCommGroupDiscrete (fun n ↦ avg x (len n) (start n)) ‖x‖
      (fun n ↦ bound x _ _)
    map_add' := by
      intro x y; ext n
      change avg (x+y) (len n) (start n) = avg x _ _ + avg y _ _
      simp [formula, sum_add_distrib, mul_add]
    map_smul' := by
      intro t x; ext n
      change avg (t • x) (len n) (start n) = t * avg x _ _
      simp [formula, ← mul_sum]; ring }
  1 (by
    intro x; rw [one_mul]; apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    exact fun n ↦ bound x _ _)

open MathlibExt.Analysis.FunctionalAnalysis.BanachLimit in
private lemma of_sample {x : Seq} {c : ℝ} {len start : ℕ → ℕ} (h : Tendsto len atTop atTop)
    (lim : Tendsto (fun n ↦ avg x (len n) (start n)) atTop (𝓝 c)) : c ∈ readings x := by
  obtain ⟨B, pos, _, _, reg⟩ := banach_limit
  let M := B.comp (sample len start)
  have pm : Pos M := by
    intro f hf; apply pos; intro n; change 0 ≤ avg f (len n) (start n)
    rw [formula]; exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hf _)
  have cm t : M (BoundedContinuousFunction.const ℕ t) = t := by
    apply reg; change Tendsto (fun n ↦ avg (BoundedContinuousFunction.const ℕ t) (len n) (start n))
      atTop (𝓝 t)
    have eq (n : ℕ) : avg (BoundedContinuousFunction.const ℕ t) (len n) (start n) = t := by
      rw [formula]; simp [nsmul_eq_mul]; field_simp
    simpa only [eq] using (tendsto_const_nhds (x := t) (f := atTop))
  have im : Inv M := by
    intro f g hg; apply sub_eq_zero.mp; change B _ - B _ = 0; rw [← map_sub]; apply reg
    have eqg : (g : ℕ → ℝ) = (f : ℕ → ℝ) ∘ Nat.succ := funext hg
    apply squeeze_zero_norm (a := fun n ↦ 2*‖f‖ / ((len n + 1 : ℕ) : ℝ))
    · intro n; change |avg f (len n) (start n) - avg g (len n) (start n)| ≤ _
      simp only [avg, eqg, birkhoffAverage_comp_apply]; rw [abs_sub_comm]; exact step_bound f _ _
    · exact (tendsto_const_div_atTop_nhds_zero_nat _).comp ((tendsto_add_atTop_nat 1).comp h)
  exact ⟨M, reg _ _ lim, pm, im, regular pm im cm⟩

private lemma select_blocks (x : Seq) {c : ℝ} (len cut : ℕ → ℕ) (hl : Tendsto len atTop atTop)
    (H : ∀ n, c ∈ Set.Icc (⨅ k : ℕ, avg x (len n) (cut n + k))
      (⨆ k : ℕ, avg x (len n) (cut n + k))) :
    ∃ s : ℕ → ℕ, (∀ n, cut n ≤ s n) ∧ Tendsto (fun n ↦ avg x (len n) (s n)) atTop (𝓝 c) := by
  let N n := ((len n + 1 : ℕ) : ℝ)
  choose k hk using fun n ↦ near_value (c := c) (g := fun j ↦ avg x (len n) (cut n+j))
    (show 0 < 1 / N n by dsimp [N]; positivity) (show 0 ≤ 2*‖x‖ / N n by positivity)
    (fun j ↦ by simpa only [← add_assoc] using step_bound x (len n) (cut n+j)) (H n).1 (H n).2
  refine ⟨fun n ↦ cut n + k n, fun n ↦ Nat.le_add_right .., tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hn := (tendsto_add_atTop_nat 1).comp hl
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (2*‖x‖)).add
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).comp hn
  apply squeeze_zero (fun _ ↦ dist_nonneg) hk; simpa [N, Function.comp_def] using lim

/-- **All Banach-limit values form the intersection of the block-mean intervals.**
For a bounded real sequence, fix a positive length and take the closed interval from the infimum
to the supremum of the consecutive block means of that length. The intersection over all positive
lengths equals the set of values assigned by Banach limits. Block means here start at any
nonnegative index and may overlap.

Source: L. Sucheston, "Banach Limits", *The American Mathematical Monthly* 74, no. 3 (March
1967), p. 308 ff., DOI `10.2307/2316038` (not read; unverified), for this description of the
set of Banach-limit values. The formal proof is given here. -/
theorem readings_eq_intervals (x : ℕ →ᵇ ℝ) : readings x = ⋂ n : ℕ, Set.Icc
    (⨅ k : ℕ, birkhoffAverage ℝ Nat.succ x (n + 1) k)
    (⨆ k : ℕ, birkhoffAverage ℝ Nat.succ x (n + 1) k) := by
  ext c; constructor
  · intro h; exact mem_iInter.mpr fun n ↦ by simpa using bracket h n 0
  · intro hc; have H := mem_iInter.mp hc
    obtain ⟨s, _, hs⟩ := select_blocks x id (fun _ ↦ 0) tendsto_id (fun n ↦ by simpa using H n)
    exact of_sample tendsto_id hs

/-- **Single late blocks of prescribed lengths realize every Banach-limit value.**
Fix a bounded real sequence, any sequence of positive integer lengths tending to infinity and any
lower bound on the starting index at each stage. A real number is a Banach-limit value exactly
when one can choose a single block of each prescribed length beyond its index bound so that the
means converge to that number. Convex mixtures of different blocks are not needed.

Source: proved here. -/
theorem late_blocks_iff (x : ℕ →ᵇ ℝ) (c : ℝ) (len cut : ℕ → ℕ) (hl : Tendsto len atTop atTop) :
    c ∈ readings x ↔ ∃ s : ℕ → ℕ, (∀ n, cut n ≤ s n) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ Nat.succ x (len n+1) (s n)) atTop (𝓝 c) :=
  ⟨fun h ↦ select_blocks x len cut hl (fun n ↦ bracket h (len n) (cut n)),
    fun ⟨_, _, h⟩ ↦ of_sample hl h⟩

/-- **Agreement of Banach limits is equivalent to uniform convergence over block starts.**
For a bounded real sequence and a real number $c$, all Banach limits give precisely the value
$c$ exactly when the means of consecutive blocks converge to $c$ as their lengths grow,
uniformly over their starting indices. No convergence of the original sequence is assumed.

Source: G. G. Lorentz, "A contribution to the theory of divergent sequences", *Acta
Mathematica* 80 (1948), 167–190, DOI `10.1007/BF02393648` (not read; unverified), main theorem
(almost convergence). The formal proof is given here. -/
theorem singleton_iff_uniform (x : ℕ →ᵇ ℝ) (c : ℝ) : readings x = {c} ↔
    TendstoUniformly (fun n k : ℕ ↦ birkhoffAverage ℝ Nat.succ x (n+1) k) (fun _ ↦ c) atTop := by
  constructor
  · intro only; by_contra bad; rw [Metric.tendstoUniformly_iff] at bad; push Not at bad
    obtain ⟨ε, he, often⟩ := bad
    choose len large k far using fun n ↦ frequently_atTop.mp often n
    have hl : Tendsto len atTop atTop := tendsto_atTop_mono large tendsto_id
    obtain ⟨v, _, φ, hm, hv⟩ := (isCompact_Icc (a := -‖x‖) (b := ‖x‖)).tendsto_subseq
      (fun n ↦ abs_le.mp (show |avg x (len n) (k n)| ≤ ‖x‖ from bound ..))
    have readv : v ∈ readings x := of_sample (hl.comp hm.tendsto_atTop) hv
    have vc : v = c := mem_singleton_iff.mp (only ▸ readv : v ∈ ({c} : Set ℝ))
    have hvc := ge_of_tendsto' (tendsto_const_nhds.dist hv) fun n ↦ far (φ n)
    simp [vc, he.not_ge] at hvc
  · intro hu
    have allStarts (s : ℕ → ℕ) : Tendsto (fun n ↦ avg x n (s n)) atTop (𝓝 c) := by
      apply Metric.tendsto_nhds.mpr; intro ε he
      filter_upwards [Metric.tendstoUniformly_iff.mp hu ε he] with n hn; rw [dist_comm]; exact hn _
    ext v; constructor
    · intro h; obtain ⟨s, _, hs⟩ := (late_blocks_iff x v id (fun _ ↦ 0) tendsto_id).mp h
      exact tendsto_nhds_unique hs (allStarts s)
    · rintro rfl; exact of_sample tendsto_id (allStarts (fun _ ↦ 0))

end MathlibExt.BlockReadings
