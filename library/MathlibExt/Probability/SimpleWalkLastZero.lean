/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SimpleRandomWalkMaximum
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Data.Nat.Choose.Central
import MathlibExt.Probability.BernoulliSumPmf
import MathlibExt.Analysis.Series.CentralBinomPowerSum
import Mathlib.Probability.IdentDistribIndep
import MathlibExt.Data.Nat.Choose.CentralBinomWallisBounds
import Mathlib.Tactic

/-!
# Last zero of the fair simple random walk at an even horizon

Splitting at the last return gives a convolution of return and avoidance probabilities.
The central binomial self-convolution determines the avoidance probabilities recursively.
In particular this argument includes paths with ties and the event of no positive return.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter
open ProbabilityTheory.SimpleRandomWalkMaximum (walkPosition)

open scoped Topology

namespace ProbabilityTheory.SimpleWalkLastZero

variable {Ω : Type*}

private abbrev pos (X : ℕ → Ω → Bool) := walkPosition (fun i ω ↦ if X i ω then 1 else -1)

/-- **Last zero of a simple walk.** For steps $+1$ on heads and $-1$ on tails, $L_m$ is the
last index $j\le m$ at which the walk started at zero is at zero, including $j=0$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§4.9, Lemma 4.9.4, p. 265](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=273). -/
@[expose] public def lastZero (X : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) : ℕ :=
  Nat.findGreatest (fun j ↦ walkPosition (fun i w ↦ if X i w then 1 else -1) j ω = 0) m

private def avoid (X : ℕ → Ω → Bool) (m : ℕ) : Set Ω := {ω | ∀ j ∈ Finset.Ioc 0 m, pos X j ω ≠ 0}

private lemma pos_count (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    pos X n ω = 2 * ((∑ i ∈ range n, (X i ω).toNat : ℕ) : ℤ) - n := by
  induction n with
  | zero => simp [walkPosition]
  | succ n ih =>
    rw [show pos X (n + 1) ω = pos X n ω + (if X n ω then 1 else -1) from sum_range_succ ..,
      ih, sum_range_succ, Nat.cast_add, Nat.cast_add_one]
    cases X n ω <;> simp <;> ring

private lemma last_character (X : ℕ → Ω → Bool) (m j : ℕ) (ω : Ω) :
    lastZero X m ω = j ↔ j ≤ m ∧ pos X j ω = 0 ∧ ∀ i, j < i → i ≤ m → pos X i ω ≠ 0 := by
  rw [lastZero, Nat.findGreatest_eq_iff]
  by_cases hj : j = 0 <;> simp [hj, walkPosition]

private lemma last_range (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    ∃ k ∈ range (n + 1), lastZero X (2 * n) ω = 2 * k := by
  let j := lastZero X (2 * n) ω
  have ⟨hle, hz, _⟩ := (last_character X (2 * n) j ω).1 rfl
  rw [pos_count] at hz
  refine ⟨j / 2, mem_range.2 (by omega), ?_⟩
  change j = 2 * (j / 2); omega

private lemma split (X : ℕ → Ω → Bool) {j m : ℕ} (hj : j ≤ m) :
    {ω | lastZero X m ω = j} = {ω | pos X j ω = 0} ∩ avoid (fun i ↦ X (j + i)) (m - j) := by
  ext ω; rw [Set.mem_ofPred_eq, last_character]
  change _ ↔ pos X j ω = 0 ∧ _
  simp only [hj, true_and]; apply and_congr_right; intro hz
  have hadd (k) : pos X (j + k) ω = pos (fun i ↦ X (j + i)) k ω := by
    change (∑ i ∈ range (j + k), _) = _; rw [sum_range_add]; change pos X j ω + _ = _
    rw [hz, zero_add]; rfl
  constructor
  · intro h k hk; have hkm := Finset.mem_Ioc.1 hk
    rw [← hadd]; exact h _ (by omega) (by omega)
  · intro h i hji him
    obtain ⟨k, rfl⟩ : ∃ k, i = j + k := ⟨i - j, by omega⟩
    rw [hadd]; exact h k (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)

private lemma measurable_avoid [MeasurableSpace Ω] {X : ℕ → Ω → Bool} (hm : ∀ i, Measurable (X i))
    (m : ℕ) : MeasurableSet (avoid X m) := by
  have h : avoid X m = ⋂ j ∈ Finset.Ioc 0 m, {ω | pos X j ω ≠ 0} := by ext; simp [avoid]
  rw [h]
  refine Finset.measurableSet_biInter _ fun j _ ↦ (measurableSet_eq_fun ?_ measurable_const).compl
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℤ) else -1)).comp (hm i)

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev u (n : ℕ) : ℝ := n.centralBinom / 4 ^ n

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}

private lemma origin_mass (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false half) P) (n : ℕ) :
    P.real {ω | pos X (2 * n) ω = 0} = u n := by
  let Y (i : Fin (2 * n)) (ω : Ω) := (X i ω).toNat
  have hnat : Measurable Bool.toNat := measurable_of_finite _
  have hb (i) : IsBernoulliRV (Y i) P (1 / 2) := by
    refine ⟨half.2, ?_⟩
    have h : HasLaw Bool.toNat (bernoulliMeasure (1 : ℕ) 0 half)
        (bernoulliMeasure true false half) :=
      ⟨hnat.aemeasurable, map_bernoulliMeasure true false Bool.toNat half⟩
    exact h.comp (hl _)
  have hind := (hi.precomp (Fin.val_injective (n := 2 * n))).comp
    (fun _ ↦ Bool.toNat) (fun _ ↦ hnat)
  have h := bernoulli_sum_pmf_iid hb hind (fun i ↦ hnat.comp (hm i)) n
  have he : {ω | pos X (2 * n) ω = 0} = (fun ω ↦ ∑ i, Y i ω) ⁻¹' {n} := by
    ext ω; change pos X (2 * n) ω = 0 ↔ ∑ i, Y i ω = n
    rw [pos_count, Finset.sum_range]; dsimp [Y]; omega
  rw [he, measureReal_def, h]
  rw [show 2 * n - n = n by omega, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← mul_pow]
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, div_pow]
  simp [u, Nat.centralBinom_eq_two_mul_choose, div_eq_mul_inv]

omit [IsProbabilityMeasure P] in
private lemma last_factor (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false half) P) {j m : ℕ} (hj : j ≤ m) :
    P.real {ω | lastZero X m ω = j} = P.real {ω | pos X j ω = 0} * P.real (avoid X (m - j)) := by
  let M (i : ℕ) := MeasurableSpace.comap (X i) inferInstance
  have hd : Disjoint (Set.Iio j) (Set.Ici j) := Set.disjoint_left.2 fun i h₁ h₂ ↦
    (show i < j from h₁).not_ge (show j ≤ i from h₂)
  have hA : Measurable[⨆ i ∈ Set.Iio j, M i] (pos X j) := by
    refine Finset.measurable_fun_sum _ fun i h ↦ ?_
    have hX := (comap_measurable (X i)).mono
      (le_biSup M (show i ∈ Set.Iio j from mem_range.1 h)) le_rfl
    exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℤ) else -1)).comp hX
  let C := avoid (fun i (x : ℕ → Bool) ↦ x i) (m - j)
  have hC : MeasurableSet C := measurable_avoid (fun i ↦ measurable_pi_apply i) _
  have hB : Measurable[⨆ i ∈ Set.Ici j, M i] (fun ω i ↦ X (j + i) ω) := by
    let : MeasurableSpace Ω := ⨆ i ∈ Set.Ici j, M i
    refine measurable_pi_iff.2 fun i ↦ (comap_measurable _).mono ?_ le_rfl
    exact le_biSup M (show j + i ∈ Set.Ici j from Nat.le_add_right j i)
  have hind := indep_iSup_of_disjoint (fun i ↦ (hm i).comap_le) hi hd
  have hs : IndepSet {ω | pos X j ω = 0} (avoid (fun i ↦ X (j + i)) (m - j)) P :=
    hind.indepSet_of_measurableSet (hA (measurableSet_singleton 0)) (hB hC)
  have hshift := IdentDistrib.pi (fun i ↦ (hl (j + i)).identDistrib (hl i))
    (hi.precomp (add_right_injective j)) hi
  have htail : P (avoid (fun i ↦ X (j + i)) (m - j)) = P (avoid X (m - j)) :=
    hshift.measure_mem_eq hC
  rw [split X hj, measureReal_def, hs.measure_inter_eq_mul, htail, ENNReal.toReal_mul]; rfl

private lemma u_convolution (n : ℕ) : ∑ k ∈ range (n + 1), u k * u (n - k) = 1 := by
  calc ∑ k ∈ range (n + 1), u k * u (n - k) =
        ∑ k ∈ range (n + 1), ((k.centralBinom * (n - k).centralBinom : ℕ) : ℝ) / 4 ^ n := by
          apply sum_congr rfl; intro k hk
          have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
          simp only [u, Nat.cast_mul, div_mul_div_comm, ← pow_add, hk']
       _ = _ := by
         rw [← sum_div, ← Nat.cast_sum, MetaMathlibExt.centralBinom_self_convolution]; norm_num

private lemma convolution_unique (a : ℕ → ℝ) (h : ∀ n, ∑ k ∈ range (n + 1), u k * a (n - k) = 1)
    (n : ℕ) : a n = u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := (h n).trans (u_convolution n).symm
    rw [sum_range_succ', sum_range_succ'] at he
    have ht : ∑ k ∈ range n, u (k + 1) * a (n - (k + 1)) =
        ∑ k ∈ range n, u (k + 1) * u (n - (k + 1)) := by
      apply sum_congr rfl; intro k hk; rw [ih _ (by have := mem_range.1 hk; omega)]
    simpa [ht, u, Nat.centralBinom_zero] using he

/-- **Discrete last-zero law and no-return probability of a fair simple random walk.** Let $S$
be the walk from zero with independent fair steps $\pm1$, and $L_{2n}$ its last visit to zero
by time $2n$. Put $u_k=\binom{2k}{k}/4^k$. The probability of no return in steps $1,\ldots,2n$
is $P(S_{2n}=0)=u_n$. The support of $L_{2n}$ is contained in the even indices from zero to
$2n$, and $P(L_{2n}=2k)=u_k u_{n-k}$ for $0\le k\le n$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§4.9, Lemmas 4.9.3–4.9.4, pp. 264–265](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=272).
The parity clause, that $L_{2n}$ puts no mass on odd indices, is derived here. -/
public theorem lastZero_law (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) P)
    (n : ℕ) :
    let S := walkPosition (fun i ω ↦ if X i ω then 1 else -1)
    let u (k : ℕ) := (k.centralBinom : ℝ) / 4 ^ k
    P.real {ω | ∀ j ∈ Finset.Ioc 0 (2 * n), S j ω ≠ 0} = P.real {ω | S (2 * n) ω = 0} ∧
      P.real {ω | S (2 * n) ω = 0} = u n ∧
      (∀ ω, ∃ k ≤ n, lastZero X (2 * n) ω = 2 * k) ∧
      ∀ k ≤ n, P.real {ω | lastZero X (2 * n) ω = 2 * k} = u k * u (n - k) := by
  intro S _
  let a (r : ℕ) := P.real (avoid X (2 * r))
  have hf (r k : ℕ) (hk : k ≤ r) :
      P.real {ω | lastZero X (2 * r) ω = 2 * k} = u k * a (r - k) := by
    rw [last_factor hm hi hl (show 2 * k ≤ 2 * r by omega), origin_mass hm hi hl]
    simp [a, Nat.mul_sub]
  have hcover (r : ℕ) : (⋃ k ∈ range (r + 1), {ω | lastZero X (2 * r) ω = 2 * k}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨k, hk, he⟩ := last_range X r ω
    exact ⟨k, hk, he⟩
  have hc (r) : ∑ k ∈ range (r + 1), u k * a (r - k) = 1 := by
    have hd : (↑(range (r + 1)) : Set ℕ).PairwiseDisjoint
        (fun k ↦ {ω | lastZero X (2 * r) ω = 2 * k}) := by
      intro i _ j _ h; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ h ?_
      have h₃ : 2 * i = 2 * j := h₁.symm.trans h₂; omega
    have hme (k) (hk : k ∈ range (r + 1)) : MeasurableSet {ω | lastZero X (2 * r) ω = 2 * k} := by
      rw [split X (show 2 * k ≤ 2 * r by have := mem_range.1 hk; omega)]
      apply MeasurableSet.inter _ (measurable_avoid (fun i ↦ hm (2 * k + i)) _)
      apply measurableSet_eq_fun _ measurable_const
      refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
      exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℤ) else -1)).comp (hm i)
    calc _ = ∑ k ∈ range (r + 1), P.real {ω | lastZero X (2 * r) ω = 2 * k} :=
             sum_congr rfl fun k hk ↦ (hf r k (by have := mem_range.1 hk; omega)).symm
         _ = P.real (⋃ k ∈ range (r + 1), {ω | lastZero X (2 * r) ω = 2 * k}) :=
             (measureReal_biUnion_finset hd hme).symm
         _ = 1 := by rw [hcover]; simp
  have havoid := convolution_unique a hc
  refine ⟨(havoid n).trans (origin_mass hm hi hl n).symm, origin_mass hm hi hl n, ?_, ?_⟩
  · intro ω; obtain ⟨k, hk, he⟩ := last_range X n ω
    exact ⟨k, by have := mem_range.1 hk; omega, he⟩
  · intro k hk; exact (hf n k hk).trans (congrArg (u k * ·) (havoid _))

private lemma scaled_mass_limit : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * u n)
    atTop (𝓝 1) := by
  let f (n : ℕ) := Real.sqrt (Real.pi * n) * u n
  have hb (n : ℕ) : 1 - 1 / (2 * n + 1 : ℝ) ≤ f n ^ 2 ∧ f n ^ 2 ≤ 1 := by
    have ⟨hlo, hhi⟩ := Nat.two_mul_sixteen_pow_lt_centralBinom_sq_mul_pi_and_lt n
    have h4 : ((4 : ℝ) ^ n) ^ 2 = (16 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hp : 0 < (16 : ℝ) ^ n := by positivity
    have hf : f n ^ 2 = Real.pi * n * (n.centralBinom : ℝ) ^ 2 / 16 ^ n := by
      simp only [f, u, mul_pow, Real.sq_sqrt (show 0 ≤ Real.pi * (n : ℝ) by positivity), div_pow]
      rw [h4, mul_div_assoc]
    rw [hf]; constructor
    · have hn : 0 ≤ (n : ℝ) := by positivity
      rw [show 1 - 1 / (2 * (n : ℝ) + 1) = (2 * n) / (2 * n + 1) by field_simp; ring,
        div_le_div_iff₀ (by positivity) hp]
      nlinarith [mul_le_mul_of_nonneg_left hlo.le hn]
    · rw [div_le_one hp]; nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (n.centralBinom : ℝ))]
  have hg : Tendsto (fun n : ℕ ↦ (2 : ℝ) * n + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hz : Tendsto (fun n : ℕ ↦ 1 / (2 * n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hg
  have hs : Tendsto (fun n ↦ f n ^ 2) atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz) tendsto_const_nhds
    (fun n ↦ (hb n).1) (fun n ↦ (hb n).2)
  have hnn (n) : 0 ≤ f n := by dsimp [f, u]; positivity
  simpa only [Real.sqrt_sq (hnn _), Real.sqrt_one] using hs.sqrt

/-- **Tail of the first positive return of a fair simple walk.** For the first return $R$ to
zero after time zero, $P(R>2n)=\binom{2n}{n}/4^n$ for every $n\ge0$ and
$\sqrt{\pi n}\,P(R>2n)\to1$ as $n\to\infty$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§4.9, (4.9.2), p. 264](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=272). -/
public theorem firstReturn_tail (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) P) :
    let S := walkPosition (fun i ω ↦ if X i ω then 1 else -1)
    let R := hittingAfter S {0} 1
    (∀ n : ℕ, P.real {ω | ((2 * n : ℕ) : WithTop ℕ) < R ω} = (n.centralBinom : ℝ) / 4 ^ n) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * P.real {ω | ((2 * n : ℕ) : WithTop ℕ) < R ω})
        atTop (𝓝 1) := by
  intro S R
  have he (n : ℕ) : {ω | ((2 * n : ℕ) : WithTop ℕ) < R ω} = avoid X (2 * n) := by
    ext ω; change _ < hittingAfter S {0} 1 ω ↔ ∀ j ∈ Finset.Ioc 0 (2 * n), pos X j ω ≠ 0
    have hle : R ω ≤ ((2 * n : ℕ) : WithTop ℕ) ↔ ∃ j ∈ Set.Icc 1 (2*n), S j ω ∈ ({0} : Set ℤ) :=
      hittingAfter_le_iff (u := S) (s := {0}) (n := 1) (i := 2*n) (ω := ω)
    refine lt_iff_not_ge.trans ((not_congr hle).trans ?_)
    simp [Finset.mem_Ioc, Set.mem_Icc, S, pos, Nat.succ_le_iff]
  have ht (n) := (lastZero_law hm hi hl n).1.trans (lastZero_law hm hi hl n).2.1
  have h (n : ℕ) : P.real {ω | ((2 * n : ℕ) : WithTop ℕ) < R ω} = u n := by rw [he]; exact ht n
  exact ⟨h, scaled_mass_limit.congr fun n ↦ congrArg (Real.sqrt (Real.pi * n) * ·) (h n).symm⟩

end ProbabilityTheory.SimpleWalkLastZero
