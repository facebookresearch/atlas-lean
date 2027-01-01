/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Defs
public import Mathlib.Computability.RE
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import MathlibExt.Computability.RE
import MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007ComputablePoissonGenericExistsHolds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity.Finset

/-!
# Martin-Löf random sequences are Poisson generic (Oberwolfach Reports 21/2021)

Oberwolfach workshop Computability Theory (2021), open problems, V. Becher: (1) Is there a
computable Poisson generic real? (2) Are all Martin-Löf random reals Poisson generic?

This module defines Martin-Löf randomness and proves `martinLofRandomIsPoissonGeneric_holds`: every
Martin-Löf random binary sequence is Poisson generic. The theorem that settles question (1) is
`computablePoissonGenericExists_holds`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted

/-!
Source: V. Becher, open problems session, in Computability Theory, Oberwolfach Reports 18 (2021),
no. 21, pp. 1178-1179, questions (1) and (2), DOI 10.4171/OWR/2021/21. UnsolvedMath record
UM-30004673 (`OWR-7155442-007`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Reals are identified with their binary expansions `x : ℕ → Bool`, as in the source. Poisson
genericity is Rudnick's definition in the precise form of Álvarez-Becher-Mereb, Definition 1 (base
`2`): the occurrences of a word of length `n` are counted at the first `⌊λ 2^n⌋` starting positions.
A sequence is computable when `n ↦ x n` is `Computable`. A Martin-Löf test is a uniformly computably
enumerable sequence of sets of strings `U m` whose generated open sets have fair-coin measure at
most `2⁻ᵐ`; `x` is Martin-Löf random when it avoids some level of every test. Question (3) (a
Kolmogorov-complexity characterization) is open-ended and question (4) (`Π⁰₃`-completeness, answered
by Becher-Jackson-Kwietniak-Mance, arXiv:2305.10529) needs the Borel hierarchy and Wadge reductions;
neither is formalized.
-/

open MeasureTheory Filter Topology

/-- The string `σ` is a prefix of the sequence `x`. -/
def IsPrefix (σ : List Bool) (x : ℕ → Bool) : Prop :=
  ∀ (i : ℕ) (h : i < σ.length), σ[i] = x i

/-- The uniform (fair-coin) product measure on binary sequences. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Martin-Löf test: a uniformly computably enumerable sequence `U 0, U 1, …` of sets of strings
such that the set of sequences with a prefix in `U m` has measure at most `2⁻ᵐ`. -/
def IsMartinLofTest (U : ℕ → Set (List Bool)) : Prop :=
  REPred (fun p : ℕ × List Bool => p.2 ∈ U p.1) ∧
    ∀ m : ℕ, coinMeasure {x | ∃ σ ∈ U m, IsPrefix σ x} ≤ (2⁻¹ : ENNReal) ^ m

/-- `x` is Martin-Löf random: it passes every Martin-Löf test, i.e. for every test `U` some level
`U m` contains no prefix of `x`. -/
def IsMartinLofRandom (x : ℕ → Bool) : Prop :=
  ∀ U : ℕ → Set (List Bool), IsMartinLofTest U → ∃ m, ∀ σ ∈ U m, ¬ IsPrefix σ x

/-- Becher's question (2) (Oberwolfach Report 21/2021, p. 1179): every Martin-Löf random binary
sequence is Poisson generic. -/
def martinLofRandomIsPoissonGeneric : Prop :=
  ∀ x : ℕ → Bool, IsMartinLofRandom x → IsPoissonGeneric x

private lemma coinMeasure_prefix (σ : List Bool) :
    coinMeasure {x | IsPrefix σ x} = 2⁻¹ ^ σ.length := by
  have h : {x | IsPrefix σ x} = Set.pi (Finset.range σ.length) fun i => {readBits σ i} := by
    ext x
    simp +contextual [IsPrefix, readBits, eq_comm]
  have hb (b : Bool) : ProbabilityTheory.bernoulliMeasure true false
      ⟨1 / 2, by norm_num, by norm_num⟩ {b} = (2⁻¹ : ENNReal) := by
    rw [← ofReal_measureReal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
    cases b <;> norm_num
  rw [h, coinMeasure, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp_rw [hb]
  simp

open Classical in
-- If one more bit raises the mean of `E` by at most `a`, then few strings of length `T` have a
-- prefix on which `E` reaches `c`.
private lemma card_crossing {E : List Bool → ℝ} {a : ℝ} (ha : 0 ≤ a) (h₀ : ∀ σ, 0 ≤ E σ)
    (hE : ∀ σ, E (σ ++ [true]) + E (σ ++ [false]) ≤ 2 * (E σ + a)) (c : ℝ) (T : ℕ) :
    c * ∑ w : Fin T → Bool, (if ∃ σ, σ <+: List.ofFn w ∧ c ≤ E σ then (1 : ℝ) else 0) ≤
      2 ^ T * (E [] + T * a) := by
  induction T generalizing E with
  | zero =>
    by_cases h : c ≤ E []
    · simp [h]
    · simpa [h] using h₀ []
  | succ T ih =>
    by_cases h : c ≤ E []
    · have hc (w : Fin (T + 1) → Bool) : ∃ σ, σ <+: List.ofFn w ∧ c ≤ E σ :=
        ⟨[], List.nil_prefix, h⟩
      simp only [hc, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_comm]
      gcongr
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have hb (b : Bool) (v : Fin T → Bool) : (∃ σ, σ <+: b :: List.ofFn v ∧ c ≤ E σ) ↔
          ∃ σ, σ <+: List.ofFn v ∧ c ≤ E (b :: σ) := by
        simp [List.prefix_cons_iff, or_and_right, exists_or, h]
      have ih' (b : Bool) := ih (E := fun σ => E (b :: σ)) (fun σ => h₀ _) (fun σ => hE (b :: σ))
      have hs : E [true] + E [false] ≤ 2 * (E [] + a) := hE []
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Bool),
        Fintype.sum_prod_type, Fintype.sum_bool, mul_add]
      simp only [Fin.consEquiv_apply, List.ofFn_cons, hb]
      refine (add_le_add (ih' true) (ih' false)).trans ?_
      rw [← mul_add, pow_succ, mul_assoc]
      gcongr
      push_cast
      linarith

-- The same bound as a probability.
private lemma coinMeasure_crossing {E : List Bool → ℝ} {a : ℝ} (ha : 0 ≤ a) (h₀ : ∀ σ, 0 ≤ E σ)
    (hE : ∀ σ, E (σ ++ [true]) + E (σ ++ [false]) ≤ 2 * (E σ + a)) {c : ℝ} (hc : 0 < c) (T : ℕ) :
    coinMeasure {x | ∃ σ : List Bool, σ.length ≤ T ∧ c ≤ E σ ∧ IsPrefix σ x} ≤
      ENNReal.ofReal ((E [] + T * a) / c) := by
  classical
  let S := Finset.univ.filter fun w : Fin T → Bool => ∃ σ, σ <+: List.ofFn w ∧ c ≤ E σ
  have hs : {x | ∃ σ : List Bool, σ.length ≤ T ∧ c ≤ E σ ∧ IsPrefix σ x} ⊆
      ⋃ w ∈ S, {x | IsPrefix (List.ofFn w) x} := by
    rintro x ⟨σ, hl, hσ, hx⟩
    refine Set.mem_biUnion (x := fun i : Fin T => x i) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, σ, ?_, hσ⟩) (fun i h => by simp)
    refine List.prefix_iff_getElem.mpr ⟨by simpa using hl, fun i hi => ?_⟩
    simpa using hx i hi
  have hS := card_crossing ha h₀ hE c T
  rw [Finset.sum_boole] at hS
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [coinMeasure_prefix, List.length_ofFn, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hc, inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private lemma energy_nonneg (x : ℕ → Bool) (t : ℕ) : 0 ≤ energy x t := by
  unfold energy
  positivity

private lemma energy_append (σ : List Bool) :
    energy (readBits (σ ++ [true])) (σ ++ [true]).length +
        energy (readBits (σ ++ [false])) (σ ++ [false]).length ≤
      2 * (energy (readBits σ) σ.length + cost) := by
  have h (b : Bool) : ∀ a < σ.length, readBits (σ ++ [b]) a = readBits σ a := fun a ha =>
    List.getD_append _ _ _ _ ha
  simpa using energy_step (h true) (h false) (by simp [readBits])

-- The strings whose energy is at least `2 ^ m * (K + 1) * (5 / 2) ^ N` for some `N` such that
-- their length is at most `2 ^ N`.
private def energyTest (K m : ℕ) : Set (List Bool) :=
  {σ | ∃ N, σ.length ≤ 2 ^ N ∧
    5 ^ N * (2 ^ m * (K + 1)) * 6 ^ σ.length ≤ 2 ^ N * score (readBits σ) σ.length}

private lemma mem_energyTest {K m : ℕ} {σ : List Bool} :
    σ ∈ energyTest K m ↔ ∃ N, σ.length ≤ 2 ^ N ∧
      2 ^ m * (K + 1) * (5 / 2 : ℝ) ^ N ≤ energy (readBits σ) σ.length := by
  refine exists_congr fun N => and_congr_right fun _ => ?_
  rw [← Nat.cast_le (α := ℝ), div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity),
    ← mul_le_mul_iff_of_pos_right (b := (2 : ℝ) ^ m * (K + 1) * 5 ^ N)
      (show (0 : ℝ) < 6 ^ σ.length by positivity)]
  push_cast
  rw [score_eq]
  ring_nf

private lemma energyTest_re (K : ℕ) :
    REPred fun p : ℕ × List Bool => p.2 ∈ energyTest K p.1 := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hl : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp .fst)
  apply MetaMathlibExt.REPred.exists (R := fun (p : ℕ × List Bool) (N : ℕ) => p.2.length ≤ 2 ^ N ∧
    5 ^ N * (2 ^ p.1 * (K + 1)) * 6 ^ p.2.length ≤ 2 ^ N * score (readBits p.2) p.2.length)
  apply (PrimrecPred.computablePred _).to_re
  refine .and (Primrec.nat_le.comp hl (hp.comp (.const 2) .snd)) (Primrec.nat_le.comp ?_ ?_)
  · exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (hp.comp (.const 5) .snd)
      (Primrec.nat_mul.comp (hp.comp (.const 2) (Primrec.fst.comp .fst)) (.const (K + 1))))
      (hp.comp (.const 6) hl)
  · exact Primrec.nat_mul.comp (hp.comp (.const 2) .snd) (score_prim.comp (Primrec.snd.comp .fst))

private lemma energyTest_measure {K : ℕ} (hK : 5 * cost ≤ K) (m : ℕ) :
    coinMeasure {x | ∃ σ ∈ energyTest K m, IsPrefix σ x} ≤ 2⁻¹ ^ m := by
  refine (measure_mono (t := ⋃ N : ℕ, {x | ∃ σ : List Bool, σ.length ≤ 2 ^ N ∧
    2 ^ m * (K + 1) * (5 / 2 : ℝ) ^ N ≤ energy (readBits σ) σ.length ∧ IsPrefix σ x}) ?_).trans
      ((measure_iUnion_le _).trans ((tsum_le_tsum
        (g := fun N => ENNReal.ofReal (2⁻¹ ^ m / 5 * (4 / 5) ^ N)) fun N => ?_).trans_eq ?_))
  · rintro x ⟨σ, hσ, hx⟩
    obtain ⟨N, hl, he⟩ := mem_energyTest.mp hσ
    exact Set.mem_iUnion.mpr ⟨N, σ, hl, he, hx⟩
  · refine (coinMeasure_crossing (E := fun σ => energy (readBits σ) σ.length)
      (a := (K + 1) / 5) (by positivity) (fun σ => energy_nonneg _ _)
      (fun σ => (energy_append σ).trans (by linarith)) (by positivity) (2 ^ N)).trans_eq ?_
    have he : (2 : ℝ) ^ N = (4 / 5) ^ N * (5 / 2) ^ N := by
      rw [← mul_pow]
      norm_num
    simp only [List.length_nil, energy, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_pow, Nat.cast_ofNat, he, inv_pow]
    congr 1
    field_simp
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
    congr 1
    ring

-- The energy of a Martin-Löf random sequence at time `t ≤ 2 ^ N` is `O((5 / 2) ^ N)`.
private lemma energy_growth {x : ℕ → Bool} (hx : IsMartinLofRandom x) :
    ∃ C : ℝ, ∀ N t : ℕ, t ≤ 2 ^ N → energy x t ≤ C * (5 / 2) ^ N := by
  obtain ⟨K, hK⟩ := exists_nat_ge (5 * cost)
  obtain ⟨m, hm⟩ := hx (energyTest K) ⟨energyTest_re K, energyTest_measure hK⟩
  refine ⟨2 ^ m * (K + 1), fun N t ht => le_of_not_ge fun h => ?_⟩
  let σ := List.ofFn fun i : Fin t => x i
  have hl : σ.length = t := List.length_ofFn
  have he : energy (readBits σ) t = energy x t := energy_congr fun a ha => by
    rw [readBits, List.getD_eq_getElem _ _ (by rwa [hl])]
    simp [σ]
  exact hm σ (mem_energyTest.mpr ⟨N, by rwa [hl], by rwa [hl, he]⟩) fun i _ => by simp [σ]

private lemma calibrated_of_growth {x : ℕ → Bool} {C : ℝ}
    (hx : ∀ N t : ℕ, t ≤ 2 ^ N → energy x t ≤ C * (5 / 2) ^ N) : Calibrated x := by
  intro k L hL ε hε
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt L one_lt_two
  have ht : Tendsto (fun n : ℕ => 2 * n * mesh n) atTop (𝓝 0) := by
    simp only [mul_assoc, mesh, one_div, ← inv_pow]
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul 2
  have hu : Tendsto (fun n : ℕ => (15 / 16 : ℝ) ^ n * (C * (5 / 2) ^ l)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 15 / 16 by norm_num) (by norm_num)).mul_const (C * (5 / 2) ^ l)
  filter_upwards [eventually_gt_atTop k, ht.eventually (gt_mem_nhds (half_pos hε)),
    hu.eventually (gt_mem_nhds (pow_pos (half_pos hε) 2))] with n hk hn hu' i hi
  have hm : 0 < mesh n := by
    unfold mesh
    positivity
  have hi' : i ≤ 2 ^ (n + l) := by
    rw [mesh, mul_one_div, div_le_iff₀ (by positivity)] at hi
    rw [pow_add, mul_comm]
    exact_mod_cast hi.trans (mul_le_mul_of_nonneg_right hl.le (by positivity))
  have he : (2 / 3 : ℝ) ^ n * debt x i n k ^ 2 ≤ energy x i := by
    by_cases h : n < i
    · exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => debt x i n j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk)) (by positivity)).trans
          (Finset.single_le_sum (f := fun a => (2 / 3 : ℝ) ^ a *
            ∑ j ∈ Finset.range a, debt x i a j ^ 2) (fun _ _ => by positivity)
              (Finset.mem_range.mpr h))
    · simpa [debt_inactive x i n k (le_of_not_gt h)] using energy_nonneg x i
  have hd : |mesh n * debt x i n k| ≤ ε / 2 := by
    apply le_of_sq_le_sq _ (half_pos hε).le
    rw [sq_abs]
    refine le_trans ?_ hu'.le
    have hr : mesh n ^ 2 = (15 / 16) ^ n * ((2 / 3) ^ n * (2 / 5) ^ n) := by
      rw [mesh, one_div, ← inv_pow, ← pow_mul, mul_comm n, pow_mul, ← mul_pow, ← mul_pow]
      norm_num
    calc
      _ = (15 / 16) ^ n * ((2 / 5) ^ n * ((2 / 3) ^ n * debt x i n k ^ 2)) := by
        rw [mul_pow, hr]
        ring
      _ ≤ (15 / 16) ^ n * ((2 / 5) ^ n * (C * (5 / 2) ^ (n + l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans (hx _ _ hi'))
          (by positivity)) (by positivity)
      _ = _ := by
        rw [pow_add, mul_left_comm C, ← mul_assoc ((2 / 5 : ℝ) ^ n), ← mul_pow]
        norm_num
  have ha := mul_le_mul_of_nonneg_left (debt_approx x i n k) hm.le
  rw [mul_comm _ (2 * n : ℝ), ← abs_of_pos hm, ← abs_mul, mul_sub, abs_of_pos hm] at ha
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hd, abs_le.mp ha]

/--
Resolved true: Álvarez, Becher and Mereb (Theorem 3) prove that every Martin-Löf random sequence
over a finite alphabet is Poisson generic, in particular every binary one. Source: V. Becher, open
problems session, in Computability Theory, Oberwolfach Reports 18 (2021), no. 21, pp. 1178-1179,
questions (1) and (2), DOI 10.4171/OWR/2021/21; resolution: N. Álvarez, V. Becher and M. Mereb,
Poisson generic sequences, Int. Math. Res. Not. IMRN 2023, no. 24, 20970-20987, DOI
10.1093/imrn/rnac234, arXiv:2202.01632, Theorem 2: there are countably many computable Poisson
generic elements of Ω^ℕ; Theorem 3: all Martin-Löf random elements of Ω^ℕ are Poisson generic (Ω an
alphabet of b ≥ 2 symbols, Poisson genericity as in Definition 1).
-/
public theorem martinLofRandomIsPoissonGeneric_holds : martinLofRandomIsPoissonGeneric := by
  intro x hx
  obtain ⟨C, hC⟩ := energy_growth hx
  exact generic_of_balanced (balanced_of_calibrated (calibrated_of_growth hC))

end MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted
