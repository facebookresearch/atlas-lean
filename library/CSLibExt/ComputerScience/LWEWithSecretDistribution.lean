/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.Floor


/-!
# LWE with a prescribed secret distribution

The secret law is arbitrary; only the matrix, secret and error draws are independent.
The integer examples below are reduced modulo `q` after sampling and, for fixed weight,
after conditioning. Search and decision use the experiments of the existing LWE framework.
Specializing to a uniform secret gives its games underlying `DecisionLWE`.

Sources: E. Wenger et al., "Benchmarking Attacks on Learning with Errors", arXiv:2408.00882v2,
§2.1; D. Micciancio, "On the Hardness of Learning With Errors with Binary Secrets", Theory of
Computing 14(13), 2018, Definitions 2.10–2.11, https://doi.org/10.4086/toc.2018.v014a013;
A. Gupte, N. Vafa and V. Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to
Learning Gaussian Mixtures", arXiv:2204.02550v3, §4, Definition 10.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Crypto.PublicKey.Lattice (centeredBinomial)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

/-- Independent integer coordinates with common law `χ`. -/
noncomputable def integerIID : (n : ℕ) → PMF ℤ → PMF (Fin n → ℤ)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, χ => χ.bind fun z => (integerIID n χ).map (Fin.cons z)

/-- Uniform binary integer vectors. -/
noncomputable def binarySecrets (n : ℕ) : PMF (Fin n → ℤ) :=
  integerIID n (uniformOfFinset {0, 1} (by simp))

/-- Uniform sign integer vectors. -/
noncomputable def signSecrets (n : ℕ) : PMF (Fin n → ℤ) :=
  integerIID n (uniformOfFinset {-1, 1} (by simp))

/-- Independent uniform ternary integer coordinates. -/
noncomputable def ternarySecrets (n : ℕ) : PMF (Fin n → ℤ) :=
  integerIID n (uniformOfFinset {-1, 0, 1} (by simp))

/-- Independent coordinates with the existing centered-binomial law. -/
noncomputable def centeredBinomialSecrets (n : ℕ) (η : ℕ+) : PMF (Fin n → ℤ) :=
  integerIID n (centeredBinomial η)

/-- A centered real Gaussian of standard deviation `σ`, rounded to the nearest integer.
Half-integer ties are rounded upward; for positive `σ` those ties have probability zero. -/
noncomputable def roundedGaussian (σ : ℝ≥0) : PMF ℤ := by
  let μ := (gaussianReal 0 (σ ^ 2)).map (fun x : ℝ => ⌊x + (1 / 2 : ℝ)⌋)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact μ.toPMF

/-- Independent rounded-Gaussian integer coordinates. -/
noncomputable def roundedGaussianSecrets (n : ℕ) (σ : ℝ≥0) : PMF (Fin n → ℤ) :=
  integerIID n (roundedGaussian σ)

/-- Coordinatewise reduction of an integer secret modulo `q`. -/
def reduceSecret {n : ℕ} (q : ℕ) (s : Fin n → ℤ) : Fin n → ZMod q :=
  fun i => (s i : ZMod q)

/-- The residue-secret law induced by an integer-vector law. -/
noncomputable def modularSecrets {n : ℕ} (q : ℕ) (χ : PMF (Fin n → ℤ)) :
    PMF (Fin n → ZMod q) :=
  χ.map (reduceSecret q)

/-- Weight at the integer sampling stage; for binary vectors this is Hamming weight. -/
def integerWeight {n : ℕ} (s : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i => s i ≠ 0).card

/-- Positive probability of the integer weight-`h` event. -/
def WeightSupported {n : ℕ} (χ : PMF (Fin n → ℤ)) (h : ℕ) : Prop :=
  ∃ s, integerWeight s = h ∧ s ∈ χ.support

/-- Condition on integer weight before reducing modulo the modulus. -/
noncomputable def fixedWeightSecrets {n : ℕ} (χ : PMF (Fin n → ℤ)) (h : ℕ)
    (hh : WeightSupported χ h) : PMF (Fin n → ℤ) :=
  χ.filter {s | integerWeight s = h} hh

/-- The public sample paired with its sampled residue secret. -/
noncomputable def secretJoint {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q)) :
    PMF ((Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) × (Fin n → ZMod q)) :=
  (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
    χs.bind fun s => (lweErrors χe m).map fun e => ((A, A *ᵥ s + e), s)

/-- The prescribed-secret LWE law on public samples `(A, A *ᵥ s + e)`. -/
noncomputable def secretLaw {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q)) :
    PMF (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) :=
  (secretJoint (m := m) χs χe).map Prod.fst

/-- Search succeeds exactly when the solver returns the sampled residue secret. -/
noncomputable def secretSearchGame {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q) :
    PMF Bool := by
  classical
  exact (uniformOfFintype S).bind fun c =>
    (secretJoint χs χe).map fun ω => decide (F ω.1.1 ω.1.2 c = ω.2)

/-- A distinguisher applied to a prescribed-secret LWE sample with independent uniform coins. -/
noncomputable def secretReal {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) : PMF Bool :=
  (uniformOfFintype S).bind fun c => (secretLaw χs χe).map fun ω => D ω.1 ω.2 c

/-- The sampled residue determines the integer secret throughout its support. -/
def RecoversIntegerSecret {n : ℕ} (q : ℕ) (χ : PMF (Fin n → ℤ)) : Prop :=
  ∃ lift : (Fin n → ZMod q) → (Fin n → ℤ),
    ∀ s ∈ χ.support, lift (reduceSecret q s) = s

private lemma integerIID_apply (n : ℕ) (χ : PMF ℤ) (s : Fin n → ℤ) :
    integerIID n χ s = ∏ i, χ (s i) := by
  classical
  induction n with
  | zero => simp [integerIID, Subsingleton.elim s Fin.elim0]
  | succ n ih =>
    rw [integerIID, PMF.bind_apply, tsum_eq_single (s 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail s)]
      · simp [ih, Fin.prod_univ_succ, Fin.tail]
      · intro t ht
        have hne : Fin.cons (s 0) t ≠ s := by
          intro he
          exact ht (by simpa using congrArg Fin.tail he)
        simp [hne.symm]
    · intro z hz
      have he : ((integerIID n χ).map (Fin.cons z)) s = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun t => ?_).trans tsum_zero
        have hne : Fin.cons z t ≠ s := by
          intro h
          exact hz (by simpa using congrFun h 0)
        simp [hne.symm]
      simp [he]

private lemma integerIID_support (n : ℕ) (χ : PMF ℤ) (s : Fin n → ℤ) :
    s ∈ (integerIID n χ).support ↔ ∀ i, s i ∈ χ.support := by
  classical
  simp [PMF.mem_support_iff, integerIID_apply, Finset.prod_ne_zero_iff]

private lemma recover_of_injective {n q : ℕ} (χ : PMF (Fin n → ℤ))
    (hi : Set.InjOn (reduceSecret q) χ.support) : RecoversIntegerSecret q χ := by
  classical
  exact ⟨Function.invFunOn (reduceSecret q) χ.support, fun s hs =>
    Set.InjOn.leftInvOn_invFunOn hi hs⟩

private lemma recover_of_interval {n q : ℕ} [NeZero q] (χ : PMF (Fin n → ℤ))
    (h : ∀ s ∈ χ.support, ∀ i, -(q : ℤ) < 2 * s i ∧ 2 * s i ≤ (q : ℤ)) :
    RecoversIntegerSecret q χ := by
  refine ⟨fun s i => (s i).valMinAbs, ?_⟩
  intro s hs
  funext i
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨rfl, by simpa [mul_comm] using h s hs i⟩

private lemma binary_support (n : ℕ) (s : Fin n → ℤ) :
    s ∈ (binarySecrets n).support ↔ ∀ i, s i = 0 ∨ s i = 1 := by
  rw [binarySecrets, integerIID_support]
  simp only [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff,
    Finset.mem_insert, Finset.mem_singleton]

private lemma sign_support (n : ℕ) (s : Fin n → ℤ) :
    s ∈ (signSecrets n).support ↔ ∀ i, s i = -1 ∨ s i = 1 := by
  rw [signSecrets, integerIID_support]
  simp only [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff,
    Finset.mem_insert, Finset.mem_singleton]

private lemma ternary_support (n : ℕ) (s : Fin n → ℤ) :
    s ∈ (ternarySecrets n).support ↔ ∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [ternarySecrets, integerIID_support]
  simp only [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff,
    Finset.mem_insert, Finset.mem_singleton]

private lemma binary_recovery (n q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    RecoversIntegerSecret q (binarySecrets n) := by
  apply recover_of_interval
  intro s hs i
  rcases (binary_support n s).mp hs i with h | h <;> rw [h] <;> omega

private lemma sign_recovery (n q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    RecoversIntegerSecret q (signSecrets n) := by
  apply recover_of_interval
  intro s hs i
  rcases (sign_support n s).mp hs i with h | h <;> rw [h] <;> omega

private lemma ternary_recovery (n q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    RecoversIntegerSecret q (ternarySecrets n) := by
  apply recover_of_interval
  intro s hs i
  have h := (ternary_support n s).mp hs i
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h <;> rw [h] <;> omega

private lemma binomial_recovery (n q : ℕ) [NeZero q] (η : ℕ+)
    (hq : 2 * (η : ℕ) < q) : RecoversIntegerSecret q (centeredBinomialSecrets n η) := by
  refine ⟨fun s i => (s i).valMinAbs, ?_⟩
  intro s hs
  funext i
  apply Cslib.Crypto.PublicKey.Lattice.valMinAbs_intCast_of_mem_centeredBinomial_support hq
  exact (integerIID_support n _ s).mp hs i

private lemma sign_mod_two (n : ℕ) (s : Fin n → ℤ) (hs : s ∈ (signSecrets n).support) :
    reduceSecret 2 s = fun _ => 1 := by
  funext i
  rcases (sign_support n s).mp hs i with h | h <;> simp [reduceSecret, h]

private lemma conditioned_support {n : ℕ} (q : ℕ) (χ : PMF (Fin n → ℤ))
    (h : ℕ) (hh : WeightSupported χ h) :
    (modularSecrets q (fixedWeightSecrets χ h hh)).support =
      reduceSecret q '' ({s | integerWeight s = h} ∩ χ.support) := by
  unfold WeightSupported at hh
  change ((χ.filter {s | integerWeight s = h} (by exact hh)).map (reduceSecret q)).support = _
  rw [PMF.support_map, PMF.support_filter]

private lemma joint_apply {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) (s : Fin n → ZMod q) :
    secretJoint χs χe ((A, b), s) =
      (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ * χs s *
        ∏ i, χe (b i - (A *ᵥ s) i) := by
  classical
  rw [secretJoint, PMF.bind_apply, tsum_eq_single A]
  · rw [PMF.bind_apply, tsum_eq_single s]
    · rw [PMF.map_apply, tsum_eq_single (b - A *ᵥ s)]
      · simp [lweErrors, PMF.ofFintype_apply, mul_assoc]
      · intro e he
        have hne : b ≠ A *ᵥ s + e := by
          intro h
          exact he (by rw [h]; simp)
        simp [hne]
    · intro t ht
      simp [PMF.map_apply, ht.symm]
  · intro B hB
    simp [PMF.bind_apply, PMF.map_apply, hB.symm]

private lemma law_apply {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) :
    secretLaw χs χe (A, b) =
      (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ s, χs s * ∏ i, χe (b i - (A *ᵥ s) i) := by
  classical
  rw [secretLaw, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (A, b)]
  · simp only [ite_true, joint_apply, mul_assoc]
  · intro p _ hp
    simp [hp.symm]
  · simp

private lemma uniform_draws {n m q : ℕ} [NeZero q]
    (S : Type) [Fintype S] [Nonempty S] (χe : PMF (ZMod q))
    (K : Matrix (Fin m) (Fin n) (ZMod q) → (Fin n → ZMod q) → S →
      (Fin m → ZMod q) → Bool) :
    ((uniformOfFintype S).bind fun c =>
      (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
        (uniformOfFintype (Fin n → ZMod q)).bind fun s =>
          (lweErrors χe m).map (K A s c)) =
      (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q) × S)).bind
        (fun ω => (lweErrors χe m).map (K ω.1 ω.2.1 ω.2.2)) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod,
    ← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.bind_map, PMF.bind_bind]
  rw [PMF.bind_comm]
  congr 1
  funext A
  rw [PMF.bind_comm]
  rfl

private lemma uniform_search {n m q : ℕ} [NeZero q]
    (S : Type) [Fintype S] [Nonempty S] (χe : PMF (ZMod q))
    (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q) :
    secretSearchGame (uniformOfFintype (Fin n → ZMod q)) χe F = lweSearchGame χe F := by
  classical
  simpa only [secretSearchGame, secretJoint, lweSearchGame, PMF.map_bind, PMF.map_comp,
    Function.comp_def] using uniform_draws S χe (fun A s c e => decide (F A (A *ᵥ s + e) c = s))

private lemma uniform_real {n m q : ℕ} [NeZero q]
    (S : Type) [Fintype S] [Nonempty S] (χe : PMF (ZMod q))
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) :
    secretReal (uniformOfFintype (Fin n → ZMod q)) χe D = lweReal χe D := by
  simpa only [secretReal, secretLaw, secretJoint, lweReal, PMF.map_bind, PMF.map_comp,
    Function.comp_def] using uniform_draws S χe (fun A s c e => D A (A *ᵥ s + e) c)

private lemma weight_le {n : ℕ} (s : Fin n → ℤ) : integerWeight s ≤ n := by
  classical
  simpa [integerWeight] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => s i ≠ 0)

private lemma supported_weights {n : ℕ} (χ : PMF (Fin n → ℤ))
    (hb : ∀ s, (∀ i, s i = 0 ∨ s i = 1) → s ∈ χ.support) (h : ℕ) :
    WeightSupported χ h ↔ h ≤ n := by
  classical
  constructor
  · rintro ⟨s, rfl, _⟩
    exact weight_le s
  · intro hh
    obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (by simpa using hh)
    let s : Fin n → ℤ := fun i => if i ∈ t then 1 else 0
    have hf : (Finset.univ.filter fun i => s i ≠ 0) = t := by
      ext i
      simp [s]
    refine ⟨s, ?_, hb s ?_⟩
    · simpa only [integerWeight, hf] using ht
    · intro i
      simp only [s]
      split_ifs <;> simp

private lemma sign_weight (n : ℕ) (s : Fin n → ℤ) (hs : s ∈ (signSecrets n).support) :
    integerWeight s = n := by
  classical
  have hne : ∀ i, s i ≠ 0 := by
    intro i
    rcases (sign_support n s).mp hs i with h | h <;> simp [h]
  simp [integerWeight, hne]

private lemma all_supported_weights (n h : ℕ) :
    (WeightSupported (binarySecrets n) h ↔ h ≤ n) ∧
    (WeightSupported (ternarySecrets n) h ↔ h ≤ n) ∧
    (WeightSupported (signSecrets n) h ↔ h = n) := by
  refine ⟨supported_weights _ (fun s hs => (binary_support n s).mpr hs) h,
    supported_weights _ (fun s hs => (ternary_support n s).mpr ?_) h, ?_⟩
  · intro i
    rcases hs i with h | h <;> simp [h]
  · constructor
    · rintro ⟨s, rfl, hs⟩
      exact sign_weight n s hs
    · intro he
      subst h
      refine ⟨fun _ => 1, ?_, ?_⟩
      · simp [integerWeight]
      · exact (sign_support n _).mpr (by simp)

private lemma rounded_support (σ : ℝ≥0) (hσ : 0 < σ) (z : ℤ) :
    z ∈ (roundedGaussian σ).support := by
  rw [PMF.mem_support_iff]
  change ((gaussianReal 0 (σ ^ 2)).map (fun x : ℝ => ⌊x + (1 / 2 : ℝ)⌋)).toPMF z ≠ 0
  rw [Measure.toPMF_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  intro hz
  have hi : Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2) ⊆
      (fun x : ℝ => ⌊x + (1 / 2 : ℝ)⌋) ⁻¹' {z} := by
    intro x hx
    apply (Int.floor_eq_iff).mpr
    constructor <;> linarith [hx.1, hx.2]
  have hg := measure_mono_null hi hz
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hvol := gaussianReal_absolutelyContinuous' 0 hv hg
  rw [Real.volume_Ico] at hvol
  norm_num at hvol

private lemma gaussian_support (n : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) :
    (roundedGaussianSecrets n σ).support = Set.univ := by
  ext s
  simp only [roundedGaussianSecrets, integerIID_support, Set.mem_univ, iff_true]
  exact fun i => rounded_support σ hσ (s i)

private lemma gaussian_nonrecovery {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (σ : ℝ≥0) (hσ : 0 < σ) : ¬ RecoversIntegerSecret q (roundedGaussianSecrets n σ) := by
  rintro ⟨lift, hl⟩
  have hzero := hl (fun _ => 0) (by rw [gaussian_support n σ hσ]; trivial)
  have hqvec := hl (fun _ => (q : ℤ)) (by rw [gaussian_support n σ hσ]; trivial)
  have he : reduceSecret q (fun _ : Fin n => (0 : ℤ)) = reduceSecret q (fun _ => (q : ℤ)) := by
    funext i
    simp [reduceSecret]
  rw [← he, hzero] at hqvec
  have h := congrFun hqvec ⟨0, hn⟩
  change (0 : ℤ) = q at h
  omega

private lemma ternary_count (n h : ℕ) :
    ∃ T : Finset (Fin n → ℤ),
      (∀ s, s ∈ T ↔ (∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight s = h) ∧
      T.card = n.choose h * 2 ^ h := by
  classical
  let X := (t : {t : Finset (Fin n) // t.card = h}) × (t.1 → Bool)
  let decode : X → (Fin n → ℤ) := fun p i =>
    if hi : i ∈ p.1.1 then if p.2 ⟨i, hi⟩ then 1 else -1 else 0
  have nonzero (p : X) (i : Fin n) : decode p i ≠ 0 ↔ i ∈ p.1.1 := by
    simp only [decode]
    split_ifs <;> simp_all
  have valid (p : X) :
      (∀ i, decode p i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight (decode p) = h := by
    constructor
    · intro i
      simp only [decode]
      split_ifs <;> simp
    · have hf : (Finset.univ.filter fun i => decode p i ≠ 0) = p.1.1 := by
        ext i
        simp [nonzero]
      simpa only [integerWeight, hf] using p.1.2
  let encode (s : Fin n → ℤ) (hs : integerWeight s = h) : X :=
    ⟨⟨Finset.univ.filter (fun i => s i ≠ 0), hs⟩, fun i => decide (s i = 1)⟩
  have right (s : Fin n → ℤ)
      (hs : (∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight s = h) :
      decode (encode s hs.2) = s := by
    funext i
    have hi := hs.1 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi | hi <;> simp [decode, encode, hi]
  have inj : Function.Injective decode := by
    intro p r he
    have ht : p.1 = r.1 := by
      apply Subtype.ext
      ext i
      rw [← nonzero, ← nonzero, he]
    rcases p with ⟨t, f⟩
    rcases r with ⟨u, g⟩
    dsimp at ht
    subst u
    congr 1
    funext i
    have hi := congrFun he i
    cases hf : f i <;> cases hg : g i <;> simp_all [decode, i.2]
  let T := (Finset.univ : Finset X).map ⟨decode, inj⟩
  refine ⟨T, ?_, ?_⟩
  · intro s
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨p, rfl⟩
      exact valid p
    · intro hs
      exact ⟨encode s hs.2, right s hs⟩
  · simp only [T, Finset.card_map, Finset.card_univ, X, Fintype.card_sigma]
    have hc (t : {t : Finset (Fin n) // t.card = h}) :
        Fintype.card (t.1 → Bool) = 2 ^ h := by
      simp [t.2]
    simp_rw [hc]
    simp [Fintype.card_finset_len]

private lemma ternary_mass (n : ℕ) (s : Fin n → ℤ) :
    ternarySecrets n s =
      if ∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ) then (3 ^ n : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hs : ∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)
  · rw [ite_eq_left hs, ternarySecrets, integerIID_apply]
    simp_rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left (hs _)]
    norm_num [ENNReal.inv_pow]
  · rw [ite_eq_right hs]
    exact (PMF.apply_eq_zero_iff _ _).mpr (by simpa only [ternary_support] using hs)

private lemma fixed_ternary_mass (n h : ℕ) (hh : WeightSupported (ternarySecrets n) h)
    (s : Fin n → ℤ) :
    fixedWeightSecrets (ternarySecrets n) h hh s =
      if (∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight s = h then
        (n.choose h * 2 ^ h : ℝ≥0∞)⁻¹ else 0 := by
  classical
  obtain ⟨T, hT, hc⟩ := ternary_count n h
  have he : (fun s => {s | integerWeight s = h}.indicator (ternarySecrets n) s) =
      (T : Set (Fin n → ℤ)).indicator (fun _ => (3 ^ n : ℝ≥0∞)⁻¹) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_coe, hT, ternary_mass]
    by_cases hv : ∀ i, t i ∈ ({-1, 0, 1} : Finset ℤ) <;>
      by_cases hw : integerWeight t = h <;>
        simp only [hv, hw, and_self, false_and, and_false, ite_true, ite_false]; simp
  have hsum : (∑' t, (T : Set (Fin n → ℤ)).indicator (fun _ => (3 ^ n : ℝ≥0∞)⁻¹) t) =
      (T.card : ℝ≥0∞) * (3 ^ n : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_sum (s := T) (fun t ht => Set.indicator_of_notMem ht _)]
    rw [Finset.sum_indicator_subset _ (by intro a ha; exact ha)]
    simp only [Finset.sum_const, nsmul_eq_mul]
  unfold WeightSupported at hh
  change ((ternarySecrets n).filter {s | integerWeight s = h} hh) s = _
  rw [PMF.filter_apply, congrFun he s, he, hsum, hc]
  by_cases hs : (∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight s = h
  · rw [Set.indicator_of_mem ((hT s).mpr hs), ite_eq_left hs]
    have h0 : (3 ^ n : ℝ≥0∞)⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.inv_eq_zero]
      finiteness
    have htop : (3 ^ n : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ = (n.choose h * 2 ^ h : ℝ≥0∞)⁻¹ *
          ((3 ^ n : ℝ≥0∞)⁻¹ * ((3 ^ n : ℝ≥0∞)⁻¹)⁻¹) := by
        rw [ENNReal.mul_inv (Or.inr htop) (Or.inr h0)]
        ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 htop, mul_one]
  · rw [Set.indicator_of_notMem ((hT s).not.mpr hs), ite_eq_right hs, zero_mul]

/-- **LWE with a prescribed secret distribution.**

Let the dimension `n` and sample count `m` be positive and the modulus `q` at least two.
Independently draw a uniform `m`-by-`n` matrix `A` modulo `q`, a residue vector `s` of any law
`χs`, and `m` independent errors of common residue law `χe`. Write `b = As + e` and let `M` be
the number of such matrices. The joint mass at `((A,b),s)` is
`M⁻¹ χs(s) ∏ᵢ χe(bᵢ − (As)ᵢ)`; summing over all residue secrets gives the mass at `(A,b)`.
For a uniform residue secret, every solver's search experiment and every distinguisher's real
experiment are equal in law to the corresponding uniform-secret LWE experiments, with independent
uniform coins in any finite nonempty coin type. This is not a hardness reduction.

For independent integer coordinates of common law `χ`, the vector mass is the product of the
coordinate masses. Reduction modulo `q` admits a left inverse on the integer law's support if it
is injective there; in particular this holds for support in `(-q/2,q/2]^n`, for uniform binary
secrets at `q ≥ 2`, for uniform sign and ternary secrets at `q ≥ 3`, and for centered-binomial
coordinates of positive integer parameter `η` at `q > 2η`. Rounding independent centered normal
coordinates of positive standard deviation to the nearest integer gives full integer support, so
the residue vector cannot determine the original vector throughout its support. Modulo two,
every sign vector gives the all-ones residue vector.

Weight counts the nonzero integer coordinates before reduction. A natural weight `h` is
supported exactly for `h ≤ n` in the binary and ternary laws, and exactly for `h = n` in the sign
law. Conditioned on a supported weight `h`, a ternary vector has mass `1 / (binom(n,h) 2^h)` on
the weight-`h` ternary set and zero elsewhere. For any integer-vector law and supported weight,
the support after conditioning and reduction is the image under reduction of the weight-`h`
vectors in the original support. The mass identities, game equalities, support and recovery
statements are derived here from the definitions.

Source: E. Wenger et al., “Benchmarking Attacks on Learning with Errors”, arXiv:2408.00882v2,
§II–II-A, for the LWE sampling and small-secret conventions, including nearest-integer rounding.

Source: D. Micciancio, “On the Hardness of Learning With Errors with Binary Secrets”,
Theory of Computing 14(13), 2018, Definitions 2.10–2.11, for the binary and sign secret laws.

Source: A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE &
Applications to Learning Gaussian Mixtures”, arXiv:2204.02550v3, §4, Definition 10 and Lemma 10,
for the weight-`h` ternary set and its cardinality. -/
theorem lweWithSecretDistribution {n m q : ℕ} [NeZero q]
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q)) :
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q)
      (s : Fin n → ZMod q),
      secretJoint χs χe ((A, b), s) =
        (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ * χs s *
          ∏ i, χe (b i - (A *ᵥ s) i)) ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q),
      secretLaw χs χe (A, b) =
        (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ s, χs s * ∏ i, χe (b i - (A *ᵥ s) i)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q),
      secretSearchGame (uniformOfFintype (Fin n → ZMod q)) χe F = lweSearchGame χe F) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool),
      secretReal (uniformOfFintype (Fin n → ZMod q)) χe D = lweReal χe D) ∧
    (∀ (χ : PMF ℤ) (s : Fin n → ℤ), integerIID n χ s = ∏ i, χ (s i)) ∧
    (∀ χ : PMF (Fin n → ℤ),
      Set.InjOn (reduceSecret q) χ.support → RecoversIntegerSecret q χ) ∧
    (∀ χ : PMF (Fin n → ℤ),
      (∀ s ∈ χ.support, ∀ i, -(q : ℤ) < 2 * s i ∧ 2 * s i ≤ (q : ℤ)) →
        RecoversIntegerSecret q χ) ∧
    RecoversIntegerSecret q (binarySecrets n) ∧
    (3 ≤ q → RecoversIntegerSecret q (signSecrets n) ∧
      RecoversIntegerSecret q (ternarySecrets n)) ∧
    (∀ η : ℕ+, 2 * (η : ℕ) < q → RecoversIntegerSecret q (centeredBinomialSecrets n η)) ∧
    (∀ σ : ℝ≥0, 0 < σ → (roundedGaussianSecrets n σ).support = Set.univ ∧
      ¬ RecoversIntegerSecret q (roundedGaussianSecrets n σ)) ∧
    (∀ h : ℕ, (WeightSupported (binarySecrets n) h ↔ h ≤ n) ∧
      (WeightSupported (ternarySecrets n) h ↔ h ≤ n) ∧
      (WeightSupported (signSecrets n) h ↔ h = n)) ∧
    (∀ (h : ℕ) (hh : WeightSupported (ternarySecrets n) h) (s : Fin n → ℤ),
      fixedWeightSecrets (ternarySecrets n) h hh s =
        if (∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight s = h then
          (n.choose h * 2 ^ h : ℝ≥0∞)⁻¹ else 0) ∧
    (∀ (χ : PMF (Fin n → ℤ)) (h : ℕ) (hh : WeightSupported χ h),
      (modularSecrets q (fixedWeightSecrets χ h hh)).support =
        reduceSecret q '' ({s | integerWeight s = h} ∩ χ.support)) ∧
    (∀ s ∈ (signSecrets n).support, reduceSecret 2 s = fun _ => 1)
 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact ⟨joint_apply χs χe, law_apply χs χe,
    fun S _ _ F => uniform_search S χe F,
    fun S _ _ D => uniform_real S χe D,
    integerIID_apply n,
    fun χ hi => recover_of_injective χ hi,
    fun χ hi => recover_of_interval χ hi,
    binary_recovery n q hq,
    fun hq3 => ⟨sign_recovery n q hq3, ternary_recovery n q hq3⟩,
    fun η hη => binomial_recovery n q η hη,
    fun σ hσ => ⟨gaussian_support n σ hσ, gaussian_nonrecovery hn hq σ hσ⟩,
    all_supported_weights n,
    fixed_ternary_mass n,
    conditioned_support q,
    sign_mod_two n⟩

/-- For a nonzero modulus and independent uniform coins in a finite nonempty type, the
probability that the solver returns the sampled residue secret. -/
noncomputable def secretSearchAdvantage {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q) : ℝ :=
  Cslib.Crypto.Framework.winProb (secretSearchGame χs χe F)

/-- For a nonzero modulus and independent uniform coins in a finite nonempty type, the absolute
acceptance-probability difference between prescribed-secret LWE and a uniform matrix/vector pair. -/
noncomputable def secretAdvantage {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) : ℝ :=
  Cslib.Crypto.Framework.advantage (secretReal χs χe D) (lweRand D)

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
