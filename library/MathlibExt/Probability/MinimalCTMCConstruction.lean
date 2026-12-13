/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MinimalCTMC
import MathlibExt.Probability.MarkovChainConstruction
import MathlibExt.MeasureTheory.Measure.InfinitePiMeasurable
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The minimal countable continuous-time Markov chain

`ProbabilityTheory.exists_minimalCTMC` constructs the input law on the product of state
sequences and clock sequences. First sample the embedded jump chain; given its entire
state sequence, sample independent holding times at the visited rates. To prove the Markov
identity at a deterministic time, condition on its holding interval. Remove completed jumps
by the first-jump decomposition, then restart the current clock by memorylessness. Paths
already at the cemetery contribute a separate term.
-/

namespace ProbabilityTheory
namespace MinimalConstruction

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open MathlibExt.Probability.MarkovChainConstruction

noncomputable section

private abbrev Ω (I : Type*) := (ℕ → I) × (ℕ → ℝ≥0∞)
private abbrev J {I : Type*} := @minimalCTMCJumpProbability I
private abbrev H := minimalCTMCHoldingMeasure
private abbrev time {I : Type*} := @minimalCTMCJumpTime I
private abbrev X {I : Type*} := @minimalCTMCPath I
private abbrev death {I : Type*} := @minimalCTMCExplosionTime I
private abbrev point {I : Type*} [MeasurableSpace I] (i : I) : ProbabilityMeasure I :=
  ⟨Measure.dirac i, inferInstance⟩

variable {I : Type*} [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
variable {Q : I → I → ℝ} {q : I → ℝ≥0}

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma normalized [DecidableEq I] (hn : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hc : ∀ i, HasSum (fun j => if j = i then 0 else Q i j) (q i : ℝ)) (i : I) :
    ∑' j, J Q q i j = 1 := by
  by_cases hz : q i = 0
  · rw [tsum_eq_single i]
    · simp [J, minimalCTMCJumpProbability, hz]
    · intro k hk; simp [J, minimalCTMCJumpProbability, hz, hk.symm]
  · have hp : (0 : ℝ) < q i := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
    have h := (hc i).div_const (q i : ℝ)
    have eq (k : I) : J Q q i k = ENNReal.ofReal ((if k = i then 0 else Q i k) / q i) := by
      by_cases he : k = i <;> simp [J, minimalCTMCJumpProbability, hz, he, Ne.symm]
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg _ h.summable, h.tsum_eq, div_self hp.ne',
      ENNReal.ofReal_one]
    intro k
    apply div_nonneg _ hp.le
    split_ifs with he
    · exact le_rfl
    · exact hn _ _ (Ne.symm he)

private instance hold_prob (r : ℝ≥0) : IsProbabilityMeasure (H r) := by
  unfold H minimalCTMCHoldingMeasure; split_ifs with h
  · infer_instance
  · have hr : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr h)
    let := isProbabilityMeasure_expMeasure hr
    exact ⟨by rw [Measure.map_apply ENNReal.measurable_ofReal MeasurableSet.univ]; simp⟩

/-! ### Embedded jump chain and conditionally independent clocks -/

private def rows (Q : I → I → ℝ) (q : I → ℝ≥0) (h : ∀ i, ∑' j, J Q q i j = 1) : Kernel I I :=
  Kernel.ofFunOfCountable fun i ↦ PMF.toMeasure (⟨J Q q i,
    (h i) ▸ CompleteLattice.summable.hasSum⟩ : PMF I)

private instance rows_prob (h : ∀ i, ∑' j, J Q q i j = 1) : IsMarkovKernel (rows Q q h) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

private lemma row_apply (h : ∀ i, ∑' j, J Q q i j = 1) (i j : I) :
    rows Q q h i {j} = J Q q i j := PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)

private def states {n : ℕ} (y : Fin n → I) := {x : ℕ → I | ∀ k : Fin n, x k = y k}

private def times {n : ℕ} (B : Fin n → Set ℝ≥0∞) := {z : ℕ → ℝ≥0∞ | ∀ k : Fin n, z k ∈ B k}

private lemma meas_states {n : ℕ} (y : Fin n → I) : MeasurableSet (states y) := by
  change MeasurableSet {x : ℕ → I | ∀ k : Fin n, x k = y k}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private lemma meas_times {n : ℕ} {B : Fin n → Set ℝ≥0∞} (hb : ∀ k, MeasurableSet (B k)) :
    MeasurableSet (times B) := by
  unfold times
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ (hb k).preimage (measurable_pi_apply _)

-- Extend a word by its last state using the one-step trajectory kernel.
private lemma chain_prefix (K : Kernel I I) [IsMarkovKernel K] (ρ : ProbabilityMeasure I)
    (n : ℕ) (y : Fin (n + 1) → I) :
    markovChainMeasure K (ρ : Measure I) (states y) = (ρ : Measure I) {y 0} * ∏ k : Fin n,
      K (y k.castSucc) {y k.succ} := by
  classical
  let η := markovChainMeasure K (ρ : Measure I)
  induction n with
  | zero =>
    have hz := congrArg (fun γ : Measure I ↦ γ {y 0})
      (markovChainMeasure_initial_distribution K (ρ : Measure I))
    rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hz
    change η {x | x 0 = y 0} = _ at hz
    simpa [η, states, Fin.forall_fin_one] using hz
  | succ n ih =>
    let z : (k : Finset.Iic n) → I := fun k ↦ y (Fin.castSucc ⟨k.val,
      by have := Finset.mem_Iic.mp k.property; omega⟩)
    have eq := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ I) (κ := markovLiftKernel K) (μ₀ := (ρ : Measure I)) (a := n)
    let b := y (Fin.last (n + 1))
    have key := congrArg (fun γ : Measure (((k : Finset.Iic n) → I) × I) ↦ γ ({z} ×ˢ {b})) eq
    change (η.map (Preorder.frestrictLe n) ⊗ₘ markovLiftKernel K n) _ = (η.map _) _ at key
    rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      setLIntegral_congr_fun (g := fun _ ↦ K (y (Fin.last n).castSucc) {b})
        (measurableSet_singleton _) (by rintro _ rfl; rfl),
      setLIntegral_const, Measure.map_apply (Preorder.measurable_frestrictLe n)
        (measurableSet_singleton _),
      Measure.map_apply ((Preorder.measurable_frestrictLe n).prodMk
        (measurable_pi_apply _)) ((measurableSet_singleton _).prod
        (measurableSet_singleton _))] at key
    have pre : Preorder.frestrictLe n ⁻¹' ({z} : Set ((k : Finset.Iic n) → I)) =
        states (fun k : Fin (n + 1) ↦ y k.castSucc) := by
      ext x; change _ = z ↔ _; constructor
      · intro e k; exact congrFun e ⟨k.val, Finset.mem_Iic.mpr (by omega)⟩
      · intro e
        funext k
        exact e ⟨k.val, by have := Finset.mem_Iic.mp k.property; omega⟩
    have pre' : (fun x : ℕ → I ↦ (Preorder.frestrictLe n x, x (n + 1))) ⁻¹'
        ({z} ×ˢ {b}) = states y := by
      change (Preorder.frestrictLe (π := fun _ : ℕ ↦ I) n ⁻¹' ({z} : Set ((k : Finset.Iic n) →
        I))) ∩ {x : ℕ → I | x (n + 1) = b} = _
      rw [pre]
      ext x
      exact (Fin.forall_fin_succ' (P := fun k : Fin (n + 2) ↦ x k = y k)).symm
    rw [pre, pre'] at key
    rw [← key, show η (states (fun k : Fin (n + 1) ↦ y k.castSucc)) = _ from ih _,
      Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, b]
    ac_rfl

private def clockKernel (q : I → ℝ≥0) : Kernel (ℕ → I) (ℕ → ℝ≥0∞) where
  toFun y := Measure.infinitePi (fun n ↦ H (q (y n)))
  measurable' := Measure.measurable_infinitePi fun n ↦
    (Measurable.of_discrete (f := fun i ↦ H (q i))).comp (measurable_pi_apply n)

private instance (q : I → ℝ≥0) : IsMarkovKernel (clockKernel q) := ⟨fun _ ↦
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

omit [Countable I] in
private lemma clock_box (q : I → ℝ≥0) (y : ℕ → I) {n : ℕ} (B : Fin n → Set ℝ≥0∞) (hb : ∀ k,
    MeasurableSet (B k)) :
    clockKernel q y (times B) = ∏ k : Fin n, H (q (y k)) (B k) := by
  classical
  let T (k : ℕ) := if h : k < n then B ⟨k, h⟩ else univ
  have eq : times B = Set.pi (↑(Finset.range n)) T := by
    ext x; constructor
    · intro h k hk
      simpa [T, Finset.mem_range.mp hk] using h ⟨k, Finset.mem_range.mp hk⟩
    · intro h k; simpa [T, k.isLt] using h k.val (Finset.mem_range.mpr k.isLt)
  change Measure.infinitePi _ _ = _
  rw [eq, Measure.infinitePi_pi _ (by intro k hk; simp [T, Finset.mem_range.mp hk, hb]),
    Finset.prod_range]
  simp [T]

private def law (K : Kernel I I) [IsMarkovKernel K] (q : I → ℝ≥0) (ρ : ProbabilityMeasure I) :=
  (markovChainMeasure K (ρ : Measure I)) ⊗ₘ clockKernel q

private lemma input (h : ∀ i, ∑' j, J Q q i j = 1) (ρ : ProbabilityMeasure I) :
    HasMinimalCTMCInputLaw Q q ρ (law (rows Q q h) q ρ) := by
  let K := rows Q q h
  let μ := law K q ρ
  have fst : μ.map Prod.fst = markovChainMeasure K (ρ : Measure I) := Measure.fst_compProd _ _
  refine ⟨inferInstanceAs (IsProbabilityMeasure (_ ⊗ₘ _)), ?_, ?_⟩
  · intro n y
    rw [← show μ.map Prod.fst (states y) = μ {ω | ∀ k : Fin (n + 1),
      ω.1 k = y k} from Measure.map_apply measurable_fst (meas_states y), fst, chain_prefix]
    simp [K, row_apply]
  · intro n B hb A ha; change law K q ρ (A ×ˢ times B) = _
    rw [show (law K q ρ).map Prod.fst = _ from fst, law,
      Measure.compProd_apply_prod ha (meas_times hb)]
    simp_rw [clock_box _ _ B hb]

/-! ### Uniqueness on state-and-clock cylinders -/

private def rect {n : ℕ} (y : Fin n → I) (B : Fin n → Set ℝ≥0∞) := states y ×ˢ times B

private lemma meas_rect {n : ℕ} (y : Fin n → I) {B : Fin n → Set ℝ≥0∞} (hb : ∀ k,
    MeasurableSet (B k)) :
    MeasurableSet (rect y B) := (meas_states y).prod (meas_times hb)

private def weight (Q : I → I → ℝ) (q : I → ℝ≥0) {n : ℕ} (y : Fin (n + 1) → I) :=
  ∏ k : Fin n, J Q q (y k.castSucc) (y k.succ)

private lemma rect_mass {ρ : ProbabilityMeasure I} {ν : Measure (Ω I)} (h :
    HasMinimalCTMCInputLaw Q q ρ ν)
    {n : ℕ} (y : Fin (n + 1) → I) (B : Fin (n + 1) → Set ℝ≥0∞) (hb : ∀ k, MeasurableSet (B k)) :
    ν (rect y B) = (ρ : Measure I) {y 0} * weight Q q y * ∏ k, H (q (y k)) (B k) := by
  change ν {ω | ω.1 ∈ states y ∧ ∀ k, ω.2 (k : Fin (n + 1)) ∈ B k} = _
  rw [h.2.2 _ B hb _ (meas_states y), setLIntegral_congr_fun (g := fun _ ↦ ∏ k,
    H (q (y k)) (B k)) (meas_states y)
    (fun z hz ↦ Finset.prod_congr rfl fun k _ ↦ by rw [show z k = y k from hz k]),
    setLIntegral_const, Measure.map_apply measurable_fst (meas_states y)]
  change _ * ν {ω | ∀ k, ω.1 (k : Fin (n + 1)) = y k} = _
  rw [h.2.1]; exact mul_comm ..

-- First condition on the countably many state words, then identify each finite clock measure
-- from its rectangles. Any cylinder fits in a sufficiently long prefix of paired coordinates.
private lemma prefix_ext {m : ℕ} (α β : Measure (Ω I)) [IsFiniteMeasure α]
    (h : ∀ (y : Fin m → I) (B : Fin m → Set ℝ≥0∞),
      (∀ k, MeasurableSet (B k)) → α (rect y B) = β (rect y B))
    (S : (Fin m → I) → Set (Fin m → ℝ≥0∞)) (hs : ∀ y, MeasurableSet (S y)) :
    α {ω | (fun k : Fin m ↦ ω.2 k) ∈ S (fun k ↦ ω.1 k)} = β {ω | (fun k : Fin m ↦ ω.2 k) ∈ S
      (fun k ↦ ω.1 k)} := by
  let F (x : Ω I) (k : Fin m) := x.2 k
  have mf : Measurable F := Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp measurable_snd
  let P (y : Fin m → I) : Set (Ω I) := Prod.fst ⁻¹' states (I := I) (n := m) y
  have mp y : MeasurableSet (P y) := (meas_states y).preimage measurable_fst
  let M (γ : Measure (Ω I)) y := (γ.restrict (P y)).map F
  have key (γ : Measure (Ω I)) y B (hb : ∀ k, MeasurableSet (B k)) : M γ y (univ.pi B) =
    γ (rect y B) := by
    simp only [M, Measure.map_apply mf (MeasurableSet.univ_pi hb),
      Measure.restrict_apply ((MeasurableSet.univ_pi hb).preimage mf)]
    congr 1; ext ω; simp [F, P, rect, times, Set.mem_pi, and_comm]
  have eq (y : Fin m → I) : M α y = M β y := by
    apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B, hB, rfl⟩
      exact (key α y B (fun k ↦ hB k trivial)).trans ((h y B (fun k ↦
        hB k trivial)).trans (key β y B (fun k ↦ hB k trivial)).symm)
    · simpa only [← key _ y (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ),
        pi_univ] using h y (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
  let part (y : Fin m → I) := F ⁻¹' S y ∩ P y
  have union : {ω : Ω I | F ω ∈ S (fun k ↦ ω.1 k)} = ⋃ y, part y := by
    ext ω; constructor
    · intro hω; exact mem_iUnion.mpr ⟨_, hω, fun _ ↦ rfl⟩
    · intro hω; obtain ⟨y, hy, hw⟩ := mem_iUnion.mp hω
      change F ω ∈ S (fun k ↦ ω.1 k)
      rw [show (fun k : Fin m ↦ ω.1 k) = y from funext hw]
      exact hy
  have dj : Pairwise (Function.onFun Disjoint part) := by
    intro y z ne
    apply disjoint_left.mpr
    intro ω hy hz
    exact ne (funext fun k ↦ (hy.2 k).symm.trans (hz.2 k))
  have hm y : MeasurableSet (part y) := ((hs y).preimage mf).inter (mp y)
  change α {ω | F ω ∈ S (fun k ↦ ω.1 k)} = β _
  rw [union, measure_iUnion dj hm, measure_iUnion dj hm]; apply tsum_congr; intro y
  simpa only [M, Measure.map_apply mf (hs y), Measure.restrict_apply ((hs y).preimage mf)] using
    congrArg (fun γ : Measure (Fin m → ℝ≥0∞) ↦ γ (S y)) (eq y)

private lemma rect_ext (α β : Measure (Ω I)) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (h : ∀ n (y : Fin (n + 2) → I) (B : Fin (n + 2) → Set ℝ≥0∞),
      (∀ k, MeasurableSet (B k)) → α (rect y B) = β (rect y B)) : α = β := by
  let e := (MeasurableEquiv.arrowProdEquivProdArrow I ℝ≥0∞ ℕ).symm
  apply e.measurableEmbedding.map_injective
  apply ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro s hs; obtain ⟨F, C, hC, rfl⟩ := (mem_measurableCylinders s).mp hs
    rw [Measure.map_apply e.measurable hC.cylinder, Measure.map_apply e.measurable hC.cylinder]
    let ix (k : F) : Fin (F.sup id + 2) := ⟨k.val, by
      have hk : k.val ≤ F.sup id := Finset.le_sup (f := id) k.property
      omega⟩
    let S (y : Fin (F.sup id + 2) → I) := (fun c : Fin (F.sup id + 2) → ℝ≥0∞ ↦ fun k : F ↦
      (y (ix k), c (ix k))) ⁻¹' C
    exact prefix_ext α β (h _) S (fun y ↦ hC.preimage (Measurable.of_eval fun k ↦
      measurable_const.prodMk (measurable_pi_apply _)))
  · simp [Measure.map_apply e.measurable]

private lemma unique_input {ρ : ProbabilityMeasure I} {α β : Measure (Ω I)}
    (ha : HasMinimalCTMCInputLaw Q q ρ α) (hb : HasMinimalCTMCInputLaw Q q ρ β) : α = β := by
  let := ha.1; let := hb.1
  exact rect_ext α β (fun _ y B h ↦ (rect_mass ha y B h).trans (rect_mass hb y B h).symm)

private def cons (i : I) (p : ℝ≥0∞ × Ω I) : Ω I :=
  ((fun | 0 => i | k + 1 => p.2.1 k), (fun | 0 => p.1 | k + 1 => p.2.2 k))

omit [Countable I] [DiscreteMeasurableSpace I] in
private lemma mcons (i : I) : Measurable (cons i) := by
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro k <;> cases k
  · exact measurable_const
  · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

private def renew (μ : I → Measure (Ω I)) (Q : I → I → ℝ) (q : I → ℝ≥0) (i : I) :=
  Measure.sum fun j ↦ J Q q i j • ((H (q i)).prod (μ j)).map (cons i)
private abbrev Starts (Q : I → I → ℝ) (q : I → ℝ≥0) (μ : I → Measure (Ω I)) :=
  ∀ i, HasMinimalCTMCInputLaw Q q (point i) (μ i)

omit [Countable I] [DiscreteMeasurableSpace I] in
private lemma renew_apply (μ : I → Measure (Ω I)) (Q : I → I → ℝ) (q : I → ℝ≥0) (i : I) {E :
    Set (Ω I)} (hE : MeasurableSet E) :
    renew μ Q q i E = ∑' j, J Q q i j * ((H (q i)).prod (μ j)) (cons i ⁻¹' E) := by
  simp [renew, Measure.sum_apply _ hE, Measure.map_apply (mcons i) hE]
-- Equality on cylinders upgrades the first-jump decomposition to an identity of
-- measures on the entire infinite input trajectory.
private lemma renew_eq {μ : I → Measure (Ω I)} (starts : Starts Q q μ) (sumJ : ∀ i, ∑' j,
    J Q q i j = 1) (i : I) :
    renew μ Q q i = μ i := by
  classical
  let (j : I) := (starts j).1
  let : IsProbabilityMeasure (renew μ Q q i) := ⟨by simp [renew_apply μ Q q i MeasurableSet.univ,
    sumJ]⟩
  apply rect_ext; intro n y B hb
  rw [renew_apply μ Q q i (meas_rect y hb), rect_mass (starts i) y B hb]
  have pre : cons i ⁻¹' rect y B = if i = y 0 then B 0 ×ˢ rect (fun k ↦ y k.succ) (fun k ↦
    B k.succ) else ∅ := by
    ext p
    simp only [rect, states, times, mem_preimage, mem_prod, mem_ofPred_eq, Fin.forall_fin_succ,
      cons]
    split_ifs with h <;> simp [h, and_left_comm]
  simp only [pre, point]
  split_ifs with hi
  · subst i
    simp_rw [Measure.prod_prod, rect_mass (starts _) _ _ (fun k ↦ hb k.succ)]
    rw [tsum_eq_single (y 1)]
    · simp only [point, weight]
      rw [Fin.prod_univ_succ (fun k : Fin (n + 1) ↦ J Q q (y k.castSucc) (y k.succ)),
        Fin.prod_univ_succ (fun k : Fin (n + 2) ↦ H (q (y k)) (B k))]
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_castSucc]
      simp
      ac_rfl
    · intro j hj
      simp [point, Measure.dirac_apply' _ (measurableSet_singleton _), hj]
  · simp [hi]

private def mix (ρ : ProbabilityMeasure I) (μ : I → Measure (Ω I)) := Measure.sum (fun i ↦ (ρ :
    Measure I) {i} • μ i)

private lemma mixture_eq {μ : I → Measure (Ω I)} (starts : Starts Q q μ) {ρ : ProbabilityMeasure I}
    {ν : Measure (Ω I)}
    (hv : HasMinimalCTMCInputLaw Q q ρ ν) : mix ρ μ = ν := by
  classical
  let (i : I) := (starts i).1; let := hv.1
  have sm : ∑' i, (ρ : Measure I) {i} = 1 := by
    have e := congrArg (fun γ : Measure I ↦ γ univ) (Measure.sum_smul_dirac (ρ : Measure I))
    change (Measure.sum _) univ = _ at e
    rw [Measure.sum_apply _ MeasurableSet.univ] at e; simpa using e
  let : IsProbabilityMeasure (mix ρ μ) := ⟨by simp [mix, Measure.sum_apply _ MeasurableSet.univ,
    sm]⟩
  apply rect_ext; intro n y B hb
  rw [mix, Measure.sum_apply _ (meas_rect y hb), rect_mass hv y B hb, tsum_eq_single (y 0)]
  · simp [rect_mass (starts _) y B hb, point, Measure.dirac_apply' _ (measurableSet_singleton _),
      mul_assoc]
  · intro j hj
    simp [rect_mass (starts _) y B hb, point, Measure.dirac_apply' _ (measurableSet_singleton _),
      hj]

/-! ### Deterministic paths and restart after the first holding time -/

private def inside (ω : Ω I) (n : ℕ) (t : ℝ≥0) := time ω n ≤ t ∧ (t : ℝ≥0∞) < time ω (n + 1)
section

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

private lemma time_succ (ω : Ω I) (n : ℕ) : time ω (n + 1) = time ω n + ω.2 n :=
    Finset.sum_range_succ ..

private lemma mono_time (ω : Ω I) : Monotone (time ω) :=
  monotone_nat_of_le_succ fun n ↦ by rw [time_succ]; exact le_self_add

private lemma inside_unique {ω : Ω I} {n m : ℕ} {t : ℝ≥0} (a : inside ω n t) (b : inside ω m t) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact ((a.2.trans_le ((mono_time ω h).trans b.1)).false).elim
  · exact h
  · exact ((b.2.trans_le ((mono_time ω h).trans a.1)).false).elim

private lemma before_iff (ω : Ω I) (t : ℝ≥0) : (t : ℝ≥0∞) < death ω ↔ ∃ n, inside ω n t := by
  classical
  constructor
  · intro h; obtain ⟨n, hn⟩ := lt_iSup_iff.mp h
    let hex : ∃ k, (t : ℝ≥0∞) < time ω (k + 1) := ⟨n, hn.trans_le (mono_time ω (Nat.le_succ _))⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases e : Nat.find hex with
    | zero => simp [time, minimalCTMCJumpTime]
    | succ k => exact le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  · rintro ⟨n, hn⟩; exact hn.2.trans_le (le_iSup (time ω) _)

private lemma at_inside {ω : Ω I} {t : ℝ≥0} {n : ℕ} (h : inside ω n t) : X ω t = Sum.inl (ω.1 n) :=
    by
  classical
  unfold X minimalCTMCPath; split_ifs with e
  · rw [inside_unique (n := Nat.find e) (Nat.find_spec e) h]
  · exact (e ⟨n, h⟩).elim

private lemma at_death (ω : Ω I) (t : ℝ≥0) : X ω t = Sum.inr () ↔ death ω ≤ (t : ℝ≥0∞) := by
  classical
  rw [← not_lt, before_iff]
  unfold X minimalCTMCPath
  split_ifs with e <;> simp_all [inside]

private lemma value_iff (ω : Ω I) (t : ℝ≥0) (i : I) : X ω t = Sum.inl i ↔ ∃ n,
    inside ω n t ∧ ω.1 n = i := by
  constructor
  · intro e; by_cases h : (t : ℝ≥0∞) < death ω
    · obtain ⟨n, hn⟩ := (before_iff ω t).mp h
      exact ⟨n, hn, Sum.inl.inj ((at_inside hn).symm.trans e)⟩
    · have := (at_death ω t).mpr (le_of_not_gt h); rw [e] at this; contradiction
  · rintro ⟨n, hn, rfl⟩; exact at_inside hn

end

private lemma mx : Measurable (fun p : ℝ≥0 × Ω I ↦ X p.2 p.1) := by
  apply measurable_to_countable; intro p; generalize X p.2 p.1 = i
  cases i with
  | inr u => cases u; change MeasurableSet {p : ℝ≥0 × Ω I | X p.2 p.1 = Sum.inr ()}
             simp_rw [at_death]
             apply measurableSet_le _ (by fun_prop)
             unfold death minimalCTMCExplosionTime minimalCTMCJumpTime
             fun_prop
  | inl i => change MeasurableSet {p : ℝ≥0 × Ω I | X p.2 p.1 = Sum.inl i}
             simp_rw [value_iff]
             simp only [ofPred_exists, inside, ofPred_and]
             apply MeasurableSet.iUnion
             intro n
             refine ((measurableSet_le ?_ (by fun_prop)).inter (measurableSet_lt
               (by fun_prop) ?_)).inter
               (measurableSet_eq_fun (by fun_prop) measurable_const) <;> unfold time
               minimalCTMCJumpTime <;> fun_prop

private lemma mx_at (t : ℝ≥0) : Measurable (fun ω : Ω I ↦ X ω t) := mx.comp
    (measurable_const.prodMk measurable_id)

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma right_const (ω : Ω I) (t : ℝ≥0) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s,
    t ≤ s → s < t + ε → X ω s = X ω t := by
  by_cases before : (t : ℝ≥0∞) < death ω
  · obtain ⟨n, h⟩ := (before_iff ω t).mp before
    obtain ⟨r, tr, rn⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.2
    have lt : t < r := by exact_mod_cast tr
    refine ⟨r - t, tsub_pos_of_lt lt, fun s ts sr ↦ ?_⟩
    rw [add_tsub_cancel_of_le lt.le] at sr
    exact (at_inside (n := n) (ω := ω) ⟨h.1.trans (by exact_mod_cast ts),
      (show (s : ℝ≥0∞) < r by exact_mod_cast sr).trans rn⟩).trans (at_inside h).symm
  · refine ⟨1, zero_lt_one, fun s ts _ ↦ ?_⟩
    exact ((at_death ω s).mpr ((le_of_not_gt before).trans
      (by exact_mod_cast ts))).trans ((at_death ω t).mpr (le_of_not_gt before)).symm

section

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

private lemma cons_time (i : I) (p : ℝ≥0∞ × Ω I) (n : ℕ) : time (cons i p) (n + 1) =
    p.1 + time p.2 n := by
  induction n with
  | zero => simp [time, minimalCTMCJumpTime, cons]
  | succ n ih => rw [time_succ, ih, time_succ p.2 n, add_assoc]; rfl

private lemma cons_zero (i : I) (c : ℝ≥0∞) (w : Ω I) (t : ℝ≥0) : inside (cons i (c,
    w)) 0 t ↔ (t : ℝ≥0∞) < c := by simp [inside, time, minimalCTMCJumpTime, cons]

private lemma cons_inside (i : I) (v : ℝ≥0) (w : Ω I) (n : ℕ) (t : ℝ≥0) :
    inside (cons i (v, w)) (n + 1) (v + t) ↔ inside w n t := by
  simp only [inside, cons_time, ENNReal.coe_add, ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top,
    ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]

private lemma cons_before (i : I) (c : ℝ≥0∞) (w : Ω I) {t : ℝ≥0} (lt : (t : ℝ≥0∞) < c) :
    X (cons i (c, w)) t = Sum.inl i := at_inside ((cons_zero ..).mpr lt)

private lemma cons_after (i : I) (v : ℝ≥0) (w : Ω I) (t : ℝ≥0) : X (cons i (v,
    w)) (v + t) = X w t := by
  by_cases yes : (t : ℝ≥0∞) < death w
  · obtain ⟨n, hn⟩ := (before_iff w t).mp yes
    rw [at_inside ((cons_inside i v w n t).mpr hn), at_inside hn]
    rfl
  · rw [(at_death w t).mpr (le_of_not_gt yes), at_death, ← not_lt, before_iff]
    rintro ⟨n, h⟩; cases n with
    | zero => have := (cons_zero ..).mp h; exact this.not_ge (by simp)
    | succ n => exact yes ((before_iff ..).mpr ⟨_, (cons_inside ..).mp h⟩)

end

private def event (n : ℕ) (i : I) (t : ℝ≥0) := {ω : Ω I | inside ω n t ∧ ω.1 n = i}

private lemma mevent (n : ℕ) (i : I) (t : ℝ≥0) : MeasurableSet (event n i t) := by
  simp only [event, inside, ofPred_and]
  apply MeasurableSet.inter _ (measurableSet_eq_fun (by fun_prop) measurable_const)
  apply MeasurableSet.inter <;> first | apply measurableSet_le | apply measurableSet_lt
  all_goals first | exact measurable_const | unfold time minimalCTMCJumpTime; fun_prop

/-! ### The residual holding-time law (including an infinite clock) -/

private lemma survival (r : ℝ≥0) (t : ℝ≥0) : H r (Ioi (t : ℝ≥0∞)) =
    ENNReal.ofReal (Real.exp (-(r * t))) := by
  by_cases hz : r = 0
  · subst r
    simp [H, minimalCTMCHoldingMeasure, Measure.dirac_apply' _ measurableSet_Ioi]
  · have hr : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
    let := isProbabilityMeasure_expMeasure hr
    have pre : ENNReal.ofReal ⁻¹' Ioi (t : ℝ≥0∞) = Ioi (t : ℝ) := by
      ext x; simp
    rw [H, minimalCTMCHoldingMeasure, ite_eq_right hz,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi, pre]
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mp
    change (expMeasure r).real (Ioi (t : ℝ)) = _
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq hr]
    simp only [ite_eq_left (show (0 : ℝ) ≤ t from t.2), ENNReal.toReal_ofReal (Real.exp_pos _).le]
    ring

private lemma hold_pos (r : ℝ≥0) : ∀ᵐ c ∂H r, 0 < c := by
  rw [ae_iff]; change H r (Ioi (0 : ℝ≥0∞))ᶜ = 0
  apply (prob_compl_eq_zero_iff measurableSet_Ioi).mpr; simpa using survival r 0

private lemma residual (r t : ℝ≥0) : (H r).restrict (Ioi (t : ℝ≥0∞)) =
    H r (Ioi (t : ℝ≥0∞)) • (H r).map (fun c ↦ (t : ℝ≥0∞) + c) := by
  apply ext_of_generate_finite _ (borel_eq_generateFrom_Ioi ℝ≥0∞) isPiSystem_Ioi
  · rintro _ ⟨x, rfl⟩
    rw [Measure.restrict_apply measurableSet_Ioi, smul_apply,
      Measure.map_apply (by fun_prop) measurableSet_Ioi, smul_eq_mul]
    by_cases xt : x = ⊤
    · subst x; simp
    obtain ⟨u, rfl⟩ := (⟨x.toNNReal, ENNReal.coe_toNNReal xt⟩ : ∃ u : ℝ≥0, (u : ℝ≥0∞) = x)
    by_cases hu : u < t
    · have eq : (fun c : ℝ≥0∞ ↦ (t : ℝ≥0∞) + c) ⁻¹' Ioi (u : ℝ≥0∞) = univ := by
        ext c
        simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
        exact (show (u : ℝ≥0∞) < t by exact_mod_cast hu).trans_le le_self_add
      rw [eq, measure_univ, mul_one, inter_eq_right.mpr (Ioi_subset_Ioi (by exact_mod_cast hu.le :
        (u : ℝ≥0∞) ≤ t))]
    · obtain ⟨v, rfl⟩ := exists_add_of_le (le_of_not_gt hu)
      have eq : (fun c : ℝ≥0∞ ↦ (t : ℝ≥0∞) + c) ⁻¹' Ioi ((t + v : ℝ≥0) : ℝ≥0∞) =
          Ioi (v : ℝ≥0∞) := by
        ext c
        simp [ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
      rw [eq, inter_eq_left.mpr (Ioi_subset_Ioi (by simp : (t : ℝ≥0∞) ≤ ((t + v : ℝ≥0) : ℝ≥0∞))),
        survival, survival, survival, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      push_cast
      ring_nf
  · simp [Measure.map_apply (by fun_prop : Measurable (fun c : ℝ≥0∞ ↦ (t : ℝ≥0∞) + c))]

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma cons_residual (i : I) (w : Ω I) (t s : ℝ≥0) (c : ℝ≥0∞) :
    X (cons i ((t : ℝ≥0∞) + c, w)) (t + s) = X (cons i (c, w)) s := by
  by_cases lt : (s : ℝ≥0∞) < c
  · rw [cons_before, cons_before]
    · exact lt
    · simpa only [ENNReal.coe_add] using (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mpr lt
  · have le := le_of_not_gt lt
    have cf := le.trans_lt ENNReal.coe_lt_top
    obtain ⟨v, rfl⟩ := (⟨c.toNNReal, ENNReal.coe_toNNReal cf.ne⟩ : ∃ v : ℝ≥0, (v : ℝ≥0∞) = c)
    have vs : v ≤ s := by exact_mod_cast le
    obtain ⟨u, rfl⟩ := exists_add_of_le vs
    rw [← ENNReal.coe_add, ← add_assoc, cons_after, cons_after]

private def past (A : Set (Ω I)) (t : ℝ≥0) := ∀ x y : Ω I,
    (∀ u ≤ t, X x u = X y u) → (x ∈ A ↔ y ∈ A)
private abbrev history (t : ℝ≥0) :=
  ⨆ u : {s : ℝ≥0 // s ≤ t}, MeasurableSpace.comap (fun w : Ω I ↦ X w u.val) inferInstance

private lemma past_of_history {A : Set (Ω I)} {t : ℝ≥0} (h : MeasurableSet[history t] A) :
    MeasurableSet A ∧ past A t := by
  let obs (w : Ω I) (u : Set.Iic t) := X w u.val
  have eq : history (I := I) t = MeasurableSpace.comap obs MeasurableSpace.pi := by
    unfold history
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  rw [eq, MeasurableSpace.measurableSet_comap] at h; obtain ⟨B, hB, rfl⟩ := h
  refine ⟨hB.preimage (Measurable.of_eval (fun u ↦ mx_at u.val)), ?_⟩
  intro x y he
  exact iff_of_eq (congrArg (· ∈ B) (funext fun u ↦ he u.val u.property))

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma past_cons {A : Set (Ω I)} {t : ℝ≥0} (hp : past A t) (i : I) (v : ℝ≥0) (hv : v ≤ t) :
    past ((fun w : Ω I ↦ cons i ((v : ℝ≥0∞), w)) ⁻¹' A) (t - v) := by
  intro x y he; apply hp; intro u hu
  by_cases uv : u < v
  · rw [cons_before, cons_before] <;> exact_mod_cast uv
  · have vu := le_of_not_gt uv
    obtain ⟨z, rfl⟩ := exists_add_of_le vu
    rw [cons_after, cons_after]
    exact he z (by rw [← add_le_add_iff_left v, add_tsub_cancel_of_le hv]; exact hu)

private def future (s : ℝ≥0) (B : Set (I ⊕ Unit)) := (fun ω : Ω I ↦ X ω s) ⁻¹' B

private lemma mfut (s : ℝ≥0) {B : Set (I ⊕ Unit)} (hB : MeasurableSet B) :
    MeasurableSet (future s B) := hB.preimage (mx_at s)

private def frozen (i : I) : Ω I := (fun _ ↦ i, fun _ ↦ ∞)
section

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

private lemma at_frozen (i : I) (t : ℝ≥0) : X (frozen i) t = Sum.inl i := by
  apply at_inside (n := 0)
  simp [inside, frozen, time, minimalCTMCJumpTime, ENNReal.coe_lt_top]

private lemma initial_pre (k i : I) (t : ℝ≥0) {A : Set (Ω I)} (hp : past A t) :
    cons k ⁻¹' (A ∩ event 0 i t) =
      (by classical exact if k = i ∧ frozen k ∈ A then Ioi (t : ℝ≥0∞) ×ˢ univ else ∅) := by
  classical
  ext p; change (cons k p ∈ A ∧ inside (cons k p) 0 t ∧ k = i) ↔ _
  rw [cons_zero]; by_cases lt : (t : ℝ≥0∞) < p.1
  · have e := hp (cons k p) (frozen k) (fun u hu ↦ (cons_before k p.1 p.2 ((show (u : ℝ≥0∞) ≤
      t by exact_mod_cast hu).trans_lt lt)).trans (at_frozen k u).symm)
    rw [e]; split_ifs with h
    · exact iff_of_true ⟨h.2, lt, h.1⟩ ⟨lt, trivial⟩
    · simp only [mem_empty_iff_false, iff_false]
      rintro ⟨ha, _, ki⟩
      exact h ⟨ki, ha⟩
  · split_ifs <;> simp [lt]

end

private lemma waited_prod (r : ℝ≥0) (ν : Measure (Ω I)) [IsProbabilityMeasure ν] (k : I) (t s : ℝ≥0)
    {B : Set (I ⊕ Unit)} (hB : MeasurableSet B) :
    ((H r).prod ν) ((Ioi (t : ℝ≥0∞) ×ˢ univ) ∩ cons k ⁻¹' future (t + s) B) =
      H r (Ioi (t : ℝ≥0∞)) * ((H r).prod ν) (cons k ⁻¹' future s B) := by
  classical
  let E u := cons k ⁻¹' future u B
  have mE u : MeasurableSet (E u) := (mfut u hB).preimage (mcons k)
  have f u : Measurable (fun c ↦ ν (Prod.mk c ⁻¹' E u)) := measurable_measure_prodMk_left (mE u)
  rw [Measure.prod_apply ((measurableSet_Ioi.prod MeasurableSet.univ).inter (mE _)),
    Measure.prod_apply (mE s)]
  have slice (c : ℝ≥0∞) : ν (Prod.mk c ⁻¹' ((Ioi (t : ℝ≥0∞) ×ˢ univ) ∩ E (t + s))) =
      (Ioi (t : ℝ≥0∞)).indicator (fun z ↦ ν (Prod.mk z ⁻¹' E (t + s))) c := by
    by_cases hc : c ∈ Ioi (t : ℝ≥0∞)
    · rw [indicator_of_mem hc]; congr 1; ext ω; simp [hc]
    · rw [indicator_of_notMem hc]
      convert measure_empty (μ := ν) using 2
      ext ω
      simp [hc]
  change (∫⁻ c, ν (Prod.mk c ⁻¹' ((Ioi (t : ℝ≥0∞) ×ˢ univ) ∩ E (t + s))) ∂H r) = _
  simp_rw [slice]
  rw [lintegral_indicator measurableSet_Ioi, residual, lintegral_smul_measure,
    lintegral_map (f (t + s)) (by fun_prop), smul_eq_mul]
  congr 1
  apply lintegral_congr
  intro c
  congr 1
  ext ω
  exact iff_of_eq (congrArg (· ∈ B) (cons_residual k ω t s c))

-- On the event that time t falls in interval n at i, split the current holding time
-- at its elapsed age. The initial case uses memorylessness; the successor case strips
-- one completed jump. The event A can look at the entire past, not only the last state.
private lemma local_markov {μ : I → Measure (Ω I)} (starts : Starts Q q μ)
    (sumJ : ∀ i, ∑' j, J Q q i j = 1)
    (n : ℕ) (k i : I) (t s : ℝ≥0) (A : Set (Ω I)) (ma : MeasurableSet A) (hp : past A t)
    (B : Set (I ⊕ Unit)) (mb : MeasurableSet B) :
    μ k ((A ∩ event n i t) ∩ future (t + s) B) = μ k (A ∩ event n i t) * μ i (future s B) := by
  classical
  let (j : I) := (starts j).1
  have unfoldM (u : I) (C : Set (Ω I)) (hm : MeasurableSet C) :
      μ u C = ∑' j, J Q q u j * ((H (q u)).prod (μ j)) (cons u ⁻¹' C) := by
    rw [← renew_apply μ Q q u hm, renew_eq starts sumJ]
  induction n generalizing k i t A with
  | zero =>
    rw [unfoldM k _ ((ma.inter (mevent ..)).inter (mfut _ mb)), unfoldM k _ (ma.inter (mevent ..)),
      preimage_inter, initial_pre k i t hp]
    by_cases h : k = i ∧ frozen k ∈ A
    · rw [ite_eq_left h]; obtain ⟨rfl, _⟩ := h
      simp_rw [waited_prod _ _ _ _ _ mb, Measure.prod_prod, measure_univ, mul_one]
      rw [unfoldM k _ (mfut _ mb)]
      simp_rw [mul_left_comm (J Q q k _) (H (q k) _), mul_comm (J Q q k _) (H (q k) _)]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, sumJ, mul_one]
    · simp [h]
  | succ n ih =>
    let C := A ∩ event (n + 1) i t
    have mc : MeasurableSet C := ma.inter (mevent ..)
    have inner (j : I) (c : ℝ≥0∞) :
        μ j (Prod.mk c ⁻¹' (cons k ⁻¹' (C ∩ future (t + s) B))) =
        μ j (Prod.mk c ⁻¹' (cons k ⁻¹' C)) * μ i (future s B) := by
      by_cases le : c ≤ (t : ℝ≥0∞)
      · obtain ⟨v, rfl⟩ := (⟨c.toNNReal,
          ENNReal.coe_toNNReal (le.trans_lt ENNReal.coe_lt_top).ne⟩ : ∃ v : ℝ≥0, (v : ℝ≥0∞) = c)
        have vt : v ≤ t := by exact_mod_cast le
        obtain ⟨u, rfl⟩ := exists_add_of_le vt
        let g (w : Ω I) := cons k ((v : ℝ≥0∞), w)
        have mg : Measurable g := (mcons k).comp (measurable_const.prodMk measurable_id)
        have ec : Prod.mk (v : ℝ≥0∞) ⁻¹' (cons k ⁻¹' C) = g ⁻¹' A ∩ event n i u := by
          ext w
          change (_ ∧ inside (cons k ((v : ℝ≥0∞), w)) (n + 1) (v + u) ∧ _) ↔ _
          rw [cons_inside]
          rfl
        have ef : Prod.mk (v : ℝ≥0∞) ⁻¹' (cons k ⁻¹' future (v + u + s) B) = future (u + s) B := by
          ext w
          change X (cons k ((v : ℝ≥0∞), w)) (v + u + s) ∈ B ↔ X w (u + s) ∈ B
          rw [add_assoc, cons_after]
        rw [preimage_inter, preimage_inter, ec, ef]
        apply ih j i u (g ⁻¹' A) (ma.preimage mg)
        simpa only [add_tsub_cancel_left] using past_cons hp k v (show v ≤ v + u from le_self_add)
      · have ec : Prod.mk c ⁻¹' (cons k ⁻¹' C) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr; intro w hw
          have he := hw.2.1.1
          change time (cons k (c, w)) (n + 1) ≤ _ at he
          rw [cons_time] at he
          exact le (le_self_add.trans he)
        rw [preimage_inter, preimage_inter, ec]; simp
    rw [unfoldM k _ (mc.inter (mfut _ mb)), unfoldM k _ mc, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro j
    rw [Measure.prod_apply ((mc.inter (mfut _ mb)).preimage (mcons k)),
      Measure.prod_apply (mc.preimage (mcons k)), mul_assoc]
    simp_rw [inner]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (mc.preimage (mcons k)))]

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma absorbed (w : Ω I) (t s : ℝ≥0) (h : X w t = Sum.inr ()) : X w (t + s) = Sum.inr () :=
  (at_death ..).mpr (((at_death ..).mp h).trans (by simp))

private instance : MeasurableSingletonClass (I ⊕ Unit) :=
  ⟨fun _ ↦ measurableSet_sum_iff.mpr ⟨.of_discrete, .of_discrete⟩⟩

/-! ### Pasting the live intervals and the cemetery event -/

private def transition (μ : I → Measure (Ω I)) (s : ℝ≥0) : Kernel (I ⊕ Unit) (I ⊕ Unit) :=
  Kernel.ofFunOfCountable fun
    | .inl i => (μ i).map (fun w ↦ X w s)
    | .inr _ => Measure.dirac (.inr ())

private instance trans_prob (μ : I → Measure (Ω I)) [∀ i, IsProbabilityMeasure (μ i)] (s : ℝ≥0) :
    IsMarkovKernel (transition μ s) := by
  constructor; intro x; cases x with
  | inl i =>
    refine ⟨?_⟩
    change (μ i).map (fun w ↦ X w s) univ = 1
    rw [Measure.map_apply (mx_at s) MeasurableSet.univ]; simp
  | inr _ => exact Measure.dirac.isProbabilityMeasure

private lemma trans_live (μ : I → Measure (Ω I)) (i : I) (s : ℝ≥0) (B : Set (I ⊕ Unit)) (mb :
    MeasurableSet B) :
    transition μ s (.inl i) B = μ i (future s B) := Measure.map_apply (mx_at s) mb

private def cell (t : ℝ≥0) : Option (ℕ × I) → Set (Ω I)
  | none => future t {Sum.inr ()}
  | some (n, i) => event n i t

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma cells (t : ℝ≥0) : (⋃ l, cell (I := I) t l) = univ := by
  apply eq_univ_of_forall; intro w; cases e : X w t with
  | inl i =>
    obtain ⟨n, hn, hi⟩ := (value_iff ..).mp e
    exact mem_iUnion.mpr ⟨some (n, i), hn, hi⟩
  | inr u => cases u; exact mem_iUnion.mpr ⟨none, e⟩

private lemma mcell (t : ℝ≥0) (l : Option (ℕ × I)) : MeasurableSet (cell t l) := by
  rcases l with _ | ⟨n, i⟩
  · exact mfut _ (measurableSet_singleton _)
  · exact mevent ..

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma unique_cell {w : Ω I} {t : ℝ≥0} {l l' : Option (ℕ × I)} (h : w ∈ cell t l) (h' :
    w ∈ cell t l') : l = l' := by
  rcases l with _ | ⟨n, i⟩ <;> rcases l' with _ | ⟨m, j⟩
  · rfl
  · have e : X w t = .inr () := h; rw [at_inside h'.1] at e; contradiction
  · have e : X w t = .inr () := h'; rw [at_inside h.1] at e; contradiction
  · obtain rfl := inside_unique h.1 h'.1; obtain rfl := h.2.symm.trans h'.2; rfl

private lemma markov_point {μ : I → Measure (Ω I)} (starts : Starts Q q μ) (sumJ : ∀ i, ∑' j,
    J Q q i j = 1)
    (k : I) (t s : ℝ≥0) (A : Set (Ω I)) (ma : MeasurableSet A) (hp : past A t)
    (B : Set (I ⊕ Unit)) (mb : MeasurableSet B) :
    μ k (A ∩ future (t + s) B) = ∫⁻ w in A, transition μ s (X w t) B ∂μ k := by
  classical
  let D (l : Option (ℕ × I)) := A ∩ cell t l
  have un : A = ⋃ l, D l := by rw [← inter_iUnion, cells, inter_univ]
  have md l : MeasurableSet (D l) := ma.inter (mcell ..)
  have dj : Pairwise (Function.onFun Disjoint D) := by
    intro l m h
    apply disjoint_left.mpr
    intro w hw hw'
    exact h (unique_cell hw.2 hw'.2)
  rw [un, iUnion_inter, measure_iUnion (fun l m ne ↦
    (dj ne).mono inter_subset_left inter_subset_left) (fun l ↦
    (md l).inter (mfut _ mb)), lintegral_iUnion md dj]
  apply tsum_congr; intro l; rcases l with _ | ⟨n, i⟩
  · have d (w : Ω I) (hw : w ∈ D none) : X w t = Sum.inr () := hw.2
    rw [setLIntegral_congr_fun (g := fun _ ↦ Measure.dirac (.inr () : I ⊕ Unit) B) (md _)
      (fun w hw ↦ by rw [d w hw]; rfl), setLIntegral_const, Measure.dirac_apply' _ mb]
    by_cases dead : (Sum.inr () : I ⊕ Unit) ∈ B
    · rw [indicator_of_mem dead, Pi.one_apply, one_mul, inter_eq_left.mpr]
      intro w hw
      change X w (t + s) ∈ B
      rw [absorbed w t s (d w hw)]
      exact dead
    · rw [indicator_of_notMem dead, zero_mul, Set.disjoint_iff_inter_eq_empty.mp, measure_empty]
      apply disjoint_left.mpr
      intro w hw hf
      apply dead
      exact absorbed w t s (d w hw) ▸ hf
  · have d (w : Ω I) (hw : w ∈ D (some (n, i))) : X w t = .inl i := (value_iff ..).mpr ⟨n, hw.2⟩
    rw [setLIntegral_congr_fun (g := fun _ ↦ μ i (future s B)) (md _) (fun w hw ↦ by rw [d w hw,
      trans_live _ _ _ _ mb]), setLIntegral_const, mul_comm]
    exact local_markov starts sumJ n k i t s A ma hp B mb

private lemma markov {μ : I → Measure (Ω I)} (starts : Starts Q q μ) (sumJ : ∀ i, ∑' j,
    J Q q i j = 1)
    {ρ : ProbabilityMeasure I} {ν : Measure (Ω I)} (hi : HasMinimalCTMCInputLaw Q q ρ ν)
    (t s : ℝ≥0) (A : Set (Ω I)) (ha : MeasurableSet[history t] A) (B : Set (I ⊕ Unit)) (mb :
      MeasurableSet B) :
    ν (A ∩ future (t + s) B) = ∫⁻ w in A, transition μ s (X w t) B ∂ν := by
  obtain ⟨ma, hp⟩ := past_of_history ha
  rw [← mixture_eq starts hi, mix, Measure.sum_apply _ (ma.inter (mfut _ mb)),
    Measure.restrict_sum _ ma, lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [smul_apply, Measure.restrict_smul, lintegral_smul_measure,
    markov_point starts sumJ k t s A ma hp B mb]

omit [Countable I] in
private lemma good_clocks (K : Kernel I I) [IsMarkovKernel K] (q : I → ℝ≥0) (ρ :
    ProbabilityMeasure I) :
    ∀ᵐ w ∂law K q ρ, ∀ n, 0 < w.2 n ∧ (q (w.1 n) = 0 → w.2 n = ⊤) := by
  apply ae_all_iff.mpr; intro n
  apply Measure.ae_compProd_of_ae_ae
  · change MeasurableSet ({w : Ω I | 0 < w.2 n} ∩ {w : Ω I | q (w.1 n) = 0 → w.2 n = ⊤})
    refine (measurableSet_lt measurable_const (by fun_prop)).inter ?_
    have eq : {w : Ω I | q (w.1 n) = 0 → w.2 n = ⊤} = {w | q (w.1 n) = 0}ᶜ ∪ {w | w.2 n = ⊤} := by
      ext
      simp [imp_iff_not_or]
    rw [eq]
    exact (measurableSet_eq_fun ((Measurable.of_discrete (f := q)).comp
      (by fun_prop)) measurable_const).compl.union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  · apply ae_of_all
    intro y
    apply ae_of_ae_map (p := fun c ↦ 0 < c ∧ (q (y n) = 0 → c = ⊤)) (f := fun z : ℕ → ℝ≥0∞ ↦ z n)
      (measurable_pi_apply _).aemeasurable
    change ∀ᵐ c ∂(Measure.infinitePi (fun l ↦ H (q (y l)))).map (fun z ↦ z n),
      0 < c ∧ (q (y n) = 0 → c = ⊤)
    rw [Measure.infinitePi_map_eval]; by_cases hz : q (y n) = 0
    · simp [hz, H, minimalCTMCHoldingMeasure, ae_dirac_eq]
    · simpa [hz] using hold_pos (q (y n))

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma zero_stays {w : Ω I} (h : ∀ n, q (w.1 n) = 0 → w.2 n = ⊤) (i : I) (t s : ℝ≥0) (hz :
    q i = 0) (hi : X w t = Sum.inl i) : X w (t + s) = Sum.inl i := by
  obtain ⟨n, hn, rfl⟩ := (value_iff ..).mp hi; apply at_inside (n := n)
  refine ⟨hn.1.trans (by simp), ?_⟩
  rw [time_succ, h n hz, add_top]
  exact ENNReal.coe_lt_top

private lemma survival_row (μ : I → Measure (Ω I)) (i : I) (t : ℝ≥0) :
    (∑' j : I, transition μ t (Sum.inl i) {Sum.inl j}) = μ i {w | (t : ℝ≥0∞) < death w} := by
  let f (j : I) := future t {Sum.inl j}
  have dj : Pairwise (Function.onFun Disjoint f) := by
    intro a b ne
    apply disjoint_left.mpr
    intro w ha hb
    exact ne (Sum.inl.inj ((show X w t = Sum.inl a from ha).symm.trans hb))
  have un : (⋃ j, f j) = {w : Ω I | (t : ℝ≥0∞) < death w} := by
    ext w; simp only [mem_iUnion, mem_ofPred_eq]; rw [before_iff]; constructor
    · rintro ⟨j, hj⟩; obtain ⟨n, hn, _⟩ := (value_iff w t j).mp hj; exact ⟨_, hn⟩
    · rintro ⟨n, hn⟩; exact ⟨_, at_inside hn⟩
  rw [← un, measure_iUnion dj (fun _ ↦ mfut _ (measurableSet_singleton _))]
  exact tsum_congr (fun j ↦ trans_live μ i t _ (measurableSet_singleton _))

omit [Countable I] [DiscreteMeasurableSpace I] in
private lemma mdeath : Measurable (death (I := I)) := by
  unfold death minimalCTMCExplosionTime minimalCTMCJumpTime
  fun_prop

private lemma conservative_iff (μ : I → Measure (Ω I)) [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    (∀ t : ℝ≥0, (∑' j : I, transition μ t (Sum.inl i) {Sum.inl j}) = 1) ↔ μ i {w | death w = ∞} =
      1 := by
  simp_rw [survival_row]
  rw [← ae_iff_prob_eq_one (measurableSet_setOfPred.mp
    (measurableSet_eq_fun mdeath measurable_const))]
  constructor
  · intro h; have all : ∀ᵐ w ∂μ i, ∀ n : ℕ, (n : ℝ≥0∞) < death w := by
      apply ae_all_iff.mpr
      intro n
      have e := (ae_iff_prob_eq_one (measurableSet_setOfPred.mp
        (measurableSet_lt measurable_const mdeath))).mpr (h (n : ℝ≥0))
      simpa using e
    filter_upwards [all] with w hw
    by_contra ht
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ht
    exact (hw n).not_ge hn.le
  · intro h t
    apply (ae_iff_prob_eq_one (measurableSet_setOfPred.mp
      (measurableSet_lt measurable_const mdeath))).mp
    filter_upwards [h] with w hw
    rw [hw]
    exact ENNReal.coe_lt_top

end
end MinimalConstruction
open MinimalConstruction MeasureTheory Set
open scoped ENNReal NNReal

open scoped Classical in
/-- **The minimal countable continuous-time Markov chain.** Construct the law of the jump
chain and its holding times for every starting distribution and a stable conservative rate
matrix. The path is jointly measurable in time and the trajectory. Under each constructed
input law, almost every path is right-continuous and remains at any zero-rate state it
reaches. It enters the cemetery at a finite explosion, including at the explosion time.
One family of kernels works for all initial laws. At deterministic times it satisfies the
Markov identity for every event in the natural past. The row mass on ordinary states at
time $t$ is the probability of survival strictly past $t$; the joint coordinate law is unique.

The diagonal condition identifies the supplied exit rates with the negative diagonal of the rate
matrix; the construction itself uses the off-diagonal entries and those supplied rates.
The original nonempty-state-space assumption is retained. No default state is needed:
initial laws are already probability measures, and the cemetery handles missing intervals.
No uniform bound on rates or nonexplosion assumption is made.

Source: P. S. Dey, *Applied Stochastic Processes* (2024),
[Lecture 20](https://psdey.web.illinois.edu/MATH466SP24/lec20.pdf), pp. 20-1–20-4:
clock construction, Example 20.2 (pure birth) and Theorem 20.10 (minimal chain). -/
public theorem exists_minimalCTMC {I : Type*} [Nonempty I] [Countable I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0)
    (h_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (h_diagonal : ∀ i, (q i : ℝ) = -Q i i)
    (h_conservative : ∀ i, HasSum (fun j => if j = i then 0 else Q i j) (q i : ℝ)) :
    ∃ (μ : ProbabilityMeasure I → Measure ((ℕ → I) × (ℕ → ℝ≥0∞)))
      (P : ℝ≥0 → Kernel (I ⊕ Unit) (I ⊕ Unit)),
      let X := fun t ω => minimalCTMCPath (I := I) ω t
      let ζ := minimalCTMCExplosionTime (I := I)
      let F := fun t : ℝ≥0 =>
        ⨆ u : {s : ℝ≥0 // s ≤ t}, MeasurableSpace.comap (X u.1) inferInstance
      (∀ ρ, HasMinimalCTMCInputLaw Q q ρ (μ ρ) ∧
        ∀ ν, HasMinimalCTMCInputLaw Q q ρ ν → ν = μ ρ) ∧
      Measurable (fun tω : ℝ≥0 × ((ℕ → I) × (ℕ → ℝ≥0∞)) => X tω.1 tω.2) ∧
      (∀ ρ, ∀ᵐ ω ∂μ ρ,
        (∀ n, 0 < ω.2 n) ∧
        (∀ t : ℝ≥0, X t ω = (Sum.inr ()) ↔ ζ ω ≤ (t : ℝ≥0∞)) ∧
        (∀ (t : ℝ≥0) n, minimalCTMCJumpTime ω n ≤ (t : ℝ≥0∞) →
          (t : ℝ≥0∞) < minimalCTMCJumpTime ω (n + 1) → X t ω = Sum.inl (ω.1 n)) ∧
        (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
          ∃! n, minimalCTMCJumpTime ω n ≤ (t : ℝ≥0∞) ∧
            (t : ℝ≥0∞) < minimalCTMCJumpTime ω (n + 1)) ∧
        (∀ t, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, t ≤ s → s < t + ε → X s ω = X t ω) ∧
        (∀ t s, X t ω = (Sum.inr ()) → X (t + s) ω = (Sum.inr ())) ∧
        (∀ i t s, q i = 0 → X t ω = Sum.inl i → X (t + s) ω = Sum.inl i)) ∧
      (∀ t, IsMarkovKernel (P t)) ∧
      (∀ t, P t (Sum.inr ()) = Measure.dirac (Sum.inr ())) ∧
      (∀ i t, P t (Sum.inl i) = (μ (⟨Measure.dirac i, inferInstance⟩)).map (X t)) ∧
      (∀ (ρ : ProbabilityMeasure I) (t s : ℝ≥0)
        (A : Set ((ℕ → I) × (ℕ → ℝ≥0∞))) (B : Set (I ⊕ Unit)),
        MeasurableSet[F t] A → MeasurableSet B →
          μ ρ (A ∩ {ω | X (t + s) ω ∈ B}) = ∫⁻ ω in A, P s (X t ω) B ∂μ ρ) ∧
      (∀ i t, (∑' j : I, P t (Sum.inl i) {Sum.inl j}) =
        μ (⟨Measure.dirac i, inferInstance⟩) {ω | (t : ℝ≥0∞) < ζ ω}) ∧
      (∀ i, (∀ t, (∑' j : I, P t (Sum.inl i) {Sum.inl j}) = 1) ↔
        μ (⟨Measure.dirac i, inferInstance⟩) {ω | ζ ω = ∞} = 1) ∧
      (∀ ρ ν, HasMinimalCTMCInputLaw Q q ρ ν →
        ν.map (fun ω => fun t => X t ω) = (μ ρ).map (fun ω => fun t => X t ω)) := by
  classical
  have _ := h_diagonal
  let norm := normalized h_nonneg h_conservative
  let K := rows Q q norm
  let laws := law K q
  let μ (i : I) := laws (point i)
  have hi (ρ : ProbabilityMeasure I) : HasMinimalCTMCInputLaw Q q ρ (laws ρ) := input norm ρ
  have st : Starts Q q μ := fun i ↦ hi (point i)
  let (i : I) := (st i).1
  refine ⟨laws, transition μ, fun ρ ↦ ⟨hi ρ, fun _ h ↦ unique_input h (hi ρ)⟩, mx, ?_,
    fun t ↦ trans_prob μ t, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_, survival_row μ, conservative_iff μ, ?_⟩
  · intro ρ; filter_upwards [good_clocks K q ρ] with w hw
    refine ⟨fun n ↦ (hw n).1, at_death w, fun t n lo up ↦ at_inside (n := n) ⟨lo, up⟩, ?_,
      right_const w, absorbed w, zero_stays (fun n ↦ (hw n).2)⟩
    intro t ht
    obtain ⟨n, hn⟩ := (before_iff w t).mp ht
    exact ⟨n, hn, fun _ e ↦ inside_unique e hn⟩
  · intro ρ t s A B ma mb; exact markov st norm (hi ρ) t s A ma B mb
  · intro ρ ν h; rw [unique_input h (hi ρ)]

end ProbabilityTheory
