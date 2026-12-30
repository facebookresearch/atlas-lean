/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirectedConfiguration.Dynamics
public import MathlibExt.Probability.DirectedConfiguration.Limits
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.FiniteProductDistance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coalescing walks that mix quickly

For a stochastic matrix `P` on a finite set of vertices, `walk P t` is the transition matrix of the
walk that jumps at rate one according to `P`, and `meet P t` gives the meeting probabilities of two
such walks. `IsMeanField` collects the conditions on a family of walks (fast mixing, small
stationary masses, and a separation rate asymptotic to the inverse of a time scale) under which the
number of coalescing walks follows Kingman's coalescent on that time scale. For the walks on uniform
stub matchings with prescribed degrees, `IsMeanField.quenchedLimits` gives the limits of the
meeting, coalescence and two-colour consensus laws.
-/

@[expose] public section

namespace DirectedConfiguration

/-!
## The random map driving meeting, coalescence and consensus

For a stochastic matrix `P` on `Fin n`, compose the maps `move x y` along arrows `x → y` that
ring at rate `P x y`. The law `flow P t` of the resulting random self-map of the vertices at
time `t` determines the transition probabilities of coalescing walks, of pairs of walks and of
the voter model.
-/

section RandomMap

open ProbabilityTheory Matrix Finset

variable {n : ℕ}

/-- The generator on configurations in which, for each ordered pair `(x, y)` of vertices, an
arrow from `x` to `y` rings at rate `P x y` and replaces the configuration `s` by `update s x y`.
Its entry at `(s, t)` is the sum over `x` and `y` of `P x y` times the indicator of
`update s x y = t` minus the indicator of `s = t`; no sign condition on `P` is imposed. For the
jump matrix of a matching `w` this is `Degrees.arrowGenerator`. -/
noncomputable def arrowGen (P : Matrix (Fin n) (Fin n) ℝ) {S : Type*} [DecidableEq S]
    (update : S → Fin n → Fin n → S) : Matrix S S ℝ := fun s t =>
  ∑ x, ∑ y, P x y * ((if update s x y = t then 1 else 0) - (if s = t then 1 else 0))

variable (P : Matrix (Fin n) (Fin n) ℝ)

private theorem arrowGen_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (update : S → Fin n → Fin n → S) (f : S → ℝ) (s : S) :
    (arrowGen P update *ᵥ f) s = ∑ x, ∑ y, P x y * (f (update s x y) - f s) := by
  simp only [mulVec, dotProduct, arrowGen, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_assoc, sub_mul, ite_mul, one_mul, zero_mul, mul_sub, mul_ite, mul_zero,
    sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

private theorem isRateMatrix_arrowGen {P : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {S : Type*} [Fintype S] [DecidableEq S]
    (update : S → Fin n → Fin n → S) : IsRateMatrix (arrowGen P update) where
  nonneg_of_ne := by
    intro s t h
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hP x y) ?_
    simp only [h, ite_false, sub_zero]
    split <;> norm_num
  sum_row := by
    intro s
    have h := arrowGen_mulVec P update (fun _ => 1) s
    simpa [mulVec, dotProduct] using h

-- Two arrow dynamics related by an equivariant map of configurations are intertwined.
private theorem ctmcTransition_arrowGen_mulVec_comp {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] (update : S → Fin n → Fin n → S)
    (update' : S' → Fin n → Fin n → S') (T : S → S')
    (hT : ∀ s x y, T (update s x y) = update' (T s) x y) (t : ℝ) (f : S' → ℝ) (s : S) :
    (ctmcTransition (arrowGen P update) t *ᵥ (f ∘ T)) s =
      (ctmcTransition (arrowGen P update') t *ᵥ f) (T s) := by
  set A := arrowGen P update
  set B := arrowGen P update'
  have hAB (g : S' → ℝ) : A *ᵥ (g ∘ T) = (B *ᵥ g) ∘ T := by
    ext s
    rw [Function.comp_apply, arrowGen_mulVec, arrowGen_mulVec]
    simp only [Function.comp_apply, hT]
  let M : Matrix S S' ℝ := fun s s' => if T s = s' then 1 else 0
  have hM (g : S' → ℝ) : M *ᵥ g = g ∘ T := by
    ext s; simp [M, mulVec, dotProduct]
  have hcomm : A * M = M * B := by
    refine Matrix.ext_iff_mulVec.2 fun g => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hM, hM, hAB]
  have hexp : ctmcTransition A t * M = M * ctmcTransition B t := by
    let := Matrix.linftyOpNormedRing (n := S) (α := ℝ)
    let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := S) (α := ℝ)
    let := Matrix.linftyOpNormedRing (n := S') (α := ℝ)
    let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := S') (α := ℝ)
    have hpow (k : ℕ) : (t • A) ^ k * M = M * (t • B) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.mul_assoc, Matrix.smul_mul, hcomm, ← Matrix.mul_smul,
          ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
    have h1' : HasSum (fun k => ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) * M)
        (ctmcTransition A t * M) :=
      h1.map (AddMonoidHom.mk' (fun X : Matrix S S ℝ => X * M) fun X Y => Matrix.add_mul X Y M)
        (continuous_id.matrix_mul continuous_const)
    have h2' : HasSum (fun k => M * ((k.factorial : ℝ)⁻¹ • (t • B) ^ k))
        (M * ctmcTransition B t) :=
      h2.map (AddMonoidHom.mk' (fun X : Matrix S' S' ℝ => M * X) fun X Y => Matrix.mul_add M X Y)
        (continuous_const.matrix_mul continuous_id)
    refine h1'.unique (h2'.congr_fun ?_)
    intro k
    simp [hpow]
  rw [← hM, mulVec_mulVec, hexp, ← mulVec_mulVec, hM, Function.comp_apply]

/-- Move a labelled family `s` of positions along the arrow from `x` to `y`: the members at `x` go
to `y` and all others stay. -/
def moveAll {I : Type*} (s : I → Fin n) (x y : Fin n) : I → Fin n := fun i => move x y (s i)

/-- The entry at `(id, φ)` of `exp (t • arrowGen P moveAll)`. For `P` with nonnegative entries and
`0 ≤ t` it is the probability that the random self-map of the vertices, started from the identity
and followed by the move along `x → y` whenever that arrow rings, the arrows ringing independently
at the rates `P x y`, is `φ` at time `t`. -/
noncomputable def flow (t : ℝ) (φ : Fin n → Fin n) : ℝ :=
  ctmcTransition (arrowGen P (moveAll (I := Fin n))) t id φ

variable {P}

private theorem flow_nonneg (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (φ : Fin n → Fin n) :
    0 ≤ flow P t φ :=
  (isRateMatrix_arrowGen hP _).ctmcTransition_nonneg ht _ _

private theorem sum_flow (hP : ∀ x y, 0 ≤ P x y) (t : ℝ) : ∑ φ, flow P t φ = 1 :=
  (isRateMatrix_arrowGen hP _).sum_ctmcTransition t _

-- Any system of coalescing positions is driven by the flow.
private theorem ctmcTransition_moveAll_mulVec {I : Type*} [Fintype I] [DecidableEq I] (t : ℝ)
    (s : I → Fin n) (f : (I → Fin n) → ℝ) :
    (ctmcTransition (arrowGen P moveAll) t *ᵥ f) s = ∑ φ, flow P t φ * f (φ ∘ s) := by
  have h := ctmcTransition_arrowGen_mulVec_comp P (moveAll (I := Fin n)) (moveAll (I := I))
    (fun φ => φ ∘ s) (fun _ _ _ => rfl) t f id
  rw [Function.id_comp] at h
  rw [← h]
  rfl

private theorem ctmcTransition_pair_mulVec (t : ℝ) (a b : Fin n) (f : Fin n × Fin n → ℝ) :
    (ctmcTransition (arrowGen P fun (s : Fin n × Fin n) x y => (move x y s.1, move x y s.2)) t
      *ᵥ f) (a, b) = ∑ φ, flow P t φ * f (φ a, φ b) := by
  have h := ctmcTransition_arrowGen_mulVec_comp P (moveAll (I := Fin n))
    (fun (s : Fin n × Fin n) x y => (move x y s.1, move x y s.2))
    (fun φ => (φ a, φ b)) (fun _ _ _ => rfl) t f id
  exact h.symm

-- Left and right compositions of the flow with arrow moves commute.
private theorem commute_left_right :
    Commute (arrowGen P (moveAll (I := Fin n)))
      (arrowGen P fun (φ : Fin n → Fin n) x y => φ ∘ move x y) := by
  have hg {S : Type} [Fintype S] [DecidableEq S] (u : S → Fin n → Fin n → S) (f : S → ℝ)
      (s : S) : (arrowGen P u *ᵥ f) s =
        ∑ p : Fin n × Fin n, P p.1 p.2 * (f (u s p.1 p.2) - f s) := by
    rw [arrowGen_mulVec, Fintype.sum_prod_type]
  refine Matrix.ext_iff_mulVec.2 fun g => ?_
  ext φ
  rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hg]
  simp only [hg, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have h : moveAll φ q.1 q.2 ∘ move p.1 p.2 = moveAll (φ ∘ move p.1 p.2) q.1 q.2 := rfl
  rw [h]
  ring

-- The law of the flow does not depend on the side on which moves are composed.
private theorem flow_eq_right (t : ℝ) (φ : Fin n → Fin n) :
    flow P t φ =
      ctmcTransition (arrowGen P fun (φ : Fin n → Fin n) x y => φ ∘ move x y) t id φ := by
  set L := arrowGen P (moveAll (I := Fin n))
  set R := arrowGen P fun (φ : Fin n → Fin n) x y => φ ∘ move x y
  let δ : (Fin n → Fin n) → ℝ := Pi.single id 1
  have hδ : δ ᵥ* (L - R) = 0 := by
    ext ψ
    simp only [δ, single_one_vecMul, Pi.zero_apply]
    exact sub_self _
  have h := (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition δ (L - R)).1 hδ t
  have hsplit : ctmcTransition L t = ctmcTransition (L - R) t * ctmcTransition R t := by
    unfold ctmcTransition
    have hc : Commute L R := commute_left_right
    rw [← Matrix.exp_add_of_commute _ _
      (((hc.sub_left (Commute.refl R)).smul_left t).smul_right t), ← smul_add, sub_add_cancel]
  have h2 : δ ᵥ* ctmcTransition L t = δ ᵥ* ctmcTransition R t := by
    rw [hsplit, ← vecMul_vecMul, h]
  simpa [δ, flow] using congrFun h2 φ

-- Duality: the voter model reads the initial opinions through the same random map.
private theorem ctmcTransition_copyAlong_mulVec (t : ℝ) (η : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) :
    (ctmcTransition (arrowGen P copyAlong) t *ᵥ f) η = ∑ φ, flow P t φ * f (η ∘ φ) := by
  have hT (φ : Fin n → Fin n) (x y : Fin n) :
      η ∘ (φ ∘ move x y) = copyAlong (η ∘ φ) x y := by
    ext z
    simp only [Function.comp_apply, copyAlong, move, Function.update_apply]
    split <;> rfl
  have h := ctmcTransition_arrowGen_mulVec_comp P (fun (φ : Fin n → Fin n) x y => φ ∘ move x y)
    copyAlong (fun φ => η ∘ φ) hT t f id
  rw [Function.comp_id] at h
  rw [← h]
  simp only [mulVec, dotProduct, flow_eq_right, Function.comp_apply]

-- The semigroup property: independent flows compose.
private theorem sum_flow_add (s t : ℝ) (f : (Fin n → Fin n) → ℝ) :
    ∑ φ, flow P (s + t) φ * f φ = ∑ φ, flow P s φ * ∑ ψ, flow P t ψ * f (ψ ∘ φ) := by
  have h1 (r : ℝ) (g : (Fin n → Fin n) → ℝ) :
      ∑ φ, flow P r φ * g φ = (ctmcTransition (arrowGen P moveAll) r *ᵥ g) id := by
    rw [ctmcTransition_moveAll_mulVec]; simp only [Function.comp_id]
  rw [h1, h1, ctmcTransition_add, ← mulVec_mulVec]
  congr 1
  ext φ
  rw [ctmcTransition_moveAll_mulVec]

@[simp] private theorem sum_flow_zero (f : (Fin n → Fin n) → ℝ) : ∑ φ, flow P 0 φ * f φ = f id := by
  simp [flow, Matrix.one_apply]

end RandomMap

/-!
## Absorption laws read off the random map

The distribution functions of the meeting, coalescence and consensus times are averages over
the flow of functions which only increase when further moves are composed.
-/

section Absorption

open ProbabilityTheory MeasureTheory Matrix Finset Filter
open scoped ENNReal NNReal Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- The mean `∑ φ, flow P t φ * h φ` of a real function `h` of the self-maps of the vertices under
the random self-map at time `t` driven by arrows ringing at the rates `P x y`. -/
noncomputable def avg (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (h : (Fin n → Fin n) → ℝ) : ℝ :=
  ∑ φ, flow P t φ * h φ

-- The number of positions still occupied.
private def blocks {I : Type*} [Fintype I] (φ : I → Fin n) : ℕ := (univ.image φ).card

private theorem blocks_comp_le {I : Type*} [Fintype I] (ψ : Fin n → Fin n) (φ : I → Fin n) :
    blocks (ψ ∘ φ) ≤ blocks φ := by
  unfold blocks
  rw [← image_image]
  exact card_image_le

private theorem blocks_comp_right_le {I J : Type*} [Fintype I] [Fintype J] (φ : I → Fin n)
    (e : J → I) :
    blocks (φ ∘ e) ≤ blocks φ := by
  unfold blocks
  refine card_le_card fun x hx => ?_
  simp only [mem_image, mem_univ, true_and, Function.comp_apply] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  exact ⟨e j, hj⟩

private theorem blocks_pos {I : Type*} [Fintype I] [Nonempty I] (φ : I → Fin n) : 0 < blocks φ :=
  card_pos.2 (univ_nonempty.image φ)

private theorem blocks_le_card {I : Type*} [Fintype I] (φ : I → Fin n) :
    blocks φ ≤ Fintype.card I :=
  card_image_le

private theorem blocks_le_one_iff {I : Type*} [Fintype I] (φ : I → Fin n) :
    blocks φ ≤ 1 ↔ ∀ i j, φ i = φ j := by
  simp only [blocks, card_le_one, mem_image, mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

private theorem avg_nonneg (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) {h : (Fin n → Fin n) → ℝ}
    (hh : ∀ φ, 0 ≤ h φ) : 0 ≤ avg P t h :=
  sum_nonneg fun φ _ => mul_nonneg (flow_nonneg hP ht φ) (hh φ)

private theorem avg_mono (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) {h g : (Fin n → Fin n) → ℝ}
    (hh : ∀ φ, h φ ≤ g φ) : avg P t h ≤ avg P t g :=
  sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (hh φ) (flow_nonneg hP ht φ)

/-- If all entries of `P` are nonnegative, then at every real time `t` the mean of a constant
function under the random self-map driven by `P` is that constant. -/
theorem avg_const (hP : ∀ x y, 0 ≤ P x y) (t c : ℝ) : avg P t (fun _ => c) = c := by
  rw [avg, ← sum_mul, sum_flow hP, one_mul]

private theorem avg_add (t : ℝ) (h g : (Fin n → Fin n) → ℝ) :
    avg P t (fun φ => h φ + g φ) = avg P t h + avg P t g := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_sub (t : ℝ) (h g : (Fin n → Fin n) → ℝ) :
    avg P t (fun φ => h φ - g φ) = avg P t h - avg P t g := by
  simp only [avg, mul_sub, sum_sub_distrib]

private theorem avg_const_mul (t c : ℝ) (h : (Fin n → Fin n) → ℝ) :
    avg P t (fun φ => c * h φ) = c * avg P t h := by
  simp only [avg, mul_sum]; exact sum_congr rfl fun _ _ => by ring

private theorem avg_sum {ι : Type*} (s : Finset ι) (t : ℝ) (h : ι → (Fin n → Fin n) → ℝ) :
    avg P t (fun φ => ∑ i ∈ s, h i φ) = ∑ i ∈ s, avg P t (h i) := by
  simp only [avg, mul_sum]; exact sum_comm

private theorem avg_comp_add (s t : ℝ) (h : (Fin n → Fin n) → ℝ) :
    avg P (s + t) h = avg P s fun φ => avg P t fun ψ => h (ψ ∘ φ) :=
  sum_flow_add s t h

/-- At time zero the mean of `h` under the random self-map driven by any matrix `P` is the value of
`h` at the identity map. -/
@[simp] theorem avg_zero (h : (Fin n → Fin n) → ℝ) : avg P 0 h = h id := sum_flow_zero h

private theorem abs_avg_le (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) {h g : (Fin n → Fin n) → ℝ}
    (hh : ∀ φ, |h φ| ≤ g φ) : |avg P t h| ≤ avg P t g := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ?_)
  rw [abs_mul, abs_of_nonneg (flow_nonneg hP ht φ)]
  exact mul_le_mul_of_nonneg_left (hh φ) (flow_nonneg hP ht φ)

private theorem hasDerivAt_avg (t : ℝ) (h : (Fin n → Fin n) → ℝ) :
    HasDerivAt (fun t => avg P t h)
      (avg P t fun φ => ∑ x, ∑ y, P x y * (h (moveAll φ x y) - h φ)) t := by
  have hd := hasDerivAt_ctmcTransition_forward (arrowGen P (moveAll (I := Fin n))) t
  have h1 (φ : Fin n → Fin n) := (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd id)) φ
  have h2 := HasDerivAt.fun_sum (u := univ) fun φ _ => (h1 φ).mul_const (h φ)
  refine h2.congr_deriv ?_
  have e (φ : Fin n → Fin n) : ∑ x, ∑ y, P x y * (h (moveAll φ x y) - h φ) =
      (arrowGen P moveAll *ᵥ h) φ := (arrowGen_mulVec P moveAll h φ).symm
  have e2 := congrFun (mulVec_mulVec h (ctmcTransition (arrowGen P moveAll) t)
    (arrowGen P (moveAll (I := Fin n)))) id
  simp only [avg, e]
  exact e2.symm

private theorem continuous_avg (h : (Fin n → Fin n) → ℝ) : Continuous fun t => avg P t h :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_avg t h).continuousAt

-- Averages of observables which increase along the flow are monotone in time.
private theorem avg_mono_time (hP : ∀ x y, 0 ≤ P x y) {h : (Fin n → Fin n) → ℝ}
    (hh : ∀ ψ φ, h φ ≤ h (ψ ∘ φ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    avg P s h ≤ avg P t h := by
  have h1 := avg_comp_add (P := P) s (t - s) h
  rw [add_sub_cancel] at h1
  rw [h1]
  refine avg_mono hP hs fun φ => ?_
  calc h φ = avg P (t - s) fun _ => h φ := (avg_const hP _ _).symm
    _ ≤ _ := avg_mono hP (sub_nonneg.2 hst) fun ψ => hh ψ φ

-- The probability that more than one position is occupied at time `t`.
private noncomputable def uncoalesced (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  avg P t fun φ => if blocks φ ≤ 1 then 0 else 1

private theorem uncoalesced_nonneg (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ uncoalesced P t := avg_nonneg hP ht fun φ => by split <;> norm_num

private theorem uncoalesced_le_one (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) :
    uncoalesced P t ≤ 1 := by
  rw [← avg_const hP t 1]
  exact avg_mono hP ht fun φ => by split <;> norm_num

-- Not having coalesced is submultiplicative in time.
private theorem uncoalesced_add_le (hP : ∀ x y, 0 ≤ P x y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    uncoalesced P (s + t) ≤ uncoalesced P s * uncoalesced P t := by
  rw [uncoalesced, avg_comp_add, mul_comm, uncoalesced, uncoalesced, ← avg_const_mul]
  refine avg_mono hP hs fun φ => ?_
  by_cases h : blocks φ ≤ 1
  · have h2 (ψ : Fin n → Fin n) : blocks (ψ ∘ φ) ≤ 1 := (blocks_comp_le ψ φ).trans h
    simp [h, h2, avg]
  · simp only [h, ite_false, mul_one]
    refine avg_mono hP ht fun ψ => ?_
    by_cases h2 : blocks ψ ≤ 1
    · simp [h2, (blocks_comp_right_le ψ φ).trans h2]
    · simp only [h2, ite_false]; split <;> norm_num

private theorem uncoalesced_nat_mul_le (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    uncoalesced P (k * t) ≤ uncoalesced P t ^ k := by
  induction k with
  | zero => simpa using uncoalesced_le_one hP le_rfl
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (uncoalesced_add_le hP (by positivity) ht).trans
      (mul_le_mul_of_nonneg_right ih (uncoalesced_nonneg hP ht))

private theorem uncoalesced_antitone (hP : ∀ x y, 0 ≤ P x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    uncoalesced P t ≤ uncoalesced P s := by
  have h := uncoalesced_add_le hP hs (sub_nonneg.2 hst)
  rw [add_sub_cancel] at h
  exact h.trans (mul_le_of_le_one_right (uncoalesced_nonneg hP hs)
    (uncoalesced_le_one hP (sub_nonneg.2 hst)))

-- Observables of the flow which increase in time and equal one after full coalescence.
private structure IsAbsorption (h : (Fin n → Fin n) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ h φ
  le_one : ∀ φ, h φ ≤ 1
  comp : ∀ ψ φ, h φ ≤ h (ψ ∘ φ)
  eq_one : ∀ φ, blocks φ ≤ 1 → h φ = 1

private theorem IsAbsorption.one_sub_le {h : (Fin n → Fin n) → ℝ} (hh : IsAbsorption h)
    (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) : 1 - avg P t h ≤ uncoalesced P t := by
  have h1 := avg_sub (P := P) t (fun _ => 1) h
  rw [avg_const hP] at h1
  rw [← h1]
  refine avg_mono hP ht fun φ => ?_
  by_cases hb : blocks φ ≤ 1
  · simp [hb, hh.eq_one φ hb]
  · simp [hb, hh.nonneg φ]

private theorem IsAbsorption.avg_le_one {h : (Fin n → Fin n) → ℝ} (hh : IsAbsorption h)
    (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) : avg P t h ≤ 1 :=
  (avg_mono hP ht hh.le_one).trans (avg_const hP t 1).le

-- The absorption distribution function, on the time scale `a`.
private noncomputable def absorptionCdf (P : Matrix (Fin n) (Fin n) ℝ) (h : (Fin n → Fin n) → ℝ)
    (a t : ℝ) : ℝ := if t < 0 then 0 else avg P (t * a) h

private theorem tendsto_uncoalesced (hP : ∀ x y, 0 ≤ P x y) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hu : uncoalesced P t₀ < 1) : Tendsto (uncoalesced P) atTop (𝓝 0) := by
  have h0 := uncoalesced_nonneg hP ht₀.le
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hu
  have hf : Tendsto (fun t : ℝ => ⌊t / t₀⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const ht₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hpow.comp hf) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using uncoalesced_nonneg hP ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine le_trans ?_ (uncoalesced_nat_mul_le hP ht₀.le _)
    refine uncoalesced_antitone hP (by positivity) ?_
    rw [← le_div_iff₀ ht₀]
    exact Nat.floor_le (by positivity)

-- Every absorption observable has a law on the real line once coalescence is certain.
private theorem IsAbsorption.exists_law {h : (Fin n → Fin n) → ℝ} (hh : IsAbsorption h)
    (hP : ∀ x y, 0 ≤ P x y) {a : ℝ} (ha : 0 < a) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hu : uncoalesced P t₀ < 1) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ t, cdf (μ : Measure ℝ) t = absorptionCdf P h a t := by
  have hmono : Monotone (absorptionCdf P h a) := by
    intro s t hst
    unfold absorptionCdf
    by_cases hs : s < 0
    · simp only [hs, ite_true]
      split
      · exact le_rfl
      · exact avg_nonneg hP (mul_nonneg (by linarith) ha.le) hh.nonneg
    · rw [ite_eq_right hs, ite_eq_right (by linarith)]
      exact avg_mono_time hP hh.comp (mul_nonneg (by linarith) ha.le)
        (mul_le_mul_of_nonneg_right hst ha.le)
  have hcont : Continuous fun t => avg P (t * a) h :=
    (continuous_avg h).comp (continuous_id.mul continuous_const)
  let F : StieltjesFunction ℝ :=
    { toFun := absorptionCdf P h a
      mono' := hmono
      right_continuous' := by
        intro t
        by_cases ht : t < 0
        · refine (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
            ?_ ?_
          · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
            simp only [absorptionCdf, Set.mem_Iio.1 hs, ite_true]
          · simp only [absorptionCdf, ht, ite_true]
        · refine hcont.continuousWithinAt.congr (fun s hs => ?_) ?_
          · rw [absorptionCdf, ite_eq_right (not_lt.2 ((not_lt.1 ht).trans hs))]
          · rw [absorptionCdf, ite_eq_right ht] }
  have hbot : Tendsto F atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    exact (ite_eq_left ht).symm
  have htop : Tendsto F atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 1 - uncoalesced P (t * a)) atTop (𝓝 1) := by
      have := ((tendsto_uncoalesced hP ht₀ hu).comp (tendsto_id.atTop_mul_const ha)).const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      change _ ≤ absorptionCdf P h a t
      rw [absorptionCdf, ite_eq_right (not_lt.2 ht)]
      linarith [hh.one_sub_le hP (mul_nonneg ht ha.le)]
    · filter_upwards [eventually_ge_atTop 0] with t ht
      change absorptionCdf P h a t ≤ 1
      rw [absorptionCdf, ite_eq_right (not_lt.2 ht)]
      exact hh.avg_le_one hP (mul_nonneg ht ha.le)
  refine ⟨⟨F.measure, F.isProbabilityMeasure hbot htop⟩, fun t => ?_⟩
  change cdf F.measure t = F t
  rw [cdf_measure_stieltjesFunction F hbot htop]

/-! ### The three laws -/

-- The probability that two independent `p`-distributed walkers have met.
private noncomputable def meetObs (p : Fin n → ℝ) (φ : Fin n → Fin n) : ℝ :=
  ∑ a, ∑ b, p a * p b * if φ a = φ b then 1 else 0

private noncomputable def coalObs (φ : Fin n → Fin n) : ℝ := if blocks φ ≤ 1 then 1 else 0

private noncomputable def consObs (u : ℝ) (φ : Fin n → Fin n) : ℝ :=
  u ^ blocks φ + (1 - u) ^ blocks φ

private theorem isAbsorption_meetObs {p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    IsAbsorption (meetObs p) where
  nonneg φ := sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hp a) (hp b)) (by split <;> norm_num)
  le_one φ := by
    calc meetObs p φ ≤ ∑ a, ∑ b, p a * p b := sum_le_sum fun a _ => sum_le_sum fun b _ =>
          mul_le_of_le_one_right (mul_nonneg (hp a) (hp b)) (by split <;> norm_num)
      _ = 1 := by simp only [← mul_sum, hp1, mul_one]
  comp ψ φ := sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (by
      by_cases h : φ a = φ b
      · simp [h]
      · simp only [h, ite_false]; split <;> norm_num) (mul_nonneg (hp a) (hp b))
  eq_one φ h := by
    have h' := (blocks_le_one_iff φ).1 h
    have h2 (a b : Fin n) : (if φ a = φ b then (1 : ℝ) else 0) = 1 := ite_eq_left (h' a b)
    simp only [meetObs, h2, mul_one, ← mul_sum, hp1]

private theorem isAbsorption_coalObs : IsAbsorption (coalObs (n := n)) where
  nonneg φ := by unfold coalObs; split <;> norm_num
  le_one φ := by unfold coalObs; split <;> norm_num
  comp ψ φ := by
    unfold coalObs
    by_cases h : blocks φ ≤ 1
    · simp [h, (blocks_comp_le ψ φ).trans h]
    · simp only [h, ite_false]; split <;> norm_num
  eq_one φ h := by simp [coalObs, h]

private theorem isAbsorption_consObs [NeZero n] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsAbsorption (consObs (n := n) u) where
  nonneg φ := add_nonneg (pow_nonneg hu0 _) (pow_nonneg (by linarith) _)
  le_one φ := by
    have h := blocks_pos φ
    have h1 := pow_le_of_le_one hu0 hu1 h.ne'
    have h2 := pow_le_of_le_one (by linarith : 0 ≤ 1 - u) (by linarith) h.ne'
    unfold consObs; linarith
  comp ψ φ := add_le_add (pow_le_pow_of_le_one hu0 hu1 (blocks_comp_le ψ φ))
    (pow_le_pow_of_le_one (by linarith) (by linarith) (blocks_comp_le ψ φ))
  eq_one φ h := by
    have h1 : blocks φ = 1 := le_antisymm h (blocks_pos φ)
    simp [consObs, h1]

variable (d : Degrees n) (w : d.Matching)

private theorem jump_nonneg (x y : Fin n) : 0 ≤ d.jump w x y := by unfold Degrees.jump; positivity

-- A scaled absorption probability of any system driven by the flow is a flow average.
private theorem sum_start_mul_eq_avg {S : Type*} [Fintype S] (T : Matrix S S ℝ)
    (start : S → ℝ) (hit : S → Bool) (A : S → (Fin n → Fin n) → S) (t : ℝ)
    (hT : ∀ s (f : S → ℝ), (T *ᵥ f) s = ∑ φ, flow P t φ * f (A s φ)) :
    ∑ s, start s * ∑ z, (if hit z then T s z else 0) =
      avg P t fun φ => ∑ s, start s * if hit (A s φ) then 1 else 0 := by
  have h (s : S) : ∑ z, (if hit z then T s z else 0) =
      ∑ φ, flow P t φ * if hit (A s φ) then 1 else 0 := by
    rw [← hT s fun z => if hit z then 1 else 0]
    simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero]
  simp only [h, avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem meetingLaw_iff [NeZero n] (a : Set.Ioi (0 : ℝ)) (μ : ProbabilityMeasure ℝ) :
    d.MeetingLaw w a μ ↔ ∀ t, cdf (μ : Measure ℝ) t =
      absorptionCdf (d.jump w) (meetObs fun x => (d.initialWalk w x).toReal) a t := by
  refine forall_congr' fun t => ?_
  have key := sum_start_mul_eq_avg (P := d.jump w) _
    (fun s : Fin n × Fin n => (d.initialWalk w s.1).toReal * (d.initialWalk w s.2).toReal)
    (fun s => decide (s.1 = s.2)) (fun s φ => (φ s.1, φ s.2)) (t * a)
    fun s f => ctmcTransition_pair_mulVec _ s.1 s.2 f
  refine iff_of_eq (congrArg (fun r => cdf (μ : Measure ℝ) t = r)
    (congrArg (fun r => if t < 0 then 0 else r) (key.trans ?_)))
  congr 1
  funext φ
  simp only [meetObs, Fintype.sum_prod_type, decide_eq_true_eq]

private theorem coalescenceLaw_iff (a : Set.Ioi (0 : ℝ)) (μ : ProbabilityMeasure ℝ) :
    d.CoalescenceLaw w a μ ↔ ∀ t, cdf (μ : Measure ℝ) t =
      absorptionCdf (d.jump w) coalObs a t := by
  refine forall_congr' fun t => ?_
  have key := sum_start_mul_eq_avg (P := d.jump w) _
    (fun s : Fin n → Fin n => if s = id then (1 : ℝ) else 0)
    (fun s => decide (∀ i j, s i = s j)) (fun s φ => φ ∘ s) (t * a)
    fun s f => ctmcTransition_moveAll_mulVec _ s f
  refine iff_of_eq (congrArg (fun r => cdf (μ : Measure ℝ) t = r)
    (congrArg (fun r => if t < 0 then 0 else r) (key.trans ?_)))
  congr 1
  funext φ
  simp only [coalObs, blocks_le_one_iff, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, Function.comp_id, decide_eq_true_eq]

-- The Bernoulli mass of the opinions which are constant along `φ`.
private theorem sum_bernoulli_const [NeZero n] (u : ℝ) (φ : Fin n → Fin n) :
    ∑ s : Fin n → Bool, (∏ i, if s i then u else 1 - u) *
      (if ∀ i j, (s ∘ φ) i = (s ∘ φ) j then 1 else 0) = consObs u φ := by
  have key (b : Bool) : ∑ s : Fin n → Bool, (∏ i, if s i then u else 1 - u) *
      (if ∀ i, s (φ i) = b then 1 else 0) = (if b then u else 1 - u) ^ blocks φ := by
    have h1 (s : Fin n → Bool) : (∏ i, if s i then u else 1 - u) *
        (if ∀ i, s (φ i) = b then 1 else 0) =
        ∏ i, (if s i then u else 1 - u) *
          (if i ∈ univ.image φ then (if s i = b then 1 else 0) else 1) := by
      rw [prod_mul_distrib]
      congr 1
      rw [prod_ite_mem univ (univ.image φ), univ_inter, prod_ite_zero]
      simp
    simp only [h1]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i c =>
      (if c then u else 1 - u) * (if i ∈ univ.image φ then (if c = b then 1 else 0) else 1)]
    have h2 (i : Fin n) : ∑ c : Bool, (if c then u else 1 - u) *
        (if i ∈ univ.image φ then (if c = b then 1 else 0) else 1) =
        if i ∈ univ.image φ then (if b then u else 1 - u) else 1 := by
      by_cases hi : i ∈ univ.image φ
      · cases b <;> simp [hi]
      · simp [hi]
    simp only [h2]
    rw [prod_ite_mem, univ_inter, prod_const, blocks]
  have h3 (s : Fin n → Bool) : (if ∀ i j, (s ∘ φ) i = (s ∘ φ) j then (1 : ℝ) else 0) =
      (if ∀ i, s (φ i) = true then 1 else 0) + if ∀ i, s (φ i) = false then 1 else 0 := by
    by_cases ht : ∀ i, s (φ i) = true
    · have hf : ¬ ∀ i, s (φ i) = false := fun h => by simpa [ht 0] using h 0
      simp [ht]
    · by_cases hf : ∀ i, s (φ i) = false
      · simp [hf]
      · have : ¬ ∀ i j, (s ∘ φ) i = (s ∘ φ) j := by
          intro h
          rcases Bool.eq_false_or_eq_true (s (φ 0)) with h0 | h0
          · exact ht fun i => (h i 0).trans h0
          · exact hf fun i => (h i 0).trans h0
        rw [ite_eq_right this, ite_eq_right ht, ite_eq_right hf, add_zero]
  simp only [h3, mul_add, sum_add_distrib, key]
  simp [consObs]

private theorem consensusLaw_iff [NeZero n] (u : unitInterval) (a : Set.Ioi (0 : ℝ))
    (μ : ProbabilityMeasure ℝ) :
    d.ConsensusLaw w u a μ ↔ ∀ t, cdf (μ : Measure ℝ) t =
      absorptionCdf (d.jump w) (consObs (u : ℝ)) a t := by
  refine forall_congr' fun t => ?_
  have key := sum_start_mul_eq_avg (P := d.jump w) _
    (fun s : Fin n → Bool => ∏ i, if s i then (u : ℝ) else 1 - (u : ℝ))
    (fun s => decide (∀ i j, s i = s j)) (fun s φ => s ∘ φ) (t * a)
    fun s f => ctmcTransition_copyAlong_mulVec _ s f
  refine iff_of_eq (congrArg (fun r => cdf (μ : Measure ℝ) t = r)
    (congrArg (fun r => if t < 0 then 0 else r) (key.trans ?_)))
  congr 1
  funext φ
  rw [← sum_bernoulli_const]
  simp only [decide_eq_true_eq]

end Absorption

/-!
## Comparison of coalescing and independent walkers

Until two of them meet, the positions read off the random map move independently, and the
uncoalesced positions are dominated by independent walkers (`avg_le_indep`).
-/

section Independent

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- The transition probability from `x` to `y` in time `t` of the walk with jump rates `P x y`: the
mean of the indicator of `φ x = y` under the random self-map `φ` at time `t`. -/
noncomputable def walk (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x y : Fin n) : ℝ :=
  avg P t fun φ => if φ x = y then 1 else 0

private theorem walk_nonneg (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (x y : Fin n) :
    0 ≤ walk P t x y := avg_nonneg hP ht fun φ => by split <;> norm_num

private theorem sum_walk_mul (t : ℝ) (x : Fin n) (f : Fin n → ℝ) :
    ∑ y, walk P t x y * f y = avg P t fun φ => f (φ x) := by
  simp only [walk, avg, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => ?_
  simp

private theorem sum_walk (hP : ∀ x y, 0 ≤ P x y) (t : ℝ) (x : Fin n) : ∑ y, walk P t x y = 1 := by
  have h := sum_walk_mul (P := P) t x fun _ => 1
  simpa [avg_const hP] using h

/-- **Backward equation for a family of walks.** Let `P` be a real matrix on the vertices, `s` a
finite family of vertices and `f` a real function of such families. At every real `t` the mean of
`f (φ ∘ s)` under the random self-map `φ` at time `t` is differentiable, with derivative the sum
over `x` and `y` of `P x y` times the same mean for the moved family `moveAll s x y` minus the
mean for `s`. -/
theorem hasDerivAt_avg_comp {I : Type*} [Finite I] (t : ℝ) (s : I → Fin n)
    (f : (I → Fin n) → ℝ) :
    HasDerivAt (fun t => avg P t fun φ => f (φ ∘ s))
      (∑ x, ∑ y, P x y * ((avg P t fun φ => f (φ ∘ moveAll s x y)) -
        avg P t fun φ => f (φ ∘ s))) t := by
  classical
  have := Fintype.ofFinite I
  have hd := hasDerivAt_ctmcTransition_backward (arrowGen P (moveAll (I := I))) t
  have h1 (z : I → Fin n) := (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd s)) z
  have h2 := HasDerivAt.fun_sum (u := univ) fun z _ => (h1 z).mul_const (f z)
  have e (s : I → Fin n) (t : ℝ) : (avg P t fun φ => f (φ ∘ s)) =
      ∑ z, ctmcTransition (arrowGen P moveAll) t s z * f z :=
    (ctmcTransition_moveAll_mulVec t s f).symm
  simp only [e] at *
  refine h2.congr_deriv ?_
  have e2 := congrFun (mulVec_mulVec f (arrowGen P (moveAll (I := I)))
    (ctmcTransition (arrowGen P moveAll) t)) s
  rw [arrowGen_mulVec] at e2
  exact e2.symm

/-- **Backward equation for one walk.** For every real matrix `P` and all vertices `x` and `y`, the
function `t ↦ walk P t x y` has derivative `∑ v, P x v * (walk P t v y - walk P t x y)` at every
real `t`. -/
theorem hasDerivAt_walk (t : ℝ) (x y : Fin n) :
    HasDerivAt (fun t => walk P t x y)
      (∑ v, P x v * (walk P t v y - walk P t x y)) t := by
  have h := hasDerivAt_avg_comp (P := P) t (fun _ : Unit => x)
    fun z => if z () = y then 1 else 0
  refine h.congr_deriv ?_
  rw [sum_eq_single x]
  · refine sum_congr rfl fun v _ => ?_
    simp only [walk, moveAll, move, Function.comp_apply, ite_true]
  · intro a _ hax
    refine sum_eq_zero fun v _ => ?_
    simp only [moveAll, move, Function.comp_apply, Ne.symm hax, ite_false, sub_self, mul_zero]
  · simp

variable {I : Type*} [Fintype I] [DecidableEq I]

-- The mean of `f` over independent walkers started at `s`.
private noncomputable def indep (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (s : I → Fin n)
    (f : (I → Fin n) → ℝ) : ℝ := ∑ z, (∏ i, walk P t (s i) (z i)) * f z

private theorem indep_zero (s : I → Fin n) (f : (I → Fin n) → ℝ) : indep P 0 s f = f s := by
  have h (z : I → Fin n) : (∏ i, walk P 0 (s i) (z i)) = if s = z then 1 else 0 := by
    simp only [walk, avg_zero, id_eq, prod_ite_zero, prod_const_one, funext_iff, mem_univ,
      true_implies]
  simp only [indep, h, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

private theorem indep_const (hP : ∀ x y, 0 ≤ P x y) (t c : ℝ) (s : I → Fin n) :
    indep P t s (fun _ => c) = c := by
  rw [indep, ← sum_mul, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) fun i y => walk P t (s i) y]
  simp only [sum_walk hP, prod_const_one, one_mul]

private theorem indep_mono (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (s : I → Fin n)
    {f g : (I → Fin n) → ℝ} (h : ∀ z, f z ≤ g z) : indep P t s f ≤ indep P t s g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z)
    (prod_nonneg fun _ _ => walk_nonneg hP ht _ _)

private theorem indep_add (t : ℝ) (s : I → Fin n) (f g : (I → Fin n) → ℝ) :
    indep P t s (fun z => f z + g z) = indep P t s f + indep P t s g := by
  simp only [indep, mul_add, sum_add_distrib]

private theorem hasDerivAt_indep (t : ℝ) (s : I → Fin n) (f : (I → Fin n) → ℝ) :
    HasDerivAt (fun t => indep P t s f)
      (∑ i, ∑ y, P (s i) y * (indep P t (Function.update s i y) f - indep P t s f)) t := by
  have h1 (z : I → Fin n) := (HasDerivAt.fun_finsetProd (u := univ) fun i _ =>
    hasDerivAt_walk (P := P) t (s i) (z i)).mul_const (f z)
  have h2 := HasDerivAt.fun_sum (u := univ) fun z _ => h1 z
  refine h2.congr_deriv ?_
  have h3 (z : I → Fin n) (i : I) (v : Fin n) :
      (∏ j ∈ univ.erase i, walk P t (s j) (z j)) * walk P t v (z i) =
        ∏ j, walk P t (Function.update s i v j) (z j) := by
    rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h4 (z : I → Fin n) (i : I) :
      (∏ j ∈ univ.erase i, walk P t (s j) (z j)) * walk P t (s i) (z i) =
        ∏ j, walk P t (s j) (z j) := prod_erase_mul univ _ (mem_univ i)
  simp only [smul_eq_mul, mul_sum, sum_mul, indep, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  rw [← h3, ← h4]
  ring

private theorem hasDerivAt_avg_param {t : ℝ} {h : ℝ → (Fin n → Fin n) → ℝ}
    {h' : (Fin n → Fin n) → ℝ}
    (hh : ∀ φ, HasDerivAt (fun t => h t φ) (h' φ) t) :
    HasDerivAt (fun t => avg P t (h t))
      ((avg P t fun φ => ∑ x, ∑ y, P x y * (h t (moveAll φ x y) - h t φ)) + avg P t h') t := by
  have h1 (φ : Fin n → Fin n) : HasDerivAt (fun r => flow P r φ)
      (avg P t fun ψ => ∑ x, ∑ y, P x y * ((if moveAll ψ x y = φ then 1 else 0) -
        if ψ = φ then 1 else 0)) t := by
    have h2 := hasDerivAt_avg (P := P) t fun ψ => if ψ = φ then 1 else 0
    simpa only [avg, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h2
  have h3 := HasDerivAt.fun_sum (u := univ) fun φ _ => (h1 φ).mul (hh φ)
  refine h3.congr_deriv ?_
  rw [sum_add_distrib]
  congr 1
  simp only [avg, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_assoc, ← mul_sum, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ite_true]

private theorem moveAll_injective_eq_sum (s : I → Fin n) (hs : Function.Injective s)
    (f : (I → Fin n) → ℝ) :
    ∑ x, ∑ y, P x y * (f (moveAll s x y) - f s) =
      ∑ i, ∑ y, P (s i) y * (f (Function.update s i y) - f s) := by
  have h1 (i : I) (y : Fin n) : moveAll s (s i) y = Function.update s i y := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [moveAll, move]
    · simp [moveAll, move, hj, hs.ne hj]
  have h2 : ∑ i, ∑ y, P (s i) y * (f (Function.update s i y) - f s) =
      ∑ x ∈ univ.image s, ∑ y, P x y * (f (moveAll s x y) - f s) := by
    rw [sum_image fun a _ b _ h => hs h]
    exact sum_congr rfl fun i _ => by simp only [h1]
  rw [h2]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => ?_
  have h3 : moveAll s x y = s := by
    ext j
    have : s j ≠ x := fun h => hx (mem_image.2 ⟨j, mem_univ _, h⟩)
    simp [moveAll, move, this]
  rw [h3, sub_self, mul_zero]

-- Observables vanishing after a meeting are dominated by independent walkers.
private theorem avg_le_indep (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t)
    (s : I → Fin n) {f : (I → Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hf0 : ∀ z, ¬ Function.Injective z → f z = 0) :
    (avg P t fun φ => f (φ ∘ s)) ≤ indep P t s f := by
  classical
  let g (r : ℝ) (z : I → Fin n) : ℝ := if Function.Injective z then indep P (t - r) z f else 0
  let g' (r : ℝ) (z : I → Fin n) : ℝ := if Function.Injective z then
    -∑ i, ∑ y, P (z i) y * (indep P (t - r) (Function.update z i y) f - indep P (t - r) z f)
    else 0
  have hg (r : ℝ) (z : I → Fin n) : HasDerivAt (fun r => g r z) (g' r z) r := by
    by_cases hz : Function.Injective z
    · simp only [g, g', hz, ite_true]
      have h1 := (hasDerivAt_indep (P := P) (t - r) z f).comp r ((hasDerivAt_id r).const_sub t)
      exact h1.congr_deriv (by rw [mul_neg_one])
    · simp only [g, g', hz, ite_false]
      exact hasDerivAt_const _ _
  have hi (r : ℝ) (hr : r ≤ t) (z : I → Fin n) : 0 ≤ indep P (t - r) z f :=
    sum_nonneg fun y _ => mul_nonneg
      (prod_nonneg fun i _ => walk_nonneg hP (sub_nonneg.2 hr) _ _) (hf y)
  let u (r : ℝ) : ℝ := avg P r fun φ => g r (φ ∘ s)
  have hu (r : ℝ) := hasDerivAt_avg_param (P := P) (t := r) (h := fun r φ => g r (φ ∘ s))
    (h' := fun φ => g' r (φ ∘ s)) fun φ => hg r (φ ∘ s)
  have hu' : ∀ r ∈ Set.Icc 0 t, u t ≤ u r := by
    have hanti : AntitoneOn u (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun r _ => (hu r).continuousAt.continuousWithinAt)
        (fun r _ => (hu r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      rw [(hu r).deriv, ← avg_add, ← avg_const hP r 0]
      refine avg_mono hP hr.1.le fun φ => ?_
      set z := φ ∘ s
      have hm (x y : Fin n) : moveAll φ x y ∘ s = moveAll z x y := rfl
      simp only [hm]
      by_cases hz : Function.Injective z
      · rw [moveAll_injective_eq_sum z hz (g r)]
        simp only [g', hz, ite_true, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_nonpos fun i _ => sum_nonpos fun y _ => ?_
        have h1 : g r z = indep P (t - r) z f := by simp only [g, hz, ite_true]
        have h2 : g r (Function.update z i y) ≤ indep P (t - r) (Function.update z i y) f := by
          simp only [g]
          split
          · exact le_rfl
          · exact hi r hr.2.le _
        rw [h1]
        nlinarith [mul_nonneg (hP (z i) y) (sub_nonneg.2 h2)]
      · have h1 : g' r z = 0 := by simp only [g', hz, ite_false]
        have h2 (x y : Fin n) : g r (moveAll z x y) = 0 := by
          have : ¬ Function.Injective (moveAll z x y) := fun h => hz fun a b hab =>
            h (by simp only [moveAll, hab])
          simp only [g, this, ite_false]
        have h3 : g r z = 0 := by simp only [g, hz, ite_false]
        simp only [h1, h2, h3, sub_self, mul_zero, sum_const_zero, add_zero, le_refl]
    exact fun r hr => hanti hr (Set.right_mem_Icc.2 ht) hr.2
  have h0 : u 0 ≤ indep P t s f := by
    simp only [u, avg_zero, Function.id_comp, g, sub_zero]
    split
    · exact le_rfl
    · simpa using hi 0 ht s
  refine le_trans (le_of_eq ?_) ((hu' 0 (Set.left_mem_Icc.2 ht)).trans h0)
  simp only [u, g, sub_self, indep_zero]
  congr 1
  funext φ
  by_cases hz : Function.Injective (φ ∘ s)
  · simp only [hz, ite_true]
  · simp only [hz, ite_false, hf0 _ hz]

end Independent

/-!
## Restarting coalescing walkers from stationarity

If one walker is close to its stationary law `p` after time `T`, then walkers which have not met
by time `T` restart from independent stationary positions, up to an error given by the
probability of meeting by time `T`.
-/

section Restart

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}

/-- The matrix `P` is stochastic, with nonnegative entries and row sums one, and `p` is a
probability vector on the vertices that is invariant under `P`. -/
structure IsStationaryPair (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Prop where
  /-- The entries of `P` are nonnegative. -/
  nonneg : ∀ x y, 0 ≤ P x y
  /-- Every row of `P` sums to one. -/
  sum_row : ∀ x, ∑ y, P x y = 1
  /-- The entries of `p` are nonnegative. -/
  prob_nonneg : ∀ x, 0 ≤ p x
  /-- The entries of `p` sum to one. -/
  sum_prob : ∑ x, p x = 1
  /-- One step of `P` preserves `p`. -/
  invariant : ∀ y, ∑ x, p x * P x y = p y

/-- From time `T` on, the transition probabilities of the walk from every vertex `x` are within `ε`
of `p` in `ℓ¹` distance: `∑ y, |walk P t x y - p y| ≤ ε` for all real `t ≥ T`. -/
def MixesBy (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (T ε : ℝ) : Prop :=
  ∀ t, T ≤ t → ∀ x, ∑ y, |walk P t x y - p y| ≤ ε

/-- The probability that two walks with jump rates `P`, started at `x` and `y`, moving independently
until they meet and together afterwards, are at the same vertex at time `t`: the mean of the
indicator of `φ x = φ y` under the random self-map `φ` at time `t`. -/
noncomputable def meet (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x y : Fin n) : ℝ :=
  avg P t fun φ => if φ x = φ y then 1 else 0

variable {I : Type*} [Fintype I] [DecidableEq I]

-- The mean over independent stationary positions.
private noncomputable def statMean (p : Fin n → ℝ) (f : (I → Fin n) → ℝ) : ℝ :=
  ∑ z, (∏ i, p (z i)) * f z

open scoped Classical in
-- The probability that some two walkers started at `s` have met by time `t`.
private noncomputable def someMeet {I : Type*} (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (s : I → Fin n) : ℝ := avg P t fun φ => if Function.Injective (φ ∘ s) then 0 else 1

private theorem meet_nonneg (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (x y : Fin n) :
    0 ≤ meet P t x y := avg_nonneg hP ht fun φ => by split <;> norm_num

private theorem meet_le_one (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (x y : Fin n) :
    meet P t x y ≤ 1 := by
  rw [← avg_const hP t 1]
  exact avg_mono hP ht fun φ => by split <;> norm_num

private theorem meet_comm (t : ℝ) (x y : Fin n) : meet P t x y = meet P t y x := by
  simp only [meet, eq_comm]

omit [Fintype I] [DecidableEq I] in
private theorem someMeet_nonneg (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (s : I → Fin n) :
    0 ≤ someMeet P t s := avg_nonneg hP ht fun φ => by split <;> norm_num

private theorem IsStationaryPair.sum_mul_walk (h : IsStationaryPair P p) (t : ℝ) (y : Fin n) :
    ∑ x, p x * walk P t x y = p y := by
  have hd (t : ℝ) : HasDerivAt (fun t => ∑ x, p x * walk P t x y) 0 t := by
    have h1 := HasDerivAt.fun_sum (u := univ) fun x _ =>
      (hasDerivAt_walk (P := P) t x y).const_mul (p x)
    refine h1.congr_deriv ?_
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.sum_row, one_mul]
    rw [sub_eq_zero]
    calc ∑ x, p x * ∑ v, P x v * walk P t v y = ∑ v, (∑ x, p x * P x v) * walk P t v y := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [h.invariant]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  rw [hc]
  simp [walk]

private theorem statMean_const (h : IsStationaryPair P p) (c : ℝ) :
    statMean p (fun _ : I → Fin n => c) = c := by
  rw [statMean, ← sum_mul, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) fun (_ : I) y => p y]
  simp only [h.sum_prob, prod_const_one, one_mul]

private theorem statMean_mono (h : IsStationaryPair P p) {f g : (I → Fin n) → ℝ}
    (hfg : ∀ z, f z ≤ g z) :
    statMean p f ≤ statMean p g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hfg z) (prod_nonneg fun _ _ => h.prob_nonneg _)

private theorem statMean_add (f g : (I → Fin n) → ℝ) :
    statMean p (fun z => f z + g z) = statMean p f + statMean p g := by
  simp only [statMean, mul_add, sum_add_distrib]

private theorem statMean_sum {ι : Type*} (s : Finset ι) (f : ι → (I → Fin n) → ℝ) :
    statMean p (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, statMean p (f i) := by
  simp only [statMean, mul_sum]; exact sum_comm

private theorem statMean_const_mul (c : ℝ) (f : (I → Fin n) → ℝ) :
    statMean p (fun z => c * f z) = c * statMean p f := by
  simp only [statMean, mul_sum]; exact sum_congr rfl fun _ _ => by ring

-- Independent walkers are close to independent stationary positions after mixing.
private theorem MixesBy.abs_indep_sub_le {T ε : ℝ} (hm : MixesBy P p T ε) (h : IsStationaryPair P p)
    {t : ℝ} (hT : T ≤ t) (ht : 0 ≤ t) (s : I → Fin n) {f : (I → Fin n) → ℝ} {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) :
    |indep P t s f - statMean p f| ≤ Fintype.card I * ε * B := by
  have h1 := MathlibExt.Probability.FiniteStatisticalDistance.tvDist_productMass_le_sum
    (fun i : I => walk P t (s i)) (fun _ => p) (fun i a => walk_nonneg h.nonneg ht _ _)
    (fun i => sum_walk h.nonneg t _) (fun _ => h.prob_nonneg) (fun _ => h.sum_prob)
  simp only [MathlibExt.Probability.MarkovMixing.tvDist,
    MathlibExt.Probability.FiniteStatisticalDistance.productMass, ← mul_sum] at h1
  have h2 : ∑ z : I → Fin n, |(∏ i, walk P t (s i) (z i)) - ∏ i, p (z i)| ≤
      Fintype.card I * ε := by
    have h3 : ∑ i : I, ∑ y, |walk P t (s i) y - p y| ≤ ∑ _i : I, ε :=
      sum_le_sum fun i _ => hm t hT (s i)
    rw [sum_const, card_univ, nsmul_eq_mul] at h3
    linarith
  have hB0 : 0 ≤ B ∨ IsEmpty (I → Fin n) := by
    by_cases he : Nonempty (I → Fin n)
    · exact Or.inl ((abs_nonneg _).trans (hB he.some))
    · exact Or.inr (not_nonempty_iff.1 he)
  rcases hB0 with hB0 | he
  · calc |indep P t s f - statMean p f|
        = |∑ z, ((∏ i, walk P t (s i) (z i)) - ∏ i, p (z i)) * f z| := by
          simp only [indep, statMean, sub_mul, sum_sub_distrib]
      _ ≤ ∑ z : I → Fin n, |(∏ i, walk P t (s i) (z i)) - ∏ i, p (z i)| * B := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
      _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right h2 hB0
  · exact (he.false s).elim

-- Observables of the walkers read through the flow restart from stationarity.
private theorem MixesBy.abs_avg_sub_statMean_le {T ε : ℝ} (hm : MixesBy P p T ε)
    (h : IsStationaryPair P p) (hT : 0 ≤ T) {t : ℝ} (s : I → Fin n)
    {f : (I → Fin n) → ℝ} {B : ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfB : ∀ z, f z ≤ B) (ht : 0 ≤ t) :
    |(avg P (T + t) fun φ => f (φ ∘ s)) - statMean p fun z => avg P t fun φ => f (φ ∘ z)| ≤
      B * someMeet P T s + Fintype.card I * ε * B := by
  classical
  let g (z : I → Fin n) : ℝ := avg P t fun φ => f (φ ∘ z)
  have hg0 (z) : 0 ≤ g z := avg_nonneg h.nonneg ht fun φ => hf0 _
  have hgB (z) : g z ≤ B :=
    (avg_mono h.nonneg ht fun φ => hfB _).trans (avg_const h.nonneg t B).le
  have h1 : (avg P (T + t) fun φ => f (φ ∘ s)) = avg P T fun φ => g (φ ∘ s) := by
    rw [avg_comp_add]; rfl
  let g1 (z : I → Fin n) : ℝ := if Function.Injective z then g z else 0
  let g2 (z : I → Fin n) : ℝ := if Function.Injective z then B - g z else 0
  have d1 := avg_le_indep h.nonneg hT s (f := g1)
    (fun z => by simp only [g1]; split; exacts [hg0 z, le_rfl])
    (fun z hz => by simp only [g1, hz, ite_false])
  have d2 := avg_le_indep h.nonneg hT s (f := g2)
    (fun z => by simp only [g2]; split; exacts [sub_nonneg.2 (hgB z), le_rfl])
    (fun z hz => by simp only [g2, hz, ite_false])
  have hs : B * someMeet P T s = B - avg P T fun φ => g1 (φ ∘ s) + g2 (φ ∘ s) := by
    have h2 : (avg P T fun φ => g1 (φ ∘ s) + g2 (φ ∘ s)) =
        avg P T fun φ => B - B * if Function.Injective (φ ∘ s) then 0 else 1 := by
      congr 1; funext φ
      simp only [g1, g2]; split <;> ring
    rw [h2, avg_sub, avg_const h.nonneg, avg_const_mul, someMeet]; ring_nf
  rw [avg_add] at hs
  have hs0 := someMeet_nonneg h.nonneg hT s
  have hu : (avg P T fun φ => g (φ ∘ s)) ≤ (avg P T fun φ => g1 (φ ∘ s)) + B * someMeet P T s := by
    rw [someMeet, ← avg_const_mul, ← avg_add]
    refine avg_mono h.nonneg hT fun φ => ?_
    simp only [g1]; split
    · simp
    · simpa using hgB _
  have hl : (avg P T fun φ => g1 (φ ∘ s)) ≤ avg P T fun φ => g (φ ∘ s) := by
    refine avg_mono h.nonneg hT fun φ => ?_
    simp only [g1]; split
    · exact le_rfl
    · exact hg0 _
  have hi1 : indep P T s g1 ≤ indep P T s g := indep_mono h.nonneg hT s fun z => by
    simp only [g1]; split; exacts [le_rfl, hg0 z]
  have hi2 : indep P T s g + indep P T s g2 ≤ B := by
    rw [← indep_add]
    refine (indep_mono h.nonneg hT s fun z => ?_).trans (indep_const h.nonneg T B s).le
    simp only [g2]; split
    · linarith
    · linarith [hgB z]
  have hmix := hm.abs_indep_sub_le h le_rfl hT s (f := g)
    (fun z => (abs_of_nonneg (hg0 z)).trans_le (hgB z))
  rw [h1]
  have h3 : |(avg P T fun φ => g (φ ∘ s)) - indep P T s g| ≤ B * someMeet P T s := by
    rw [abs_le]; constructor <;> linarith
  calc _ = |((avg P T fun φ => g (φ ∘ s)) - indep P T s g) +
        (indep P T s g - statMean p g)| := by congr 1; simp only [g]; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 hmix)

-- A union bound over pairs of walkers.
private theorem someMeet_le_sum (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (s : I → Fin n) :
    someMeet P t s ≤ ∑ i, ∑ j ∈ univ.erase i, meet P t (s i) (s j) := by
  simp only [meet, ← avg_sum]
  refine avg_mono hP ht fun φ => ?_
  have h0 (i j : I) : 0 ≤ if φ (s i) = φ (s j) then (1 : ℝ) else 0 := by split <;> norm_num
  split
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => h0 i j
  · next hn =>
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨i, j, hij, hne⟩ := hn
    have h1 := single_le_sum (f := fun j => if φ (s i) = φ (s j) then (1 : ℝ) else 0)
      (fun j _ => h0 i j) (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩)
    have h2 := single_le_sum (f := fun i => ∑ j ∈ univ.erase i,
      if φ (s i) = φ (s j) then (1 : ℝ) else 0)
      (fun i _ => sum_nonneg fun j _ => h0 i j) (mem_univ i)
    refine le_trans ?_ h2
    refine le_trans ?_ h1
    have : φ (s i) = φ (s j) := hij
    simp [this]

-- The rate at which two walkers meet is bounded by that of independent walkers.
private theorem hasDerivAt_meet_le (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (x y : Fin n) :
    ∃ r, HasDerivAt (fun t => meet P t x y) r t ∧
      r ≤ ∑ u, ∑ v, walk P t x u * walk P t y v * (P u v + P v u) := by
  refine ⟨_, hasDerivAt_avg t _, ?_⟩
  let k (z : Fin 2 → Fin n) : ℝ := if z 0 = z 1 then 0 else P (z 0) (z 1) + P (z 1) (z 0)
  have h1 : (avg P t fun φ => k (φ ∘ ![x, y])) ≤ indep P t ![x, y] k := by
    refine avg_le_indep hP ht _ (fun z => ?_) fun z hz => ?_
    · simp only [k]; split; exacts [le_rfl, add_nonneg (hP _ _) (hP _ _)]
    · have : z 0 = z 1 := by
        by_contra hne
        refine hz fun a b hab => ?_
        fin_cases a <;> fin_cases b <;> simp_all
      simp only [k, this, ite_true]
  have h2 : indep P t ![x, y] k ≤ ∑ u, ∑ v, walk P t x u * walk P t y v * (P u v + P v u) := by
    rw [indep, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, cons_val_zero, cons_val_one, k]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (walk_nonneg hP ht _ _) (walk_nonneg hP ht _ _))
    by_cases huv : u = v
    · subst huv
      simpa using hP u u
    · simp [huv]
  refine le_trans (avg_mono hP ht fun φ => ?_) (h1.trans h2)
  have hk : k (φ ∘ ![x, y]) = if φ x = φ y then 0 else P (φ x) (φ y) + P (φ y) (φ x) := by
    simp [k]
  rw [hk]
  by_cases he : φ x = φ y
  · simp [moveAll, he]
  · simp only [he, ite_false, sub_zero]
    calc ∑ a, ∑ b, P a b * (if moveAll φ a b x = moveAll φ a b y then 1 else 0)
        ≤ ∑ a, ∑ b, P a b * ((if a = φ x then (if b = φ y then 1 else 0) else 0) +
          (if a = φ y then (if b = φ x then 1 else 0) else 0)) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left ?_ (hP a b)
          simp only [moveAll, move]
          by_cases h1 : φ x = a
          · subst h1
            have h2 : φ y ≠ φ x := Ne.symm he
            simp [h2, he]
          · by_cases h2 : φ y = a
            · subst h2
              simp [h1, eq_comm]
            · simp [h1, h2, he, Ne.symm h1, Ne.symm h2]
      _ = _ := by
          simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_irrel,
            sum_const_zero, sum_ite_eq', mem_univ, ite_true]

-- A function with derivative at most `c` grows at most linearly.
private theorem le_add_mul_of_hasDerivAt_le {u : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r, 0 ≤ r → ∃ u', HasDerivAt u u' r ∧ u' ≤ c) : u t ≤ u 0 + c * t := by
  choose! u' hu' hc using h
  have hanti : AntitoneOn (fun r => u r - c * r) (Set.Icc 0 t) := by
    have hd (r : ℝ) (hr : 0 ≤ r) : HasDerivAt (fun r => u r - c * r) (u' r - c * 1) r :=
      (hu' r hr).sub ((hasDerivAt_id r).const_mul c)
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
      fun r hr => ?_
    rw [(hd r (interior_subset hr).1).deriv]
    linarith [hc r (interior_subset hr).1]
  have := hanti (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
  simp only [mul_zero, sub_zero] at this
  linarith

-- A walker from anywhere rarely meets a stationary walker.
private theorem IsStationaryPair.sum_mul_meet_le (h : IsStationaryPair P p) {M : ℝ}
    (hM : ∀ x, p x ≤ M) {t : ℝ} (ht : 0 ≤ t) (z : Fin n) :
    ∑ y, p y * meet P t z y ≤ M * (1 + 2 * t) := by
  have h0 : ∑ y, p y * meet P 0 z y = p z := by simp [meet]
  have key := le_add_mul_of_hasDerivAt_le (u := fun t => ∑ y, p y * meet P t z y) (c := 2 * M) ht
    fun r hr => by
      choose q hq hq2 using fun y => hasDerivAt_meet_le h.nonneg hr z y
      refine ⟨_, HasDerivAt.fun_sum (u := univ) fun y _ => (hq y).const_mul (p y), ?_⟩
      calc ∑ y, p y * q y ≤ ∑ y, p y * ∑ u, ∑ v, walk P r z u * walk P r y v * (P u v + P v u) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hq2 y) (h.prob_nonneg y)
        _ = ∑ u, ∑ v, walk P r z u * (∑ y, p y * walk P r y v) * (P u v + P v u) := by
            simp only [mul_sum, sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun u _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => by ring
        _ = ∑ u, walk P r z u * (∑ v, p v * P u v + ∑ v, p v * P v u) := by
            simp only [h.sum_mul_walk, mul_add, mul_sum, sum_add_distrib, mul_assoc]
        _ ≤ ∑ u, walk P r z u * (2 * M) := by
            refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (walk_nonneg h.nonneg hr _ _)
            rw [h.invariant]
            have : ∑ v, p v * P u v ≤ ∑ v, M * P u v :=
              sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hM v) (h.nonneg u v)
            rw [← mul_sum, h.sum_row] at this
            linarith [hM u]
        _ = 2 * M := by rw [← sum_mul, sum_walk h.nonneg, one_mul]
  simp only [h0] at key
  linarith [hM z]

-- Two stationary walkers rarely meet.
private theorem IsStationaryPair.sum_mul_mul_meet_le (h : IsStationaryPair P p) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ x, ∑ y, p x * p y * meet P t x y ≤ (∑ x, p x ^ 2) * (1 + 2 * t) := by
  have h0 : ∑ x, ∑ y, p x * p y * meet P 0 x y = ∑ x, p x ^ 2 := by simp [meet, sq]
  have key := le_add_mul_of_hasDerivAt_le (u := fun t => ∑ x, ∑ y, p x * p y * meet P t x y)
    (c := 2 * ∑ x, p x ^ 2) ht fun r hr => by
      choose q hq hq2 using fun x y => hasDerivAt_meet_le h.nonneg hr x y
      refine ⟨_, HasDerivAt.fun_sum (u := univ) fun x _ =>
        HasDerivAt.fun_sum (u := univ) fun y _ => (hq x y).const_mul (p x * p y), ?_⟩
      calc ∑ x, ∑ y, p x * p y * q x y
          ≤ ∑ x, ∑ y, p x * p y *
              ∑ u, ∑ v, walk P r x u * walk P r y v * (P u v + P v u) :=
            sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hq2 x y)
              (mul_nonneg (h.prob_nonneg x) (h.prob_nonneg y))
        _ = ∑ u, ∑ v, (∑ x, p x * walk P r x u) * (∑ y, p y * walk P r y v) *
              (P u v + P v u) := by
            simp only [mul_sum, sum_mul]
            calc _ = ∑ x, ∑ u, ∑ y, ∑ v, p x * p y *
                  (walk P r x u * walk P r y v * (P u v + P v u)) :=
                  sum_congr rfl fun x _ => sum_comm
              _ = ∑ u, ∑ x, ∑ v, ∑ y, p x * p y *
                  (walk P r x u * walk P r y v * (P u v + P v u)) := by
                  rw [sum_comm]
                  exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_comm
              _ = _ := by
                  refine sum_congr rfl fun u _ => ?_
                  rw [sum_comm]
                  refine sum_congr rfl fun v _ => ?_
                  rw [sum_comm]
                  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
        _ = ∑ v, p v * ∑ u, p u * P u v + ∑ u, p u * ∑ v, p v * P v u := by
            simp only [h.sum_mul_walk, mul_add, sum_add_distrib, mul_sum]
            congr 1
            · rw [sum_comm]
              exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
            · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * ∑ x, p x ^ 2 := by
            simp only [h.invariant, ← sq]; linarith
  simp only [h0] at key
  linarith

end Restart

/-!
## The generator of coalescing walkers at coinciding positions

The coalescing and independent generators agree at injective positions. At positions with one
coinciding pair their difference is a second difference in the two coordinates of the pair.
-/

section Generator

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
variable {I : Type*} [Fintype I] [DecidableEq I]

-- Redrawing one coordinate from the stationary law does not change the mean.
private theorem statMean_resample (hp : ∑ x, p x = 1) (l : I) (f : (I → Fin n) → ℝ) :
    statMean p f = statMean p fun s => ∑ y, p y * f (Function.update s l y) := by
  classical
  let e := (Equiv.funSplitAt l (Fin n)).symm
  have hs (g : (I → Fin n) → ℝ) : statMean p g =
      ∑ r : {j // j ≠ l} → Fin n, (∏ i, p (r i)) * ∑ x, p x * g (e (x, r)) := by
    rw [statMean, ← e.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ l)]
    have h1 : e (x, r) l = x := by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    have h2 : ∏ i ∈ univ.erase l, p (e (x, r) i) = ∏ i, p (r i) := by
      rw [Finset.prod_subtype (univ.erase l) (p := fun i => i ≠ l) (by simp)
        fun i => p (e (x, r) i)]
      refine prod_congr rfl fun i _ => ?_
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, i.2]
    rw [h1, h2]; ring
  rw [hs, hs]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  have h3 (x y : Fin n) : Function.update (e (x, r)) l y = e (y, r) := by
    ext j
    by_cases hj : j = l
    · subst hj; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  simp only [h3]
  rw [← sum_mul, hp, one_mul]

-- Replace the positions of two walkers.
private def upd2 (s : I → Fin n) (i j : I) (a b : Fin n) : I → Fin n :=
  Function.update (Function.update s i a) j b

omit [Fintype I] in
private theorem upd2_left {i j : I} (hij : i ≠ j) (s : I → Fin n) (a b : Fin n) :
    upd2 s i j a b i = a := by
  rw [upd2, Function.update_of_ne hij, Function.update_self]

omit [Fintype I] in
@[simp] private theorem upd2_right (i j : I) (s : I → Fin n) (a b : Fin n) :
    upd2 s i j a b j = b := by rw [upd2, Function.update_self]

omit [Fintype I] in
private theorem upd2_of_ne {i j l : I} (hi : l ≠ i) (hj : l ≠ j) (s : I → Fin n) (a b : Fin n) :
    upd2 s i j a b l = s l := by
  rw [upd2, Function.update_of_ne hj, Function.update_of_ne hi]

-- The mean over positions with one prescribed coinciding pair.
private theorem statMean_pair (hp : ∑ x, p x = 1) {i j : I} (hij : i ≠ j) (h : (I → Fin n) → ℝ) :
    (statMean p fun s => if s i = s j then h s else 0) =
      statMean p fun s => ∑ x, p x ^ 2 * h (upd2 s i j x x) := by
  rw [statMean_resample hp j, statMean_resample hp i]
  congr 1
  funext s
  have h1 (x y : Fin n) : Function.update (Function.update s i x) j y i = x :=
    upd2_left hij s x y
  have h2 (x y : Fin n) : Function.update (Function.update s i x) j y j = y :=
    upd2_right i j s x y
  simp only [h1, h2, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun x _ => by rw [upd2]; ring

-- The coalescing generator applied to `g`.
private def coalGen (P : Matrix (Fin n) (Fin n) ℝ) (g : (I → Fin n) → ℝ) (s : I → Fin n) : ℝ :=
  ∑ x, ∑ y, P x y * (g (moveAll s x y) - g s)

-- The generator of independent walkers applied to `g`.
private def indepGen (P : Matrix (Fin n) (Fin n) ℝ) (g : (I → Fin n) → ℝ) (s : I → Fin n) : ℝ :=
  ∑ i, ∑ y, P (s i) y * (g (Function.update s i y) - g s)

-- The second difference in the coordinates `i` and `j` along a step from the position of `i`.
private def pairTerm (P : Matrix (Fin n) (Fin n) ℝ) (g : (I → Fin n) → ℝ) (i j : I)
    (s : I → Fin n) :
    ℝ :=
  ∑ y, P (s i) y * (g (upd2 s i j y y) + g s - g (Function.update s i y) -
    g (Function.update s j y))

private theorem coalGen_eq_of_injective {s : I → Fin n} (hs : Function.Injective s)
    (g : (I → Fin n) → ℝ) : coalGen P g s = indepGen P g s :=
  moveAll_injective_eq_sum s hs g

omit [DecidableEq I] in
private theorem coalGen_eq_sum_image (g : (I → Fin n) → ℝ) (s : I → Fin n) :
    coalGen P g s = ∑ x ∈ univ.image s, ∑ y, P x y * (g (moveAll s x y) - g s) := by
  symm
  refine sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => ?_
  have h3 : moveAll s x y = s := by
    ext j
    have : s j ≠ x := fun h => hx (mem_image.2 ⟨j, mem_univ _, h⟩)
    simp [moveAll, move, this]
  rw [h3, sub_self, mul_zero]

private theorem coalGen_sub_indepGen_of_pair {s : I → Fin n} {i j : I} (hij : i ≠ j)
    (hs : s i = s j)
    (hu : ∀ a b, a ≠ b → s a = s b → (a = i ∧ b = j) ∨ (a = j ∧ b = i))
    (g : (I → Fin n) → ℝ) : coalGen P g s - indepGen P g s = pairTerm P g i j s := by
  have himg : univ.image s = (univ.erase j).image s := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a = j
      · exact ⟨i, hij, by rw [ha, hs]⟩
      · exact ⟨a, ha, rfl⟩
    · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  have hinj : Set.InjOn s (univ.erase j : Finset I) := by
    intro a ha b hb hab
    by_contra hne
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at ha hb
    rcases hu a b hne hab with h | h
    · exact hb h.2
    · exact ha h.1
  have h1 (l : I) (hl : l ≠ i) (hlj : l ≠ j) (y : Fin n) :
      moveAll s (s l) y = Function.update s l y := by
    ext a
    by_cases ha : a = l
    · subst ha; simp [moveAll, move]
    · have : s a ≠ s l := fun h => by
        rcases hu a l ha h with h | h
        · exact hlj h.2
        · exact hl h.2
      simp [moveAll, move, ha, this]
  have h2 (y : Fin n) : moveAll s (s i) y = upd2 s i j y y := by
    ext a
    by_cases ha : a = i
    · subst ha; simp [moveAll, move, upd2_left hij]
    · by_cases hb : a = j
      · subst hb; simp [moveAll, move, hs]
      · have : s a ≠ s i := fun h => by
          rcases hu a i ha h with h | h
          · exact ha h.1
          · exact hb h.1
        simp [moveAll, move, upd2_of_ne ha hb, this]
  have hi : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ _⟩
  rw [coalGen_eq_sum_image, himg, sum_image hinj, ← add_sum_erase _ _ hi, indepGen,
    ← add_sum_erase univ _ (mem_univ j), ← add_sum_erase _ _ hi]
  have h3 : ∑ l ∈ (univ.erase j).erase i, ∑ y, P (s l) y * (g (moveAll s (s l) y) - g s) =
      ∑ l ∈ (univ.erase j).erase i, ∑ y, P (s l) y * (g (Function.update s l y) - g s) := by
    refine sum_congr rfl fun l hl => sum_congr rfl fun y _ => ?_
    rw [mem_erase, mem_erase] at hl
    rw [h1 l hl.1 hl.2.1]
  rw [h3, pairTerm]
  simp only [h2, ← hs]
  have h4 : ∑ y, P (s i) y * (g (upd2 s i j y y) + g s - g (Function.update s i y) -
      g (Function.update s j y)) = ∑ y, P (s i) y * (g (upd2 s i j y y) - g s) -
      (∑ y, P (s i) y * (g (Function.update s j y) - g s) +
        ∑ y, P (s i) y * (g (Function.update s i y) - g s)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h4]; ring

-- The independent generator has mean zero under independent stationary positions.
private theorem IsStationaryPair.statMean_indepGen (h : IsStationaryPair P p)
    (g : (I → Fin n) → ℝ) :
    statMean p (indepGen P g) = 0 := by
  have h1 (i : I) : (statMean p fun s => ∑ y, P (s i) y * (g (Function.update s i y) - g s)) =
      0 := by
    have h2 : (statMean p fun s => ∑ y, P (s i) y * g (Function.update s i y)) =
        statMean p g := by
      rw [statMean_resample h.sum_prob i, statMean_resample h.sum_prob i g]
      congr 1; funext s
      simp only [Function.update_self, Function.update_idem, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← h.invariant y, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    have h3 : (statMean p fun s => ∑ y, P (s i) y * (g (Function.update s i y) - g s)) =
        (statMean p fun s => ∑ y, P (s i) y * g (Function.update s i y)) - statMean p g := by
      simp only [statMean, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sub]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.sum_row, one_mul]
    rw [h3, h2, sub_self]
  change (statMean p fun s => ∑ i, ∑ y, P (s i) y * (g (Function.update s i y) - g s)) = 0
  rw [statMean_sum]
  exact sum_eq_zero fun i _ => h1 i

end Generator

/-!
## The number of lineages of independent stationary walkers

`lin P p ψ m t` is the mean of `ψ` at the number of positions still occupied at time `t` by `m`
coalescing walkers started from independent `p`-distributed positions.
-/

section Lineages

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
variable {I : Type*} [Fintype I]

-- The mean of `ψ` at the number of occupied positions at time `t`, from the positions `s`.
private noncomputable def obs (P : Matrix (Fin n) (Fin n) ℝ) (ψ : ℕ → ℝ) (t : ℝ) (s : I → Fin n) :
    ℝ :=
  avg P t fun φ => ψ (blocks (φ ∘ s))

private noncomputable def lin (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (ψ : ℕ → ℝ) (m : ℕ)
    (t : ℝ) : ℝ := statMean p fun s : Fin m → Fin n => obs P ψ t s

private theorem obs_nonneg (hP : ∀ x y, 0 ≤ P x y) {ψ : ℕ → ℝ} (hψ : ∀ k, 0 ≤ ψ k) {t : ℝ}
    (ht : 0 ≤ t)
    (s : I → Fin n) : 0 ≤ obs P ψ t s := avg_nonneg hP ht fun _ => hψ _

private theorem obs_le (hP : ∀ x y, 0 ≤ P x y) {ψ : ℕ → ℝ} {B : ℝ} (hψ : ∀ k, ψ k ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (s : I → Fin n) : obs P ψ t s ≤ B :=
  (avg_mono hP ht fun _ => hψ _).trans (avg_const hP t B).le

private theorem blocks_comp_equiv {J : Type*} [Fintype J] (e : J ≃ I) (s : I → Fin n) :
    blocks (s ∘ e) = blocks s :=
  le_antisymm (blocks_comp_right_le s e)
    (by simpa [Function.comp_assoc] using blocks_comp_right_le (s ∘ e) e.symm)

variable [DecidableEq I]

private theorem statMean_obs_eq_lin {m : ℕ} (hm : Fintype.card I = m) (ψ : ℕ → ℝ) (t : ℝ) :
    (statMean p fun s : I → Fin n => obs P ψ t s) = lin P p ψ m t := by
  let e : Fin m ≃ I := (Fintype.equivFinOfCardEq hm).symm
  rw [lin, statMean, statMean, ← (Equiv.arrowCongr e (Equiv.refl (Fin n))).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  have h1 : (Equiv.arrowCongr e (Equiv.refl (Fin n))) s = s ∘ e.symm := by
    ext i; simp [Equiv.arrowCongr]
  rw [h1]
  congr 1
  · exact (e.symm.prod_comp fun i => p (s i))
  · unfold obs
    congr 1; funext φ
    rw [← Function.comp_assoc, blocks_comp_equiv]

private theorem hasDerivAt_statMean_obs (ψ : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun t => statMean p fun s : I → Fin n => obs P ψ t s)
      (statMean p (coalGen P fun s : I → Fin n => obs P ψ t s)) t :=
  HasDerivAt.fun_sum fun s _ =>
    (hasDerivAt_avg_comp t s fun z => ψ (blocks z)).const_mul (∏ i, p (s i))

private theorem hasDerivAt_lin (ψ : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (lin P p ψ m)
      (statMean p (coalGen P fun s : Fin m → Fin n => obs P ψ t s)) t :=
  hasDerivAt_statMean_obs ψ t

/-! ### Reduction to one coinciding pair -/

-- Counts ordered pairs of coincidences of which the second is not contained in the first.
private noncomputable def doubles (s : I → Fin n) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ k, ∑ l ∈ univ.erase k,
    if l ≠ i ∧ l ≠ j then (if s i = s j then (if s k = s l then 1 else 0) else 0) else 0

private theorem doubles_nonneg (s : I → Fin n) : 0 ≤ doubles s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> norm_num

private theorem one_le_doubles {s : I → Fin n} {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : l ≠ i)
    (hj : l ≠ j) (h1 : s i = s j) (h2 : s k = s l) : 1 ≤ doubles s := by
  have h0 (i j k l : I) : (0 : ℝ) ≤ if l ≠ i ∧ l ≠ j then
      (if s i = s j then (if s k = s l then 1 else 0) else 0) else 0 := by
    split_ifs <;> norm_num
  have e1 := single_le_sum (f := fun l => if l ≠ i ∧ l ≠ j then
      (if s i = s j then (if s k = s l then (1 : ℝ) else 0) else 0) else 0)
      (fun l _ => h0 i j k l) (mem_erase.2 ⟨Ne.symm hkl, mem_univ l⟩)
  have e2 := single_le_sum (f := fun k => ∑ l ∈ univ.erase k, if l ≠ i ∧ l ≠ j then
      (if s i = s j then (if s k = s l then (1 : ℝ) else 0) else 0) else 0)
      (fun k _ => sum_nonneg fun l _ => h0 i j k l) (mem_univ k)
  have e3 := single_le_sum (f := fun j => ∑ k, ∑ l ∈ univ.erase k, if l ≠ i ∧ l ≠ j then
      (if s i = s j then (if s k = s l then (1 : ℝ) else 0) else 0) else 0)
      (fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => h0 i j k l)
      (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)
  have e4 := single_le_sum (f := fun i => ∑ j ∈ univ.erase i, ∑ k, ∑ l ∈ univ.erase k,
      if l ≠ i ∧ l ≠ j then
      (if s i = s j then (if s k = s l then (1 : ℝ) else 0) else 0) else 0)
      (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => h0 i j k l)
      (mem_univ i)
  refine le_trans (le_of_eq ?_) (e1.trans (e2.trans (e3.trans e4)))
  simp [hi, hj, h1, h2]

private theorem abs_sum_row_le (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) (x : Fin n)
    {v : Fin n → ℝ} {c : ℝ} (hv : ∀ y, |v y| ≤ c) : |∑ y, P x y * v y| ≤ c := by
  calc |∑ y, P x y * v y| ≤ ∑ y, P x y * c := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (hP x y)]
        exact mul_le_mul_of_nonneg_left (hv y) (hP x y)
    _ = c := by rw [← sum_mul, hP1, one_mul]

private theorem sum_le_card_mul {ι : Type*} [Fintype ι] (S : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c)
    (hf : ∀ i ∈ S, f i ≤ c) : ∑ i ∈ S, f i ≤ Fintype.card ι * c := by
  calc ∑ i ∈ S, f i ≤ S.card • c := sum_le_card_nsmul _ _ _ hf
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hc

omit [Fintype I] in
private theorem abs_pairTerm_le (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    {g : (I → Fin n) → ℝ} {B : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgB : ∀ z, g z ≤ B) (i j : I)
    (s : I → Fin n) : |pairTerm P g i j s| ≤ 2 * B := by
  refine abs_sum_row_le hP hP1 _ fun y => ?_
  rw [abs_le]
  constructor <;> linarith [hg0 (upd2 s i j y y), hgB (upd2 s i j y y), hg0 s, hgB s,
    hg0 (Function.update s i y), hgB (Function.update s i y),
    hg0 (Function.update s j y), hgB (Function.update s j y)]

omit [DecidableEq I] in
private theorem abs_coalGen_le (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    {g : (I → Fin n) → ℝ} {B : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgB : ∀ z, g z ≤ B)
    (s : I → Fin n) : |coalGen P g s| ≤ Fintype.card I * B := by
  have hB : 0 ≤ B := (hg0 s).trans (hgB s)
  rw [coalGen_eq_sum_image]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun x _ => ?_).trans ?_)
  · refine abs_sum_row_le hP hP1 _ fun y => ?_
    rw [abs_le]
    constructor <;> linarith [hg0 (moveAll s x y), hgB (moveAll s x y), hg0 s, hgB s]
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) hB

private theorem abs_indepGen_le (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    {g : (I → Fin n) → ℝ} {B : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgB : ∀ z, g z ≤ B)
    (s : I → Fin n) : |indepGen P g s| ≤ Fintype.card I * B := by
  have hB : 0 ≤ B := (hg0 s).trans (hgB s)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_mul univ _ hB fun i _ => ?_)
  refine abs_sum_row_le hP hP1 _ fun y => ?_
  rw [abs_le]
  constructor <;> linarith [hg0 (Function.update s i y), hgB (Function.update s i y), hg0 s, hgB s]

omit [Fintype I] in
private theorem pairTerm_comm {g : (I → Fin n) → ℝ} {i j : I} {s : I → Fin n} (hij : i ≠ j)
    (hs : s i = s j) : pairTerm P g i j s = pairTerm P g j i s := by
  unfold pairTerm
  rw [hs]
  refine sum_congr rfl fun y _ => ?_
  have : upd2 s i j y y = upd2 s j i y y := Function.update_comm hij _ _ _
  rw [this]; ring

-- The generators differ by the pair terms, up to positions with two coincidences.
private theorem abs_coalGen_sub_le (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    {g : (I → Fin n) → ℝ} {B : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgB : ∀ z, g z ≤ B) (s : I → Fin n) :
    |coalGen P g s - indepGen P g s -
      1 / 2 * ∑ i, ∑ j ∈ univ.erase i, if s i = s j then pairTerm P g i j s else 0| ≤
      3 * (Fintype.card I) ^ 2 * B * doubles s := by
  have hB : 0 ≤ B := (hg0 s).trans (hgB s)
  have hrhs : 0 ≤ 3 * (Fintype.card I : ℝ) ^ 2 * B * doubles s :=
    mul_nonneg (by positivity) (doubles_nonneg s)
  by_cases hs : Function.Injective s
  · have h0 : ∑ i, ∑ j ∈ univ.erase i, (if s i = s j then pairTerm P g i j s else 0) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j hj =>
        ite_eq_right fun h => (ne_of_mem_erase hj) (hs h).symm
    rw [h0, coalGen_eq_of_injective hs]
    simpa using hrhs
  · simp only [Function.Injective, not_forall] at hs
    obtain ⟨i, j, hsij, hij⟩ := hs
    by_cases hu : ∀ a b, a ≠ b → s a = s b → (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have h1 : ∑ a, ∑ b ∈ univ.erase a, (if s a = s b then pairTerm P g a b s else 0) =
          pairTerm P g i j s + pairTerm P g j i s := by
        rw [Fintype.sum_eq_add i j hij]
        · congr 1
          · rw [sum_eq_single_of_mem j (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
            · simp [hsij]
            · intro b hb hbj
              refine ite_eq_right fun h => ?_
              rcases hu i b (ne_of_mem_erase hb).symm h with h | h
              · exact hbj h.2
              · exact hij h.1
          · rw [sum_eq_single_of_mem i (mem_erase.2 ⟨hij, mem_univ i⟩)]
            · simp [hsij]
            · intro b hb hbj
              refine ite_eq_right fun h => ?_
              rcases hu j b (ne_of_mem_erase hb).symm h with h | h
              · exact hij h.1.symm
              · exact hbj h.2
        · rintro a ⟨hai, haj⟩
          refine sum_eq_zero fun b hb => ite_eq_right fun h => ?_
          rcases hu a b (ne_of_mem_erase hb).symm h with h | h
          · exact hai h.1
          · exact haj h.1
      rw [h1, coalGen_sub_indepGen_of_pair hij hsij hu, ← pairTerm_comm hij hsij]
      have : pairTerm P g i j s - 1 / 2 * (pairTerm P g i j s + pairTerm P g i j s) = 0 := by ring
      rw [this, abs_zero]
      exact hrhs
    · push Not at hu
      obtain ⟨a, b, hab, hsab, hn1, hn2⟩ := hu
      have hd : 1 ≤ doubles s := by
        by_cases hb : b ≠ i ∧ b ≠ j
        · exact one_le_doubles hij hab hb.1 hb.2 hsij hsab
        · by_cases ha : a ≠ i ∧ a ≠ j
          · exact one_le_doubles hij (Ne.symm hab) ha.1 ha.2 hsij hsab.symm
          · exfalso
            by_cases h1 : a = i
            · by_cases h2 : b = j
              · exact hn1 h1 h2
              · by_cases h3 : b = i
                · exact hab (h1.trans h3.symm)
                · exact hb ⟨h3, h2⟩
            · by_cases h2 : a = j
              · by_cases h3 : b = i
                · exact hn2 h2 h3
                · by_cases h4 : b = j
                  · exact hab (h2.trans h4.symm)
                  · exact hb ⟨h3, h4⟩
              · exact ha ⟨h1, h2⟩
      have hm : (1 : ℝ) ≤ Fintype.card I := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
      have e1 := abs_coalGen_le hP hP1 hg0 hgB s
      have e2 := abs_indepGen_le hP hP1 hg0 hgB s
      have e3 : |∑ a, ∑ b ∈ univ.erase a, (if s a = s b then pairTerm P g a b s else 0)| ≤
          Fintype.card I * (Fintype.card I * (2 * B)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_mul univ _ (by positivity) fun a _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_mul _ _ (by positivity) fun b _ => ?_)
        split
        · exact abs_pairTerm_le hP hP1 hg0 hgB a b s
        · simpa using hB
      set m : ℝ := (Fintype.card I : ℝ)
      have hmB : m * B ≤ m ^ 2 * B :=
        mul_le_mul_of_nonneg_right (by nlinarith) hB
      calc _ ≤ |coalGen P g s| + |indepGen P g s| + 1 / 2 *
            |∑ a, ∑ b ∈ univ.erase a, (if s a = s b then pairTerm P g a b s else 0)| := by
            refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ 3 * m ^ 2 * B := by nlinarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hd

private theorem IsStationaryPair.statMean_coincide (h : IsStationaryPair P p) {i j : I}
    (hij : i ≠ j) :
    (statMean p fun s => if s i = s j then (1 : ℝ) else 0) = ∑ x, p x ^ 2 := by
  rw [statMean_pair h.sum_prob hij fun _ => 1]
  simp only [mul_one, statMean_const h]

-- The mean number of double coincidences.
private theorem IsStationaryPair.statMean_doubles_le (h : IsStationaryPair P p) {M : ℝ}
    (hM : ∀ x, p x ≤ M) (hM0 : 0 ≤ M) :
    statMean p (doubles : (I → Fin n) → ℝ) ≤ (Fintype.card I) ^ 4 * (M * ∑ x, p x ^ 2) := by
  have hS : 0 ≤ ∑ x, p x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have hc : 0 ≤ M * ∑ x, p x ^ 2 := mul_nonneg hM0 hS
  have key (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) : (statMean p fun s =>
      if l ≠ i ∧ l ≠ j then (if s i = s j then (if s k = s l then (1 : ℝ) else 0) else 0) else 0) ≤
      M * ∑ x, p x ^ 2 := by
    by_cases hl : l ≠ i ∧ l ≠ j
    · simp only [hl, ne_eq, not_false_eq_true, and_self, ite_true]
      rw [statMean_resample h.sum_prob l]
      calc _ ≤ statMean p fun s => M * if s i = s j then (1 : ℝ) else 0 := by
            refine statMean_mono h fun s => ?_
            simp only [Function.update_self, Function.update_of_ne (Ne.symm hl.1),
              Function.update_of_ne (Ne.symm hl.2), Function.update_of_ne hkl]
            by_cases hs : s i = s j
            · simpa [hs] using hM (s k)
            · simp [hs]
        _ = _ := by rw [statMean_const_mul, h.statMean_coincide hij]
    · simp only [hl, ite_false]
      rw [statMean_const h]; exact hc
  unfold doubles
  set m : ℝ := (Fintype.card I : ℝ)
  have e : m ^ 4 * (M * ∑ x, p x ^ 2) = m * (m * (m * (m * (M * ∑ x, p x ^ 2)))) := by ring
  rw [statMean_sum, e]
  refine sum_le_card_mul univ _ (by positivity) fun i _ => ?_
  rw [statMean_sum]
  refine sum_le_card_mul _ _ (by positivity) fun j hj => ?_
  rw [statMean_sum]
  refine sum_le_card_mul univ _ (by positivity) fun k _ => ?_
  rw [statMean_sum]
  exact sum_le_card_mul _ _ (by positivity) fun l hl =>
    key i j k l (ne_of_mem_erase hj).symm (ne_of_mem_erase hl).symm

end Lineages

/-!
## The approximate equation for the number of lineages

For a rapidly mixing walk, the mean of a function of the number of lineages of `m` stationary
walkers nearly solves the backward equation of Kingman's death chain, with pair rate `rate P p T`.
-/

section LineageEquation

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The separation rate `2 * ∑ x, p x ^ 2 * ∑ y, P x y * (1 - meet P t x y)`: twice the sum over
the vertices `x` of `p x ^ 2` times the probability that a walk started at `x` and a walk started
at a vertex chosen with the probabilities `P x y` have not met by time `t`. -/
noncomputable def rate (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  2 * ∑ x, p x ^ 2 * ∑ y, P x y * (1 - meet P t x y)

-- The meeting probabilities of all pairs of walkers other than `i` and `j`.
private noncomputable def others (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : I) (s : I → Fin n) :
    ℝ :=
  ∑ k, ∑ l ∈ univ.erase k,
    if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else meet P t (s k) (s l)

private theorem avg_meet (s t : ℝ) (x y : Fin n) :
    (avg P s fun φ => meet P t (φ x) (φ y)) = meet P (s + t) x y := by
  rw [meet, avg_comp_add]; rfl

private theorem avg_others (s t : ℝ) (i j : I) (z : I → Fin n) :
    (avg P s fun φ => others P t i j (φ ∘ z)) = others P (s + t) i j z := by
  simp only [others, avg_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split
  · simp [avg]
  · exact avg_meet s t _ _

private theorem someMeet_le_others (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) {i j : I}
    (hij : i ≠ j)
    (s : I → Fin n) :
    someMeet P t s ≤ others P t i j s + 2 * meet P t (s i) (s j) := by
  refine (someMeet_le_sum hP ht s).trans (le_of_eq ?_)
  have h1 (k l : I) : meet P t (s k) (s l) =
      (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else meet P t (s k) (s l)) +
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then meet P t (s i) (s j) else 0 := by
    split
    · next h =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · rw [meet_comm]; simp
    · simp
  have h2 : ∑ k, ∑ l ∈ univ.erase k,
      (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then meet P t (s i) (s j) else 0) =
      2 * meet P t (s i) (s j) := by
    rw [Fintype.sum_eq_add i j hij, two_mul]
    · congr 1
      · rw [sum_eq_single_of_mem j (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
        · simp
        · intro b _ hb; simp [hb, hij]
      · rw [sum_eq_single_of_mem i (mem_erase.2 ⟨hij, mem_univ i⟩)]
        · simp
        · intro b _ hb; simp [hb, Ne.symm hij]
    · rintro a ⟨hai, haj⟩
      exact sum_eq_zero fun b _ => by simp [hai, haj]
  calc _ = ∑ k, ∑ l ∈ univ.erase k,
        ((if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else meet P t (s k) (s l)) +
        if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then meet P t (s i) (s j) else 0) :=
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => h1 k l
    _ = _ := by simp only [sum_add_distrib, h2, others]

private theorem someMeet_restrict_le (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (i j : I)
    (s : I → Fin n) :
    someMeet P t (fun l : {l // l ≠ j} => s l) ≤ others P t i j s := by
  have h1 : others P t i j s = avg P t fun φ => ∑ k, ∑ l ∈ univ.erase k,
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else
        if φ (s k) = φ (s l) then (1 : ℝ) else 0 := by
    simp only [others, avg_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split
    · simp [avg]
    · rfl
  rw [h1]
  refine avg_mono hP ht fun φ => ?_
  have h0 (k l : I) : (0 : ℝ) ≤ if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else
      if φ (s k) = φ (s l) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  split
  · exact sum_nonneg fun k _ => sum_nonneg fun l _ => h0 k l
  · next hn =>
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, hkl, hne⟩ := hn
    have hne' : k ≠ l := fun h => hne (Subtype.ext h)
    have e1 := single_le_sum (f := fun l => if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else
      if φ (s k) = φ (s l) then (1 : ℝ) else 0) (fun l _ => h0 k l)
      (mem_erase.2 ⟨Ne.symm hne', mem_univ l⟩)
    have e2 := single_le_sum (f := fun k => ∑ l ∈ univ.erase k,
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else
      if φ (s k) = φ (s l) then (1 : ℝ) else 0) (fun k _ => sum_nonneg fun l _ => h0 k l)
      (mem_univ k)
    refine le_trans (le_of_eq ?_) (e1.trans e2)
    have : φ (s k) = φ (s l) := hkl
    simp [hk, hl, this]

-- Pairs not contained in `{i, j}` rarely meet when the other walkers are stationary.
private theorem IsStationaryPair.statMean_others_le (h : IsStationaryPair P p) {M : ℝ}
    (hM : ∀ x, p x ≤ M) (hM0 : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) {i j : I} (hij : i ≠ j)
    (a b : Fin n) :
    (statMean p fun s => others P t i j (upd2 s i j a b)) ≤
      (Fintype.card I) ^ 2 * (M * (1 + 2 * t)) := by
  have hc : 0 ≤ M * (1 + 2 * t) := mul_nonneg hM0 (by linarith)
  have key (l : I) (z : (I → Fin n) → Fin n) (hz : ∀ s y, z (Function.update s l y) = z s) :
      (statMean p fun s => meet P t (z s) (s l)) ≤ M * (1 + 2 * t) := by
    rw [statMean_resample h.sum_prob l]
    simp only [hz, Function.update_self]
    exact (statMean_mono h fun s => h.sum_mul_meet_le hM ht (z s)).trans (statMean_const h _).le
  have hfix (k l : I) (hl : l ≠ i) (hl' : l ≠ j) (hkl : k ≠ l) (s : I → Fin n) (y : Fin n) :
      upd2 (Function.update s l y) i j a b k = upd2 s i j a b k := by
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : k = i
      · subst h2; rw [upd2_left hij, upd2_left hij]
      · rw [upd2_of_ne h2 h1, upd2_of_ne h2 h1, Function.update_of_ne hkl]
  simp only [others]
  have e : (Fintype.card I : ℝ) ^ 2 * (M * (1 + 2 * t)) =
      Fintype.card I * (Fintype.card I * (M * (1 + 2 * t))) := by ring
  rw [statMean_sum, e]
  refine sum_le_card_mul univ _ (by positivity) fun k _ => ?_
  rw [statMean_sum]
  refine sum_le_card_mul _ _ hc fun l hl => ?_
  have hkl : k ≠ l := (ne_of_mem_erase hl).symm
  by_cases hex : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · simp only [hex, ite_true]
    rw [statMean_const h]; exact hc
  · simp only [hex, ite_false]
    by_cases h1 : l ≠ i ∧ l ≠ j
    · have h2 := key l (fun s => upd2 s i j a b k) fun s y => hfix k l h1.1 h1.2 hkl s y
      simpa only [upd2_of_ne h1.1 h1.2] using h2
    · have h3 : k ≠ i ∧ k ≠ j := by
        by_contra h4
        by_cases a1 : l = i
        · by_cases a2 : k = i
          · exact hkl (a2.trans a1.symm)
          · by_cases a3 : k = j
            · exact hex (Or.inr ⟨a3, a1⟩)
            · exact h4 ⟨a2, a3⟩
        · by_cases a2 : l = j
          · by_cases a3 : k = j
            · exact hkl (a3.trans a2.symm)
            · by_cases a4 : k = i
              · exact hex (Or.inl ⟨a4, a2⟩)
              · exact h4 ⟨a4, a3⟩
          · exact h1 ⟨a1, a2⟩
      have h2 := key k (fun s => upd2 s i j a b l) fun s y => hfix l k h3.1 h3.2 hkl.symm s y
      simp only [upd2_of_ne h3.1 h3.2]
      simpa only [meet_comm] using h2

private theorem blocks_restrict {i j : I} (hij : i ≠ j) (s : I → Fin n) (hs : s i = s j) :
    blocks (fun l : {l // l ≠ j} => s l) = blocks s := by
  refine le_antisymm (blocks_comp_right_le s Subtype.val) ?_
  unfold blocks
  refine card_le_card fun x hx => ?_
  simp only [mem_image, mem_univ, true_and] at hx ⊢
  obtain ⟨l, rfl⟩ := hx
  by_cases hl : l = j
  · exact ⟨⟨i, hij⟩, by rw [hl, hs]⟩
  · exact ⟨⟨l, hl⟩, rfl⟩

private theorem obs_restrict {i j : I} (hij : i ≠ j) (ψ : ℕ → ℝ) (t : ℝ) (s : I → Fin n)
    (hs : s i = s j) : obs P ψ t (fun l : {l // l ≠ j} => s l) = obs P ψ t s := by
  unfold obs
  congr 1; funext φ
  exact congrArg ψ (blocks_restrict hij (φ ∘ s) (congrArg φ hs))

-- Two walkers at the same position count as one.
private theorem MixesBy.abs_obs_sub_lin_of_eq {T ε B : ℝ} (hm : MixesBy P p T ε)
    (h : IsStationaryPair P p) (hT : 0 ≤ T) (hε : 0 ≤ ε) {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψB : ∀ k, ψ k ≤ B) {t : ℝ} (ht : 0 ≤ t) {i j : I} (hij : i ≠ j) (s : I → Fin n)
    (hs : s i = s j) :
    |obs P ψ (T + t) s - lin P p ψ (Fintype.card I - 1) t| ≤
      B * others P T i j s + Fintype.card I * ε * B := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  have hcard : Fintype.card {l : I // l ≠ j} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h1 := hm.abs_avg_sub_statMean_le h hT (fun l : {l // l ≠ j} => s l)
    (f := fun z => ψ (blocks z)) (fun z => hψ0 _) (fun z => hψB _) ht
  have h2 : (statMean p fun z : {l // l ≠ j} → Fin n => avg P t fun φ => ψ (blocks (φ ∘ z))) =
      lin P p ψ (Fintype.card I - 1) t := statMean_obs_eq_lin hcard ψ t
  rw [h2] at h1
  rw [← obs_restrict hij ψ (T + t) s hs]
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left
    (someMeet_restrict_le h.nonneg hT i j s) hB) ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε) hB
  rw [hcard]; exact_mod_cast Nat.sub_le _ _

-- Two walkers either meet quickly and count as one, or separate and restart.
private theorem MixesBy.abs_obs_sub_lin {T ε B : ℝ} (hm : MixesBy P p T ε)
    (h : IsStationaryPair P p) (hT : 0 ≤ T) (hε : 0 ≤ ε) {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψB : ∀ k, ψ k ≤ B) {t : ℝ} (ht : 0 ≤ t) {i j : I} (hij : i ≠ j) (s : I → Fin n) :
    |obs P ψ (T + (T + t)) s - (meet P T (s i) (s j) * lin P p ψ (Fintype.card I - 1) t +
      (1 - meet P T (s i) (s j)) * lin P p ψ (Fintype.card I) t)| ≤
      B * others P (T + T) i j s +
        2 * B * (meet P (T + T) (s i) (s j) - meet P T (s i) (s j)) + Fintype.card I * ε * B := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  set L1 := lin P p ψ (Fintype.card I - 1) t
  set L2 := lin P p ψ (Fintype.card I) t
  set c := (Fintype.card I : ℝ) * ε * B
  let δ (φ : Fin n → Fin n) : ℝ := if φ (s i) = φ (s j) then 1 else 0
  have h1 : obs P ψ (T + (T + t)) s - (meet P T (s i) (s j) * L1 +
      (1 - meet P T (s i) (s j)) * L2) =
      avg P T fun φ => obs P ψ (T + t) (φ ∘ s) - (δ φ * L1 + (1 - δ φ) * L2) := by
    have e1 : obs P ψ (T + (T + t)) s = avg P T fun φ => obs P ψ (T + t) (φ ∘ s) := by
      rw [obs, avg_comp_add]; rfl
    have e2 : (avg P T fun φ => δ φ * L1 + (1 - δ φ) * L2) =
        meet P T (s i) (s j) * L1 + (1 - meet P T (s i) (s j)) * L2 := by
      have e3 : (fun φ => δ φ * L1 + (1 - δ φ) * L2) = fun φ => (L1 - L2) * δ φ + L2 := by
        funext φ; ring
      rw [e3, avg_add, avg_const_mul, avg_const h.nonneg]
      change (L1 - L2) * meet P T (s i) (s j) + L2 = _
      ring
    rw [avg_sub, e2, e1]
  rw [h1]
  have h2 : B * others P (T + T) i j s +
      2 * B * (meet P (T + T) (s i) (s j) - meet P T (s i) (s j)) + c =
      avg P T fun φ => B * others P T i j (φ ∘ s) +
        2 * B * (meet P T (φ (s i)) (φ (s j)) - δ φ) + c := by
    rw [avg_add, avg_add, avg_const_mul, avg_const_mul, avg_sub, avg_const h.nonneg,
      avg_others, avg_meet]
    rfl
  rw [h2]
  refine abs_avg_le h.nonneg hT fun φ => ?_
  by_cases hφ : φ (s i) = φ (s j)
  · have e := hm.abs_obs_sub_lin_of_eq h hT hε hψ0 hψB ht hij (φ ∘ s) hφ
    have hm1 : meet P T (φ (s i)) (φ (s j)) = 1 := by
      simp only [hφ, meet, ite_true]
      exact avg_const h.nonneg T 1
    simp only [δ, hφ, ite_true, one_mul, sub_self, zero_mul, add_zero]
    rw [hφ] at hm1
    rw [hm1]
    simpa using e
  · have e := hm.abs_avg_sub_statMean_le h hT (φ ∘ s) (f := fun z => ψ (blocks z))
      (fun z => hψ0 _) (fun z => hψB _) ht
    have e2 : (statMean p fun z : I → Fin n => avg P t fun φ => ψ (blocks (φ ∘ z))) = L2 :=
      statMean_obs_eq_lin rfl ψ t
    rw [e2] at e
    have e3 := someMeet_le_others h.nonneg hT hij (φ ∘ s)
    simp only [δ, hφ, ite_false, zero_mul, sub_zero, one_mul, zero_add]
    refine e.trans (add_le_add ?_ le_rfl)
    have := mul_le_mul_of_nonneg_left e3 hB
    simp only [Function.comp_apply] at this
    linarith

private theorem MixesBy.mono {T T' ε : ℝ} (hm : MixesBy P p T ε) (hT : T ≤ T') : MixesBy P p T' ε :=
  fun t ht => hm t (hT.trans ht)

private theorem meet_mono (hP : ∀ x y, 0 ≤ P x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x y : Fin n) :
    meet P s x y ≤ meet P t x y :=
  avg_mono_time hP (fun ψ φ => by
    by_cases h : φ x = φ y
    · simp [h]
    · simp only [h, ite_false]; split <;> norm_num) hs hst

private theorem IsStationaryPair.rate_antitone (h : IsStationaryPair P p) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : rate P p t ≤ rate P p s := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg x y)) (sq_nonneg _)) (by norm_num)
  linarith [meet_mono h.nonneg hs hst x y]

private theorem IsStationaryPair.rate_nonneg (h : IsStationaryPair P p) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rate P p t :=
  mul_nonneg (by norm_num) (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun y _ => mul_nonneg (h.nonneg x y)
      (sub_nonneg.2 (meet_le_one h.nonneg ht x y))))

private theorem IsStationaryPair.rate_le (h : IsStationaryPair P p) {t : ℝ} (ht : 0 ≤ t) :
    rate P p t ≤ 2 * ∑ x, p x ^ 2 := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  exact (sum_le_sum fun y _ => mul_le_of_le_one_right (h.nonneg x y)
    (by linarith [meet_nonneg h.nonneg ht x y])).trans (h.sum_row x).le

-- The contribution of one coinciding pair to the evolution of the number of lineages.
private theorem MixesBy.abs_statMean_pairTerm_sub_le {T ε B M : ℝ} (hm : MixesBy P p T ε)
    (h : IsStationaryPair P p) (hM : ∀ x, p x ≤ M) (hM0 : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k) (hψB : ∀ k, ψ k ≤ B) {t : ℝ} (ht : 0 ≤ t) {i j : I}
    (hij : i ≠ j) :
    |(statMean p fun s : I → Fin n =>
        if s i = s j then pairTerm P (obs P ψ (T + (T + t))) i j s else 0) -
      rate P p T * (lin P p ψ (Fintype.card I - 1) t - lin P p ψ (Fintype.card I) t)| ≤
      (∑ x, p x ^ 2) * (4 * B * ((Fintype.card I) ^ 2 * (M * (1 + 2 * (T + T)))) +
        4 * (Fintype.card I * ε * B)) + 2 * B * (rate P p T - rate P p (T + T)) := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  set g : (I → Fin n) → ℝ := obs P ψ (T + (T + t)) with hg
  set L1 := lin P p ψ (Fintype.card I - 1) t
  set L2 := lin P p ψ (Fintype.card I) t
  set c := (Fintype.card I : ℝ) * ε * B
  set D := (Fintype.card I : ℝ) ^ 2 * (M * (1 + 2 * (T + T)))
  let O (s : I → Fin n) (a b : Fin n) : ℝ := others P (T + T) i j (upd2 s i j a b)
  let br (s : I → Fin n) (x y : Fin n) : ℝ := g (upd2 s i j y y) + g (upd2 s i j x x) -
    g (upd2 s i j y x) - g (upd2 s i j x y)
  have hbr (s : I → Fin n) (x y : Fin n) :
      |br s x y - 2 * (1 - meet P T x y) * (L1 - L2)| ≤
        B * (O s y y + O s x x + O s y x + O s x y) +
          4 * B * (meet P (T + T) x y - meet P T x y) + 4 * c := by
    have hd (a : Fin n) : |g (upd2 s i j a a) - L1| ≤ B * O s a a + c := by
      have e := (hm.mono (by linarith : T ≤ T + T)).abs_obs_sub_lin_of_eq h (add_nonneg hT hT) hε
        hψ0 hψB ht hij (upd2 s i j a a) (by rw [upd2_left hij, upd2_right])
      rwa [add_assoc] at e
    have ho (a b : Fin n) : |g (upd2 s i j a b) - (meet P T a b * L1 + (1 - meet P T a b) * L2)| ≤
        B * O s a b + 2 * B * (meet P (T + T) a b - meet P T a b) + c := by
      have e := hm.abs_obs_sub_lin h hT hε hψ0 hψB ht hij (upd2 s i j a b)
      rwa [upd2_left hij, upd2_right] at e
    have e1 := abs_le.1 (hd y)
    have e2 := abs_le.1 (hd x)
    have e3 := ho y x
    rw [meet_comm T y x, meet_comm (T + T) y x] at e3
    have e3 := abs_le.1 e3
    have e4 := abs_le.1 (ho x y)
    simp only [br]
    rw [abs_le]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have h1 : (statMean p fun s : I → Fin n => if s i = s j then pairTerm P g i j s else 0) =
      ∑ x, p x ^ 2 * ∑ y, P x y * statMean p fun s : I → Fin n => br s x y := by
    rw [statMean_pair h.sum_prob hij, statMean_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [statMean_const_mul]
    congr 1
    have e (s : I → Fin n) : pairTerm P g i j (upd2 s i j x x) = ∑ y, P x y * br s x y := by
      unfold pairTerm
      rw [upd2_left hij]
      refine sum_congr rfl fun y _ => ?_
      have e1 : upd2 (upd2 s i j x x) i j y y = upd2 s i j y y := by
        ext l
        by_cases h1 : l = j
        · subst h1; simp
        · by_cases h2 : l = i
          · subst h2; rw [upd2_left hij, upd2_left hij]
          · rw [upd2_of_ne h2 h1, upd2_of_ne h2 h1, upd2_of_ne h2 h1]
      have e2 : Function.update (upd2 s i j x x) i y = upd2 s i j y x := by
        rw [upd2, upd2, Function.update_comm hij, Function.update_idem,
          Function.update_comm hij.symm]
      have e3 : Function.update (upd2 s i j x x) j y = upd2 s i j x y := by
        rw [upd2, upd2, Function.update_idem]
      rw [e1, e2, e3]
    simp only [e, statMean_sum, statMean_const_mul]
  have h2 (x y : Fin n) : |(statMean p fun s : I → Fin n => br s x y) -
      2 * (1 - meet P T x y) * (L1 - L2)| ≤
        4 * B * D + 4 * B * (meet P (T + T) x y - meet P T x y) + 4 * c := by
    have e0 : (statMean p fun s : I → Fin n => br s x y) - 2 * (1 - meet P T x y) * (L1 - L2) =
        statMean p fun s : I → Fin n => br s x y - 2 * (1 - meet P T x y) * (L1 - L2) := by
      have := statMean_add (p := p) (fun s : I → Fin n => br s x y)
        fun _ => -(2 * (1 - meet P T x y) * (L1 - L2))
      rw [statMean_const h] at this
      simp only [sub_eq_add_neg] at *
      linarith
    rw [e0]
    calc _ ≤ statMean p fun s : I → Fin n =>
          B * (O s y y + O s x x + O s y x + O s x y) +
          (4 * B * (meet P (T + T) x y - meet P T x y) + 4 * c) := by
          rw [abs_le]
          constructor
          · have e1 := statMean_mono h (I := I) fun s => (abs_le.1 (hbr s x y)).1
            have e2 := statMean_const_mul (p := p) (-1) fun s : I → Fin n =>
              B * (O s y y + O s x x + O s y x + O s x y) +
                (4 * B * (meet P (T + T) x y - meet P T x y) + 4 * c)
            simp only [neg_mul, one_mul, ← add_assoc] at e2 ⊢
            rw [← e2]
            exact e1
          · exact statMean_mono h fun s => by
              have := (abs_le.1 (hbr s x y)).2
              linarith
      _ ≤ _ := by
          have ho (a b : Fin n) : (statMean p fun s : I → Fin n => O s a b) ≤ D :=
            h.statMean_others_le hM hM0 (add_nonneg hT hT) hij a b
          rw [statMean_add, statMean_const_mul, statMean_add, statMean_add, statMean_add,
            statMean_const h]
          have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (ho y y) (ho x x))
            (ho y x)) (ho x y)) hB
          linarith
  rw [h1]
  have h3 : rate P p T * (L1 - L2) =
      ∑ x, p x ^ 2 * ∑ y, P x y * (2 * (1 - meet P T x y) * (L1 - L2)) := by
    simp only [rate, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h3, ← sum_sub_distrib]
  calc _ ≤ ∑ x, p x ^ 2 * ∑ y, P x y *
        (4 * B * D + 4 * B * (meet P (T + T) x y - meet P T x y) + 4 * c) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (p x)), ← sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun y _ => ?_)) (sq_nonneg _)
        rw [← mul_sub, abs_mul, abs_of_nonneg (h.nonneg x y)]
        exact mul_le_mul_of_nonneg_left (h2 x y) (h.nonneg x y)
    _ = _ := by
        have e1 (x : Fin n) : ∑ y, P x y *
            (4 * B * D + 4 * B * (meet P (T + T) x y - meet P T x y) + 4 * c) =
            (4 * B * D + 4 * c) + 4 * B * (∑ y, P x y * (1 - meet P T x y) -
              ∑ y, P x y * (1 - meet P (T + T) x y)) := by
          have e2 : 4 * B * D + 4 * c = ∑ y, P x y * (4 * B * D + 4 * c) := by
            rw [← sum_mul, h.sum_row, one_mul]
          rw [e2, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
        have e3 : ∑ x, p x ^ 2 * (4 * B * (∑ y, P x y * (1 - meet P T x y) -
            ∑ y, P x y * (1 - meet P (T + T) x y))) =
            4 * B * (∑ x, p x ^ 2 * ∑ y, P x y * (1 - meet P T x y) -
              ∑ x, p x ^ 2 * ∑ y, P x y * (1 - meet P (T + T) x y)) := by
          rw [← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun x _ => by ring
        simp only [e1]
        calc _ = ∑ x, (p x ^ 2 * (4 * B * D + 4 * c) + p x ^ 2 * (4 * B *
              (∑ y, P x y * (1 - meet P T x y) - ∑ y, P x y * (1 - meet P (T + T) x y)))) :=
              sum_congr rfl fun x _ => mul_add _ _ _
          _ = _ := by rw [sum_add_distrib, ← sum_mul, e3]; simp only [rate]; ring

-- The approximate Kingman equation for the number of lineages.
private theorem MixesBy.abs_deriv_lin_sub_le {T ε B M : ℝ} (hm : MixesBy P p T ε)
    (h : IsStationaryPair P p) (hM : ∀ x, p x ≤ M) (hM0 : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k) (hψB : ∀ k, ψ k ≤ B) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    |(statMean p (coalGen P fun s : Fin m → Fin n => obs P ψ (T + (T + t)) s)) -
      (m.choose 2 : ℝ) * rate P p T * (lin P p ψ (m - 1) t - lin P p ψ m t)| ≤
      B * m ^ 6 * ((∑ x, p x ^ 2) * (5 * M * (1 + 4 * T) + 2 * ε) +
        (rate P p T - rate P p (T + T))) := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  have hS : 0 ≤ ∑ x, p x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have hr : 0 ≤ rate P p T - rate P p (T + T) :=
    sub_nonneg.2 (h.rate_antitone hT (by linarith))
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have e : (coalGen P fun s : Fin 0 → Fin n => obs P ψ (T + (T + t)) s) = fun _ => 0 := by
      funext s
      rw [coalGen_eq_sum_image]; simp
    rw [e, statMean_const h]
    simp
  set g : (Fin m → Fin n) → ℝ := fun s => obs P ψ (T + (T + t)) s with hg
  have ht' : 0 ≤ T + (T + t) := by linarith
  have hg0 (z) : 0 ≤ g z := obs_nonneg h.nonneg hψ0 ht' z
  have hgB (z) : g z ≤ B := obs_le h.nonneg hψB ht' z
  set L := lin P p ψ (m - 1) t - lin P p ψ m t
  set S := ∑ x, p x ^ 2
  let pt (i j : Fin m) (s : Fin m → Fin n) : ℝ := if s i = s j then pairTerm P g i j s else 0
  set E := S * (4 * B * ((m : ℝ) ^ 2 * (M * (1 + 2 * (T + T)))) + 4 * (m * ε * B)) +
    2 * B * (rate P p T - rate P p (T + T))
  have hE : 0 ≤ E := by positivity
  have h1 (i j : Fin m) (hij : i ≠ j) : |statMean p (pt i j) - rate P p T * L| ≤ E := by
    have := hm.abs_statMean_pairTerm_sub_le h hM hM0 hT hε hψ0 hψB ht hij
    simpa only [Fintype.card_fin] using this
  have h2 : |statMean p (coalGen P g) -
      1 / 2 * ∑ i : Fin m, ∑ j ∈ univ.erase i, statMean p (pt i j)| ≤
      3 * (m : ℝ) ^ 2 * B * ((m : ℝ) ^ 4 * (M * S)) := by
    have e : statMean p (coalGen P g) -
        1 / 2 * ∑ i : Fin m, ∑ j ∈ univ.erase i, statMean p (pt i j) =
        statMean p fun s => coalGen P g s - indepGen P g s -
          1 / 2 * ∑ i : Fin m, ∑ j ∈ univ.erase i, pt i j s := by
      have e0 := h.statMean_indepGen g
      have e1 : (statMean p fun s => ∑ i : Fin m, ∑ j ∈ univ.erase i, pt i j s) =
          ∑ i : Fin m, ∑ j ∈ univ.erase i, statMean p (pt i j) := by
        rw [statMean_sum]; exact sum_congr rfl fun i _ => statMean_sum _ _
      rw [← e1]
      simp only [statMean, mul_sub, sum_sub_distrib] at e0 ⊢
      rw [e0, sub_zero]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [e]
    calc _ ≤ statMean p fun s : Fin m → Fin n => 3 * (m : ℝ) ^ 2 * B * doubles s := by
          have e1 (s : Fin m → Fin n) := abs_le.1 (abs_coalGen_sub_le h.nonneg h.sum_row hg0 hgB s)
          simp only [Fintype.card_fin] at e1
          rw [abs_le]
          constructor
          · rw [← neg_one_mul, ← statMean_const_mul]
            exact statMean_mono h fun s => by rw [neg_one_mul]; exact (e1 s).1
          · exact statMean_mono h fun s => (e1 s).2
      _ ≤ _ := by
          rw [statMean_const_mul]
          have := h.statMean_doubles_le (I := Fin m) hM hM0
          rw [Fintype.card_fin] at this
          exact mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : |1 / 2 * ∑ i : Fin m, ∑ j ∈ univ.erase i, statMean p (pt i j) -
      (m.choose 2 : ℝ) * rate P p T * L| ≤ 1 / 2 * (m * (m * E)) := by
    have e : (m.choose 2 : ℝ) * rate P p T * L =
        1 / 2 * ∑ i : Fin m, ∑ j ∈ univ.erase i, rate P p T * L := by
      simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have e4 : (m.choose 2 : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
      rw [e4, Nat.cast_pred hmpos]; ring
    rw [e, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have e2 := sum_le_card_mul (univ : Finset (Fin m))
      (fun i => |∑ j ∈ univ.erase i, statMean p (pt i j) - ∑ j ∈ univ.erase i, rate P p T * L|)
      (c := m * E) (by positivity) fun i _ => by
        rw [← sum_sub_distrib]
        have e3 := sum_le_card_mul (univ.erase i)
          (fun j => |statMean p (pt i j) - rate P p T * L|) hE fun j hj =>
            h1 i j (ne_of_mem_erase hj).symm
        rw [Fintype.card_fin] at e3
        exact (abs_sum_le_sum_abs _ _).trans e3
    rw [Fintype.card_fin] at e2
    exact (abs_sum_le_sum_abs _ _).trans e2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have p2 : (m : ℝ) ^ 2 ≤ m ^ 6 := pow_le_pow_right₀ hm1 (by norm_num)
  have p3 : (m : ℝ) ^ 3 ≤ m ^ 6 := pow_le_pow_right₀ hm1 (by norm_num)
  have p4 : (m : ℝ) ^ 4 ≤ m ^ 6 := pow_le_pow_right₀ hm1 (by norm_num)
  calc _ ≤ 3 * (m : ℝ) ^ 2 * B * ((m : ℝ) ^ 4 * (M * S)) + 1 / 2 * (m * (m * E)) := by
        refine le_trans ?_ (add_le_add h2 h3)
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
    _ = B * (m ^ 6 * (3 * (M * S)) + m ^ 4 * (2 * (S * (M * (1 + 4 * T)))) +
          m ^ 3 * (2 * (S * ε)) + m ^ 2 * (rate P p T - rate P p (T + T))) := by
        simp only [E]; ring
    _ ≤ B * (m ^ 6 * (3 * (M * S * (1 + 4 * T))) + m ^ 6 * (2 * (S * (M * (1 + 4 * T)))) +
          m ^ 6 * (2 * (S * ε)) + m ^ 6 * (rate P p T - rate P p (T + T))) := by
        have q1 : M * S ≤ M * S * (1 + 4 * T) :=
          le_mul_of_one_le_right (mul_nonneg hM0 hS) (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ hB
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · exact mul_le_mul_of_nonneg_right p4 (by positivity)
        · exact mul_le_mul_of_nonneg_right p3 (by positivity)
        · exact mul_le_mul_of_nonneg_right p2 hr
    _ = _ := by ring

end LineageEquation

/-!
## The lineage equation on the meeting time scale

All errors in the approximate equation for the number of lineages are collected in one quantity
`lineageError`, and linear comparison lemmas for the resulting equations are proved.
-/

section ScaledEquation

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}

/-- The error quantity
`a * ((∑ x, p x ^ 2) * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T)))` of a walk
with jump matrix `P` and invariant law `p`, on the time scale `a`, with mixing time `T`, mixing
error `ε` and stationary masses at most `M`. -/
noncomputable def lineageError (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (a T ε M : ℝ) :
    ℝ :=
  a * ((∑ x, p x ^ 2) * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T)))

/-- The matrix `P` is stochastic with invariant law `p`; from time `T ≥ 0` on, its walk from every
vertex is within `ε ≥ 0` of `p` in `ℓ¹` distance (`MixesBy`); every vertex has stationary mass at
most `M`, where `0 ≤ M ≤ 1`; and the time scale `a` is positive. -/
structure IsRapid (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (a T ε M : ℝ) : Prop where
  /-- `P` is stochastic with invariant law `p`. -/
  stat : IsStationaryPair P p
  /-- From time `T` on every row of the transition matrix is within `ε` of `p`. -/
  mixes : MixesBy P p T ε
  /-- The mixing time is nonnegative. -/
  time_nonneg : 0 ≤ T
  /-- The mixing error is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- Every stationary mass is at most `M`. -/
  le_mass : ∀ x, p x ≤ M
  /-- The mass bound is nonnegative. -/
  mass_nonneg : 0 ≤ M
  /-- The mass bound is at most one. -/
  mass_le_one : M ≤ 1
  /-- The time scale is positive. -/
  scale_pos : 0 < a

variable {a T ε M B : ℝ} {ψ : ℕ → ℝ}

private theorem IsRapid.sum_sq_nonneg (_h : IsRapid P p a T ε M) : 0 ≤ ∑ x, p x ^ 2 :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem IsRapid.sum_sq_le (h : IsRapid P p a T ε M) : ∑ x, p x ^ 2 ≤ M := by
  calc ∑ x, p x ^ 2 ≤ ∑ x, p x * M := sum_le_sum fun x _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (h.le_mass x) (h.stat.prob_nonneg x)
    _ = M := by rw [← sum_mul, h.stat.sum_prob, one_mul]

/-- If `P`, `p`, `a`, `T`, `ε` and `M` satisfy `IsRapid`, then the error quantity
`lineageError P p a T ε M` is nonnegative. -/
theorem IsRapid.lineageError_nonneg (h : IsRapid P p a T ε M) : 0 ≤ lineageError P p a T ε M := by
  have h1 := h.stat.rate_antitone h.time_nonneg (by linarith [h.time_nonneg] : T ≤ T + T)
  have h2 := h.sum_sq_nonneg
  have h3 := h.time_nonneg
  have h4 := h.eps_nonneg
  have h5 := h.mass_nonneg
  exact mul_nonneg h.scale_pos.le (add_nonneg (by positivity) (by linarith))

-- A crude bound on the speed of the number of lineages.
private theorem IsRapid.abs_statMean_coalGen_le (h : IsRapid P p a T ε M) (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψB : ∀ k, ψ k ≤ B) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    |statMean p (coalGen P fun s : Fin m → Fin n => obs P ψ t s)| ≤
      4 * m ^ 6 * B * ∑ x, p x ^ 2 := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  have hS := h.sum_sq_nonneg
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have e : (coalGen P fun s : Fin 0 → Fin n => obs P ψ t s) = fun _ => 0 := by
      funext s
      rw [coalGen_eq_sum_image]; simp
    rw [e, statMean_const h.stat]; simp
  set g : (Fin m → Fin n) → ℝ := fun s => obs P ψ t s
  have hg0 (z) : 0 ≤ g z := obs_nonneg h.stat.nonneg hψ0 ht z
  have hgB (z) : g z ≤ B := obs_le h.stat.nonneg hψB ht z
  let co (s : Fin m → Fin n) : ℝ := ∑ i, ∑ j ∈ univ.erase i, if s i = s j then (1 : ℝ) else 0
  have hpt (s : Fin m → Fin n) :
      |coalGen P g s - indepGen P g s| ≤ B * co s + 3 * m ^ 2 * B * doubles s := by
    have e1 := abs_coalGen_sub_le h.stat.nonneg h.stat.sum_row hg0 hgB s
    rw [Fintype.card_fin] at e1
    set A := ∑ i, ∑ j ∈ univ.erase i, if s i = s j then pairTerm P g i j s else 0
    have e2 : |A| ≤ 2 * B * co s := by
      simp only [co, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      split
      · simpa using abs_pairTerm_le h.stat.nonneg h.stat.sum_row hg0 hgB i j s
      · simp
    have e3 := abs_le.1 e1
    have e4 := abs_le.1 e2
    rw [abs_le]; constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  have e0 : statMean p (coalGen P g) = statMean p fun s => coalGen P g s - indepGen P g s := by
    have := h.stat.statMean_indepGen g
    simp only [statMean, mul_sub, sum_sub_distrib] at this ⊢
    rw [this, sub_zero]
  have hco : statMean p co ≤ m * (m * ∑ x, p x ^ 2) := by
    simp only [co]
    rw [statMean_sum]
    have := sum_le_card_mul (univ : Finset (Fin m)) (fun i => statMean p fun s : Fin m → Fin n =>
      ∑ j ∈ univ.erase i, if s i = s j then (1 : ℝ) else 0) (c := m * ∑ x, p x ^ 2)
      (by positivity) fun i _ => by
        rw [statMean_sum]
        have := sum_le_card_mul (univ.erase i) (fun j => statMean p fun s : Fin m → Fin n =>
          if s i = s j then (1 : ℝ) else 0) hS fun j hj =>
            (h.stat.statMean_coincide (ne_of_mem_erase hj).symm).le
        rwa [Fintype.card_fin] at this
    rwa [Fintype.card_fin] at this
  have hdb := h.stat.statMean_doubles_le (I := Fin m) h.le_mass h.mass_nonneg
  rw [Fintype.card_fin] at hdb
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have p2 : (m : ℝ) ^ 2 ≤ m ^ 6 := pow_le_pow_right₀ hm1 (by norm_num)
  have hu : (statMean p fun s : Fin m → Fin n => B * co s + 3 * m ^ 2 * B * doubles s) ≤
      4 * m ^ 6 * B * ∑ x, p x ^ 2 := by
    rw [statMean_add, statMean_const_mul, statMean_const_mul]
    calc _ ≤ B * (m * (m * ∑ x, p x ^ 2)) +
          3 * m ^ 2 * B * ((m : ℝ) ^ 4 * (M * ∑ x, p x ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hco hB)
            (mul_le_mul_of_nonneg_left hdb (by positivity))
      _ = (m ^ 2 + 3 * m ^ 6 * M) * (B * ∑ x, p x ^ 2) := by ring
      _ ≤ (4 * m ^ 6) * (B * ∑ x, p x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := mul_le_mul_of_nonneg_left h.mass_le_one (by positivity : 0 ≤ 3 * (m : ℝ) ^ 6)
          linarith
      _ = _ := by ring
  rw [e0, abs_le]
  constructor
  · refine le_trans (neg_le_neg hu) ?_
    rw [← neg_one_mul, ← statMean_const_mul]
    exact statMean_mono h.stat fun s => by rw [neg_one_mul]; exact (abs_le.1 (hpt s)).1
  · exact (statMean_mono h.stat fun s => (abs_le.1 (hpt s)).2).trans hu

-- The number of lineages moves little during a mixing time.
private theorem IsRapid.abs_lin_shift_le (h : IsRapid P p a T ε M) (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψB : ∀ k, ψ k ≤ B) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (m : ℕ) :
    |lin P p ψ m (t + r) - lin P p ψ m t| ≤ 4 * m ^ 6 * B * (∑ x, p x ^ 2) * r := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.Ici 0)
    (f := lin P p ψ m) (x := t) (y := t + r) (C := 4 * m ^ 6 * B * ∑ x, p x ^ 2)
    (fun x _ => (hasDerivAt_lin ψ m x).hasDerivWithinAt)
    (fun x hx => h.abs_statMean_coalGen_le hψ0 hψB hx m) (convex_Ici 0) ht
    (add_nonneg ht hr : (0 : ℝ) ≤ t + r)
  simpa [abs_of_nonneg hr] using this

-- The lineage equation on the time scale `a`.
private theorem IsRapid.hasDerivAt_lin_scaled (h : IsRapid P p a T ε M) (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψB : ∀ k, ψ k ≤ B) {s : ℝ} (hs : T + T ≤ a * s) (m : ℕ) :
    ∃ q, HasDerivAt (fun s => lin P p ψ m (a * s)) q s ∧
      |q - (m.choose 2 : ℝ) * (a * rate P p T) *
        (lin P p ψ (m - 1) (a * s) - lin P p ψ m (a * s))| ≤
        3 * B * m ^ 8 * lineageError P p a T ε M := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  have hS := h.sum_sq_nonneg
  have hT := h.time_nonneg
  have hM := h.mass_nonneg
  have ha := h.scale_pos
  have hr := h.stat.rate_nonneg hT
  have hr2 := h.stat.rate_le hT
  set t := a * s - (T + T) with htdef
  have ht : 0 ≤ t := by linarith
  have e1 : a * s = T + (T + t) := by rw [htdef]; ring
  refine ⟨_, (hasDerivAt_lin ψ m (a * s)).comp s ((hasDerivAt_id s).const_mul a), ?_⟩
  have h1 := h.mixes.abs_deriv_lin_sub_le h.stat h.le_mass hM hT h.eps_nonneg hψ0 hψB ht m
  rw [← e1] at h1
  set D := statMean p (coalGen P fun z : Fin m → Fin n => obs P ψ (a * s) z)
  set S := ∑ x, p x ^ 2
  have hsh (k : ℕ) (hk : k ≤ m) : |lin P p ψ k (a * s) - lin P p ψ k t| ≤
      4 * m ^ 6 * B * S * (T + T) := by
    have e2 : a * s = t + (T + T) := by rw [htdef]; ring
    rw [e2]
    refine (h.abs_lin_shift_le hψ0 hψB ht (by linarith) k).trans ?_
    have : (k : ℝ) ^ 6 ≤ m ^ 6 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 6
    gcongr
  have h2 := hsh m le_rfl
  have h3 := hsh (m - 1) (Nat.sub_le _ _)
  have hc : (m.choose 2 : ℝ) ≤ m ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc0 : (0 : ℝ) ≤ m.choose 2 := Nat.cast_nonneg _
  set c := (m.choose 2 : ℝ)
  set r := rate P p T
  set L1 := lin P p ψ (m - 1) (a * s)
  set L2 := lin P p ψ m (a * s)
  set L1' := lin P p ψ (m - 1) t
  set L2' := lin P p ψ m t
  have h4 : |c * r * (L1' - L2') - c * r * (L1 - L2)| ≤ m ^ 2 / 2 * (2 * S) *
      (2 * (4 * m ^ 6 * B * S * (T + T))) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hc0 hr)]
    refine mul_le_mul (mul_le_mul hc hr2 hr (by positivity)) ?_ (abs_nonneg _) (by positivity)
    have h2' := abs_le.1 h2
    have h3' := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith [h2'.1, h2'.2, h3'.1, h3'.2]
  have hm8 : (m : ℝ) ^ 6 ≤ m ^ 8 := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · exact pow_le_pow_right₀ (by exact_mod_cast hmpos) (by norm_num)
  have hRr : 0 ≤ rate P p T - rate P p (T + T) :=
    sub_nonneg.2 (h.stat.rate_antitone hT (by linarith))
  have hε := h.eps_nonneg
  have h5 : |D - c * r * (L1 - L2)| ≤ 3 * B * m ^ 8 *
      (S * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T))) := by
    calc _ ≤ |D - c * r * (L1' - L2')| + |c * r * (L1' - L2') - c * r * (L1 - L2)| := by
          refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
      _ ≤ B * m ^ 6 * (S * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T))) +
          m ^ 2 / 2 * (2 * S) * (2 * (4 * m ^ 6 * B * S * (T + T))) := add_le_add h1 h4
      _ ≤ B * m ^ 8 * (S * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T))) +
          2 * B * m ^ 8 *
            (S * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T))) := by
          refine add_le_add ?_ ?_
          · gcongr
          · have e3 : m ^ 2 / 2 * (2 * S) * (2 * (4 * m ^ 6 * B * S * (T + T))) =
                2 * B * m ^ 8 * (S * (8 * S * T)) := by ring
            rw [e3]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have e4 : S * (8 * S * T) ≤ S * (5 * M * (1 + 4 * T) + 2 * ε) := by
              refine mul_le_mul_of_nonneg_left ?_ hS
              have := mul_le_mul_of_nonneg_right h.sum_sq_le hT
              nlinarith [mul_nonneg hM hT]
            linarith
      _ = _ := by ring
  have e5 : D * (a * 1) - c * (a * r) * (L1 - L2) = a * (D - c * r * (L1 - L2)) := by ring
  rw [e5, abs_mul, abs_of_pos ha, lineageError]
  calc a * |D - c * r * (L1 - L2)| ≤ a * (3 * B * m ^ 8 *
        (S * (5 * M * (1 + 4 * T) + 2 * ε) + (rate P p T - rate P p (T + T)))) :=
        mul_le_mul_of_nonneg_left h5 ha.le
    _ = _ := by ring

-- Linear equations with nearby coefficients and data have nearby solutions.
private theorem abs_sub_le_of_linear {v V w W : ℝ → ℝ} {c δ θ s₀ : ℝ} (hc : 0 < c)
    (hv : ∀ s, s₀ ≤ s → ∃ q, HasDerivAt v q s ∧ |q - c * (w s - v s)| ≤ c * δ)
    (hV : ∀ s, s₀ ≤ s → HasDerivAt V (c * (W s - V s)) s)
    (hw : ∀ s, s₀ ≤ s → |w s - W s| ≤ δ) (h0 : |v s₀ - V s₀| ≤ θ) {s : ℝ} (hs : s₀ ≤ s) :
    |v s - V s| ≤ θ + 2 * δ := by
  choose! q hq hq2 using hv
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hw s₀ le_rfl)
  let f (r : ℝ) : ℝ := Real.exp (c * r) * (v r - V r)
  let g (r : ℝ) : ℝ := 2 * δ * Real.exp (c * r)
  have hf (r : ℝ) (hr : s₀ ≤ r) : HasDerivAt f
      (Real.exp (c * r) * (c * 1) * (v r - V r) + Real.exp (c * r) *
        (q r - c * (W r - V r))) r :=
    (((hasDerivAt_id r).const_mul c).exp).mul ((hq r hr).sub (hV r hr))
  have hg (r : ℝ) : HasDerivAt g (2 * δ * (Real.exp (c * r) * (c * 1))) r :=
    (((hasDerivAt_id r).const_mul c).exp).const_mul (2 * δ)
  have hbound (r : ℝ) (hr : s₀ ≤ r) : |Real.exp (c * r) * (c * 1) * (v r - V r) +
      Real.exp (c * r) * (q r - c * (W r - V r))| ≤ 2 * δ * (Real.exp (c * r) * (c * 1)) := by
    have e : Real.exp (c * r) * (c * 1) * (v r - V r) + Real.exp (c * r) *
        (q r - c * (W r - V r)) = Real.exp (c * r) *
          ((q r - c * (w r - v r)) + c * (w r - W r)) := by ring
    rw [e, abs_mul, Real.abs_exp]
    have h1 := hq2 r hr
    have h2 : |c * (w r - W r)| ≤ c * δ := by
      rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (hw r hr) hc.le
    calc _ ≤ Real.exp (c * r) * (c * δ + c * δ) := mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add h1 h2)) (Real.exp_pos _).le
      _ = _ := by ring
  have key : |f s - f s₀| ≤ g s - g s₀ := by
    have h1 : MonotoneOn (g - f) (Set.Icc s₀ s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun r hr => ((hg r).sub (hf r hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => ((hg r).sub
          (hf r (interior_subset hr).1)).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [((hg r).sub (hf r (interior_subset hr).1)).deriv]
      linarith [(abs_le.1 (hbound r (interior_subset hr).1)).2]
    have h2 : MonotoneOn (g + f) (Set.Icc s₀ s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun r hr => ((hg r).add (hf r hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => ((hg r).add
          (hf r (interior_subset hr).1)).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [((hg r).add (hf r (interior_subset hr).1)).deriv]
      linarith [(abs_le.1 (hbound r (interior_subset hr).1)).1]
    have h3 := h1 (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs
    have h4 := h2 (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs
    simp only [Pi.sub_apply, Pi.add_apply] at h3 h4
    rw [abs_le]; constructor <;> linarith
  have hfs : |f s| ≤ Real.exp (c * s) * (θ + 2 * δ) := by
    have h1 : |f s₀| ≤ Real.exp (c * s₀) * θ := by
      simp only [f]
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
    have hmono : Real.exp (c * s₀) ≤ Real.exp (c * s) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs hc.le)
    have hθ : 0 ≤ θ := (abs_nonneg _).trans h0
    calc |f s| ≤ |f s₀| + |f s - f s₀| := by
          refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
      _ ≤ Real.exp (c * s₀) * θ + (g s - g s₀) := add_le_add h1 key
      _ ≤ Real.exp (c * s) * θ + g s := by
          have : 0 ≤ g s₀ := by simp only [g]; positivity
          have := mul_le_mul_of_nonneg_right hmono hθ
          linarith
      _ = _ := by simp only [g]; ring
  have h5 : |f s| = Real.exp (c * s) * |v s - V s| := by
    simp only [f]; rw [abs_mul, Real.abs_exp]
  rw [h5] at hfs
  exact le_of_mul_le_mul_left hfs (Real.exp_pos _)

end ScaledEquation

/-!
## Kingman's death chain as the limit of finitely many stationary lineages

`death ψ m s` is the mean of `ψ` at the state at time `s` of the death chain which leaves state
`k` at rate `choose k 2`, started from `m`. It is the limit of the mean of `ψ` at the number of
lineages of `m` stationary walkers on the meeting time scale.
-/

section DeathChain

open ProbabilityTheory MeasureTheory Matrix Finset Filter
open scoped Topology

-- The backward solution of the death chain with rates `choose k 2`.
private noncomputable def death (ψ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => ψ 0
  | 1, _ => ψ 1
  | m + 2, s => Real.exp (-((m + 2).choose 2 * s)) *
      (ψ (m + 2) + ∫ r in (0 : ℝ)..s, (m + 2).choose 2 * Real.exp ((m + 2).choose 2 * r) *
        death ψ (m + 1) r)

variable (ψ : ℕ → ℝ)

private theorem hasDerivAt_death_and_continuous (m : ℕ) : Continuous (death ψ m) ∧
    ∀ s, HasDerivAt (death ψ m) (m.choose 2 * (death ψ (m - 1) s - death ψ m s)) s := by
  induction m with
  | zero =>
    have h : death ψ 0 = fun _ => ψ 0 := by funext s; rw [death]
    rw [h]
    exact ⟨continuous_const, fun s => by simpa using hasDerivAt_const s (ψ 0)⟩
  | succ m ih =>
    rcases m with _ | m
    · have h : death ψ 1 = fun _ => ψ 1 := by funext s; rw [death]
      rw [zero_add, h]
      exact ⟨continuous_const, fun s => by simpa using hasDerivAt_const s (ψ 1)⟩
    · have h : death ψ (m + 2) = fun s => Real.exp (-((m + 2).choose 2 * s)) *
          (ψ (m + 2) + ∫ r in (0 : ℝ)..s, (m + 2).choose 2 * Real.exp ((m + 2).choose 2 * r) *
            death ψ (m + 1) r) := by funext s; rw [death]
      have hd (s : ℝ) : HasDerivAt (death ψ (m + 2))
          ((m + 2).choose 2 * (death ψ (m + 1) s - death ψ (m + 2) s)) s := by
        have hcont : Continuous fun r => (m + 2).choose 2 * Real.exp ((m + 2).choose 2 * r) *
            death ψ (m + 1) r := by
          have := ih.1
          fun_prop
        have h1 := (hcont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (ψ (m + 2))
        have h2 := (((hasDerivAt_id s).const_mul ((m + 2).choose 2 : ℝ)).fun_neg).exp
        have h3 := h2.mul h1
        rw [h]
        refine h3.congr_deriv ?_
        have e : Real.exp (-((m + 2).choose 2 * s)) * Real.exp ((m + 2).choose 2 * s) = 1 := by
          rw [← Real.exp_add]; simp
        simp only [id_eq]
        linear_combination ((m + 2).choose 2 * death ψ (m + 1) s) * e
      exact ⟨continuous_iff_continuousAt.2 fun s => (hd s).continuousAt, hd⟩

private theorem continuous_death (m : ℕ) : Continuous (death ψ m) :=
  (hasDerivAt_death_and_continuous ψ m).1

private theorem hasDerivAt_death (m : ℕ) (s : ℝ) :
    HasDerivAt (death ψ m) (m.choose 2 * (death ψ (m - 1) s - death ψ m s)) s :=
  (hasDerivAt_death_and_continuous ψ m).2 s

@[simp] private theorem death_apply_zero (m : ℕ) : death ψ m 0 = ψ m := by
  rcases m with _ | _ | m <;> rw [death]; simp

variable {ψ} {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {a T ε M B : ℝ}

private theorem IsRapid.lin_of_le_one (h : IsRapid P p a T ε M) {m : ℕ} (hm : m ≤ 1) (t : ℝ) :
    lin P p ψ m t = ψ m := by
  have hb (z : Fin m → Fin n) : blocks z = m := by
    have : Function.Injective z := fun i j _ => Fin.ext (by omega)
    rw [blocks, card_image_of_injective _ this, card_univ, Fintype.card_fin]
  simp only [lin, obs, hb, avg_const h.stat.nonneg, statMean_const h.stat]

-- At early times the lineages of `m` stationary walkers are distinct.
private theorem IsRapid.abs_lin_sub_le (h : IsRapid P p a T ε M) (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψB : ∀ k, ψ k ≤ B) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    |lin P p ψ m t - ψ m| ≤ 5 * m ^ 6 * B * (M * (1 + t)) := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  have hS := h.sum_sq_nonneg
  have hSM := h.sum_sq_le
  have h1 := h.abs_lin_shift_le hψ0 hψB le_rfl ht m
  rw [zero_add] at h1
  let co (s : Fin m → Fin n) : ℝ := ∑ i, ∑ j ∈ univ.erase i, if s i = s j then (1 : ℝ) else 0
  have hco0 (s) : 0 ≤ co s := sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split <;> norm_num
  have h2 : |lin P p ψ m 0 - ψ m| ≤ B * (m * (m * ∑ x, p x ^ 2)) := by
    have e : lin P p ψ m 0 - ψ m = statMean p fun s : Fin m → Fin n => ψ (blocks s) - ψ m := by
      have := statMean_const h.stat (I := Fin m) (ψ m)
      simp only [lin, obs, avg_zero, Function.id_comp]
      simp only [statMean, mul_sub, sum_sub_distrib] at this ⊢
      rw [this]
    have hpt (s : Fin m → Fin n) : |ψ (blocks s) - ψ m| ≤ B * co s := by
      by_cases hs : Function.Injective s
      · have : blocks s = m := by
          rw [blocks, card_image_of_injective _ hs, card_univ, Fintype.card_fin]
        rw [this, sub_self, abs_zero]
        exact mul_nonneg hB (hco0 s)
      · simp only [Function.Injective, not_forall] at hs
        obtain ⟨i, j, hij, hne⟩ := hs
        have e1 := single_le_sum (f := fun j => if s i = s j then (1 : ℝ) else 0)
          (fun j _ => by split <;> norm_num) (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩)
        have e2 := single_le_sum (f := fun i => ∑ j ∈ univ.erase i,
          if s i = s j then (1 : ℝ) else 0)
          (fun i _ => sum_nonneg fun j _ => by split <;> norm_num) (mem_univ i)
        have e3 : 1 ≤ co s := le_trans (le_of_eq (by simp [hij])) (e1.trans e2)
        have e4 : |ψ (blocks s) - ψ m| ≤ B := by
          rw [abs_le]; constructor <;> linarith [hψ0 (blocks s), hψB (blocks s), hψ0 m, hψB m]
        exact e4.trans (le_mul_of_one_le_right hB e3)
    have hcom : statMean p co ≤ m * (m * ∑ x, p x ^ 2) := by
      simp only [co]
      rw [statMean_sum]
      have := sum_le_card_mul (univ : Finset (Fin m)) (fun i => statMean p fun s : Fin m → Fin n =>
        ∑ j ∈ univ.erase i, if s i = s j then (1 : ℝ) else 0) (c := m * ∑ x, p x ^ 2)
        (by positivity) fun i _ => by
          rw [statMean_sum]
          have := sum_le_card_mul (univ.erase i) (fun j => statMean p fun s : Fin m → Fin n =>
            if s i = s j then (1 : ℝ) else 0) hS fun j hj =>
              (h.stat.statMean_coincide (ne_of_mem_erase hj).symm).le
          rwa [Fintype.card_fin] at this
      rwa [Fintype.card_fin] at this
    rw [e, abs_le]
    constructor
    · refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hcom hB)) ?_
      rw [← statMean_const_mul, ← neg_one_mul, ← statMean_const_mul]
      exact statMean_mono h.stat fun s => by rw [neg_one_mul]; exact (abs_le.1 (hpt s)).1
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hcom hB)
      rw [← statMean_const_mul]
      exact statMean_mono h.stat fun s => (abs_le.1 (hpt s)).2
  have hm : (m : ℝ) * m ≤ m ^ 6 := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [← sq]; exact pow_le_pow_right₀ (by exact_mod_cast hmpos) (by norm_num)
  calc _ ≤ |lin P p ψ m t - lin P p ψ m 0| + |lin P p ψ m 0 - ψ m| := by
        refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
    _ ≤ 4 * m ^ 6 * B * (∑ x, p x ^ 2) * t + B * (m * (m * ∑ x, p x ^ 2)) := add_le_add h1 h2
    _ ≤ 4 * m ^ 6 * B * M * t + m ^ 6 * B * M := by
        refine add_le_add (by gcongr) ?_
        calc _ = m * m * (B * ∑ x, p x ^ 2) := by ring
          _ ≤ m ^ 6 * (B * M) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        have : 0 ≤ m ^ 6 * B * M := by have := h.mass_nonneg; positivity
        nlinarith [mul_nonneg this ht]

-- The lineages of finitely many stationary walkers converge to the death chain, uniformly in time.
private theorem eventually_abs_lin_sub_death_le {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {P : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) ℝ} {p : (i : ι) → Fin (n i) → ℝ}
    {a T ε M : ι → ℝ} {ψ : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ i in l, IsRapid (P i) (p i) (a i) (T i) (ε i) (M i))
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψB : ∀ k, ψ k ≤ B)
    (hrate : Tendsto (fun i => a i * rate (P i) (p i) (T i)) l (𝓝 1))
    (herr : Tendsto (fun i => lineageError (P i) (p i) (a i) (T i) (ε i) (M i)) l (𝓝 0))
    (hM : Tendsto (fun i => M i * (1 + T i)) l (𝓝 0))
    (hTa : Tendsto (fun i => T i / a i) l (𝓝 0)) (m : ℕ) :
    ∀ δ > 0, ∀ᶠ i in l, ∀ s, 0 ≤ s → |lin (P i) (p i) ψ m (a i * s) - death ψ m s| ≤ δ := by
  have hB : 0 ≤ B := (hψ0 0).trans (hψB 0)
  induction m with
  | zero =>
    intro δ hδ
    filter_upwards [h] with i hi s _
    rw [hi.lin_of_le_one (by norm_num), death, sub_self, abs_zero]; exact hδ.le
  | succ m ih =>
    rcases m with _ | m
    · intro δ hδ
      filter_upwards [h] with i hi s _
      rw [zero_add, hi.lin_of_le_one le_rfl, death, sub_self, abs_zero]; exact hδ.le
    intro δ hδ
    set c : ℝ := ((m + 2).choose 2 : ℝ) with hc
    have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos (by omega)
    -- near time zero both functions are close to `ψ (m + 2)`
    have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), |death ψ (m + 2) r - ψ (m + 2)| < δ / 6 := by
      have := (continuous_death ψ (m + 2)).tendsto 0
      rw [death_apply_zero] at this
      exact (tendsto_iff_norm_sub_tendsto_zero.1 this).eventually (gt_mem_nhds (by positivity))
    obtain ⟨η, hη, hη2⟩ := Metric.eventually_nhds_iff.1 hnear
    have e1 : ∀ᶠ i in l, 5 * ((m + 2 : ℕ) : ℝ) ^ 6 * B * (2 * (M i * (1 + T i))) < δ / 6 := by
      have := (hM.const_mul 2).const_mul (5 * ((m + 2 : ℕ) : ℝ) ^ 6 * B)
      rw [mul_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    have e2 : ∀ᶠ i in l, 2 * (T i / a i) < η := by
      have := hTa.const_mul 2
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hη)
    have e3 : ∀ᶠ i in l, 3 * B * ((m + 2 : ℕ) : ℝ) ^ 8 *
        lineageError (P i) (p i) (a i) (T i) (ε i) (M i) +
        c * |a i * rate (P i) (p i) (T i) - 1| * B < c * (δ / 6) := by
      have h1 := herr.const_mul (3 * B * ((m + 2 : ℕ) : ℝ) ^ 8)
      have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 hrate).const_mul c).mul_const B
      have h3 := h1.add h2
      rw [mul_zero, mul_zero, zero_mul, add_zero] at h3
      exact h3.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h, e1, e2, e3, ih (δ / 6) (by positivity)] with i hi h1 h2 h3 h4
    have hT := hi.time_nonneg
    have ha := hi.scale_pos
    have hearly (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 2 * (T i / a i)) :
        |lin (P i) (p i) ψ (m + 2) (a i * s) - death ψ (m + 2) s| ≤ δ / 3 := by
      have q1 := hi.abs_lin_sub_le hψ0 hψB (mul_nonneg ha.le hs0) (m + 2)
      have q2 : a i * s ≤ 2 * T i := by
        calc a i * s ≤ a i * (2 * (T i / a i)) := mul_le_mul_of_nonneg_left hs ha.le
          _ = _ := by field_simp
      have q3 : 5 * ((m + 2 : ℕ) : ℝ) ^ 6 * B * (M i * (1 + a i * s)) ≤
          5 * ((m + 2 : ℕ) : ℝ) ^ 6 * B * (2 * (M i * (1 + T i))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left q2 hi.mass_nonneg
        linarith [hi.mass_nonneg]
      have q4 : |death ψ (m + 2) s - ψ (m + 2)| < δ / 6 := by
        refine hη2 ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
        linarith
      have q5 := abs_le.1 (q1.trans (q3.trans h1.le))
      have q6 := abs_le.1 q4.le
      rw [abs_le]; constructor <;> linarith [q5.1, q5.2, q6.1, q6.2]
    intro s hs
    rcases le_total s (2 * (T i / a i)) with hle | hge
    · exact (hearly s hs hle).trans (by linarith)
    · have hs₀ : 0 ≤ 2 * (T i / a i) := by positivity
      have key := abs_sub_le_of_linear (v := fun s => lin (P i) (p i) ψ (m + 2) (a i * s))
        (V := death ψ (m + 2)) (w := fun s => lin (P i) (p i) ψ (m + 1) (a i * s))
        (W := death ψ (m + 1)) (c := c) (δ := δ / 6) (θ := δ / 3) (s₀ := 2 * (T i / a i)) hcpos
        (fun r hr => ?_) (fun r _ => hasDerivAt_death ψ (m + 2) r)
        (fun r hr => h4 r (hs₀.trans hr)) (hearly _ hs₀ le_rfl) hge
      · linarith
      · have hr2 : T i + T i ≤ a i * r := by
          calc T i + T i = a i * (2 * (T i / a i)) := by field_simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hr ha.le
        obtain ⟨q, hq, hq2⟩ := hi.hasDerivAt_lin_scaled hψ0 hψB hr2 (m + 2)
        refine ⟨q, hq, ?_⟩
        have har : 0 ≤ a i * r := by linarith
        have b1 (k : ℕ) : 0 ≤ lin (P i) (p i) ψ k (a i * r) := by
          rw [← statMean_const hi.stat (I := Fin k) 0]
          exact statMean_mono hi.stat fun z => obs_nonneg hi.stat.nonneg hψ0 har z
        have b2 (k : ℕ) : lin (P i) (p i) ψ k (a i * r) ≤ B := by
          rw [← statMean_const hi.stat (I := Fin k) B]
          exact statMean_mono hi.stat fun z => obs_le hi.stat.nonneg hψB har z
        have b3 : |lin (P i) (p i) ψ (m + 1) (a i * r) - lin (P i) (p i) ψ (m + 2) (a i * r)| ≤
            B := by
          rw [abs_le]; constructor <;> linarith [b1 (m + 1), b2 (m + 1), b1 (m + 2), b2 (m + 2)]
        have hsub : m + 2 - 1 = m + 1 := rfl
        rw [hsub] at hq2
        set X := lin (P i) (p i) ψ (m + 1) (a i * r) - lin (P i) (p i) ψ (m + 2) (a i * r)
        calc |q - c * X| ≤ |q - c * (a i * rate (P i) (p i) (T i)) * X| +
              |c * (a i * rate (P i) (p i) (T i) - 1) * X| := by
              refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
          _ ≤ 3 * B * ((m + 2 : ℕ) : ℝ) ^ 8 *
                lineageError (P i) (p i) (a i) (T i) (ε i) (M i) +
              c * |a i * rate (P i) (p i) (T i) - 1| * B := by
              refine add_le_add hq2 ?_
              rw [abs_mul, abs_mul, abs_of_pos hcpos]
              exact mul_le_mul_of_nonneg_left b3 (by positivity)
          _ ≤ _ := h3.le

end DeathChain

/-!
## The death chain and sums of independent holding times

The probability that the death chain started from `m + 1` has at most `j` particles at time `s`
is the probability that the sum of the holding times at the levels `j + 1, …, m + 1` is at most
`s`. As `m` grows this decreases to the distribution function of `holdingTail j`.
-/

section HoldingTimes

open ProbabilityTheory MeasureTheory Finset Filter
open scoped Topology

-- At most `j` lineages.
private noncomputable def atMost (j k : ℕ) : ℝ := if k ≤ j then 1 else 0

private theorem atMost_nonneg (j k : ℕ) : 0 ≤ atMost j k := by unfold atMost; split <;> norm_num

private theorem atMost_le_one (j k : ℕ) : atMost j k ≤ 1 := by unfold atMost; split <;> norm_num

-- The first `m` holding times strictly above level `j`.
private noncomputable def partialTail (j m : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, if j < i + 2 then z i else 0

private noncomputable def level (i : ℕ) : ℝ := ((i + 2).choose 2 : ℝ)

private theorem level_pos (i : ℕ) : 0 < level i := by
  unfold level; exact_mod_cast Nat.choose_pos (by omega)

private theorem measurable_partialTail (j m : ℕ) : Measurable (partialTail j m) := by
  unfold partialTail
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  split
  · exact measurable_pi_apply i
  · exact measurable_const

private theorem holdingTimes_nonneg :
    ∀ᵐ z ∂(holdingTimesLaw : Measure (ℕ → ℝ)), ∀ i, 0 ≤ z i := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ x ∂((holdingTimesLaw : Measure (ℕ → ℝ)).map fun z => z i), 0 ≤ x := by
    rw [holdingTimesLaw_marginal]
    have hp := isProbabilityMeasure_expMeasure (level_pos i)
    have h2 := cdf_expMeasure_eq (level_pos i) 0
    rw [cdf_eq_real] at h2
    simp only [le_refl, ite_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h2
    have h3 : expMeasure (level i) (Set.Iio 0) = 0 := by
      refine measure_mono_null Set.Iio_subset_Iic_self ?_
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h3
    simpa using hx
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1

private theorem partialTail_nonneg {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (j m : ℕ) :
    0 ≤ partialTail j m z :=
  sum_nonneg fun i _ => by split; exacts [hz i, le_rfl]

private noncomputable def tailCdf (j m : ℕ) (s : ℝ) : ℝ :=
  (holdingTimesLaw : Measure (ℕ → ℝ)).real {z | partialTail j m z ≤ s}

private theorem tailCdf_of_neg (j m : ℕ) {s : ℝ} (hs : s < 0) : tailCdf j m s = 0 := by
  rw [tailCdf, measureReal_eq_zero_iff (measure_ne_top _ _), ← nonpos_iff_eq_zero]
  refine le_of_le_of_eq (measure_mono_ae ?_) (measure_empty (μ := holdingTimesLaw.toMeasure))
  filter_upwards [holdingTimes_nonneg] with z hz h
  exact absurd (partialTail_nonneg hz j m) (not_le.2 (lt_of_le_of_lt h hs))

-- Conditioning on the holding time at the highest level.
private theorem tailCdf_succ {j m : ℕ} (hj : j < m + 2) (s : ℝ) :
    tailCdf j (m + 1) s = ∫ y, tailCdf j m (s - y) ∂(expMeasure (level m)) := by
  set μ : Measure (ℕ → ℝ) := (holdingTimesLaw : Measure (ℕ → ℝ))
  let f (i : ℕ) (z : ℕ → ℝ) : ℝ := if j < i + 2 then z i else 0
  have hf (i : ℕ) : Measurable (f i) := by
    by_cases h : j < i + 2
    · simp only [f, h, ite_true]; exact measurable_pi_apply i
    · simp only [f, h, ite_false]; exact measurable_const
  have hind : iIndepFun f μ := by
    have := holdingTimesLaw_independent.comp (fun i x => if j < i + 2 then x else 0)
      fun i => by split; exacts [measurable_id, measurable_const]
    exact this
  have h1 : IndepFun (partialTail j m) (f m) μ := by
    have := hind.indepFun_finsetSum_of_notMem (fun i => hf i) (s := range m) (i := m) (by simp)
    convert this using 1
    funext z; simp [partialTail, f]
  have hfm : f m = fun z => z m := by funext z; simp [f, hj]
  rw [hfm] at h1
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_partialTail j m).aemeasurable
    (measurable_pi_apply m).aemeasurable).1 h1
  have h3 : μ.map (fun z => z m) = expMeasure (level m) := holdingTimesLaw_marginal m
  have hp := isProbabilityMeasure_expMeasure (level_pos m)
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ≤ s} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have h4 : μ {z | partialTail j (m + 1) z ≤ s} =
      ∫⁻ y, μ {z | partialTail j m z ≤ s - y} ∂(expMeasure (level m)) := by
    have e1 : {z | partialTail j (m + 1) z ≤ s} =
        (fun z => (partialTail j m z, z m)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 ≤ s} := by
      ext z; simp [partialTail, sum_range_succ, hj]
    rw [e1, ← Measure.map_apply ((measurable_partialTail j m).prodMk (measurable_pi_apply m)) hS,
      h2, h3, Measure.prod_apply_symm hS]
    refine lintegral_congr fun y => ?_
    rw [Measure.map_apply (measurable_partialTail j m) (measurable_prodMk_right hS)]
    congr 1
    ext z; simp [le_sub_iff_add_le]
  rw [tailCdf, Measure.real, h4]
  have hn : ∀ y, 0 ≤ tailCdf j m (s - y) := fun y => measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)]
  · congr 1
    refine lintegral_congr fun y => ?_
    rw [tailCdf, ofReal_measureReal]
  · have hmono : Monotone (tailCdf j m) := fun a b hab =>
      measureReal_mono fun z hz => le_trans hz hab
    exact (hmono.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable

private theorem death_atMost_eq_one {j m : ℕ} (hm : m ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    death (atMost j) m s = 1 := by
  induction m generalizing s with
  | zero => rw [death]; simp [atMost]
  | succ m ih =>
    rcases m with _ | m
    · rw [death]; simp only [atMost, ite_eq_left_iff]; omega
    · have hc : (0 : ℝ) < ((m + 2).choose 2 : ℝ) := level_pos m
      have key := abs_sub_le_of_linear (v := death (atMost j) (m + 2)) (V := fun _ => 1)
        (w := death (atMost j) (m + 1)) (W := fun _ => 1) (δ := 0) (θ := 0) (s₀ := 0) hc
        (fun r _ => ⟨_, hasDerivAt_death (atMost j) (m + 2) r, by simp⟩)
        (fun r _ => by simpa using hasDerivAt_const r (1 : ℝ))
        (fun r hr => by rw [ih (by omega) hr]; simp)
        (by rw [death_apply_zero]; simp [atMost, hm]) hs
      have h2 : |death (atMost j) (m + 2) s - 1| = 0 :=
        le_antisymm (by simpa using key) (abs_nonneg _)
      linarith [abs_eq_zero.1 h2]

-- The death chain has at most `j` particles once the higher holding times have elapsed.
private theorem tailCdf_eq_death {j : ℕ} (hj : 1 ≤ j) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    tailCdf j m s = death (atMost j) (m + 1) s := by
  induction m generalizing s with
  | zero =>
    rw [zero_add, death_atMost_eq_one hj hs, tailCdf]
    simp [partialTail, hs]
  | succ m ih =>
    by_cases hjm : j < m + 2
    · rw [tailCdf_succ hjm, integral_expMeasure_eq_setIntegral (level_pos m)]
      have e1 : ∫ y in Set.Ioi 0, level m * Real.exp (-(level m * y)) * tailCdf j m (s - y) =
          ∫ y in Set.Ioc 0 s, level m * Real.exp (-(level m * y)) * tailCdf j m (s - y) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Set.Ioc_subset_Ioi_self fun y hy => ?_
        have : s < y := by
          by_contra h
          exact hy.2 ⟨hy.1, not_lt.1 h⟩
        rw [tailCdf_of_neg j m (by linarith), mul_zero]
      rw [e1, ← intervalIntegral.integral_of_le hs]
      have e2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
        (fun r => level m * Real.exp (-(level m * (s - r))) * tailCdf j m r) s
      simp only [sub_sub_cancel, sub_self, sub_zero] at e2
      rw [e2, death]
      have h0 : atMost j (m + 2) = 0 := by simp [atMost, hjm]
      rw [h0, zero_add, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hs] at hr
      rw [ih hr.1]
      have e3 : Real.exp (-(level m * (s - r))) =
          Real.exp (-(level m * s)) * Real.exp (level m * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e3]
      change _ = Real.exp (-(level m * s)) * (level m * Real.exp (level m * r) * _)
      ring
    · rw [death_atMost_eq_one (by omega) hs, tailCdf]
      have : ∀ z, partialTail j (m + 1) z = 0 := fun z => sum_eq_zero fun i hi => by
        rw [mem_range] at hi
        exact ite_eq_right (by omega)
      simp [this, hs]

/-! ### Infinitely many levels -/

private theorem summable_holdingTimes :
    ∀ᵐ z ∂(holdingTimesLaw : Measure (ℕ → ℝ)), Summable z := by
  have hint (i : ℕ) : ∫⁻ z, ENNReal.ofReal (z i) ∂(holdingTimesLaw : Measure (ℕ → ℝ)) =
      ENNReal.ofReal (level i)⁻¹ := by
    have hp := isProbabilityMeasure_expMeasure (level_pos i)
    have h1 : ∫⁻ x, ENNReal.ofReal x ∂((holdingTimesLaw : Measure (ℕ → ℝ)).map fun z => z i) =
        ENNReal.ofReal (level i)⁻¹ := by
      rw [holdingTimesLaw_marginal, ← integral_id_expMeasure (level_pos i)]
      refine (ofReal_integral_eq_lintegral_ofReal
        (integrable_id_expMeasure (level_pos i)) ?_).symm
      · have := holdingTimes_nonneg
        rw [ae_all_iff] at this
        have h2 := (ae_map_iff (measurable_pi_apply i).aemeasurable
          (measurableSet_le measurable_const measurable_id)).2 (this i)
        rw [holdingTimesLaw_marginal] at h2
        exact h2
    rwa [lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply i)] at h1
  have hsum : Summable fun i => (level i)⁻¹ := by
    have h1 : Summable fun i : ℕ => 2 * (1 / ((i : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      simpa using this.mul_left 2
    refine Summable.of_nonneg_of_le (fun i => (inv_pos.2 (level_pos i)).le) (fun i => ?_) h1
    have e : level i = ((i : ℝ) + 2) * (i + 1) / 2 := by
      rw [level, Nat.cast_choose_two]; push_cast; ring
    rw [e, inv_div, mul_one_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hfin : ∫⁻ z, ∑' i, ENNReal.ofReal (z i) ∂(holdingTimesLaw : Measure (ℕ → ℝ)) ≠ ⊤ := by
    rw [lintegral_tsum fun i => (measurable_pi_apply i).ennreal_ofReal.aemeasurable]
    simp only [hint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (inv_pos.2 (level_pos i)).le) hsum]
    exact ENNReal.ofReal_ne_top
  have h2 := ae_lt_top (Measurable.tsum fun i => (measurable_pi_apply i).ennreal_ofReal) hfin
  filter_upwards [h2, holdingTimes_nonneg] with z hz hz0
  have h3 := ENNReal.summable_toReal hz.ne
  refine h3.congr fun i => ?_
  rw [ENNReal.toReal_ofReal (hz0 i)]

-- The distribution function of the holding times above level `j`.
private noncomputable def limitCdf (j : ℕ) (s : ℝ) : ℝ :=
  (holdingTimesLaw : Measure (ℕ → ℝ)).real {z | holdingTail j z ≤ s}

private theorem measurable_holdingTail_right (j : ℕ) : Measurable (holdingTail j) :=
  measurable_holdingTail.comp (measurable_const.prodMk measurable_id)

private theorem partialTail_le_holdingTail (j m : ℕ) {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hs : Summable z) : partialTail j m z ≤ holdingTail j z := by
  refine Summable.sum_le_tsum _ (fun i _ => by split; exacts [hz i, le_rfl]) ?_
  refine Summable.of_nonneg_of_le (fun i => by split; exacts [hz i, le_rfl]) (fun i => ?_) hs
  split; exacts [le_rfl, hz i]

private theorem limitCdf_le_tailCdf (j m : ℕ) (s : ℝ) : limitCdf j s ≤ tailCdf j m s := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [holdingTimes_nonneg, summable_holdingTimes] with z hz hs h
  exact (partialTail_le_holdingTail j m hz hs).trans h

private theorem limitCdf_mono (j : ℕ) : Monotone (limitCdf j) := fun a b hab =>
  measureReal_mono fun z hz => le_trans hz hab

private theorem limitCdf_of_neg (j : ℕ) {s : ℝ} (hs : s < 0) : limitCdf j s = 0 :=
  le_antisymm ((limitCdf_le_tailCdf j 0 s).trans (tailCdf_of_neg j 0 hs).le) measureReal_nonneg

private theorem limitCdf_le_death {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    limitCdf j s ≤ death (atMost j) m s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← tailCdf_eq_death hj m hs]
  exact limitCdf_le_tailCdf j m s

private theorem tendsto_death {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m => death (atMost j) m s) atTop (𝓝 (limitCdf j s)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [← tailCdf_eq_death hj _ hs]
  let μ : Measure (ℕ → ℝ) := (holdingTimesLaw : Measure (ℕ → ℝ))
  let S : Set (ℕ → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ Summable z}
  have hS : ∀ᵐ z ∂μ, z ∈ S := by
    filter_upwards [holdingTimes_nonneg, summable_holdingTimes] with z h1 h2 using ⟨h1, h2⟩
  have hSn : ∀ᵐ z ∂μ, z ∈ toMeasurable μ Sᶜ ↔ False := by
    have : μ (toMeasurable μ Sᶜ) = 0 := by rw [measure_toMeasurable]; exact hS
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with z hz using by simp [hz]
  let G : Set (ℕ → ℝ) := (toMeasurable μ Sᶜ)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGS : ∀ z ∈ G, z ∈ S := fun z hz => by
    by_contra h
    exact hz (subset_toMeasurable _ _ h)
  let A (m : ℕ) : Set (ℕ → ℝ) := {z | partialTail j m z ≤ s} ∩ G
  have hA (m : ℕ) : MeasurableSet (A m) :=
    (measurableSet_le (measurable_partialTail j m) measurable_const).inter hG
  have hanti : Antitone A := by
    refine antitone_nat_of_succ_le fun m z hz => ⟨?_, hz.2⟩
    have h1 := (hGS z hz.2).1 m
    have h2 : partialTail j (m + 1) z ≤ s := hz.1
    rw [partialTail, sum_range_succ] at h2
    change partialTail j m z ≤ s
    rw [partialTail]
    split at h2 <;> linarith
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun m => (hA m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hinter : μ (⋂ m, A m) = μ {z | holdingTail j z ≤ s} := by
    refine measure_congr ?_
    filter_upwards [hSn] with z hz
    have hzG : z ∈ G := by simpa [G] using hz
    have hzS := hGS z hzG
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : ∀ m, partialTail j m z ≤ s := fun m => (Set.mem_iInter.1 h m).1
      have hsum : Summable fun i => if j < i + 2 then z i else 0 :=
        Summable.of_nonneg_of_le (fun i => by split; exacts [hzS.1 i, le_rfl])
          (fun i => by split; exacts [le_rfl, hzS.1 i]) hzS.2
      exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat h1
    · exact Set.mem_iInter.2 fun m =>
        ⟨(partialTail_le_holdingTail j m hzS.1 hzS.2).trans h, hzG⟩
  have hA2 (m : ℕ) : μ (A m) = μ {z | partialTail j m z ≤ s} := by
    refine measure_congr ?_
    filter_upwards [hSn] with z hz
    have hzG : z ∈ G := by simpa [G] using hz
    exact ⟨fun h => h.1, fun h => ⟨h, hzG⟩⟩
  rw [hinter] at hlim
  simp only [Function.comp_def, hA2] at hlim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

end HoldingTimes

/-!
## Coalescing walkers come down from infinity

Starting from all vertices, the number of occupied positions is bounded in probability after a
small multiple of the meeting time scale.
-/

section ComingDown

open ProbabilityTheory Matrix Finset Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {a T ε M : ℝ}

-- The mean number of positions occupied at time `t` by walkers started from the set `A`.
private noncomputable def meanCard (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (A : Finset (Fin n)) :
    ℝ :=
  avg P t fun φ => ((A.image φ).card : ℝ)

private theorem meanCard_le_card (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t) (A : Finset (Fin n)) :
    meanCard P t A ≤ A.card :=
  (avg_mono hP ht fun _ => by exact_mod_cast card_image_le).trans (avg_const hP t _).le

-- The probability that `m` stationary walkers have not met by time `t`.
private noncomputable def apart (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (m : ℕ) (t : ℝ) :
    ℝ :=
  lin P p (fun k => if m ≤ k then 1 else 0) m t

private theorem le_blocks_iff {m : ℕ} (s : Fin m → Fin n) : m ≤ blocks s ↔ Function.Injective s :=
    by
  constructor
  · intro h
    have h1 : blocks s = (univ : Finset (Fin m)).card := by
      rw [card_univ, Fintype.card_fin]
      exact le_antisymm ((blocks_le_card s).trans_eq (Fintype.card_fin m)) h
    exact fun i j hij => card_image_iff.1 h1 (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) hij
  · intro h
    rw [blocks, card_image_of_injective _ h, card_univ, Fintype.card_fin]

-- The probability that no walker has been lost.
private noncomputable def noLoss (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (A : Finset (Fin n)) : ℝ :=
  avg P t fun φ => if A.card ≤ (A.image φ).card then 1 else 0

-- From any distinct positions some two walkers meet with a definite probability.
private theorem IsRapid.noLoss_add_le (h : IsRapid P p a T ε M) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) :
    noLoss P (T + t) A ≤ apart P p A.card t + A.card * ε := by
  set m := A.card with hm
  let y : Fin m → Fin n := fun i => (A.equivFin.symm i : Fin n)
  have hy : univ.image y = A := by
    ext x; simp only [mem_image, mem_univ, true_and, y]
    constructor
    · rintro ⟨i, rfl⟩; exact (A.equivFin.symm i).2
    · intro hx; exact ⟨A.equivFin ⟨x, hx⟩, by simp⟩
  classical
  let f (z : Fin m → Fin n) : ℝ := avg P t fun φ => if m ≤ blocks (φ ∘ z) then 1 else 0
  have hf0 (z) : 0 ≤ f z := avg_nonneg h.stat.nonneg ht fun φ => by split <;> norm_num
  have hf1 (z) : f z ≤ 1 := by
    rw [← avg_const h.stat.nonneg t 1]
    exact avg_mono h.stat.nonneg ht fun φ => by split <;> norm_num
  have h1 : (avg P T fun φ => f (φ ∘ y)) ≤ indep P T y f := by
    refine avg_le_indep h.stat.nonneg h.time_nonneg y hf0 fun z hz => ?_
    have : ∀ φ : Fin n → Fin n, ¬ m ≤ blocks (φ ∘ z) := fun φ hφ =>
      hz (Function.Injective.of_comp ((le_blocks_iff _).1 hφ))
    simp [f, this, avg]
  have h2 := h.mixes.abs_indep_sub_le h.stat le_rfl h.time_nonneg y (f := f) (B := 1)
    fun z => by rw [abs_of_nonneg (hf0 z)]; exact hf1 z
  rw [Fintype.card_fin, mul_one] at h2
  have h3 : indep P T y f ≤ apart P p m t + m * ε := by
    have := (abs_le.1 h2).2
    have e : statMean p f = apart P p m t := rfl
    linarith
  refine le_trans (le_of_eq ?_) (h1.trans h3)
  have e2 (φ : Fin n → Fin n) : (A.image φ).card = blocks (φ ∘ y) := by
    rw [blocks, ← image_image, hy]
  simp only [noLoss, e2]
  rw [avg_comp_add]; rfl

private theorem meanCard_le_of_noLoss (hP : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) : meanCard P t A ≤ A.card - (1 - noLoss P t A) := by
  have e : (A.card : ℝ) - (1 - noLoss P t A) =
      avg P t fun φ => ((A.card : ℝ) - 1) + if A.card ≤ (A.image φ).card then 1 else 0 := by
    rw [avg_add, avg_const hP, noLoss]; ring
  rw [e]
  refine avg_mono hP ht fun φ => ?_
  split
  · have : ((A.image φ).card : ℝ) ≤ A.card := by exact_mod_cast card_image_le
    linarith
  · next hlt =>
    have : ((A.image φ).card : ℝ) + 1 ≤ A.card := by exact_mod_cast not_le.1 hlt
    linarith

private theorem IsRapid.apart_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T) {m : ℕ}
    (hm : 2 ≤ m) (herr : 100 * (m : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1) :
    apart P p m (2 * T + 16 * a / m ^ 2) ≤ 3 / 8 := by
  set ψ : ℕ → ℝ := fun k => if m ≤ k then 1 else 0
  have hψ0 (k) : 0 ≤ ψ k := by simp only [ψ]; split <;> norm_num
  have hψ1 (k) : ψ k ≤ 1 := by simp only [ψ]; split <;> norm_num
  have ha := h.scale_pos
  have hT := h.time_nonneg
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (m : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by rw [Nat.cast_choose_two]; nlinarith
  set c := (m.choose 2 : ℝ) * (a * rate P p T)
  have hc2 : (m : ℝ) ^ 2 / 8 ≤ c := by
    calc (m : ℝ) ^ 2 / 8 = m ^ 2 / 4 * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hc1 hr (by norm_num) (Nat.cast_nonneg _)
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc2
  have hlow (t : ℝ) (ht : 0 ≤ t) : lin P p ψ (m - 1) t = 0 := by
    have : ∀ z : Fin (m - 1) → Fin n, ∀ φ : Fin n → Fin n, ψ (blocks (φ ∘ z)) = 0 := by
      intro z φ
      have := (blocks_le_card (φ ∘ z)).trans_eq (Fintype.card_fin (m - 1))
      simp only [ψ, ite_eq_right_iff]; intro h; omega
    simp [lin, obs, this, avg, statMean]
  set s₀ := 2 * T / a
  set s₁ := s₀ + 16 / (m : ℝ) ^ 2
  have hs₀ : 0 ≤ s₀ := by positivity
  have hs₁ : s₀ ≤ s₁ := by simp only [s₁]; linarith [show 0 < 16 / (m : ℝ) ^ 2 by positivity]
  set e := lineageError P p a T ε M
  have he : 0 ≤ e := h.lineageError_nonneg
  set v₀ := lin P p ψ m (a * s₀)
  have hv₀ : v₀ ≤ 1 := by
    rw [← statMean_const h.stat (I := Fin m) 1]
    exact statMean_mono h.stat fun z => obs_le h.stat.nonneg hψ1 (by positivity) z
  have key := abs_sub_le_of_linear (v := fun s => lin P p ψ m (a * s))
    (V := fun s => v₀ * Real.exp (-(c * (s - s₀)))) (w := fun _ => 0) (W := fun _ => 0) (c := c)
    (δ := 3 * m ^ 8 * e / c) (θ := 0) (s₀ := s₀) hcpos (fun s hs => ?_) (fun s _ => ?_)
    (fun s _ => by simp only [sub_self, abs_zero]; positivity) (by simp [v₀]) hs₁
  · have e1 : a * s₁ = 2 * T + 16 * a / m ^ 2 := by simp only [s₁, s₀]; field_simp
    have e2 : c * (s₁ - s₀) ≥ 2 := by
      simp only [s₁, add_sub_cancel_left]
      calc c * (16 / (m : ℝ) ^ 2) ≥ m ^ 2 / 8 * (16 / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = 2 := by field_simp; norm_num
    have e3 : Real.exp (-(c * (s₁ - s₀))) ≤ 1 / 4 := by
      have h1 : Real.exp (-(c * (s₁ - s₀))) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-2) ≤ 1 / 4 := by
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by rw [h4]; nlinarith)
      exact h1.trans h2
    have e4 : 3 * (m : ℝ) ^ 8 * e / c ≤ 1 / 16 := by
      have h1 : (1 : ℝ) / 2 ≤ c := le_trans (by nlinarith) hc2
      rw [div_le_iff₀ hcpos]
      linarith
    have e5 := (abs_le.1 key).2
    rw [e1] at e5
    have e6 : v₀ * Real.exp (-(c * (s₁ - s₀))) ≤ 1 / 4 := by
      calc _ ≤ 1 * Real.exp (-(c * (s₁ - s₀))) :=
            mul_le_mul_of_nonneg_right hv₀ (Real.exp_pos _).le
        _ ≤ _ := by rw [one_mul]; exact e3
    change lin P p ψ m (2 * T + 16 * a / m ^ 2) ≤ 3 / 8
    linarith
  · have hs2 : T + T ≤ a * s := by
      calc T + T = a * s₀ := by simp only [s₀]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs ha.le
    obtain ⟨q, hq, hq2⟩ := h.hasDerivAt_lin_scaled hψ0 hψ1 hs2 m
    refine ⟨q, hq, ?_⟩
    rw [hlow _ (by linarith)] at hq2
    rw [mul_div_cancel₀ _ hcpos.ne']
    simpa using hq2
  · have h1 := (((hasDerivAt_id s).sub_const s₀).const_mul c).fun_neg.exp.const_mul v₀
    refine h1.congr_deriv ?_
    simp only [id_eq]; ring

-- The time after which a set of `m` walkers has lost a walker with probability one half.
private noncomputable def lossTime (a T : ℝ) (m : ℕ) : ℝ := T + (2 * T + 16 * a / m ^ 2)

private theorem IsRapid.lossTime_nonneg (h : IsRapid P p a T ε M) (m : ℕ) : 0 ≤ lossTime a T m := by
  have := h.time_nonneg
  have := h.scale_pos
  unfold lossTime; positivity

private theorem IsRapid.noLoss_lossTime_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    {A : Finset (Fin n)} (hA : 2 ≤ A.card)
    (herr : 100 * (A.card : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1) (hε : 8 * A.card * ε ≤ 1) :
    noLoss P (lossTime a T A.card) A ≤ 1 / 2 := by
  have h1 := h.noLoss_add_le (t := 2 * T + 16 * a / (A.card : ℝ) ^ 2)
    (by have := h.time_nonneg; have := h.scale_pos; positivity) A
  have h2 := h.apart_le hr hA herr
  unfold lossTime
  linarith

private theorem IsRapid.meanCard_lossTime_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    {A : Finset (Fin n)} (hA : 2 ≤ A.card)
    (herr : 100 * (A.card : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1) (hε : 8 * A.card * ε ≤ 1) :
    meanCard P (lossTime a T A.card) A ≤ A.card - 1 / 2 := by
  have h1 := meanCard_le_of_noLoss h.stat.nonneg (h.lossTime_nonneg A.card) A
  have h2 := h.noLoss_lossTime_le hr hA herr hε
  linarith

-- Groups of `m` walkers lose walkers independently of the others.
private theorem IsRapid.meanCard_group_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    {m : ℕ} (hm : 2 ≤ m) (herr : 100 * (m : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1)
    (hε : 8 * m * ε ≤ 1) (A : Finset (Fin n)) :
    meanCard P (lossTime a T m) A ≤ A.card - (A.card / m : ℕ) / 2 := by
  have hτ := h.lossTime_nonneg m
  induction hk : A.card using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    rcases lt_or_ge k m with hlt | hge
    · rw [Nat.div_eq_of_lt hlt]
      simpa [hk] using meanCard_le_card h.stat.nonneg hτ A
    · obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (hk ▸ hge : m ≤ A.card)
      have hcard : (A \ B).card = k - m := by rw [card_sdiff_of_subset hBA, hk, hB]
      have h1 := ih (k - m) (by omega) (A \ B) hcard
      have h2 := h.meanCard_lossTime_le hr (A := B) (by omega) (by rwa [hB]) (by rwa [hB])
      rw [hB] at h2
      have h3 : meanCard P (lossTime a T m) A ≤ meanCard P (lossTime a T m) B +
          meanCard P (lossTime a T m) (A \ B) := by
        unfold meanCard
        rw [← avg_add]
        refine avg_mono h.stat.nonneg hτ fun φ => ?_
        have : A.image φ ⊆ B.image φ ∪ (A \ B).image φ := by
          rw [← image_union, union_sdiff_of_subset hBA]
        exact_mod_cast (card_le_card this).trans (card_union_le _ _)
      have h4 : k / m = (k - m) / m + 1 := by
        rw [Nat.div_eq_sub_div (by omega) hge]
      rw [h4]
      push_cast [Nat.cast_sub hge] at h1 ⊢
      linarith

-- Iterating the loss in groups from all vertices.
private theorem IsRapid.meanCard_univ_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    {m : ℕ} (hm : 2 ≤ m) (herr : 100 * (m : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1)
    (hε : 8 * m * ε ≤ 1) (k : ℕ) :
    meanCard P (k * lossTime a T m) univ ≤ (1 - 1 / (2 * m)) ^ k * n + m := by
  have hτ := h.lossTime_nonneg m
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  induction k with
  | zero =>
    have := meanCard_le_card h.stat.nonneg le_rfl (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin] at this
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul]
    linarith
  | succ k ih =>
    have h1 : meanCard P ((k + 1 : ℕ) * lossTime a T m) univ =
        avg P (k * lossTime a T m) fun φ => meanCard P (lossTime a T m) (univ.image φ) := by
      rw [meanCard, Nat.cast_succ, add_mul, one_mul, avg_comp_add]
      simp only [meanCard, image_image]
    have h2 (A : Finset (Fin n)) : meanCard P (lossTime a T m) A ≤
        (1 - 1 / (2 * m)) * A.card + 1 / 2 := by
      have e1 := h.meanCard_group_le hr hm herr hε A
      have e2 : (A.card : ℝ) / m ≤ (A.card / m : ℕ) + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have := (Nat.lt_div_mul_add (a := A.card) (by omega : 0 < m)).le
        have : (A.card : ℝ) ≤ (A.card / m : ℕ) * m + m := by exact_mod_cast this
        linarith
      have e3 : 1 / (2 * (m : ℝ)) * A.card = (A.card / m) / 2 := by field_simp
      rw [sub_mul, one_mul, e3]
      linarith
    rw [h1]
    calc _ ≤ avg P (k * lossTime a T m) fun φ =>
          (1 - 1 / (2 * m)) * ((univ.image φ).card : ℝ) + 1 / 2 :=
          avg_mono h.stat.nonneg (by positivity) fun φ => h2 _
      _ = (1 - 1 / (2 * m)) * meanCard P (k * lossTime a T m) univ + 1 / 2 := by
          rw [avg_add, avg_const_mul, avg_const h.stat.nonneg, meanCard]
      _ ≤ (1 - 1 / (2 * m)) * ((1 - 1 / (2 * m)) ^ k * n + m) + 1 / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
      _ = _ := by rw [pow_succ]; field_simp; ring

/-! ### From many walkers to a bounded number -/

-- The probability that more than `K` positions are occupied, from the set `A`.
private noncomputable def exceed (P : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (t : ℝ)
    (A : Finset (Fin n)) :
    ℝ := avg P t fun φ => if K < (A.image φ).card then 1 else 0

private theorem exceed_nonneg (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) :
    0 ≤ exceed P K t A := avg_nonneg hP ht fun _ => by split <;> norm_num

private theorem exceed_le_one (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) : exceed P K t A ≤ 1 := by
  rw [← avg_const hP t 1]
  exact avg_mono hP ht fun _ => by split <;> norm_num

private theorem exceed_add (K : ℕ) (s t : ℝ) (A : Finset (Fin n)) :
    exceed P K (s + t) A = avg P s fun φ => exceed P K t (A.image φ) := by
  rw [exceed, avg_comp_add]
  simp only [exceed, image_image]

private theorem continuous_exceed (K : ℕ) (A : Finset (Fin n)) :
    Continuous fun t => exceed P K t A :=
  continuous_avg _

private theorem exceed_antitone (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (A : Finset (Fin n)) : exceed P K t A ≤ exceed P K s A := by
  have h1 := exceed_add (P := P) K s (t - s) A
  rw [add_sub_cancel] at h1
  rw [h1]
  refine avg_mono hP hs fun φ => ?_
  split
  · exact exceed_le_one hP K (sub_nonneg.2 hst) _
  · next hlt =>
    have : ∀ ψ : Fin n → Fin n, ¬ K < ((A.image φ).image ψ).card := fun ψ h =>
      hlt (h.trans_le card_image_le)
    simp [exceed, this, avg]

-- The mean time spent with more than `K` occupied positions during `[0, R]`.
private noncomputable def exceedTime (P : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (R : ℝ)
    (A : Finset (Fin n)) : ℝ := ∫ t in (0 : ℝ)..R, exceed P K t A

private theorem exceedTime_le_add (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) {R τ : ℝ} (hR : 0 ≤ R)
    (hτ : 0 ≤ τ)
    (A : Finset (Fin n)) :
    exceedTime P K R A ≤ τ + avg P τ fun φ => exceedTime P K R (A.image φ) := by
  have hint (B : Finset (Fin n)) (x y : ℝ) :
      IntervalIntegrable (fun t => exceed P K t B) volume x y :=
    (continuous_exceed K B).intervalIntegrable x y
  have h0 (B : Finset (Fin n)) : 0 ≤ exceedTime P K R B :=
    intervalIntegral.integral_nonneg hR fun t ht => exceed_nonneg hP K ht.1 B
  have hone (B : Finset (Fin n)) {x : ℝ} (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, exceed P K t B ≤ x := by
    calc _ ≤ ∫ _t in (0 : ℝ)..x, (1 : ℝ) := intervalIntegral.integral_mono_on hx (hint B _ _)
          intervalIntegrable_const fun t ht => exceed_le_one hP K ht.1 B
      _ = x := by simp
  rcases le_total R τ with hle | hge
  · have := avg_nonneg hP hτ fun φ => h0 (A.image φ)
    have := hone A hR
    unfold exceedTime at *
    linarith
  · have h1 : exceedTime P K R A = (∫ t in (0 : ℝ)..τ, exceed P K t A) +
        ∫ t in τ..R, exceed P K t A :=
      (intervalIntegral.integral_add_adjacent_intervals (hint A _ _) (hint A _ _)).symm
    have h2 : ∫ t in τ..R, exceed P K t A =
        avg P τ fun φ => ∫ t in (0 : ℝ)..(R - τ), exceed P K t (A.image φ) := by
      have e1 := intervalIntegral.integral_comp_add_left (a := 0) (b := R - τ)
        (fun t => exceed P K t A) τ
      rw [add_zero, add_sub_cancel] at e1
      rw [← e1]
      simp only [exceed_add, avg]
      rw [intervalIntegral.integral_finsetSum fun φ _ =>
        ((hint (A.image φ) _ _).const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
    rw [h1, h2]
    refine add_le_add (hone A hτ) (avg_mono hP hτ fun φ => ?_)
    have e1 : exceedTime P K R (A.image φ) =
        (∫ t in (0 : ℝ)..(R - τ), exceed P K t (A.image φ)) +
          ∫ t in (R - τ)..R, exceed P K t (A.image φ) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _ _) (hint _ _ _)).symm
    have e2 : 0 ≤ ∫ t in (R - τ)..R, exceed P K t (A.image φ) :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        exceed_nonneg hP K (by linarith [ht.1]) _
    linarith

-- The mean time spent with more than `K` walkers is at most the sum of twice the loss times.
private theorem IsRapid.exceedTime_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    {M₀ : ℕ} (herr : 100 * (M₀ : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1)
    (hε : 8 * M₀ * ε ≤ 1) {K : ℕ} (hK : 1 ≤ K) {R : ℝ} (hR : 0 ≤ R) (j : ℕ) (hj : j ≤ M₀) :
    ∀ A : Finset (Fin n), A.card ≤ j →
      exceedTime P K R A ≤ ∑ i ∈ Ioc K j, 2 * lossTime a T i := by
  have hP := h.stat.nonneg
  have he := h.lineageError_nonneg
  have h0 (B : Finset (Fin n)) : 0 ≤ exceedTime P K R B :=
    intervalIntegral.integral_nonneg hR fun t ht => exceed_nonneg hP K ht.1 B
  have hsmall (B : Finset (Fin n)) (hB : B.card ≤ K) : exceedTime P K R B = 0 := by
    have : ∀ t, exceed P K t B = 0 := fun t => by
      have : ∀ φ : Fin n → Fin n, ¬ K < (B.image φ).card := fun φ hφ =>
        absurd (hφ.trans_le card_image_le) (not_lt.2 hB)
      simp [exceed, this, avg]
    simp [exceedTime, this]
  induction j with
  | zero =>
    intro A hA
    rw [hsmall A (by omega)]
    exact sum_nonneg fun i _ => mul_nonneg (by norm_num) (h.lossTime_nonneg i)
  | succ j ih =>
    have ih := ih (by omega)
    rcases le_or_gt (j + 1) K with hjK | hjK
    · intro A hA
      rw [hsmall A (hA.trans hjK)]
      exact sum_nonneg fun i _ => mul_nonneg (by norm_num) (h.lossTime_nonneg i)
    set Θ := ∑ i ∈ Ioc K j, 2 * lossTime a T i
    have hΘ : ∑ i ∈ Ioc K (j + 1), 2 * lossTime a T i = Θ + 2 * lossTime a T (j + 1) := by
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp), add_comm]
    rw [hΘ]
    -- the maximum over sets of at most `j + 1` walkers
    obtain ⟨A₀, hA₀, hmax⟩ := exists_max_image
      ((univ : Finset (Finset (Fin n))).filter fun A => A.card ≤ j + 1)
      (exceedTime P K R) ⟨∅, by simp⟩
    rw [mem_filter] at hA₀
    have hτ := h.lossTime_nonneg (j + 1)
    suffices hs : exceedTime P K R A₀ ≤ Θ + 2 * lossTime a T (j + 1) from
      fun A hA => (hmax A (by simp [hA])).trans hs
    rcases lt_or_ge (exceedTime P K R A₀) Θ with hlt | hge
    · linarith
    rcases Nat.lt_or_ge A₀.card (j + 1) with hc | hc
    · have := ih A₀ (by omega)
      linarith
    have hcard : A₀.card = j + 1 := le_antisymm hA₀.2 hc
    have hjM : ((j + 1 : ℕ) : ℝ) ≤ M₀ := by exact_mod_cast hj
    have hε0 := h.eps_nonneg
    have hq := h.noLoss_lossTime_le hr (A := A₀) (by omega)
      (by
        rw [hcard]
        refine le_trans ?_ herr
        gcongr)
      (by
        rw [hcard]
        refine le_trans ?_ hε
        gcongr)
    rw [hcard] at hq
    have h1 := exceedTime_le_add hP K hR hτ A₀
    have h2 : (avg P (lossTime a T (j + 1)) fun φ => exceedTime P K R (A₀.image φ)) ≤
        Θ + noLoss P (lossTime a T (j + 1)) A₀ * (exceedTime P K R A₀ - Θ) := by
      have e : Θ + noLoss P (lossTime a T (j + 1)) A₀ * (exceedTime P K R A₀ - Θ) =
          avg P (lossTime a T (j + 1)) fun φ =>
            Θ + (exceedTime P K R A₀ - Θ) * if A₀.card ≤ (A₀.image φ).card then 1 else 0 := by
        rw [avg_add, avg_const hP, avg_const_mul, noLoss]; ring
      rw [e]
      refine avg_mono hP hτ fun φ => ?_
      split
      · rw [mul_one, add_sub_cancel]
        exact hmax _ (mem_filter.2 ⟨mem_univ _, card_image_le.trans hA₀.2⟩)
      · next hlt =>
        rw [mul_zero, add_zero]
        exact ih _ (by omega)
    have h3 : noLoss P (lossTime a T (j + 1)) A₀ * (exceedTime P K R A₀ - Θ) ≤
        1 / 2 * (exceedTime P K R A₀ - Θ) :=
      mul_le_mul_of_nonneg_right hq (sub_nonneg.2 hge)
    linarith

private theorem IsRapid.exceed_mul_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    {M₀ : ℕ} (herr : 100 * (M₀ : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1)
    (hε : 8 * M₀ * ε ≤ 1) {K : ℕ} (hK : 1 ≤ K) {R : ℝ} (hR : 0 ≤ R)
    {A : Finset (Fin n)} (hA : A.card ≤ M₀) :
    exceed P K R A * R ≤ 6 * T * M₀ + 32 * a / K := by
  have hP := h.stat.nonneg
  have h1 := h.exceedTime_le hr herr hε hK hR M₀ le_rfl A hA
  have h2 : exceed P K R A * R ≤ exceedTime P K R A := by
    calc _ = ∫ _t in (0 : ℝ)..R, exceed P K R A := by simp [mul_comm]
      _ ≤ _ := intervalIntegral.integral_mono_on hR intervalIntegrable_const
          ((continuous_exceed K A).intervalIntegrable _ _)
          fun t ht => exceed_antitone hP K ht.1 ht.2 A
  refine h2.trans (h1.trans ?_)
  have ha := h.scale_pos
  have hT := h.time_nonneg
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h3 : ∑ i ∈ Ioc K M₀, 2 * lossTime a T i =
      ((Ioc K M₀).card : ℝ) * (6 * T) + 32 * a * ∑ i ∈ Ioc K M₀, ((i : ℝ) ^ 2)⁻¹ := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold lossTime; ring
  have h4 : ((Ioc K M₀).card : ℝ) ≤ M₀ := by
    rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
  have h5 : ∑ i ∈ Ioc K M₀, ((i : ℝ) ^ 2)⁻¹ ≤ (K : ℝ)⁻¹ := by
    rcases le_total K M₀ with hle | hge
    · have := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : K ≠ 0) hle
      have h6 : (0 : ℝ) ≤ (M₀ : ℝ)⁻¹ := by positivity
      linarith
    · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  rw [h3]
  calc _ ≤ (M₀ : ℝ) * (6 * T) + 32 * a * (K : ℝ)⁻¹ := by gcongr
    _ = _ := by ring

end ComingDown

/-!
## The number of lineages started from every vertex

On the meeting time scale the number of positions occupied by coalescing walkers started from
all vertices is squeezed between the death chains started from finitely many stationary walkers
and the holding times above a given level.
-/

section FullSystem

open ProbabilityTheory Matrix Finset Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {a T ε M : ℝ}

-- The probability that at most `j` positions are occupied, from the set `A`.
private noncomputable def few (P : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (t : ℝ) (A : Finset (Fin n)) :
    ℝ :=
  avg P t fun φ => atMost j (A.image φ).card

private theorem few_nonneg (hP : ∀ x y, 0 ≤ P x y) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) :
    0 ≤ few P j t A := avg_nonneg hP ht fun _ => atMost_nonneg _ _

private theorem few_le_one (hP : ∀ x y, 0 ≤ P x y) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) :
    few P j t A ≤ 1 := by
  rw [← avg_const hP t 1]; exact avg_mono hP ht fun _ => atMost_le_one _ _

private theorem few_add (j : ℕ) (s t : ℝ) (A : Finset (Fin n)) :
    few P j (s + t) A = avg P s fun φ => few P j t (A.image φ) := by
  rw [few, avg_comp_add]
  simp only [few, image_image]

private theorem few_mono (hP : ∀ x y, 0 ≤ P x y) (j : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (A : Finset (Fin n)) : few P j s A ≤ few P j t A := by
  refine avg_mono_time hP (fun ψ φ => ?_) hs hst
  have : (A.image (ψ ∘ φ)).card ≤ (A.image φ).card := by
    rw [← image_image]; exact card_image_le
  unfold atMost
  by_cases h : (A.image φ).card ≤ j
  · simp [h, this.trans h]
  · simp only [h, ite_false]; split <;> norm_num

-- Fewer stationary walkers have fewer lineages.
private theorem IsRapid.few_univ_le_lin (h : IsRapid P p a T ε M) (j m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    few P j t univ ≤ lin P p (atMost j) m t := by
  rw [← statMean_const h.stat (I := Fin m) (few P j t univ)]
  refine statMean_mono h.stat fun z => avg_mono h.stat.nonneg ht fun φ => ?_
  have h1 : blocks (φ ∘ z) ≤ (univ.image φ).card := blocks_comp_right_le φ z
  unfold atMost
  by_cases h2 : (univ.image φ).card ≤ j
  · simp [h2, h1.trans h2]
  · simp only [h2, ite_false]; split <;> norm_num

-- The meeting probabilities of all ordered pairs in a set.
private noncomputable def pairs (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x, meet P t x y

private theorem IsRapid.abs_few_sub_lin_le (h : IsRapid P p a T ε M) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) :
    |few P j (T + t) A - lin P p (atMost j) A.card t| ≤ pairs P T A + A.card * ε := by
  set m := A.card with hm
  let y : Fin m → Fin n := fun i => (A.equivFin.symm i : Fin n)
  have hy : univ.image y = A := by
    ext x; simp only [mem_image, mem_univ, true_and, y]
    constructor
    · rintro ⟨i, rfl⟩; exact (A.equivFin.symm i).2
    · intro hx; exact ⟨A.equivFin ⟨x, hx⟩, by simp⟩
  have hinj : Function.Injective y := fun i j hij =>
    A.equivFin.symm.injective (Subtype.ext hij)
  have h1 := h.mixes.abs_avg_sub_statMean_le h.stat h.time_nonneg y
    (f := fun z => atMost j (blocks z)) (B := 1) (fun _ => atMost_nonneg _ _)
    (fun _ => atMost_le_one _ _) ht
  rw [one_mul, mul_one, Fintype.card_fin] at h1
  have e1 : (avg P (T + t) fun φ => atMost j (blocks (φ ∘ y))) = few P j (T + t) A := by
    unfold few
    congr 1; funext φ
    rw [blocks, ← image_image, hy]
  rw [e1] at h1
  refine h1.trans (add_le_add ((someMeet_le_sum h.stat.nonneg h.time_nonneg y).trans ?_) le_rfl)
  unfold pairs
  have e2 (g : Fin n → ℝ) : ∑ x ∈ A, g x = ∑ i, g (y i) := by
    rw [← hy, sum_image fun i _ j _ hij => hinj hij]
  rw [e2]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have e3 : A.erase (y i) = (univ.erase i).image y := by
    rw [image_erase hinj, hy]
  rw [e3, sum_image fun i _ j _ hij => hinj hij]

-- Walkers which have not met by time `T` rarely meet during the next `T`.
private theorem IsRapid.meet_sub_meet_le (h : IsRapid P p a T ε M) (x y : Fin n) :
    meet P (T + T) x y - meet P T x y ≤ M * (1 + 2 * T) + 2 * ε := by
  have hP := h.stat.nonneg
  have hT := h.time_nonneg
  let f (z : Fin 2 → Fin n) : ℝ := if z 0 = z 1 then 0 else meet P T (z 0) (z 1)
  have hf0 (z) : 0 ≤ f z := by
    simp only [f]; split; exacts [le_rfl, meet_nonneg hP hT _ _]
  have hf1 (z) : f z ≤ 1 := by
    simp only [f]; split; exacts [zero_le_one, meet_le_one hP hT _ _]
  have h1 := avg_le_indep hP hT ![x, y] hf0 fun z hz => by
    have : z 0 = z 1 := by
      by_contra hne
      refine hz fun a b hab => ?_
      fin_cases a <;> fin_cases b <;> simp_all
    simp only [f, this, ite_true]
  have h2 := h.mixes.abs_indep_sub_le h.stat le_rfl hT ![x, y] (f := f) (B := 1)
    fun z => by rw [abs_of_nonneg (hf0 z)]; exact hf1 z
  rw [Fintype.card_fin, mul_one] at h2
  have h3 : statMean p f ≤ M * (1 + 2 * T) := by
    have e : statMean p f ≤ ∑ u, ∑ v, p u * p v * meet P T u v := by
      rw [statMean, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, cons_val_zero, cons_val_one, f]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.stat.prob_nonneg u) (h.stat.prob_nonneg v))
      by_cases huv : u = v
      · simpa [huv] using meet_nonneg hP hT v v
      · simp [huv]
    refine e.trans ((h.stat.sum_mul_mul_meet_le hT).trans ?_)
    exact mul_le_mul_of_nonneg_right h.sum_sq_le (by linarith)
  have h4 : (avg P T fun φ => f (φ ∘ ![x, y])) = meet P (T + T) x y - meet P T x y := by
    have e0 : meet P T x y = avg P T fun φ => if φ x = φ y then 1 else 0 := rfl
    rw [← avg_meet T T x y, e0, ← avg_sub]
    congr 1; funext φ
    have e : f (φ ∘ ![x, y]) = if φ x = φ y then 0 else meet P T (φ x) (φ y) := by simp [f]
    rw [e]
    by_cases hφ : φ x = φ y
    · simp only [hφ, ite_true]
      have : meet P T (φ y) (φ y) = 1 := by simp [meet, avg_const hP]
      rw [this, sub_self]
    · simp [hφ]
  rw [h4] at h1
  have := (abs_le.1 h2).2
  push_cast at this
  linarith

private theorem sum_image_le_sum {α β : Type*} [DecidableEq β] (A : Finset α) (φ : α → β)
    {H : β → ℝ}
    (hH : ∀ u, 0 ≤ H u) : ∑ u ∈ A.image φ, H u ≤ ∑ x ∈ A, H (φ x) := by
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := A.image φ)
    (fun x hx => mem_image_of_mem φ hx) fun x => H (φ x)]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
  exact single_le_sum (f := fun y => H (φ y)) (fun y _ => hH _) (mem_filter.2 ⟨hx, rfl⟩)

private theorem IsRapid.avg_pairs_le (h : IsRapid P p a T ε M) (A : Finset (Fin n)) :
    (avg P T fun φ => pairs P T (A.image φ)) ≤ A.card ^ 2 * (M * (1 + 2 * T) + 2 * ε) := by
  have hP := h.stat.nonneg
  have hT := h.time_nonneg
  have hc : 0 ≤ M * (1 + 2 * T) + 2 * ε := by
    have := h.mass_nonneg; have := h.eps_nonneg; positivity
  let g (φ : Fin n → Fin n) (x y : Fin n) : ℝ :=
    if φ x = φ y then 0 else meet P T (φ x) (φ y)
  have hg (φ x y) : 0 ≤ g φ x y := by
    simp only [g]; split; exacts [le_rfl, meet_nonneg hP hT _ _]
  have h1 (φ : Fin n → Fin n) : pairs P T (A.image φ) ≤ ∑ x ∈ A, ∑ y ∈ A, g φ x y := by
    let G (u v : Fin n) : ℝ := if u = v then 0 else meet P T u v
    have hG (u v) : 0 ≤ G u v := by
      simp only [G]; split; exacts [le_rfl, meet_nonneg hP hT _ _]
    have e : pairs P T (A.image φ) = ∑ u ∈ A.image φ, ∑ v ∈ A.image φ, G u v := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_erase (A.image φ) (f := fun v => G u v) (a := u) (by simp [G])]
      exact sum_congr rfl fun v hv => by simp [G, (ne_of_mem_erase hv).symm]
    rw [e]
    refine (sum_image_le_sum A φ fun u => sum_nonneg fun v _ => hG u v).trans ?_
    exact sum_le_sum fun x _ => sum_image_le_sum A φ fun v => hG (φ x) v
  have h2 (x y : Fin n) : (avg P T fun φ => g φ x y) ≤ M * (1 + 2 * T) + 2 * ε := by
    refine le_trans (le_of_eq ?_) (h.meet_sub_meet_le x y)
    have e0 : meet P T x y = avg P T fun φ => if φ x = φ y then 1 else 0 := rfl
    rw [← avg_meet T T x y, e0, ← avg_sub]
    congr 1; funext φ
    simp only [g]
    by_cases hφ : φ x = φ y
    · simp only [hφ, ite_true]
      have : meet P T (φ y) (φ y) = 1 := by simp [meet, avg_const hP]
      rw [this, sub_self]
    · simp [hφ]
  calc _ ≤ avg P T fun φ => ∑ x ∈ A, ∑ y ∈ A, g φ x y := avg_mono hP hT h1
    _ = ∑ x ∈ A, ∑ y ∈ A, avg P T fun φ => g φ x y := by
        rw [avg_sum]; exact sum_congr rfl fun x _ => avg_sum _ _ _
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, (M * (1 + 2 * T) + 2 * ε) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h2 x y
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

-- From any set of walkers the lineages are close to those of stationary walkers after a
-- random initial loss.
private theorem IsRapid.avg_lin_sub_le_few (h : IsRapid P p a T ε M) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) :
    (avg P T fun φ => lin P p (atMost j) (A.image φ).card t) -
      (A.card ^ 2 * (M * (1 + 2 * T) + 2 * ε) + A.card * ε) ≤ few P j (T + (T + t)) A := by
  have hP := h.stat.nonneg
  have hT := h.time_nonneg
  have h1 := h.avg_pairs_le A
  have h2 : (avg P T fun φ => lin P p (atMost j) (A.image φ).card t) - A.card * ε -
      (avg P T fun φ => pairs P T (A.image φ)) ≤ few P j (T + (T + t)) A := by
    rw [few_add, ← avg_const hP T (A.card * ε), ← avg_sub, ← avg_sub]
    refine avg_mono hP hT fun φ => ?_
    have h3 := (abs_le.1 (h.abs_few_sub_lin_le j ht (A.image φ))).1
    have h4 : ((A.image φ).card : ℝ) * ε ≤ A.card * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) h.eps_nonneg
    linarith
  linarith

/-- A mean-field family of walks along a filter `l`, with jump matrices `P i` on `n i` vertices,
invariant laws `p i`, time scales `a i`, mixing times `T i`, mixing errors `ε i`, mass bounds `M i`
and group sizes `m₀ i` and `M₀ i`. Eventually along `l`, the `i`-th walk satisfies `IsRapid` with
these data, `1 ≤ n i` and `m₀ i ≤ M₀ i`. Along `l`, the product `a i * rate (P i) (p i) (T i)` tends
to one, `m₀ i` tends to infinity, and the following tend to zero: `M i * (1 + T i)`, `M₀ i * ε i`,
`M₀ i ^ 8 * lineageError (P i) (p i) (a i) (T i) (ε i) (M i)`, `log (n i) / m₀ i`, `m₀ i / M₀ i` and
`T i / a i * (m₀ i * (log (n i) + 1) + M₀ i)`. -/
structure IsMeanField {ι : Type*} (l : Filter ι) (n : ι → ℕ)
    (P : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (p : (i : ι) → Fin (n i) → ℝ)
    (a T ε M : ι → ℝ) (m₀ M₀ : ι → ℕ) : Prop where
  /-- Eventually the walk satisfies `IsRapid` with the given data. -/
  rapid : ∀ᶠ i in l, IsRapid (P i) (p i) (a i) (T i) (ε i) (M i)
  /-- Eventually there is at least one vertex. -/
  size_pos : ∀ᶠ i in l, 1 ≤ n i
  /-- The separation rate at the mixing time is asymptotic to the inverse of the time scale. -/
  rate_tendsto : Tendsto (fun i => a i * rate (P i) (p i) (T i)) l (𝓝 1)
  /-- The mass bound times one plus the mixing time tends to zero. -/
  mass : Tendsto (fun i => M i * (1 + T i)) l (𝓝 0)
  /-- The mixing error times `M₀ i` tends to zero. -/
  eps : Tendsto (fun i => M₀ i * ε i) l (𝓝 0)
  /-- The error quantity `lineageError` times the eighth power of `M₀ i` tends to zero. -/
  error : Tendsto (fun i => (M₀ i : ℝ) ^ 8 *
    lineageError (P i) (p i) (a i) (T i) (ε i) (M i)) l (𝓝 0)
  /-- The group size tends to infinity. -/
  group : Tendsto (fun i => (m₀ i : ℝ)) l atTop
  /-- Eventually the group size is at most `M₀ i`. -/
  group_le : ∀ᶠ i in l, m₀ i ≤ M₀ i
  /-- The group size is of larger order than the logarithm of the number of vertices. -/
  log_group : Tendsto (fun i => Real.log (n i) / m₀ i) l (𝓝 0)
  /-- The group size is of smaller order than `M₀ i`. -/
  group_many : Tendsto (fun i => (m₀ i : ℝ) / M₀ i) l (𝓝 0)
  /-- The mixing time over the time scale, times `m₀ i * (log (n i) + 1) + M₀ i`, tends to zero. -/
  time : Tendsto (fun i => T i / a i * (m₀ i * (Real.log (n i) + 1) + M₀ i)) l (𝓝 0)

end FullSystem

/-!
## Convergence of the number of lineages started from every vertex

For a mean-field family of walks (`IsMeanField`), the probability that at most `j` positions are
occupied at time `a * s` converges to the distribution function of the holding times above `j`.
-/

section MeanField

open ProbabilityTheory Matrix Finset Filter MeasureTheory
open scoped Topology

section Single

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {a T ε M : ℝ}

private theorem exceed_mul_le_meanCard (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset (Fin n)) : K * exceed P K t A ≤ meanCard P t A := by
  rw [exceed, ← avg_const_mul]
  refine avg_mono hP ht fun φ => ?_
  split
  · next h => rw [mul_one]; exact_mod_cast h.le
  · rw [mul_zero]; exact Nat.cast_nonneg _

-- An explicit bound on the probability of many lineages.
private theorem IsRapid.exceed_univ_le (h : IsRapid P p a T ε M) (hr : 1 / 2 ≤ a * rate P p T)
    (hn : 1 ≤ n) {m M₀ : ℕ} (hm : 2 ≤ m) (hmM : m ≤ M₀)
    (herr : 100 * (M₀ : ℝ) ^ 8 * lineageError P p a T ε M ≤ 1) (hε : 8 * M₀ * ε ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (htime : 6 * (T / a * (m * (Real.log n + 1) + M₀)) + 32 * (Real.log n / m) + 16 / m ≤ η / 2) :
    exceed P K (a * η) univ ≤
      2 * ((m : ℝ) / M₀) + 12 * (T / a * (m * (Real.log n + 1) + M₀)) / η + 64 / (K * η) := by
  have hP := h.stat.nonneg
  have ha := h.scale_pos
  have hT := h.time_nonneg
  have he := h.lineageError_nonneg
  have hε0 := h.eps_nonneg
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmM' : (m : ℝ) ≤ M₀ := by exact_mod_cast hmM
  have hM₀ : (0 : ℝ) < M₀ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set k := ⌈2 * m * Real.log n⌉₊
  have hk1 : 2 * m * Real.log n ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 2 * m * Real.log n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 := h.meanCard_univ_le hr hm
    (by refine le_trans ?_ herr; gcongr) (by refine le_trans ?_ hε; gcongr) k
  set t₁ := k * lossTime a T m
  have ht₁ : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg _) (h.lossTime_nonneg m)
  have h2 : (1 - 1 / (2 * (m : ℝ))) ^ k * n ≤ 1 := by
    have e1 : 1 - 1 / (2 * (m : ℝ)) ≤ Real.exp (-(1 / (2 * (m : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / (2 * (m : ℝ)))); linarith
    have e0 : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have e2 : (1 - 1 / (2 * (m : ℝ))) ^ k ≤ Real.exp (-Real.log n) := by
      refine (pow_le_pow_left₀ e0 e1 k).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : Real.log n ≤ k * (1 / (2 * m)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    rw [Real.exp_neg, Real.exp_log (by linarith)] at e2
    calc _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_right e2 (by linarith)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  have h3 : exceed P M₀ t₁ univ ≤ 2 * ((m : ℝ) / M₀) := by
    have e1 := exceed_mul_le_meanCard hP M₀ ht₁ (univ : Finset (Fin n))
    rw [← mul_div_assoc, le_div_iff₀ hM₀]
    linarith
  -- the first phase ends before half of the time
  have h4 : t₁ ≤ a * (η / 2) := by
    have e1 : lossTime a T m = a * (3 * (T / a) + 16 / m ^ 2) := by
      unfold lossTime; field_simp; ring
    have e2 : t₁ ≤ (2 * m * Real.log n + 1) * (a * (3 * (T / a) + 16 / m ^ 2)) := by
      simp only [t₁, e1]
      exact mul_le_mul_of_nonneg_right hk2 (by positivity)
    refine e2.trans ?_
    have e3 : (2 * m * Real.log n + 1) * (a * (3 * (T / a) + 16 / m ^ 2)) =
        a * (3 * (T / a * (2 * m * Real.log n + 1)) + 32 * (Real.log n / m) + 16 / m ^ 2) := by
      field_simp; ring
    rw [e3]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ htime) ha.le
    have hTa : 0 ≤ T / a := by positivity
    have e4 : 16 / (m : ℝ) ^ 2 ≤ 16 / m := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith
    have e5 : T / a * (2 * m * Real.log n + 1) ≤ 2 * (T / a * (m * (Real.log n + 1) + M₀)) := by
      have : 2 * m * Real.log n + 1 ≤ 2 * (m * (Real.log n + 1) + M₀) := by nlinarith
      calc _ ≤ T / a * (2 * (m * (Real.log n + 1) + M₀)) := mul_le_mul_of_nonneg_left this hTa
        _ = _ := by ring
    linarith
  set R := a * (η / 2)
  have hR : 0 < R := by positivity
  have h5 : exceed P K (t₁ + R) univ ≤ exceed P M₀ t₁ univ + (6 * T * M₀ + 32 * a / K) / R := by
    rw [exceed_add]
    have e1 : exceed P M₀ t₁ univ + (6 * T * M₀ + 32 * a / K) / R =
        avg P t₁ fun φ => (if M₀ < ((univ : Finset (Fin n)).image φ).card then 1 else 0) +
          (6 * T * M₀ + 32 * a / K) / R := by
      rw [avg_add, avg_const hP, exceed]
    rw [e1]
    refine avg_mono hP ht₁ fun φ => ?_
    have e2 : 0 ≤ (6 * T * M₀ + 32 * a / K) / R := by positivity
    split
    · linarith [exceed_le_one hP K hR.le ((univ : Finset (Fin n)).image φ)]
    · next hlt =>
      rw [zero_add, le_div_iff₀ hR]
      exact h.exceed_mul_le hr herr hε hK hR.le (not_lt.1 hlt)
  have h6 : exceed P K (a * η) univ ≤ exceed P K (t₁ + R) univ := by
    refine exceed_antitone hP K (by positivity) ?_ _
    simp only [R] at h4 ⊢; linarith
  have h7 : (6 * T * M₀ + 32 * a / K) / R = 12 * (T / a * M₀) / η + 64 / (K * η) := by
    simp only [R]; field_simp; ring
  have h8 : 12 * (T / a * M₀) / η ≤ 12 * (T / a * (m * (Real.log n + 1) + M₀)) / η := by
    have : 0 ≤ (m : ℝ) * (Real.log n + 1) := by positivity
    gcongr
    linarith
  linarith

end Single

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
  {P : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) ℝ} {p : (i : ι) → Fin (n i) → ℝ}
  {a T ε M : ι → ℝ} {m₀ M₀ : ι → ℕ}

-- After a small multiple of the meeting time the number of lineages is bounded in probability.
private theorem IsMeanField.tight (h : IsMeanField l n P p a T ε M m₀ M₀) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) : ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ i in l, exceed (P i) K (a i * η) univ ≤ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (128 / (δ * η))
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  refine ⟨K, by exact_mod_cast hKpos, ?_⟩
  have hK2 : 64 / (K * η) ≤ δ / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hK
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : Tendsto (fun i => 6 * (T i / a i * (m₀ i * (Real.log (n i) + 1) + M₀ i)) +
      32 * (Real.log (n i) / m₀ i) + 16 / (m₀ i : ℝ)) l (𝓝 0) := by
    simpa using ((h.time.const_mul 6).add (h.log_group.const_mul 32)).add
      (h.group.const_div_atTop 16)
  have t2 : Tendsto (fun i => 2 * ((m₀ i : ℝ) / M₀ i) +
      12 * (T i / a i * (m₀ i * (Real.log (n i) + 1) + M₀ i)) / η) l (𝓝 0) := by
    simpa using (h.group_many.const_mul 2).add ((h.time.const_mul 12).div_const η)
  have t3 := h.error.const_mul 100
  have t4 := h.eps.const_mul 8
  rw [mul_zero] at t3 t4
  filter_upwards [h.rapid, h.size_pos, h.group_le, h.group.eventually_ge_atTop 2,
    h.rate_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    t1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2)),
    t2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)),
    t3.eventually (gt_mem_nhds one_pos), t4.eventually (gt_mem_nhds one_pos)]
    with i h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine (h1.exceed_univ_le h5.le h2 (by exact_mod_cast h4) h3 (by linarith) (by linarith)
    (by exact_mod_cast hKpos) hη h6.le).trans ?_
  linarith

private theorem IsMeanField.tendsto_many (h : IsMeanField l n P p a T ε M m₀ M₀) :
    Tendsto (fun i => (M₀ i : ℝ)) l atTop :=
  tendsto_atTop_mono' l (h.group_le.mono fun _ hi => (Nat.cast_le (α := ℝ)).2 hi) h.group

private theorem IsMeanField.tendsto_error (h : IsMeanField l n P p a T ε M m₀ M₀) :
    Tendsto (fun i => lineageError (P i) (p i) (a i) (T i) (ε i) (M i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.error ?_ ?_
  · filter_upwards [h.rapid] with i hi using hi.lineageError_nonneg
  · filter_upwards [h.rapid, h.tendsto_many.eventually_ge_atTop 1] with i hi h1
    exact le_mul_of_one_le_left hi.lineageError_nonneg (one_le_pow₀ h1)

private theorem IsMeanField.tendsto_eps (h : IsMeanField l n P p a T ε M m₀ M₀) :
    Tendsto ε l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.eps ?_ ?_
  · filter_upwards [h.rapid] with i hi using hi.eps_nonneg
  · filter_upwards [h.rapid, h.tendsto_many.eventually_ge_atTop 1] with i hi h1
    exact le_mul_of_one_le_left hi.eps_nonneg h1

private theorem IsMeanField.tendsto_time (h : IsMeanField l n P p a T ε M m₀ M₀) :
    Tendsto (fun i => T i / a i) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.time ?_ ?_
  · filter_upwards [h.rapid] with i hi
    have := hi.time_nonneg; have := hi.scale_pos; positivity
  · filter_upwards [h.rapid, h.tendsto_many.eventually_ge_atTop 1, h.size_pos] with i hi h1 h2
    have := hi.time_nonneg; have := hi.scale_pos
    have hlog : 0 ≤ Real.log (n i) := Real.log_nonneg (by exact_mod_cast h2)
    refine le_mul_of_one_le_right (by positivity) ?_
    have : 0 ≤ (m₀ i : ℝ) * (Real.log (n i) + 1) := by positivity
    linarith

-- Finitely many stationary walkers follow the death chain.
private theorem IsMeanField.eventually_abs_lin_sub_death_le (h : IsMeanField l n P p a T ε M m₀ M₀)
    {ψ : ℕ → ℝ} {B : ℝ} (hψ0 : ∀ k, 0 ≤ ψ k) (hψB : ∀ k, ψ k ≤ B) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ s, 0 ≤ s → |lin (P i) (p i) ψ m (a i * s) - death ψ m s| ≤ δ :=
  DirectedConfiguration.eventually_abs_lin_sub_death_le h.rapid hψ0 hψB h.rate_tendsto
    h.tendsto_error h.mass h.tendsto_time m δ hδ

-- The upper bound by the death chain from `m` lineages.
private theorem IsMeanField.eventually_few_le (h : IsMeanField l n P p a T ε M m₀ M₀) (j m : ℕ)
    {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∀ s, 0 ≤ s →
      few (P i) j (a i * s) univ ≤ death (atMost j) m s + δ := by
  filter_upwards [h.rapid, h.eventually_abs_lin_sub_death_le (atMost_nonneg j) (atMost_le_one j) m
    hδ] with i h1 h2 s hs
  have h3 := h1.few_univ_le_lin j m (mul_nonneg h1.scale_pos.le hs)
  have h4 := (abs_le.1 (h2 s hs)).2
  linarith

-- The lower bound by the holding times, after a short delay.
private theorem IsMeanField.eventually_le_few (h : IsMeanField l n P p a T ε M m₀ M₀) {j : ℕ}
    (hj : 1 ≤ j) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∀ᶠ i in l, ∀ s, 0 ≤ s →
      limitCdf j s - δ ≤ few (P i) j (a i * (s + η)) univ := by
  obtain ⟨K, hK, htight⟩ := h.tight (half_pos hη) (by positivity : 0 < δ / 3)
  have hfin : ∀ᶠ i in l, ∀ m ∈ Finset.range (K + 1), ∀ s, 0 ≤ s →
      |lin (P i) (p i) (atMost j) m (a i * s) - death (atMost j) m s| ≤ δ / 3 :=
    (Finset.eventually_all _).2 fun m _ =>
      h.eventually_abs_lin_sub_death_le (atMost_nonneg j) (atMost_le_one j) m (by positivity)
  have t1 : Tendsto (fun i => (K : ℝ) ^ 2 * (2 * (M i * (1 + T i)) + 2 * ε i) + K * ε i) l
      (𝓝 0) := by
    simpa using (((h.mass.const_mul 2).add (h.tendsto_eps.const_mul 2)).const_mul
      ((K : ℝ) ^ 2)).add (h.tendsto_eps.const_mul (K : ℝ))
  have t2 := h.tendsto_time.const_mul 2
  rw [mul_zero] at t2
  filter_upwards [h.rapid, h.size_pos, htight, hfin,
    t1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3)),
    t2.eventually (gt_mem_nhds (half_pos hη))] with i h1 h2 h3 h4 h5 h6 s hs
  have hP := h1.stat.nonneg
  have ha := h1.scale_pos
  have hT := h1.time_nonneg
  have hM := h1.mass_nonneg
  have hε := h1.eps_nonneg
  have : Nonempty (Fin (n i)) := ⟨⟨0, h2⟩⟩
  have has : 0 ≤ a i * s := mul_nonneg ha.le hs
  set G := limitCdf j s
  have hG1 : G ≤ 1 := measureReal_le_one
  have hG0 : 0 ≤ G := measureReal_nonneg
  -- from at most `K` occupied positions
  have key (A : Finset (Fin (n i))) (hA : A.card ≤ K) (hA0 : A.Nonempty) :
      G - 2 * δ / 3 ≤ few (P i) j (T i + (T i + a i * s)) A := by
    refine le_trans ?_ (h1.avg_lin_sub_le_few j has A)
    have e1 : G - δ / 3 ≤ avg (P i) (T i) fun φ => lin (P i) (p i) (atMost j)
        (A.image φ).card (a i * s) := by
      rw [← avg_const hP (T i) (G - δ / 3)]
      refine avg_mono hP hT fun φ => ?_
      have e2 := (abs_le.1 (h4 (A.image φ).card
        (mem_range.2 (Nat.lt_succ_of_le (card_image_le.trans hA))) s hs)).1
      have e3 := limitCdf_le_death hj (card_pos.2 (hA0.image φ) : 1 ≤ (A.image φ).card) hs
      linarith
    have hA' : (A.card : ℝ) ≤ K := by exact_mod_cast hA
    have e4 : (A.card : ℝ) ^ 2 * (M i * (1 + 2 * T i) + 2 * ε i) + A.card * ε i ≤
        (K : ℝ) ^ 2 * (2 * (M i * (1 + T i)) + 2 * ε i) + K * ε i := by
      have e5 : M i * (1 + 2 * T i) ≤ 2 * (M i * (1 + T i)) := by nlinarith [mul_nonneg hM hT]
      gcongr
    linarith
  have e1 : G - δ ≤ few (P i) j (a i * (η / 2) + (T i + (T i + a i * s))) univ := by
    rw [few_add]
    have e2 : G - δ ≤ avg (P i) (a i * (η / 2)) fun φ => (G - 2 * δ / 3) -
        if K < ((univ : Finset (Fin (n i))).image φ).card then 1 else 0 := by
      rw [avg_sub, avg_const hP]
      change G - δ ≤ G - 2 * δ / 3 - exceed (P i) K (a i * (η / 2)) univ
      linarith
    refine e2.trans (avg_mono hP (by positivity) fun φ => ?_)
    have e0 := few_nonneg hP j (add_nonneg hT (add_nonneg hT has))
      ((univ : Finset (Fin (n i))).image φ)
    split
    · linarith
    · next hlt =>
      rw [sub_zero]
      exact key _ (not_lt.1 hlt) (univ_nonempty.image φ)
  refine e1.trans (few_mono hP j (by positivity) ?_ _)
  have e2 : 2 * T i ≤ a i * (η / 2) := by
    have : 2 * (T i / a i) * a i ≤ η / 2 * a i := mul_le_mul_of_nonneg_right h6.le ha.le
    calc 2 * T i = 2 * (T i / a i) * a i := by field_simp
      _ ≤ _ := by linarith
  linarith

end MeanField

/-!
## Convergence in probability over matchings and distribution functions

`typicalFilter d` is the filter of properties of the sampled matching that hold with
probability tending to one, and `wasserstein_one_le_lintegral_cdf` bounds the Wasserstein-1
distance of two real laws by the integral of the difference of their distribution functions.
-/

section Convergence

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

/-- The filter on pairs of an index `k` and a stub matching of the prescribed degrees `d k` on
`k + 1` vertices: a set of pairs belongs to it if the probability that the uniform matching at
index `k` lies in the set tends to one as `k → ∞`. -/
def typicalFilter (d : (k : ℕ) → Degrees (k + 1)) : Filter (Σ k, (d k).Matching) where
  sets := {S | Typical d fun k w => (⟨k, w⟩ : Σ k, (d k).Matching) ∈ S}
  univ_sets := by simp [Typical]
  sets_of_superset {S T} hS hST := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
      (fun _ => zero_le) fun k => measure_mono fun w hw hT => hw (hST hT)
  inter_sets {S T} hS hT := by
    have h := Tendsto.add hS hT
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun k => (measure_mono ?_).trans (measure_union_le _ _)
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hw ⟨hc.1, hc.2⟩

/-- A property of the matchings holds with probability tending to one under the uniform stub
matchings with degrees `d k` (`Typical`) if and only if it holds eventually along
`typicalFilter d`. -/
theorem typical_iff_eventually {d : (k : ℕ) → Degrees (k + 1)}
    {P : (k : ℕ) → (d k).Matching → Prop} :
    Typical d P ↔ ∀ᶠ z in typicalFilter d, P z.1 z.2 := Iff.rfl

/-- Along `typicalFilter d` the index `k` of the pair tends to infinity. -/
theorem tendsto_fst_typicalFilter (d : (k : ℕ) → Degrees (k + 1)) :
    Tendsto (fun z : Σ k, (d k).Matching => z.1) (typicalFilter d) atTop := by
  refine tendsto_atTop.2 fun N => ?_
  change Tendsto _ _ _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  simp [hk]

private theorem edist_eq_lintegral_Ico (a b : ℝ) :
    edist a b = ∫⁻ t, (Set.Ico a b).indicator 1 t + (Set.Ico b a).indicator 1 t := by
  have hm : Measurable ((Set.Ico a b).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ico
  rw [lintegral_add_left hm]
  rw [lintegral_indicator_one measurableSet_Ico, lintegral_indicator_one measurableSet_Ico,
    Real.volume_Ico, Real.volume_Ico, edist_dist, Real.dist_eq]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : a - b ≤ 0), add_zero, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : b - a ≤ 0), zero_add,
      abs_of_nonneg (by linarith)]

-- The quantile coupling bounds `W₁` by the area between the distribution functions.
private theorem wasserstein_one_le_lintegral_cdf (μ ν : ProbabilityMeasure ℝ) :
    wasserstein 1 μ ν ≤
      ∫⁻ t, ENNReal.ofReal |cdf (μ : Measure ℝ) t - cdf (ν : Measure ℝ) t| := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let p := cdfQuantile (μ : Measure ℝ)
  let q := cdfQuantile (ν : Measure ℝ)
  have hp : Measurable p := measurable_cdfQuantile _
  have hq : Measurable q := measurable_cdfQuantile _
  let c : ProbabilityMeasure (ℝ × ℝ) := ⟨U.map fun u => (p u, q u),
    (Measure.isProbabilityMeasure_map_iff (hp.prodMk hq).aemeasurable).2 hU⟩
  have hc : MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.IsCoupling μ ν c := by
    refine ⟨?_, ?_⟩
    · change (μ : Measure ℝ) = (U.map fun u => (p u, q u)).map Prod.fst
      rw [Measure.map_map measurable_fst (hp.prodMk hq)]
      exact (map_cdfQuantile_restrict_Icc (μ : Measure ℝ)).symm
    · change (ν : Measure ℝ) = (U.map fun u => (p u, q u)).map Prod.snd
      rw [Measure.map_map measurable_snd (hp.prodMk hq)]
      exact (map_cdfQuantile_restrict_Icc (ν : Measure ℝ)).symm
  refine (wasserstein_le_of_isCoupling zero_le_one hc).trans ?_
  simp only [ENNReal.rpow_one, div_one]
  change ∫⁻ z, edist z.1 z.2 ∂(U.map fun u => (p u, q u)) ≤ _
  rw [lintegral_map measurable_edist (hp.prodMk hq)]
  simp only [edist_eq_lintegral_Ico]
  have hm : Measurable (Function.uncurry fun u t =>
      (Set.Ico (p u) (q u)).indicator (1 : ℝ → ℝ≥0∞) t + (Set.Ico (q u) (p u)).indicator 1 t) := by
    have key (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
        Measurable (Function.uncurry fun u t =>
          (Set.Ico (f u) (g u)).indicator (1 : ℝ → ℝ≥0∞) t) := by
      have hs : MeasurableSet {z : ℝ × ℝ | f z.1 ≤ z.2 ∧ z.2 < g z.1} :=
        (measurableSet_le (hf.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hg.comp measurable_fst))
      convert (measurable_const (a := (1 : ℝ≥0∞))).indicator hs using 1
      ext z
      simp [Function.uncurry, Set.indicator]
    exact (key p q hp hq).add (key q p hq hp)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_mono fun t => ?_
  have hIoo : U = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  have hle : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (Set.Ico (p u) (q u)).indicator (1 : ℝ → ℝ≥0∞) t + (Set.Ico (q u) (p u)).indicator 1 t ≤
      (Set.uIoc (cdf (μ : Measure ℝ) t) (cdf (ν : Measure ℝ) t)).indicator 1 u := by
    intro u hu
    have h1 : p u ≤ t ↔ u ≤ cdf (μ : Measure ℝ) t := cdfQuantile_le_iff _ hu
    have h2 : q u ≤ t ↔ u ≤ cdf (ν : Measure ℝ) t := cdfQuantile_le_iff _ hu
    by_cases a : p u ≤ t <;> by_cases b : q u ≤ t
    · simp [Set.indicator, not_lt.2 a, not_lt.2 b]
    · have : u ∈ Set.uIoc (cdf (μ : Measure ℝ) t) (cdf (ν : Measure ℝ) t) :=
        Set.mem_uIoc.2 (Or.inr ⟨not_le.1 (h2.not.1 b), h1.1 a⟩)
      simp [Set.indicator, a, b, this, not_le.1 b]
    · have : u ∈ Set.uIoc (cdf (μ : Measure ℝ) t) (cdf (ν : Measure ℝ) t) :=
        Set.mem_uIoc.2 (Or.inl ⟨not_le.1 (h1.not.1 a), h2.1 b⟩)
      simp [Set.indicator, a, b, this, not_le.1 a]
    · simp [Set.indicator, a, b]
  rw [hIoo]
  refine (setLIntegral_mono' measurableSet_Ioo hle).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator_one measurableSet_uIoc, Real.volume_uIoc, abs_sub_comm]

end Convergence

/-!
## Integrated convergence of the number of lineages

The convergence of the distribution functions of the lineage counts holds in `L¹` of the time
axis, with exponential tails which are uniform along a mean-field family.
-/

section IntegratedLimit

open ProbabilityTheory Matrix Finset Filter MeasureTheory
open scoped Topology ENNReal

private theorem tendsto_limitCdf (j : ℕ) : Tendsto (limitCdf j) atTop (𝓝 1) := by
  have h1 : IsProbabilityMeasure ((holdingTimesLaw : Measure (ℕ → ℝ)).map (holdingTail j)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_holdingTail_right j).aemeasurable).2
      inferInstance
  have h2 := tendsto_cdf_atTop ((holdingTimesLaw : Measure (ℕ → ℝ)).map (holdingTail j))
  refine h2.congr fun s => ?_
  rw [cdf_eq_real, map_measureReal_apply (measurable_holdingTail_right j) measurableSet_Iic]
  rfl

private theorem few_univ_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (t : ℝ) :
    uncoalesced P t = 1 - few P 1 t univ := by
  have h := avg_sub (P := P) t (fun _ => 1) fun φ => atMost 1 ((univ : Finset (Fin n)).image φ).card
  rw [avg_const hP] at h
  rw [few, ← h, uncoalesced]
  congr 1; funext φ
  unfold atMost blocks
  split <;> norm_num

private theorem few_univ_mono_level {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) : 1 - uncoalesced P t ≤ few P j t univ := by
  rw [few_univ_one hP, sub_sub_cancel]
  refine avg_mono hP ht fun φ => ?_
  unfold atMost
  by_cases h : ((univ : Finset (Fin n)).image φ).card ≤ 1
  · simp [h, h.trans hj]
  · simp only [h, ite_false]; split <;> norm_num

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
  {P : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) ℝ} {p : (i : ι) → Fin (n i) → ℝ}
  {a T ε M : ι → ℝ} {m₀ M₀ : ι → ℕ}

-- Coalescence has uniform exponential tails on the meeting time scale.
private theorem IsMeanField.exists_tail (h : IsMeanField l n P p a T ε M m₀ M₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ s, 0 ≤ s →
      uncoalesced (P i) (a i * s) ≤ 2 * Real.exp (-(c * s)) := by
  obtain ⟨s₀, hs₀, hs₀'⟩ := ((tendsto_limitCdf 1).eventually
    (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).and (eventually_ge_atTop 0) |>.exists
  set s₁ := s₀ + 1
  have hs₁ : 0 < s₁ := by linarith
  refine ⟨Real.log 2 / s₁, div_pos (Real.log_pos (by norm_num)) hs₁, ?_⟩
  filter_upwards [h.rapid, h.eventually_le_few le_rfl one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)] with i h1 h2 s hs
  have hP := h1.stat.nonneg
  have ha := h1.scale_pos
  have e1 : uncoalesced (P i) (a i * s₁) ≤ 1 / 2 := by
    rw [few_univ_one hP]; linarith [h2 s₀ hs₀']
  have e0 := uncoalesced_nonneg hP (mul_nonneg ha.le hs₁.le)
  set k := ⌊s / s₁⌋₊
  have e2 : uncoalesced (P i) (a i * s) ≤ (1 / 2) ^ k := by
    have e3 := uncoalesced_nat_mul_le hP (mul_nonneg ha.le hs₁.le) k
    refine le_trans (uncoalesced_antitone hP (by positivity) ?_)
      (e3.trans (pow_le_pow_left₀ e0 e1 k))
    have : (k : ℝ) * s₁ ≤ s := by
      rw [← le_div_iff₀ hs₁]; exact Nat.floor_le (by positivity)
    calc (k : ℝ) * (a i * s₁) = a i * (k * s₁) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this ha.le
  refine e2.trans ?_
  have e4 : s / s₁ ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have e5 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [← mul_neg, ← Real.log_inv, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  have e6 : 2 * Real.exp (-(Real.log 2 / s₁ * s)) =
      Real.exp (Real.log 2 - Real.log 2 / s₁ * s) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
  rw [e5, e6]
  refine Real.exp_le_exp.2 ?_
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : Real.log 2 / s₁ * s = Real.log 2 * (s / s₁) := by ring
  rw [this]
  nlinarith

private theorem limitCdf_tail [l.NeBot] (h : IsMeanField l n P p a T ε M m₀ M₀) {c : ℝ}
    (hc : ∀ᶠ i in l, ∀ s, 0 ≤ s → uncoalesced (P i) (a i * s) ≤ 2 * Real.exp (-(c * s)))
    {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    1 - limitCdf j s ≤ 2 * Real.exp (-(c * s)) := by
  have h1 (m : ℕ) : 1 - 2 * Real.exp (-(c * s)) ≤ death (atMost j) m s := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨i, h1, h2, h3⟩ := (h.rapid.and (hc.and (h.eventually_few_le j m hδ))).exists
    have e1 := few_univ_mono_level h1.stat.nonneg hj (mul_nonneg h1.scale_pos.le hs)
    linarith [h2 s hs, h3 s hs]
  have h2 := ge_of_tendsto' (tendsto_death hj hs) h1
  linarith

private theorem limitCdf_nonneg (j : ℕ) (s : ℝ) : 0 ≤ limitCdf j s := measureReal_nonneg

private theorem limitCdf_le_one (j : ℕ) (s : ℝ) : limitCdf j s ≤ 1 := measureReal_le_one

private theorem intervalIntegrable_limitCdf (j : ℕ) (x y : ℝ) :
    IntervalIntegrable (limitCdf j) volume x y := (limitCdf_mono j).intervalIntegrable

-- A distribution function changes little in the mean under a small shift.
private theorem integral_limitCdf_shift_le (j : ℕ) {η R : ℝ} (hη : 0 ≤ η) :
    ∫ s in (0 : ℝ)..R, (limitCdf j s - limitCdf j (s - η)) ≤ η := by
  have hi := intervalIntegrable_limitCdf j
  have h1 : ∫ s in (0 : ℝ)..R, limitCdf j (s - η) = ∫ s in (0 - η)..(R - η), limitCdf j s :=
    intervalIntegral.integral_comp_sub_right (limitCdf j) η
  have hi2 : IntervalIntegrable (fun s => limitCdf j (s - η)) volume 0 R :=
    ((limitCdf_mono j).comp (fun a b hab => by linarith :
      Monotone fun s : ℝ => s - η)).intervalIntegrable
  rw [intervalIntegral.integral_sub (hi _ _) hi2, h1]
  have h2 : (∫ s in (0 - η)..(R - η), limitCdf j s) =
      (∫ s in (0 - η)..0, limitCdf j s) + ∫ s in (0 : ℝ)..(R - η), limitCdf j s :=
    (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have h3 : (∫ s in (0 : ℝ)..R, limitCdf j s) =
      (∫ s in (0 : ℝ)..(R - η), limitCdf j s) + ∫ s in (R - η)..R, limitCdf j s :=
    (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have h4 : 0 ≤ ∫ s in (0 - η)..0, limitCdf j s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => limitCdf_nonneg j s
  have h5 : ∫ s in (R - η)..R, limitCdf j s ≤ η := by
    calc _ ≤ ∫ _s in (R - η)..R, (1 : ℝ) := intervalIntegral.integral_mono_on (by linarith)
          (hi _ _) intervalIntegrable_const fun s _ => limitCdf_le_one j s
      _ = η := by simp
  linarith

private theorem tendsto_integral_death_sub {j : ℕ} (hj : 1 ≤ j) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun m => ∫ s in (0 : ℝ)..R, (death (atMost j) (m + 1) s - limitCdf j s)) atTop
      (𝓝 0) := by
  have h1 : ∫ s in (0 : ℝ)..R, (0 : ℝ) = 0 := by simp
  suffices h : Tendsto (fun m => ∫ s in (0 : ℝ)..R, (death (atMost j) (m + 1) s - limitCdf j s))
      atTop (𝓝 (∫ s in (0 : ℝ)..R, (0 : ℝ))) by rwa [h1] at h
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (ι := ℕ) (l := atTop)
    (μ := volume) (F := fun m s => death (atMost j) (m + 1) s - limitCdf j s)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
    intervalIntegrable_const ?_
  · exact ((continuous_death (atMost j) (m + 1)).measurable.sub
      (limitCdf_mono j).measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hR] at hs
    rw [Real.norm_eq_abs, abs_le, ← tailCdf_eq_death hj m hs.1.le]
    have e1 : tailCdf j m s ≤ 1 := measureReal_le_one
    have e2 := limitCdf_le_tailCdf j m s
    constructor <;> linarith [limitCdf_nonneg j s]
  · refine Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hR] at hs
    have := (tendsto_death hj hs.1.le).comp (tendsto_add_atTop_nat 1)
    simpa using this.sub_const (limitCdf j s)

-- Convergence of the distribution functions of the lineage counts in `L¹` on bounded times.
private theorem IsMeanField.eventually_integral_le (h : IsMeanField l n P p a T ε M m₀ M₀) {j : ℕ}
    (hj : 1 ≤ j) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) : ∀ᶠ i in l,
      ∫ s in (0 : ℝ)..R, |few (P i) j (a i * s) univ - limitCdf j s| ≤ δ := by
  obtain ⟨m, hm⟩ := ((tendsto_integral_death_sub hj hR).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))).exists
  set δ' := δ / (6 * (R + 1))
  have hδ' : 0 < δ' := by positivity
  have hδR : 2 * δ' * R ≤ δ / 3 := by
    have : 2 * δ' * R = δ / 3 * (R / (R + 1)) := by simp only [δ']; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  filter_upwards [h.rapid, h.eventually_few_le j (m + 1) hδ',
    h.eventually_le_few hj (by positivity : 0 < δ / 3) hδ'] with i h1 h2 h3
  have hP := h1.stat.nonneg
  have ha := h1.scale_pos
  have hcont : Continuous fun s => few (P i) j (a i * s) univ :=
    (continuous_avg _).comp (continuous_const.mul continuous_id)
  have hi := intervalIntegrable_limitCdf j
  have hi2 : IntervalIntegrable (fun s => limitCdf j (s - δ / 3)) volume 0 R :=
    ((limitCdf_mono j).comp (fun a b hab => by linarith :
      Monotone fun s : ℝ => s - δ / 3)).intervalIntegrable
  have hd : IntervalIntegrable (death (atMost j) (m + 1)) volume 0 R :=
    (continuous_death _ _).intervalIntegrable _ _
  calc _ ≤ ∫ s in (0 : ℝ)..R, ((death (atMost j) (m + 1) s - limitCdf j s) +
        (limitCdf j s - limitCdf j (s - δ / 3)) + 2 * δ') := by
        refine intervalIntegral.integral_mono_on hR
          ((hcont.intervalIntegrable _ _).sub (hi _ _)).abs
          (((hd.sub (hi _ _)).add ((hi _ _).sub hi2)).add intervalIntegrable_const)
          fun s hs => ?_
        have e1 := h2 s hs.1
        have e2 : limitCdf j (s - δ / 3) - δ' ≤ few (P i) j (a i * s) univ := by
          rcases le_or_gt (δ / 3) s with hle | hlt
          · have := h3 (s - δ / 3) (by linarith)
            rwa [sub_add_cancel] at this
          · rw [limitCdf_of_neg j (by linarith)]
            linarith [few_nonneg hP j (mul_nonneg ha.le hs.1) univ]
        have e3 := limitCdf_le_death hj (by omega : 1 ≤ m + 1) hs.1
        have e4 := limitCdf_mono j (by linarith : s - δ / 3 ≤ s)
        rw [abs_le]; constructor <;> linarith
    _ = (∫ s in (0 : ℝ)..R, (death (atMost j) (m + 1) s - limitCdf j s)) +
          (∫ s in (0 : ℝ)..R, (limitCdf j s - limitCdf j (s - δ / 3))) + 2 * δ' * R := by
        rw [intervalIntegral.integral_add ((hd.sub (hi _ _)).add ((hi _ _).sub hi2))
          intervalIntegrable_const, intervalIntegral.integral_add (hd.sub (hi _ _))
          ((hi _ _).sub hi2)]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
    _ ≤ _ := by
        have := integral_limitCdf_shift_le j (R := R) (by positivity : 0 ≤ δ / 3)
        linarith

-- The `L¹` distance over all times of the distribution functions of the lineage counts.
private noncomputable def cdfDist {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal |few P j (a * s) univ - limitCdf j s|

private theorem lintegral_exp_tail {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫⁻ s in Set.Ioi R, ENNReal.ofReal (2 * Real.exp (-(c * s))) =
      ENNReal.ofReal (2 / c * Real.exp (-(c * R))) := by
  have h1 : IntegrableOn (fun s => 2 * Real.exp (-(c * s))) (Set.Ioi R) := by
    have := (integrableOn_exp_mul_Ioi (a := -c) (by linarith) R).const_mul 2
    simp only [neg_mul] at this
    exact this
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun s => by positivity)]
  congr 1
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -c) (by linarith) R
  simp only [neg_mul] at this
  rw [this]; field_simp

private theorem IsMeanField.eventually_cdfDist_tail_le [l.NeBot]
    (h : IsMeanField l n P p a T ε M m₀ M₀) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ᶠ i in l, ∀ s, 0 ≤ s → uncoalesced (P i) (a i * s) ≤ 2 * Real.exp (-(c * s))) :
    ∀ᶠ i in l, ∀ j, 1 ≤ j → ∀ R, 0 ≤ R →
      ∫⁻ s in Set.Ioi R, ENNReal.ofReal |few (P i) j (a i * s) univ - limitCdf j s| ≤
        ENNReal.ofReal (2 / c * Real.exp (-(c * R))) := by
  filter_upwards [h.rapid, hc] with i h1 h2 j hj R hR
  rw [← lintegral_exp_tail hc0 R]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal ?_
  have hs0 : 0 ≤ s := hR.trans (le_of_lt hs)
  have has := mul_nonneg h1.scale_pos.le hs0
  have e1 := few_univ_mono_level h1.stat.nonneg hj has
  have e2 := h2 s hs0
  have e3 := limitCdf_tail h hc hj hs0
  have e4 := few_le_one h1.stat.nonneg j has univ
  have e5 := limitCdf_le_one j s
  rw [abs_le]; constructor <;> linarith

-- Convergence of the distribution functions of the lineage counts in `L¹`.
private theorem IsMeanField.eventually_cdfDist_le [l.NeBot] (h : IsMeanField l n P p a T ε M m₀ M₀)
    {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, cdfDist (P i) (a i) j ≤ ENNReal.ofReal δ := by
  obtain ⟨c, hc0, hc⟩ := h.exists_tail
  have h1 : Tendsto (fun R : ℝ => 2 / c * Real.exp (-(c * R))) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-(c * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
    simpa using this.const_mul (2 / c)
  obtain ⟨R, hR1, hR⟩ := ((h1.eventually (gt_mem_nhds (half_pos hδ))).and
    (eventually_ge_atTop 0)).exists
  filter_upwards [h.eventually_cdfDist_tail_le hc0 hc,
    h.eventually_integral_le hj hR (half_pos hδ)] with i h2 h3
  have hcont : Continuous fun s => few (P i) j (a i * s) univ :=
    (continuous_avg _).comp (continuous_const.mul continuous_id)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hR).symm
  have e1 : ∫⁻ s in Set.Ioc 0 R, ENNReal.ofReal |few (P i) j (a i * s) univ - limitCdf j s| ≤
      ENNReal.ofReal (δ / 2) := by
    have hi : IntervalIntegrable (fun s => |few (P i) j (a i * s) univ - limitCdf j s|) volume
        0 R := ((hcont.intervalIntegrable _ _).sub (intervalIntegrable_limitCdf j _ _)).abs
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hi)
      (Eventually.of_forall fun s => abs_nonneg _), ← intervalIntegral.integral_of_le hR]
    exact ENNReal.ofReal_le_ofReal h3
  calc cdfDist (P i) (a i) j ≤
        (∫⁻ s in Set.Ioc 0 R, ENNReal.ofReal |few (P i) j (a i * s) univ - limitCdf j s|) +
          ∫⁻ s in Set.Ioi R, ENNReal.ofReal |few (P i) j (a i * s) univ - limitCdf j s| := by
        rw [cdfDist, hsplit]; exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add e1 ((h2 j hj R hR).trans (ENNReal.ofReal_le_ofReal hR1.le))
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end IntegratedLimit

/-!
## Convergence of the meeting, coalescence and consensus laws of a mean-field family

The Wasserstein-1 distances of the absorption laws from their limits tend to zero along every
mean-field family of walks.
-/

section LawLimit

open ProbabilityTheory Matrix Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)

/-! ### Distribution functions of the limits -/

private theorem cdf_coalescenceLimit (s : ℝ) :
    cdf (coalescenceLimit : Measure ℝ) s = limitCdf 1 s := by
  have h1 : (coalescenceLimit : Measure ℝ) =
      (holdingTimesLaw : Measure (ℕ → ℝ)).map (holdingTail 1) := rfl
  rw [cdf_eq_real, h1, map_measureReal_apply (measurable_holdingTail_right 1) measurableSet_Iic]
  rfl

private theorem cutoffLaw_real_zero (u : Set.Ioo (0 : ℝ) 1) : (cutoffLaw u : Measure ℕ).real
    {0} = 0 := by
  rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
  change (Measure.map _ _) {0} = 0
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  refine measure_mono_null (fun z hz => ?_) measure_empty
  simp at hz

-- The initial monochromatic run has length `k ≥ 1` with probability `(1-u) u^k + u (1-u)^k`.
private theorem cutoffLaw_real_succ (bias : Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (cutoffLaw bias : Measure ℕ).real {k + 1} =
      (1 - bias.1) * bias.1 ^ (k + 1) + bias.1 * (1 - bias.1) ^ (k + 1) := by
  let u : unitInterval := ⟨bias.1, bias.2.1.le, bias.2.2.le⟩
  let select := fun (z : Bool × ℕ × ℕ) => (if z.1 then z.2.1 else z.2.2) + 1
  let a : Set (Bool × ℕ × ℕ) := {true} ×ˢ ({k} ×ˢ Set.univ)
  let b : Set (Bool × ℕ × ℕ) := {false} ×ˢ (Set.univ ×ˢ {k})
  have event : select ⁻¹' {k + 1} = a ∪ b := by
    ext ⟨bit, x, y⟩; cases bit <;> simp [select, a, b]
  have disj : Disjoint a b := by
    apply Set.disjoint_left.mpr
    rintro ⟨bit, x, y⟩ ha hb; cases bit <;> simp_all [a, b]
  have hu : u ≠ 0 := fun h => (ne_of_gt bias.2.1) (congrArg Subtype.val h)
  have hv : unitInterval.symm u ≠ 0 := by
    intro h; have hh := congrArg Subtype.val h
    change 1 - bias.1 = 0 at hh; linarith [bias.2.2]
  change (((bernoulliMeasure true false u).prod
    ((geometricMeasure (unitInterval.symm u)).prod (geometricMeasure u))).map select).real
      {k + 1} = _
  rw [map_measureReal_apply (measurable_of_countable select) (measurableSet_singleton _), event,
    measureReal_union disj (Set.to_countable b).measurableSet]
  simp [a, b, geometricMeasure_real_singleton hu, geometricMeasure_real_singleton hv,
    unitInterval.coe_symm_eq, u]
  ring

-- The probability that the initial monochromatic run has length at least `N`.
private theorem hasSum_cutoffLaw (u : Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k => (cutoffLaw u : Measure ℕ).real {k} * atMost k N)
      (u.1 ^ N + (1 - u.1) ^ N) := by
  obtain ⟨hu0, hu1⟩ := u.2
  have hz : ∑ k ∈ range N, (cutoffLaw u : Measure ℕ).real {k} * atMost k N = 0 :=
    sum_eq_zero fun k hk => by
      rw [mem_range] at hk
      simp [atMost, not_le.2 hk]
  rw [← hasSum_nat_add_iff' N, hz, sub_zero]
  have h1 : HasSum (fun k => (1 - u.1) * u.1 ^ N * u.1 ^ k) (u.1 ^ N) := by
    have := (hasSum_geometric_of_lt_one hu0.le hu1).mul_left ((1 - u.1) * u.1 ^ N)
    rwa [mul_assoc, mul_comm (u.1 ^ N), ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
      at this
  have h2 : HasSum (fun k => u.1 * (1 - u.1) ^ N * (1 - u.1) ^ k) ((1 - u.1) ^ N) := by
    have := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - u.1) (by linarith)).mul_left
      (u.1 * (1 - u.1) ^ N)
    rwa [mul_assoc, mul_comm ((1 - u.1) ^ N), ← mul_assoc, sub_sub_cancel,
      mul_inv_cancel₀ hu0.ne', one_mul] at this
  refine (h1.add h2).congr_fun fun k => ?_
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have e : k + (N + 1) = (k + N) + 1 := by ring
  rw [e, cutoffLaw_real_succ]
  simp only [atMost, show N + 1 ≤ k + N + 1 by omega, ite_true]
  ring

private theorem cdf_consensusLimit (u : Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    HasSum (fun k => (cutoffLaw u : Measure ℕ).real {k} * limitCdf k s)
      (cdf (consensusLimit u : Measure ℝ) s) := by
  have h1 : (consensusLimit u : Measure ℝ) =
      ((cutoffLaw u : Measure ℕ).prod (holdingTimesLaw : Measure (ℕ → ℝ))).map
        fun z => holdingTail z.1 z.2 := rfl
  have hS : MeasurableSet ((fun z : ℕ × (ℕ → ℝ) => holdingTail z.1 z.2) ⁻¹' Set.Iic s) :=
    measurable_holdingTail measurableSet_Iic
  have h2 : (consensusLimit u : Measure ℝ) (Set.Iic s) =
      ∑' k, (cutoffLaw u : Measure ℕ) {k} *
        (holdingTimesLaw : Measure (ℕ → ℝ)) {z | holdingTail k z ≤ s} := by
    rw [h1, Measure.map_apply measurable_holdingTail measurableSet_Iic, Measure.prod_apply hS,
      lintegral_countable']
    exact tsum_congr fun k => mul_comm _ _
  have h3 : ∑' k, (cutoffLaw u : Measure ℕ) {k} *
      (holdingTimesLaw : Measure (ℕ → ℝ)) {z | holdingTail k z ≤ s} ≠ ⊤ := by
    rw [← h2]; exact measure_ne_top _ _
  rw [cdf_eq_real, Measure.real, h2, ENNReal.tsum_toReal_eq fun k =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  have h4 := ENNReal.hasSum_toReal h3
  refine h4.congr_fun fun k => ?_
  rw [ENNReal.toReal_mul]; rfl

private theorem death_atMost_one_two {s : ℝ} (_hs : 0 ≤ s) :
    death (atMost 1) 2 s = 1 - Real.exp (-s) := by
  rw [death]
  have h1 : ((0 + 2).choose 2 : ℝ) = 1 := by norm_num
  have h2 : ∀ r, death (atMost 1) (0 + 1) r = 1 := fun r => by
    rw [zero_add, death]; simp [atMost]
  have h3 : atMost 1 (0 + 2) = 0 := by simp [atMost]
  simp only [h1, h2, h3, one_mul, mul_one, zero_add, integral_exp, Real.exp_zero]
  rw [mul_sub, ← Real.exp_add]; simp

/-! ### From distribution functions to `W₁` -/

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

-- The absorption law is close in `W₁` when its distribution function is close in `L¹`.
private theorem wasserstein_le_of_absorptionCdf {h : (Fin n → Fin n) → ℝ} {a : ℝ}
    {μ ν : ProbabilityMeasure ℝ}
    (hμ : ∀ t, cdf (μ : Measure ℝ) t = absorptionCdf P h a t)
    (hν : ∀ t < 0, cdf (ν : Measure ℝ) t = 0) :
    wasserstein 1 μ ν ≤ ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal |avg P (a * s) h - cdf (ν : Measure ℝ) s| := by
  refine (wasserstein_one_le_lintegral_cdf μ ν).trans ?_
  rw [← lintegral_add_compl _ (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))]
  have h1 : ∫⁻ t in (Set.Ici (0 : ℝ))ᶜ,
      ENNReal.ofReal |cdf (μ : Measure ℝ) t - cdf (ν : Measure ℝ) t| = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici.compl]
    · simp
    · intro t ht
      have ht' : t < 0 := by simpa using ht
      simp only [hμ, absorptionCdf, ht', ite_true, hν t ht', sub_self, abs_zero,
        ENNReal.ofReal_zero]
  rw [h1, add_zero, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [hμ, absorptionCdf, ite_eq_right (not_lt.2 (le_of_lt ht)), mul_comm]

private theorem avg_meetObs_eq_lin (p : Fin n → ℝ) (t : ℝ) :
    avg P t (meetObs p) = lin P p (atMost 1) 2 t := by
  have h1 (φ : Fin n → Fin n) (u v : Fin n) :
      atMost 1 (blocks (φ ∘ ![u, v])) = if φ u = φ v then 1 else 0 := by
    unfold atMost
    refine if_congr ?_ rfl rfl
    rw [blocks_le_one_iff]
    constructor
    · intro h; simpa using h 0 1
    · intro h i j
      fin_cases i <;> fin_cases j <;> simp [h]
  rw [lin, statMean, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, cons_val_zero, cons_val_one, obs, h1]
  unfold meetObs
  rw [avg_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [avg_sum]
  exact sum_congr rfl fun v _ => avg_const_mul _ _ _

private theorem avg_coalObs_eq_few (t : ℝ) : avg P t coalObs = few P 1 t univ := rfl

private theorem hasSum_avg_consObs [NeZero n] (u : Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun k => (cutoffLaw u : Measure ℕ).real {k} * few P k t univ)
      (avg P t (consObs u.1)) := by
  have h1 : HasSum (fun k => ∑ φ, flow P t φ *
      ((cutoffLaw u : Measure ℕ).real {k} * atMost k (blocks φ))) (avg P t (consObs u.1)) :=
    hasSum_sum fun φ _ => (hasSum_cutoffLaw u (blocks_pos φ)).mul_left (flow P t φ)
  refine h1.congr_fun fun k => ?_
  rw [few, ← avg_const_mul]; rfl

/-! ### The three limits -/

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
  {P : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) ℝ} {p : (i : ι) → Fin (n i) → ℝ}
  {a T ε M : ι → ℝ} {m₀ M₀ : ι → ℕ}

private theorem IsMeanField.eventually_exists_law (h : IsMeanField l n P p a T ε M m₀ M₀) :
    ∀ᶠ i in l, ∀ f : (Fin (n i) → Fin (n i)) → ℝ, IsAbsorption f →
      ∃ μ : ProbabilityMeasure ℝ, ∀ t, cdf (μ : Measure ℝ) t = absorptionCdf (P i) f (a i) t := by
  obtain ⟨c, hc0, hc⟩ := h.exists_tail
  have h1 : Tendsto (fun s : ℝ => 2 * Real.exp (-(c * s))) atTop (𝓝 0) := by
    have : Tendsto (fun s : ℝ => Real.exp (-(c * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
    simpa using this.const_mul 2
  obtain ⟨s, hs, hs0⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [h.rapid, hc] with i h2 h3 f hf
  exact hf.exists_law h2.stat.nonneg h2.scale_pos (mul_pos h2.scale_pos hs0)
    ((h3 s hs0.le).trans_lt hs)

private theorem IsMeanField.coalescence [l.NeBot] (h : IsMeanField l n P p a T ε M m₀ M₀) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∃ μ : ProbabilityMeasure ℝ,
      (∀ t, cdf (μ : Measure ℝ) t = absorptionCdf (P i) coalObs (a i) t) ∧
        wasserstein 1 μ coalescenceLimit ≤ ENNReal.ofReal δ := by
  filter_upwards [h.eventually_exists_law, h.eventually_cdfDist_le le_rfl hδ] with i h1 h2
  obtain ⟨μ, hμ⟩ := h1 coalObs isAbsorption_coalObs
  refine ⟨μ, hμ, (wasserstein_le_of_absorptionCdf hμ fun t ht => ?_).trans ?_⟩
  · rw [cdf_coalescenceLimit, limitCdf_of_neg 1 ht]
  · simp only [cdf_coalescenceLimit, avg_coalObs_eq_few]
    exact h2

private theorem IsMeanField.meeting (h : IsMeanField l n P p a T ε M m₀ M₀) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∃ μ : ProbabilityMeasure ℝ,
      (∀ t, cdf (μ : Measure ℝ) t = absorptionCdf (P i) (meetObs (p i)) (a i) t) ∧
        wasserstein 1 μ (exponentialLaw 1 one_pos) ≤ ENNReal.ofReal δ := by
  obtain ⟨c', hc0', hc'⟩ := h.exists_tail
  set c := min c' 1
  have hc0 : 0 < c := lt_min hc0' one_pos
  have hν (t : ℝ) : cdf ((exponentialLaw 1 one_pos : ProbabilityMeasure ℝ) : Measure ℝ) t =
      if 0 ≤ t then 1 - Real.exp (-(1 * t)) else 0 := cdf_expMeasure_eq one_pos t
  have h1 : Tendsto (fun R : ℝ => 2 / c * Real.exp (-(c * R))) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-(c * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
    simpa using this.const_mul (2 / c)
  obtain ⟨R, hR1, hR⟩ := ((h1.eventually (gt_mem_nhds (half_pos hδ))).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [h.rapid, h.eventually_exists_law, hc',
    h.eventually_abs_lin_sub_death_le (atMost_nonneg 1) (atMost_le_one 1) 2
      (by positivity : 0 < δ / (2 * R))] with i h2 h3 h4 h5
  have hobs := isAbsorption_meetObs h2.stat.prob_nonneg h2.stat.sum_prob
  obtain ⟨μ, hμ⟩ := h3 _ hobs
  refine ⟨μ, hμ, (wasserstein_le_of_absorptionCdf hμ fun t ht => ?_).trans ?_⟩
  · rw [hν, ite_eq_right (not_le.2 ht)]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hR.le).symm
  have e1 : ∫⁻ s in Set.Ioc 0 R, ENNReal.ofReal |avg (P i) (a i * s) (meetObs (p i)) -
      cdf ((exponentialLaw 1 one_pos : ProbabilityMeasure ℝ) : Measure ℝ) s| ≤
      ENNReal.ofReal (δ / 2) := by
    calc _ ≤ ∫⁻ _s in Set.Ioc 0 R, ENNReal.ofReal (δ / (2 * R)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ENNReal.ofReal_le_ofReal ?_
          rw [hν, ite_eq_left hs.1.le, one_mul, avg_meetObs_eq_lin,
            ← death_atMost_one_two hs.1.le]
          exact h5 s hs.1.le
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  have e2 : ∫⁻ s in Set.Ioi R, ENNReal.ofReal |avg (P i) (a i * s) (meetObs (p i)) -
      cdf ((exponentialLaw 1 one_pos : ProbabilityMeasure ℝ) : Measure ℝ) s| ≤
      ENNReal.ofReal (δ / 2) := by
    refine le_trans ?_ ((lintegral_exp_tail hc0 R).trans_le (ENNReal.ofReal_le_ofReal hR1.le))
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal ?_
    have hs0 : 0 ≤ s := hR.le.trans (le_of_lt hs)
    have has := mul_nonneg h2.scale_pos.le hs0
    have q1 := hobs.one_sub_le h2.stat.nonneg has
    have q2 := h4 s hs0
    have q3 := hobs.avg_le_one h2.stat.nonneg has
    have q4 : Real.exp (-(c' * s)) ≤ Real.exp (-(c * s)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0))
    have q5 : Real.exp (-s) ≤ Real.exp (-(c * s)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc c * s ≤ 1 * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs0
        _ = s := one_mul s
    rw [hν, ite_eq_left hs0, one_mul]
    have q6 := Real.exp_pos (-s)
    rw [abs_le]; constructor <;> linarith
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private theorem IsMeanField.consensus [l.NeBot] (h : IsMeanField l n P p a T ε M m₀ M₀)
    (u : Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in l, ∃ μ : ProbabilityMeasure ℝ,
      (∀ t, cdf (μ : Measure ℝ) t = absorptionCdf (P i) (consObs u.1) (a i) t) ∧
        wasserstein 1 μ (consensusLimit u) ≤ ENNReal.ofReal δ := by
  obtain ⟨hu0, hu1⟩ := u.2
  obtain ⟨c, hc0, hc⟩ := h.exists_tail
  let q (k : ℕ) : ℝ := (cutoffLaw u : Measure ℕ).real {k}
  have hq0 (k) : 0 ≤ q k := measureReal_nonneg
  have h1 : Tendsto (fun N : ℕ => 2 / c * (u.1 ^ N + (1 - u.1) ^ N)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hu0.le hu1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - u.1)
        (by linarith))).const_mul (2 / c)
    simpa using this
  obtain ⟨N, hN1, hN⟩ := ((h1.eventually (gt_mem_nhds (half_pos hδ))).and
    (eventually_ge_atTop 1)).exists
  have hfin : ∀ᶠ i in l, ∀ k ∈ Finset.Ico 1 N, cdfDist (P i) (a i) k ≤ ENNReal.ofReal (δ / 2) :=
    (Finset.eventually_all _).2 fun k hk =>
      h.eventually_cdfDist_le (Finset.mem_Ico.1 hk).1 (half_pos hδ)
  filter_upwards [h.rapid, h.size_pos, h.eventually_exists_law, hfin,
    h.eventually_cdfDist_tail_le hc0 hc] with i h2 hn h3 h4 h5
  have : NeZero (n i) := ⟨by omega⟩
  obtain ⟨μ, hμ⟩ := h3 _ (isAbsorption_consObs hu0.le hu1.le)
  have hsum1 : HasSum q 1 := by
    have := hasSum_cutoffLaw u le_rfl
    rw [pow_one, pow_one, add_sub_cancel] at this
    refine this.congr_fun fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : q 0 = 0 := cutoffLaw_real_zero u
      change q 0 = q 0 * atMost 0 1
      rw [h0, zero_mul]
    · simp [q, atMost, show 1 ≤ k from hk]
  refine ⟨μ, hμ, (wasserstein_le_of_absorptionCdf hμ fun t ht => ?_).trans ?_⟩
  · have := cdf_consensusLimit u t
    simp only [limitCdf_of_neg _ ht, mul_zero] at this
    exact this.unique hasSum_zero
  -- the difference of the distribution functions is an average over the cutoff
  have hpt (s : ℝ) (hs : 0 < s) : ENNReal.ofReal |avg (P i) (a i * s) (consObs u.1) -
      cdf (consensusLimit u : Measure ℝ) s| ≤
      ∑' k, ENNReal.ofReal (q k) *
        ENNReal.ofReal |few (P i) k (a i * s) univ - limitCdf k s| := by
    have e1 := (hasSum_avg_consObs (P := P i) u (a i * s)).sub (cdf_consensusLimit u s)
    have has := mul_nonneg h2.scale_pos.le hs.le
    have hle (k : ℕ) : |few (P i) k (a i * s) univ - limitCdf k s| ≤ 1 := by
      have b1 := few_nonneg h2.stat.nonneg k has univ
      have b2 := few_le_one h2.stat.nonneg k has univ
      have b3 := limitCdf_nonneg k s
      have b4 := limitCdf_le_one k s
      rw [abs_le]; constructor <;> linarith
    have e2 : Summable fun k => q k * |few (P i) k (a i * s) univ - limitCdf k s| :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hq0 k) (abs_nonneg _))
        (fun k => mul_le_of_le_one_right (hq0 k) (hle k)) hsum1.summable
    have e3 : |avg (P i) (a i * s) (consObs u.1) - cdf (consensusLimit u : Measure ℝ) s| ≤
        ∑' k, q k * |few (P i) k (a i * s) univ - limitCdf k s| := by
      rw [← e1.tsum_eq]
      have e4 (k : ℕ) : ‖q k * few (P i) k (a i * s) univ - q k * limitCdf k s‖ =
          q k * |few (P i) k (a i * s) univ - limitCdf k s| := by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 k)]
      have e5 := norm_tsum_le_tsum_norm (f := fun k => q k * few (P i) k (a i * s) univ -
        q k * limitCdf k s) (by simpa only [e4] using e2)
      simpa only [e4, Real.norm_eq_abs] using e5
    refine (ENNReal.ofReal_le_ofReal e3).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hq0 k) (abs_nonneg _)) e2]
    exact tsum_congr fun k => ENNReal.ofReal_mul (hq0 k)
  have hmeas (k : ℕ) : Measurable fun s : ℝ =>
      ENNReal.ofReal |few (P i) k (a i * s) univ - limitCdf k s| := by
    have hcont : Continuous fun s => few (P i) k (a i * s) univ :=
      (continuous_avg _).comp (continuous_const.mul continuous_id)
    exact (measurable_norm.comp
      (hcont.measurable.sub (limitCdf_mono k).measurable)).ennreal_ofReal
  calc _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ∑' k, ENNReal.ofReal (q k) *
        ENNReal.ofReal |few (P i) k (a i * s) univ - limitCdf k s| :=
        setLIntegral_mono' measurableSet_Ioi fun s hs => hpt s hs
    _ = ∑' k, ENNReal.ofReal (q k) * cdfDist (P i) (a i) k := by
        rw [lintegral_tsum fun k => ((hmeas k).const_mul _).aemeasurable]
        exact tsum_congr fun k => lintegral_const_mul _ (hmeas k)
    _ ≤ ∑' k, (ENNReal.ofReal (q k) * ENNReal.ofReal (δ / 2) +
          ENNReal.ofReal (q k * atMost k N) * ENNReal.ofReal (2 / c)) := by
        refine tsum_le_tsum fun k => ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have : q 0 = 0 := cutoffLaw_real_zero u
          simp [this]
        · by_cases hkN : N ≤ k
          · refine le_add_left ?_
            have e1 : atMost k N = 1 := by simp [atMost, hkN]
            rw [e1, mul_one]
            refine mul_le_mul_right ?_ _
            have := h5 k hk 0 le_rfl
            simpa [cdfDist] using this
          · exact le_add_right (mul_le_mul_right (h4 k (Finset.mem_Ico.2 ⟨hk, by omega⟩)) _)
    _ = ENNReal.ofReal (δ / 2) + ENNReal.ofReal (2 / c * (u.1 ^ N + (1 - u.1) ^ N)) := by
        have hs2 := hasSum_cutoffLaw u hN
        rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          ← ENNReal.ofReal_tsum_of_nonneg hq0 hsum1.summable, hsum1.tsum_eq,
          ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hq0 k) (atMost_nonneg _ _))
            hs2.summable, hs2.tsum_eq, ENNReal.ofReal_one, one_mul, mul_comm (2 / c),
          ENNReal.ofReal_mul (add_nonneg (pow_pos hu0 N).le (pow_pos (sub_pos.2 hu1) N).le)]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hN1.le)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end LawLimit

/-!
## Quenched limits on random matchings

For a mean-field family of walks on uniform stub matchings the absorption laws converge in
Wasserstein-1 distance, in probability over the matchings.
-/

section QuenchedLimits

open ProbabilityTheory Matrix Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein
  lintegral_le_add_mul_wasserstein_one wasserstein_comm)

private theorem neBot_typicalFilter (d : (k : ℕ) → Degrees (k + 1)) :
    (typicalFilter d).NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 : (∅ : Set (Σ k, (d k).Matching)) ∈ typicalFilter d := by rw [h]; exact mem_bot
  have h2 : Tendsto (fun k => (d k).matchingLaw.toOuterMeasure {w | True}) atTop (𝓝 0) := by
    have h3 : Typical d fun k w => (⟨k, w⟩ : Σ k, (d k).Matching) ∈ (∅ : Set _) := h1
    simpa [Typical] using h3
  have h4 (k : ℕ) : (d k).matchingLaw.toOuterMeasure {w | True} = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact fun _ _ => trivial
  simp only [h4] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

-- A meeting law close to `Exp(1)` in `W₁` has mean close to one.
private theorem integrable_and_abs_mean_sub_one_lt {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ t < 0, cdf (μ : Measure ℝ) t = 0) {δ : ℝ≥0}
    (h : wasserstein 1 μ (exponentialLaw 1 one_pos) ≤ δ) :
    Integrable id (μ : Measure ℝ) ∧ |(∫ t, t ∂(μ : Measure ℝ)) - 1| ≤ δ := by
  set ν := exponentialLaw 1 one_pos
  have hL : LipschitzWith 1 Real.toNNReal := Real.lipschitzWith_toNNReal
  have hE : ∫⁻ x, (Real.toNNReal x : ℝ≥0∞) ∂(ν : Measure ℝ) = 1 := by
    have h1 : ∫ x, x ∂(expMeasure 1) = (1 : ℝ)⁻¹ := integral_id_expMeasure one_pos
    have hp := isProbabilityMeasure_expMeasure one_pos
    have h0 : 0 ≤ᵐ[expMeasure 1] fun x : ℝ => x := by
      have h2 := cdf_expMeasure_eq one_pos 0
      rw [cdf_eq_real] at h2
      simp only [le_refl, ite_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h2
      have h3 : expMeasure 1 (Set.Iio 0) = 0 :=
        measure_mono_null Set.Iio_subset_Iic_self
          ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2)
      rw [Filter.EventuallyLE, ae_iff]
      refine measure_mono_null (fun x hx => ?_) h3
      simpa using hx
    have h4 := ofReal_integral_eq_lintegral_ofReal (integrable_id_expMeasure one_pos) h0
    change ∫⁻ x, ENNReal.ofReal x ∂(expMeasure 1) = 1
    calc _ = ENNReal.ofReal (∫ x, x ∂(expMeasure 1)) := h4.symm
      _ = 1 := by rw [h1]; simp
  have h0 : 0 ≤ᵐ[(μ : Measure ℝ)] fun x : ℝ => x := by
    have h3 : (μ : Measure ℝ) (Set.Iio 0) = 0 := by
      have e : Set.Iio (0 : ℝ) = ⋃ k : ℕ, Set.Iic (-(1 / ((k : ℝ) + 1))) := by
        ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
          linarith
      rw [e]
      refine measure_iUnion_null fun k => ?_
      have := hμ (-(1 / ((k : ℝ) + 1))) (by
        have : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith)
      rw [cdf_eq_real] at this
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx => ?_) h3
    simpa using hx
  have h1 := lintegral_le_add_mul_wasserstein_one hL μ ν
  have h2 := lintegral_le_add_mul_wasserstein_one hL ν μ
  rw [wasserstein_comm 1 ν μ] at h2
  rw [hE] at h1 h2
  simp only [ENNReal.coe_one, one_mul] at h1 h2
  have h1' := h1.trans (add_le_add le_rfl h)
  have h2' := h2.trans (add_le_add le_rfl h)
  have hfin : ∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) h1'
  have hint : Integrable (fun x : ℝ => x) (μ : Measure ℝ) :=
    ⟨measurable_id.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal h0]; exact lt_top_iff_ne_top.2 hfin⟩
  refine ⟨hint, ?_⟩
  have e : ENNReal.ofReal (∫ t, t ∂(μ : Measure ℝ)) = ∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ) :=
    ofReal_integral_eq_lintegral_ofReal hint h0
  have hI : 0 ≤ ∫ t, t ∂(μ : Measure ℝ) := integral_nonneg_of_ae h0
  change ∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ) ≤ 1 + δ at h1'
  change 1 ≤ ∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ) + δ at h2'
  rw [← e] at h1' h2'
  have hδ : (δ : ℝ≥0∞) = ENNReal.ofReal δ := (ENNReal.ofReal_coe_nnreal).symm
  rw [hδ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg δ)] at h1'
  rw [hδ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hI (NNReal.coe_nonneg δ)] at h2'
  have q1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1'
  have q2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2'
  rw [abs_le]; constructor <;> linarith

/-- **Quenched limits for mean-field walks on random matchings.** Let `d k` be prescribed balanced
degrees on `k + 1` vertices and `a k` positive time scales. Suppose that along `typicalFilter d`
the walks on the uniform stub matchings, with the laws `Degrees.initialWalk`, form a mean-field
family on the time scales `a k`. Divide all times by `a k`. Conditionally on the matching, the
meeting law of two independent walks started from these laws approaches `Exp(1)`, the law of the
time at which walks started from all vertices have coalesced approaches `coalescenceLimit`, and for
every fixed bias `0 < u < 1` the law of the consensus time started from independent Bernoulli bits
approaches `consensusLimit u`: in each case the Wasserstein-1 distance tends to zero in probability
over the matchings. The conditional mean of the scaled meeting time tends to one in probability. -/
theorem IsMeanField.quenchedLimits {d : (k : ℕ) → Degrees (k + 1)} (a : ℕ → Set.Ioi (0 : ℝ))
    {T ε M : (Σ k, (d k).Matching) → ℝ} {m₀ M₀ : (Σ k, (d k).Matching) → ℕ}
    (h : IsMeanField (typicalFilter d) (fun z => z.1 + 1) (fun z => (d z.1).jump z.2)
      (fun z x => ((d z.1).initialWalk z.2 x).toReal) (fun z => (a z.1 : ℝ)) T ε M m₀ M₀) :
    QuenchedLimit d (fun k w => (d k).MeetingLaw w (a k)) (exponentialLaw 1 one_pos) ∧
    (∀ δ : ℝ, 0 < δ → Typical d fun k w => ∃ μ : ProbabilityMeasure ℝ,
      (d k).MeetingLaw w (a k) μ ∧ Integrable id (μ : Measure ℝ) ∧
        |(∫ t, t ∂(μ : Measure ℝ)) - 1| < δ) ∧
    QuenchedLimit d (fun k w => (d k).CoalescenceLaw w (a k)) coalescenceLimit ∧
    ∀ u : Set.Ioo (0 : ℝ) 1,
      QuenchedLimit d (fun k w => (d k).ConsensusLaw w ⟨u.1, u.2.1.le, u.2.2.le⟩ (a k))
        (consensusLimit u) := by
  have := neBot_typicalFilter d
  have half (δ : ℝ≥0) (hδ : 0 < δ) : ENNReal.ofReal ((δ : ℝ) / 2) < (δ : ℝ≥0∞) := by
    have h0 : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
    rw [← ENNReal.ofReal_coe_nnreal (p := δ)]
    exact (ENNReal.ofReal_lt_ofReal_iff h0).2 (half_lt_self h0)
  refine ⟨fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_, fun u δ hδ => ?_⟩
  · rw [typical_iff_eventually]
    filter_upwards [h.meeting (half_pos (NNReal.coe_pos.2 hδ))] with z ⟨μ, h1, h2⟩
    exact ⟨μ, (meetingLaw_iff _ _ _ _).2 h1, h2.trans_lt (half δ hδ)⟩
  · rw [typical_iff_eventually]
    filter_upwards [h.meeting (half_pos hδ)] with z ⟨μ, h1, h2⟩
    have h3 := integrable_and_abs_mean_sub_one_lt (δ := ⟨δ / 2, (half_pos hδ).le⟩)
      (fun t ht => (h1 t).trans (ite_eq_left ht)) (by
        refine h2.trans (le_of_eq ?_)
        exact ENNReal.ofReal_eq_coe_nnreal _)
    exact ⟨μ, (meetingLaw_iff _ _ _ _).2 h1, h3.1, h3.2.trans_lt (half_lt_self hδ)⟩
  · rw [typical_iff_eventually]
    filter_upwards [h.coalescence (half_pos (NNReal.coe_pos.2 hδ))] with z ⟨μ, h1, h2⟩
    exact ⟨μ, (coalescenceLaw_iff _ _ _ _).2 h1, h2.trans_lt (half δ hδ)⟩
  · rw [typical_iff_eventually]
    filter_upwards [h.consensus u (half_pos (NNReal.coe_pos.2 hδ))] with z ⟨μ, h1, h2⟩
    exact ⟨μ, (consensusLaw_iff _ _ _ _ _).2 h1, h2.trans_lt (half δ hδ)⟩

end QuenchedLimits

end DirectedConfiguration
