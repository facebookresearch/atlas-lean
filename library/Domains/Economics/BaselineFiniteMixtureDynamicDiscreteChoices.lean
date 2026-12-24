/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Baseline finite mixture model of dynamic discrete choices

A population consists of $M$ unobserved types, and an individual belongs to type $m$ with a
positive probability $\pi_m$. In each of $T$ periods the individual observes a state $x_t$ in a
discrete set $X$ and makes a binary choice $a_t$. In the baseline model the first pair
$(a_1, x_1)$ has a law $p^{*m}$ that depends on the type; each later state follows one
transition law $f(x_t \mid x_{t-1}, a_{t-1})$, which is positive, shared by all types and the
same in every period; and each later choice depends only on the type and the current state,
through the probability $P^m(a_t \mid x_t)$. The law of an observed history is the mixture over
types of the first-period law times the transition and choice probabilities of the later
periods. Dividing it by the transition probabilities gives the adjusted law, the mixture over
types of the first-period law times the choice probabilities of the later periods. Evaluated at
histories whose actions are $1$, the adjusted law and its marginals give the observable
functions $F$ and the two matrices built from them. The parameters are identified when every
baseline model with the same history law has the same type probabilities, first-period laws and
choice probabilities, up to one relabelling of the types.

`baselineFiniteMixtureModel` bundles these objects for a state space `X` and `M` types and
proves the facts that its fields state: prefix laws are marginals of the full law, transitions
are the conditional state probabilities given histories of positive probability, the adjusted
law of a baseline model is the type mixture of the first-period law times the later choice
probabilities, and the three-period observable functions are adjusted probabilities and
marginals of the adjusted law. The proofs compute in `ℝ≥0∞`, where sums of probability mass
functions need no summability conditions, and pass to `ℝ` at the end. Every real `tsum` in a
proved field has nonnegative terms with total at most one, so it converges, and the convention
that a non-summable `tsum` is zero never applies. The adjusted law divides by the product of the
transition probabilities, and `x / 0 = 0` makes it zero where that product is zero, which
happens only outside the baseline class. When `X` is empty or `M = 0` there is no model data,
since no probability mass function lives on an empty type.

## References

* [H. Kasahara and K. Shimotsu, *Nonparametric identification of finite mixture models of
  dynamic discrete choices* (§2, Assumption 1, equations (8)–(17))][kasahara2009nonparametric]
-/

@[expose] public section

noncomputable section

namespace WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices

open scoped ENNReal

-- The primitives of a model with `M` types and `T` periods; the docstring of
-- `baselineFiniteMixtureModel` states them.
@[nolint docBlame]
structure ModelData (X : Type*) (M T : ℕ) where
  weights : PMF (Fin M)
  initial : Fin M → PMF (Bool × X)
  choice : Fin M → X → PMF Bool
  transition : (t : Fin T) → (Fin t.val → Bool × X) → PMF X

-- The baseline model class; the docstring of `baselineFiniteMixtureModel` states it.
@[nolint docBlame]
def IsBaseline (X : Type*) (M T : ℕ) (q : ModelData X M T) : Prop :=
  0 < M ∧ 0 < T ∧
    (∀ m, 0 < (q.weights m).toReal) ∧
    (∀ t : Fin T, 0 < t.val → ∀ past x, 0 < (q.transition t past x).toReal) ∧
    ∃ K : (Bool × X) → PMF X,
      ∀ (t : Fin T) (ht : 0 < t.val) (past : Fin t.val → Bool × X),
        q.transition t past = K (past ⟨t.val - 1, Nat.sub_lt ht (by decide)⟩)

-- The transition factor of period `t`, with `1` in period zero.
@[nolint docBlame]
def transitionFactor (X : Type*) (M T : ℕ) (q : ModelData X M T)
    (h : Fin T → Bool × X) (t : Fin T) : ℝ :=
  if t.val = 0 then 1 else
    (q.transition t (fun s => h ⟨s.val, lt_trans s.isLt t.isLt⟩) (h t).2).toReal

-- The choice factor of type `m` in period `t`, with `1` in period zero.
@[nolint docBlame]
def choiceFactor (X : Type*) (M T : ℕ) (q : ModelData X M T)
    (m : Fin M) (h : Fin T → Bool × X) (t : Fin T) : ℝ :=
  if t.val = 0 then 1 else (q.choice m (h t).2 (h t).1).toReal

-- The type mixture of the first-period law times the choice factors: the adjusted law of a
-- baseline model.
@[nolint docBlame]
def choiceMixture (X : Type*) (M T : ℕ) (hT : 0 < T)
    (q : ModelData X M T) (h : Fin T → Bool × X) : ℝ :=
  ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
    ∏ t, choiceFactor X M T q m h t

-- The model restricted to its first `S` periods.
@[nolint docBlame]
def truncateModel (X : Type*) (M T S : ℕ) (hST : S ≤ T)
    (q : ModelData X M T) : ModelData X M S where
  weights := q.weights
  initial := q.initial
  choice := q.choice
  transition t past := q.transition ⟨t.val, lt_of_lt_of_le t.isLt hST⟩ past

-- A history of `S` periods followed by a tail of `T - S` periods.
@[nolint docBlame]
def appendHistory (X : Type*) (T S : ℕ) (hST : S ≤ T)
    (past : Fin S → Bool × X) (tail : Fin (T - S) → Bool × X) :
    Fin T → Bool × X :=
  fun t => Fin.addCases past tail (Fin.cast (Nat.add_sub_of_le hST).symm t)

-- The bundle that `baselineFiniteMixtureModel` constructs; its docstring states the bundle.
@[nolint docBlame]
structure BaselineFiniteMixtureModel (X : Type*) (M : ℕ) where
  models : (T : ℕ) → Set (ModelData X M T)
  models_iff : ∀ T q, q ∈ models T ↔ IsBaseline X M T q
  historyProbability : (T : ℕ) → 0 < T → ModelData X M T → (Fin T → Bool × X) → ℝ
  historyProbability_eq : ∀ T hT q h,
    historyProbability T hT q h =
      ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
        ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t
  adjustedProbability : (T : ℕ) → 0 < T → ModelData X M T → (Fin T → Bool × X) → ℝ
  adjustedProbability_eq : ∀ T hT q h,
    adjustedProbability T hT q h =
      historyProbability T hT q h / ∏ t, transitionFactor X M T q h t
  adjustedProbability_eq_choiceMixture : ∀ T hT q, q ∈ models T → ∀ h,
    adjustedProbability T hT q h = choiceMixture X M T hT q h
  adjustedProbability_zero : ∀ T hT q h, historyProbability T hT q h = 0 →
    adjustedProbability T hT q h = 0
  prefix_marginal : ∀ T S hS hST q, q ∈ models T → ∀ h,
    historyProbability S hS (truncateModel X M T S hST q) h =
      ∑' tail, historyProbability T (lt_of_lt_of_le hS hST) q
        (appendHistory X T S hST h tail)
  transition_observable : ∀ T q, q ∈ models T → ∀ (t : Fin T) (ht : 0 < t.val) past x,
    0 < historyProbability t.val ht
      (truncateModel X M T t.val (Nat.le_of_lt t.isLt) q) past →
    (q.transition t past x).toReal =
      (∑ a : Bool, historyProbability (t.val + 1) (Nat.succ_pos t.val)
        (truncateModel X M T (t.val + 1) (Nat.succ_le_of_lt t.isLt) q)
        (Fin.snoc past (a, x))) /
      historyProbability t.val ht
        (truncateModel X M T t.val (Nat.le_of_lt t.isLt) q) past
  lambdaStar : (T : ℕ) → ModelData X M T → Fin M → X → ℝ
  lambdaStar_eq : ∀ T q m x, lambdaStar T q m x = (q.initial m (true, x)).toReal
  lambda : (T : ℕ) → ModelData X M T → Fin M → X → ℝ
  lambda_eq : ∀ T q m x, lambda T q m x = (q.choice m x true).toReal
  V : (T : ℕ) → ModelData X M T → Matrix (Fin M) (Fin M) ℝ
  V_eq : ∀ T q, V T q = Matrix.diagonal (fun m => (q.weights m).toReal)
  D : (T : ℕ) → ModelData X M T → X → Matrix (Fin M) (Fin M) ℝ
  D_eq : ∀ T q k, D T q k = Matrix.diagonal (fun m => lambdaStar T q m k)
  L : (T : ℕ) → ModelData X M T → (Fin (M - 1) → X) →
    Matrix (Fin M) (Option (Fin (M - 1))) ℝ
  L_eq : ∀ T q ξ m j, L T q ξ m j = match j with
    | none => 1
    | some i => lambda T q m (ξ i)
  FStarTriple : ModelData X M 3 → X → X → X → ℝ
  FStarTriple_eq : ∀ q k x y, FStarTriple q k x y =
    ∑ m, (q.weights m).toReal * lambdaStar 3 q m k * lambda 3 q m x * lambda 3 q m y
  FStarTriple_observable : ∀ q, q ∈ models 3 → ∀ k x y,
    FStarTriple q k x y = adjustedProbability 3 (by decide) q ![(true, k), (true, x), (true, y)]
  FPair : ModelData X M 3 → X → X → ℝ
  FPair_eq : ∀ q x y, FPair q x y =
    ∑ m, (q.weights m).toReal * lambda 3 q m x * lambda 3 q m y
  FPair_marginal : ∀ q, q ∈ models 3 → ∀ x y,
    FPair q x y = ∑' o : Bool × X,
      adjustedProbability 3 (by decide) q ![o, (true, x), (true, y)]
  FStarPair : ModelData X M 3 → X → X → ℝ
  FStarPair_eq : ∀ q k x, FStarPair q k x =
    ∑ m, (q.weights m).toReal * lambdaStar 3 q m k * lambda 3 q m x
  FStarPair_truncated : ∀ q, q ∈ models 3 → ∀ k x,
    FStarPair q k x = adjustedProbability 2 (by decide)
      (truncateModel X M 3 2 (by decide) q) ![(true, k), (true, x)]
  FStarPair_marginal : ∀ q, q ∈ models 3 → ∀ k x y,
    FStarPair q k x = ∑ a : Bool,
      adjustedProbability 3 (by decide) q ![(true, k), (true, x), (a, y)]
  FStar : ModelData X M 3 → X → ℝ
  FStar_eq : ∀ q k, FStar q k = ∑ m, (q.weights m).toReal * lambdaStar 3 q m k
  FStar_truncated : ∀ q, q ∈ models 3 → ∀ k,
    FStar q k = adjustedProbability 1 (by decide)
      (truncateModel X M 3 1 (by decide) q) ![(true, k)]
  FStar_marginal : ∀ q, q ∈ models 3 → ∀ k x y,
    FStar q k = ∑ a : Bool, ∑ b : Bool,
      adjustedProbability 3 (by decide) q ![(true, k), (a, x), (b, y)]
  F : ModelData X M 3 → X → ℝ
  F_eq : ∀ q x, F q x = ∑ m, (q.weights m).toReal * lambda 3 q m x
  F_truncated_marginal : ∀ q, q ∈ models 3 → ∀ x,
    F q x = ∑' o : Bool × X, adjustedProbability 2 (by decide)
      (truncateModel X M 3 2 (by decide) q) ![o, (true, x)]
  F_marginal : ∀ q, q ∈ models 3 → ∀ x y,
    F q x = ∑' o : Bool × X, ∑ a : Bool,
      adjustedProbability 3 (by decide) q ![o, (true, x), (a, y)]
  observableMatrix : ModelData X M 3 → (Fin (M - 1) → X) →
    Matrix (Option (Fin (M - 1))) (Option (Fin (M - 1))) ℝ
  observableMatrix_eq : ∀ q ξ i j, observableMatrix q ξ i j = match i, j with
    | none, none => 1
    | none, some j => F q (ξ j)
    | some i, none => F q (ξ i)
    | some i, some j => FPair q (ξ i) (ξ j)
  initialObservableMatrix : ModelData X M 3 → (Fin (M - 1) → X) → X →
    Matrix (Option (Fin (M - 1))) (Option (Fin (M - 1))) ℝ
  initialObservableMatrix_eq : ∀ q ξ k i j, initialObservableMatrix q ξ k i j =
    match i, j with
    | none, none => FStar q k
    | none, some j => FStarPair q k (ξ j)
    | some i, none => FStarPair q k (ξ i)
    | some i, some j => FStarTriple q k (ξ i) (ξ j)
  ParametersIdentified : (T : ℕ) → 0 < T → ModelData X M T → Prop
  ParametersIdentified_iff : ∀ T hT q, ParametersIdentified T hT q ↔
    q ∈ models T ∧ ∀ q' : ModelData X M T, q' ∈ models T →
      (∀ h, historyProbability T hT q' h = historyProbability T hT q h) →
      ∃ σ : Equiv.Perm (Fin M), ∀ m,
        q'.weights m = q.weights (σ m) ∧
        q'.initial m = q.initial (σ m) ∧ q'.choice m = q.choice (σ m)

attribute [nolint docBlame] ModelData.weights ModelData.initial ModelData.choice
  ModelData.transition

attribute [nolint docBlame] BaselineFiniteMixtureModel.models
  BaselineFiniteMixtureModel.historyProbability BaselineFiniteMixtureModel.adjustedProbability
  BaselineFiniteMixtureModel.lambdaStar BaselineFiniteMixtureModel.lambda
  BaselineFiniteMixtureModel.V BaselineFiniteMixtureModel.D BaselineFiniteMixtureModel.L
  BaselineFiniteMixtureModel.FStarTriple BaselineFiniteMixtureModel.FPair
  BaselineFiniteMixtureModel.FStarPair BaselineFiniteMixtureModel.FStar
  BaselineFiniteMixtureModel.F BaselineFiniteMixtureModel.observableMatrix
  BaselineFiniteMixtureModel.initialObservableMatrix
  BaselineFiniteMixtureModel.ParametersIdentified

section Proofs

variable {X : Type*} {M T : ℕ}

-- The transition factor of period `t` in `ℝ≥0∞`.
private def tfE (q : ModelData X M T) (h : Fin T → Bool × X) (t : Fin T) : ℝ≥0∞ :=
  if t.val = 0 then 1 else
    q.transition t (fun s => h ⟨s.val, lt_trans s.isLt t.isLt⟩) (h t).2

-- The choice factor of type `m` in period `t` in `ℝ≥0∞`.
private def cfE (q : ModelData X M T) (m : Fin M) (h : Fin T → Bool × X) (t : Fin T) : ℝ≥0∞ :=
  if t.val = 0 then 1 else q.choice m (h t).2 (h t).1

private theorem tfE_ne_top (q : ModelData X M T) (h : Fin T → Bool × X) (t : Fin T) :
    tfE q h t ≠ ⊤ := by
  unfold tfE
  split_ifs
  · exact ENNReal.one_ne_top
  · exact PMF.apply_ne_top _ _

private theorem cfE_ne_top (q : ModelData X M T) (m : Fin M) (h : Fin T → Bool × X)
    (t : Fin T) : cfE q m h t ≠ ⊤ := by
  unfold cfE
  split_ifs
  · exact ENNReal.one_ne_top
  · exact PMF.apply_ne_top _ _

private theorem transitionFactor_eq (q : ModelData X M T) (h : Fin T → Bool × X) (t : Fin T) :
    transitionFactor X M T q h t = (tfE q h t).toReal := by
  unfold transitionFactor tfE
  split_ifs <;> simp

private theorem choiceFactor_eq (q : ModelData X M T) (m : Fin M) (h : Fin T → Bool × X)
    (t : Fin T) : choiceFactor X M T q m h t = (cfE q m h t).toReal := by
  unfold choiceFactor cfE
  split_ifs <;> simp

-- The term of type `m` in the history law, in `ℝ≥0∞`.
private def termE (hT : 0 < T) (q : ModelData X M T) (m : Fin M) (h : Fin T → Bool × X) :
    ℝ≥0∞ :=
  q.weights m * q.initial m (h ⟨0, hT⟩) * ∏ t, tfE q h t * cfE q m h t

-- The history law in `ℝ≥0∞`.
private def histE (hT : 0 < T) (q : ModelData X M T) (h : Fin T → Bool × X) : ℝ≥0∞ :=
  ∑ m, termE hT q m h

private theorem termE_ne_top (hT : 0 < T) (q : ModelData X M T) (m : Fin M)
    (h : Fin T → Bool × X) : termE hT q m h ≠ ⊤ := by
  unfold termE
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) ?_
  exact ENNReal.prod_ne_top fun t _ => ENNReal.mul_ne_top (tfE_ne_top q h t) (cfE_ne_top q m h t)

private theorem histE_ne_top (hT : 0 < T) (q : ModelData X M T) (h : Fin T → Bool × X) :
    histE hT q h ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun m _ => termE_ne_top hT q m h

-- The real history law is the real part of `histE`.
private theorem hist_eq_toReal (hT : 0 < T) (q : ModelData X M T) (h : Fin T → Bool × X) :
    ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
        ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t =
      (histE hT q h).toReal := by
  rw [histE, ENNReal.toReal_sum fun m _ => termE_ne_top hT q m h]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [termE, ENNReal.toReal_mul, ENNReal.toReal_prod, transitionFactor_eq,
    choiceFactor_eq]

/-! ### Step 1: the adjusted law of a baseline model -/

private theorem transitionFactor_pos (q : ModelData X M T) (hq : IsBaseline X M T q)
    (h : Fin T → Bool × X) (t : Fin T) :
    0 < transitionFactor X M T q h t := by
  unfold transitionFactor
  split_ifs with ht
  · exact one_pos
  · exact hq.2.2.2.1 t (Nat.pos_of_ne_zero ht) _ _

private theorem adjusted_eq_choiceMixture (hT : 0 < T) (q : ModelData X M T)
    (hq : IsBaseline X M T q) (h : Fin T → Bool × X) :
    (∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
        ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t) /
      ∏ t, transitionFactor X M T q h t = choiceMixture X M T hT q h := by
  have hne : ∏ t, transitionFactor X M T q h t ≠ 0 :=
    (Finset.prod_pos fun t _ => transitionFactor_pos q hq h t).ne'
  rw [div_eq_iff hne, choiceMixture, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-! ### Step 2: summing out the last period -/

private theorem snoc_of_lt {n : ℕ} (h : Fin n → Bool × X) (o : Bool × X) {i : ℕ} (hi : i < n)
    (hi' : i < n + 1) : (Fin.snoc h o : Fin (n + 1) → Bool × X) ⟨i, hi'⟩ = h ⟨i, hi⟩ := by
  simp [Fin.snoc, hi]

private theorem factors_castSucc (q : ModelData X M T) {n : ℕ} (hnT : n + 1 ≤ T) (m : Fin M)
    (h : Fin n → Bool × X) (o : Bool × X) (s : Fin n) :
    tfE (truncateModel X M T (n + 1) hnT q) (Fin.snoc h o) s.castSucc *
        cfE (truncateModel X M T (n + 1) hnT q) m (Fin.snoc h o) s.castSucc =
      tfE (truncateModel X M T n (Nat.le_of_succ_le hnT) q) h s *
        cfE (truncateModel X M T n (Nat.le_of_succ_le hnT) q) m h s := by
  have hpast : (fun r : Fin s.val => (Fin.snoc h o : Fin (n + 1) → Bool × X)
      ⟨r.val, lt_trans r.isLt (Fin.castSucc s).isLt⟩) =
      fun r : Fin s.val => h ⟨r.val, lt_trans r.isLt s.isLt⟩ :=
    funext fun r => snoc_of_lt h o (lt_trans r.isLt s.isLt) _
  simp only [tfE, cfE, Fin.val_castSucc, Fin.snoc_castSucc]
  split_ifs
  · rfl
  · simp only [truncateModel]
    rw [hpast]
    rfl

private theorem factors_last (q : ModelData X M T) {n : ℕ} (hn : 0 < n) (hnT : n + 1 ≤ T)
    (m : Fin M) (h : Fin n → Bool × X) (o : Bool × X) :
    tfE (truncateModel X M T (n + 1) hnT q) (Fin.snoc h o) (Fin.last n) *
        cfE (truncateModel X M T (n + 1) hnT q) m (Fin.snoc h o) (Fin.last n) =
      q.transition ⟨n, hnT⟩ h o.2 * q.choice m o.2 o.1 := by
  have hpast : (fun r : Fin n => (Fin.snoc h o : Fin (n + 1) → Bool × X)
      ⟨r.val, lt_trans r.isLt (Fin.last n).isLt⟩) = h :=
    funext fun r => snoc_of_lt h o r.isLt _
  simp only [tfE, cfE, Fin.val_last, Nat.pos_iff_ne_zero.mp hn, ite_false, Fin.snoc_last,
    truncateModel]
  rw [hpast]

private theorem termE_snoc (q : ModelData X M T) {n : ℕ} (hn : 0 < n) (hnT : n + 1 ≤ T)
    (m : Fin M) (h : Fin n → Bool × X) (o : Bool × X) :
    termE (Nat.succ_pos n) (truncateModel X M T (n + 1) hnT q) m (Fin.snoc h o) =
      termE hn (truncateModel X M T n (Nat.le_of_succ_le hnT) q) m h *
        (q.transition ⟨n, hnT⟩ h o.2 * q.choice m o.2 o.1) := by
  unfold termE
  rw [Fin.prod_univ_castSucc, factors_last q hn hnT m h o,
    Finset.prod_congr rfl fun s _ => factors_castSucc q hnT m h o s,
    snoc_of_lt h o hn (Nat.succ_pos n)]
  simp only [truncateModel]
  ring

private theorem tsum_trans_choice (q : ModelData X M T) (t : Fin T)
    (past : Fin t.val → Bool × X) (m : Fin M) :
    ∑' o : Bool × X, q.transition t past o.2 * q.choice m o.2 o.1 = 1 := by
  rw [tsum_prod', tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  exact PMF.tsum_coe _

private theorem tsum_histE_snoc (q : ModelData X M T) {n : ℕ} (hn : 0 < n) (hnT : n + 1 ≤ T)
    (h : Fin n → Bool × X) :
    ∑' o, histE (Nat.succ_pos n) (truncateModel X M T (n + 1) hnT q) (Fin.snoc h o) =
      histE hn (truncateModel X M T n (Nat.le_of_succ_le hnT) q) h := by
  unfold histE
  rw [Summable.tsum_finsetSum fun m _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [termE_snoc q hn hnT m h, ENNReal.tsum_mul_left]
  rw [tsum_trans_choice q ⟨n, hnT⟩ h m, mul_one]

/-! ### Step 3: prefix laws are marginals -/

private theorem histE_append (q : ModelData X M T) :
    ∀ (k n : ℕ) (hn : 0 < n) (hnk : n + k ≤ T) (h : Fin n → Bool × X),
      histE hn (truncateModel X M T n (le_trans (Nat.le_add_right n k) hnk) q) h =
        ∑' tail : Fin k → Bool × X,
          histE (Nat.lt_of_lt_of_le hn (Nat.le_add_right n k))
            (truncateModel X M T (n + k) hnk q) (Fin.append h tail)
  | 0, n, hn, hnk, h => by
      rw [tsum_eq_single default fun b hb => absurd (Subsingleton.elim b default) hb]
      have happ : Fin.append h (default : Fin 0 → Bool × X) = h :=
        funext fun i => Fin.append_left h _ i
      rw [happ]
      rfl
  | k + 1, n, hn, hnk, h => by
      rw [← (Fin.snocEquiv fun _ => Bool × X).tsum_eq, tsum_prod', tsum_comm,
        histE_append q k n hn (by omega) h]
      refine tsum_congr fun tail => ?_
      simp only [Fin.snocEquiv_apply, Fin.append_snoc]
      exact (tsum_histE_snoc q (n := n + k) (by omega) hnk (Fin.append h tail)).symm

private theorem appendHistory_eq_append {S k : ℕ} (hST : S ≤ S + k) (h : Fin S → Bool × X)
    (tail : Fin (S + k - S) → Bool × X) :
    appendHistory X (S + k) S hST h tail =
      Fin.append h (tail ∘ (finCongr (Nat.add_sub_cancel_left S k)).symm) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · have e : Fin.cast (Nat.add_sub_of_le hST).symm (Fin.castAdd k i) =
        Fin.castAdd (S + k - S) i := Fin.ext rfl
    simp only [appendHistory, e, Fin.addCases_left, Fin.append_left]
  · have e : Fin.cast (Nat.add_sub_of_le hST).symm (Fin.natAdd S j) =
        Fin.natAdd S ((finCongr (Nat.add_sub_cancel_left S k)).symm j) := Fin.ext (by simp)
    simp only [appendHistory, e, Fin.addCases_right, Fin.append_right, Function.comp_apply]

private theorem prefix_marginal_aux {S : ℕ} (hS : 0 < S) (hST : S ≤ T) (q : ModelData X M T)
    (h : Fin S → Bool × X) :
    histE hS (truncateModel X M T S hST q) h =
      ∑' tail : Fin (T - S) → Bool × X,
        histE (lt_of_lt_of_le hS hST) q (appendHistory X T S hST h tail) := by
  obtain ⟨k, rfl⟩ : ∃ k, T = S + k := ⟨T - S, (Nat.add_sub_of_le hST).symm⟩
  rw [histE_append q k S hS le_rfl h,
    ← ((finCongr (Nat.add_sub_cancel_left S k)).arrowCongr (Equiv.refl (Bool × X))).tsum_eq]
  refine tsum_congr fun tail => ?_
  rw [appendHistory_eq_append hST h tail]
  rfl

/-! ### The real laws -/

-- The real history law of the bundle.
private def histR (hT : 0 < T) (q : ModelData X M T) (h : Fin T → Bool × X) : ℝ :=
  ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
    ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t

-- The real adjusted law of the bundle.
private def adjR (hT : 0 < T) (q : ModelData X M T) (h : Fin T → Bool × X) : ℝ :=
  histR hT q h / ∏ t, transitionFactor X M T q h t

private theorem histR_eq (hT : 0 < T) (q : ModelData X M T) (h : Fin T → Bool × X) :
    histR hT q h = (histE hT q h).toReal :=
  hist_eq_toReal hT q h

private theorem adjR_eq (hT : 0 < T) (q : ModelData X M T) (hq : IsBaseline X M T q)
    (h : Fin T → Bool × X) : adjR hT q h = choiceMixture X M T hT q h :=
  adjusted_eq_choiceMixture hT q hq h

private theorem prefix_marginal_real {S : ℕ} (hS : 0 < S) (hST : S ≤ T) (q : ModelData X M T)
    (h : Fin S → Bool × X) :
    histR hS (truncateModel X M T S hST q) h =
      ∑' tail : Fin (T - S) → Bool × X,
        histR (lt_of_lt_of_le hS hST) q (appendHistory X T S hST h tail) := by
  simp only [histR_eq]
  rw [← ENNReal.tsum_toReal_eq fun _ => histE_ne_top _ _ _, prefix_marginal_aux hS hST q h]

/-! ### Step 4: transitions are conditional state probabilities -/

private theorem sum_choice (q : ModelData X M T) (m : Fin M) (x : X) :
    ∑ a : Bool, q.choice m x a = 1 := by
  have h := PMF.tsum_coe (q.choice m x)
  rwa [tsum_fintype] at h

private theorem sum_histE_snoc (q : ModelData X M T) {n : ℕ} (hn : 0 < n) (hnT : n + 1 ≤ T)
    (h : Fin n → Bool × X) (x : X) :
    ∑ a : Bool, histE (Nat.succ_pos n) (truncateModel X M T (n + 1) hnT q) (Fin.snoc h (a, x)) =
      q.transition ⟨n, hnT⟩ h x *
        histE hn (truncateModel X M T n (Nat.le_of_succ_le hnT) q) h := by
  unfold histE
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [termE_snoc q hn hnT m h]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_choice, mul_one, mul_comm]

private theorem transition_observable_real (q : ModelData X M T) (t : Fin T) (ht : 0 < t.val)
    (past : Fin t.val → Bool × X) (x : X)
    (hpos : 0 < histR ht (truncateModel X M T t.val (Nat.le_of_lt t.isLt) q) past) :
    (q.transition t past x).toReal =
      (∑ a : Bool, histR (Nat.succ_pos t.val)
          (truncateModel X M T (t.val + 1) (Nat.succ_le_of_lt t.isLt) q)
          (Fin.snoc past (a, x))) /
        histR ht (truncateModel X M T t.val (Nat.le_of_lt t.isLt) q) past := by
  simp only [histR_eq] at hpos ⊢
  rw [← ENNReal.toReal_sum fun a _ => histE_ne_top _ _ _, sum_histE_snoc q ht t.isLt past x,
    ENNReal.toReal_mul, mul_div_assoc, div_self hpos.ne', mul_one]

/-! ### Step 5: the three-period observables -/

private theorem sum_choice_toReal (q : ModelData X M T) (m : Fin M) (x : X) :
    ∑ a : Bool, (q.choice m x a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _, sum_choice, ENNReal.toReal_one]

private theorem summable_initial_toReal (q : ModelData X M T) (m : Fin M) :
    Summable fun o => (q.initial m o).toReal :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem tsum_initial_toReal (q : ModelData X M T) (m : Fin M) :
    ∑' o, (q.initial m o).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun o => PMF.apply_ne_top _ _, PMF.tsum_coe, ENNReal.toReal_one]

-- Summing the initial observation out of a type mixture.
private theorem tsum_mixture_initial (q : ModelData X M T) (c : Fin M → ℝ) :
    ∑' o, ∑ m, (q.weights m).toReal * (q.initial m o).toReal * c m =
      ∑ m, (q.weights m).toReal * c m := by
  rw [Summable.tsum_finsetSum fun m _ => ((summable_initial_toReal q m).mul_left _).mul_right _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_initial_toReal, mul_one]

/-- **Truncation keeps the baseline assumptions.** Let $X$ be a set of states and let $M$ and $T$
be natural numbers. A model with $M$ types and $T$ periods, numbered from $0$, consists of type
probabilities $\pi_1, \dots, \pi_M$; for each type, a law of the action in $\{0, 1\}$ and the state
in $X$ of period $0$; for each type and state, a law of the action chosen at that state; and for
each period $t$, a law of the state of period $t$ given the actions and states of the periods
before it. The model meets the baseline assumptions (`IsBaseline`) when $M > 0$, $T > 0$, every
$\pi_m$ is positive, every state has positive probability in every period $t \ge 1$ given every
history of the periods before it, and there is a kernel $K$, assigning a law on $X$ to each pair
of an action and a state, such that in every period $t \ge 1$ the law of the state given the
periods before it is $K$ at the action and the state of period $t - 1$.

Let $S$ be a natural number with $0 < S \le T$. If a model with $M$ types and $T$ periods meets the
baseline assumptions, then so does its restriction to its first $S$ periods (`truncateModel`): the
model with $M$ types and $S$ periods that has the same type probabilities, period-$0$ laws and
choice laws, and the state laws of the periods $t < S$. The hypothesis $S > 0$ cannot be dropped,
since a model with no periods does not meet the baseline assumptions.

Source: derived here. -/
theorem isBaseline_truncateModel {S : ℕ} (hS : 0 < S) (hST : S ≤ T) (q : ModelData X M T)
    (hq : IsBaseline X M T q) : IsBaseline X M S (truncateModel X M T S hST q) := by
  obtain ⟨hM, -, hw, htr, K, hK⟩ := hq
  exact ⟨hM, hS, hw, fun t ht past x => htr ⟨t.val, lt_of_lt_of_le t.isLt hST⟩ ht past x, K,
    fun t ht past => hK ⟨t.val, lt_of_lt_of_le t.isLt hST⟩ ht past⟩

private theorem choiceMixture_one (q : ModelData X M 1) (o₀ : Bool × X) :
    choiceMixture X M 1 (by decide) q ![o₀] =
      ∑ m, (q.weights m).toReal * (q.initial m o₀).toReal := by
  simp [choiceMixture, choiceFactor]

private theorem choiceMixture_two (q : ModelData X M 2) (o₀ o₁ : Bool × X) :
    choiceMixture X M 2 (by decide) q ![o₀, o₁] =
      ∑ m, (q.weights m).toReal * (q.initial m o₀).toReal * (q.choice m o₁.2 o₁.1).toReal := by
  simp [choiceMixture, choiceFactor, Fin.prod_univ_two]

private theorem choiceMixture_three (q : ModelData X M 3) (o₀ o₁ o₂ : Bool × X) :
    choiceMixture X M 3 (by decide) q ![o₀, o₁, o₂] =
      ∑ m, (q.weights m).toReal * (q.initial m o₀).toReal *
        ((q.choice m o₁.2 o₁.1).toReal * (q.choice m o₂.2 o₂.1).toReal) := by
  simp [choiceMixture, choiceFactor, Fin.prod_univ_three, mul_assoc]

end Proofs

/-- **Baseline finite mixture model of dynamic discrete choices.** The bundle specifies
the baseline model class and its history law, adjusted law, parameter notation,
observable functions and matrices, and nonparametric identification predicate by the
equations in `BaselineFiniteMixtureModel`.

For every positive number `M` of types and positive period count `T`, the primitives are normalized
PMFs: positive mixing weights, initial joint laws on `Bool × X`, state-only type-specific choices,
and one strictly positive transition kernel shared by all types and all periods after the first,
depending only on the immediately preceding action-state pair. The discrete space `X` need not be
finite. Periods are zero-based, `true` means action `1`, and the period-zero factors are `1`,
including the empty-product convention for `T = 1`.

The history law is `Σₘ πₘ p*ᵐ(a₁,x₁) Πₜ₌₂ᵀ fₜ(xₜ | h<t) Pᵐ(aₜ | xₜ)`.
The adjusted law divides by the transition product; on baseline models it is
`Σₘ πₘ p*ᵐ(a₁,x₁) Πₜ₌₂ᵀ Pᵐ(aₜ | xₜ)`, and it is zero on histories of probability
zero. Prefix laws are marginals of the full observed law, and transitions are its
conditional state probabilities on positive-probability preceding histories.

Here `λ*ᵐₓ = p*ᵐ(1,x)`, `λᵐₓ = Pᵐ(1 | x)`, `V = diag(π)`, `Dₖ = diag(λ*ₖ)`, and
row `m` of `L` is `(1, λᵐξ₁, …, λᵐξ₍M₋₁₎)`. For three-period models,
`F*ₖₓᵧ = Σₘ πₘ λ*ᵐₖ λᵐₓ λᵐᵧ` is the adjusted all-ones history probability;
`Fₓᵧ = Σₘ πₘ λᵐₓ λᵐᵧ` sums the adjusted history law
over both initial actions and all initial states, with the two later actions fixed at one.
`F*ₖₓ = Σₘ πₘ λ*ᵐₖ λᵐₓ` and `F*ₖ = Σₘ πₘ λ*ᵐₖ` are adjusted
two- and one-period prefix probabilities. They are also action marginals of the
adjusted three-period law with omitted-period states fixed. `Fₓ = Σₘ πₘ λᵐₓ`
sums the adjusted two-period prefix over the initial observation; equivalently it
sums the adjusted triple over that observation and the last action at a fixed
last state. State sums use `tsum`; no summation over a fixed later state is implied.

The observable matrices have blocks `(1, Fξⱼ; Fξᵢ, Fξᵢξⱼ)` and
`(F*ₖ, F*ₖξⱼ; F*ₖξᵢ, F*ₖξᵢξⱼ)`, indexed by `none` and `some j` with
`j : Fin (M - 1)`. For baseline models this gives `M` indices. Identification means
that every baseline model with the same `M`, `T`, and observed history law has
the same `(weights, initial, choice)` under one common permutation of types.

Source: H. Kasahara and K. Shimotsu, "Nonparametric identification of finite mixture
models of dynamic discrete choices", Econometrica 77(1):135–175 (2009), Section 2,
the definition of nonparametric identification, Assumption 1, equations (8)–(17).
https://doi.org/10.3982/ECTA6763 -/
def baselineFiniteMixtureModel (X : Type*) (M : ℕ) :
    BaselineFiniteMixtureModel X M where
  models T := {q | IsBaseline X M T q}
  models_iff _ _ := Iff.rfl
  historyProbability T hT q h :=
    ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
      ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t
  historyProbability_eq _ _ _ _ := rfl
  adjustedProbability T hT q h :=
    (∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
        ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t) /
      ∏ t, transitionFactor X M T q h t
  adjustedProbability_eq _ _ _ _ := rfl
  adjustedProbability_eq_choiceMixture T hT q hq h := by
    exact adjR_eq hT q hq h
  adjustedProbability_zero T hT q h h0 := by
    change histR hT q h / ∏ t, transitionFactor X M T q h t = 0
    rw [show histR hT q h = 0 from h0, zero_div]
  prefix_marginal T S hS hST q _ h := by
    exact prefix_marginal_real hS hST q h
  transition_observable T q _ t ht past x hpos := by
    exact transition_observable_real q t ht past x hpos
  lambdaStar _ q m x := (q.initial m (true, x)).toReal
  lambdaStar_eq _ _ _ _ := rfl
  lambda _ q m x := (q.choice m x true).toReal
  lambda_eq _ _ _ _ := rfl
  V _ q := Matrix.diagonal fun m => (q.weights m).toReal
  V_eq _ _ := rfl
  D _ q k := Matrix.diagonal fun m => (q.initial m (true, k)).toReal
  D_eq _ _ _ := rfl
  L _ q ξ m j := match j with
    | none => 1
    | some i => (q.choice m (ξ i) true).toReal
  L_eq _ _ _ _ j := by cases j <;> rfl
  FStarTriple q k x y := ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
    (q.choice m x true).toReal * (q.choice m y true).toReal
  FStarTriple_eq _ _ _ _ := rfl
  FStarTriple_observable q hq k x y := by
    change _ = adjR _ q ![(true, k), (true, x), (true, y)]
    rw [adjR_eq _ q hq, choiceMixture_three]
    exact Finset.sum_congr rfl fun m _ => by ring
  FPair q x y := ∑ m, (q.weights m).toReal * (q.choice m x true).toReal *
    (q.choice m y true).toReal
  FPair_eq _ _ _ := rfl
  FPair_marginal q hq x y := by
    change _ = ∑' o, adjR _ q ![o, (true, x), (true, y)]
    simp_rw [adjR_eq _ q hq, choiceMixture_three]
    rw [tsum_mixture_initial q fun m => (q.choice m x true).toReal * (q.choice m y true).toReal]
    exact Finset.sum_congr rfl fun m _ => by ring
  FStarPair q k x := ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
    (q.choice m x true).toReal
  FStarPair_eq _ _ _ := rfl
  FStarPair_truncated q hq k x := by
    change _ = adjR _ (truncateModel X M 3 2 (by decide) q) ![(true, k), (true, x)]
    rw [adjR_eq _ _ (isBaseline_truncateModel (by decide) _ q hq), choiceMixture_two]
    rfl
  FStarPair_marginal q hq k x y := by
    change _ = ∑ a : Bool, adjR _ q ![(true, k), (true, x), (a, y)]
    simp_rw [adjR_eq _ q hq, choiceMixture_three]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← Finset.mul_sum, sum_choice_toReal, mul_one]
  FStar q k := ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal
  FStar_eq _ _ := rfl
  FStar_truncated q hq k := by
    change _ = adjR _ (truncateModel X M 3 1 (by decide) q) ![(true, k)]
    rw [adjR_eq _ _ (isBaseline_truncateModel (by decide) _ q hq), choiceMixture_one]
    rfl
  FStar_marginal q hq k x y := by
    change _ = ∑ a : Bool, ∑ b : Bool, adjR _ q ![(true, k), (a, x), (b, y)]
    simp_rw [adjR_eq _ q hq, choiceMixture_three]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))
      (t := (Finset.univ : Finset (Fin M)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← Finset.mul_sum, sum_choice_toReal, mul_one]
  F q x := ∑ m, (q.weights m).toReal * (q.choice m x true).toReal
  F_eq _ _ := rfl
  F_truncated_marginal q hq x := by
    change _ = ∑' o, adjR _ (truncateModel X M 3 2 (by decide) q) ![o, (true, x)]
    have hq₂ : IsBaseline X M 2 (truncateModel X M 3 2 (by decide) q) :=
      isBaseline_truncateModel (by decide) _ q hq
    simp_rw [adjR_eq _ _ hq₂, choiceMixture_two]
    exact (tsum_mixture_initial (truncateModel X M 3 2 (by decide) q)
      fun m => (q.choice m x true).toReal).symm
  F_marginal q hq x y := by
    change _ = ∑' o, ∑ a : Bool, adjR _ q ![o, (true, x), (a, y)]
    simp_rw [adjR_eq _ q hq, choiceMixture_three]
    have key : ∀ o : Bool × X, ∑ a : Bool, ∑ m, (q.weights m).toReal * (q.initial m o).toReal *
        ((q.choice m x true).toReal * (q.choice m y a).toReal) =
        ∑ m, (q.weights m).toReal * (q.initial m o).toReal * (q.choice m x true).toReal := by
      intro o
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [← Finset.mul_sum, sum_choice_toReal, mul_one]
    simp_rw [key]
    exact (tsum_mixture_initial q fun m => (q.choice m x true).toReal).symm
  observableMatrix q ξ i j := match i, j with
    | none, none => 1
    | none, some j => ∑ m, (q.weights m).toReal * (q.choice m (ξ j) true).toReal
    | some i, none => ∑ m, (q.weights m).toReal * (q.choice m (ξ i) true).toReal
    | some i, some j => ∑ m, (q.weights m).toReal * (q.choice m (ξ i) true).toReal *
        (q.choice m (ξ j) true).toReal
  observableMatrix_eq _ _ i j := by cases i <;> cases j <;> rfl
  initialObservableMatrix q ξ k i j := match i, j with
    | none, none => ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal
    | none, some j => ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
        (q.choice m (ξ j) true).toReal
    | some i, none => ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
        (q.choice m (ξ i) true).toReal
    | some i, some j => ∑ m, (q.weights m).toReal * (q.initial m (true, k)).toReal *
        (q.choice m (ξ i) true).toReal * (q.choice m (ξ j) true).toReal
  initialObservableMatrix_eq _ _ _ i j := by cases i <;> cases j <;> rfl
  ParametersIdentified T hT q :=
    q ∈ {q | IsBaseline X M T q} ∧ ∀ q' : ModelData X M T, q' ∈ {q | IsBaseline X M T q} →
      (∀ h, ∑ m, (q'.weights m).toReal * (q'.initial m (h ⟨0, hT⟩)).toReal *
          ∏ t, transitionFactor X M T q' h t * choiceFactor X M T q' m h t =
        ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
          ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t) →
      ∃ σ : Equiv.Perm (Fin M), ∀ m,
        q'.weights m = q.weights (σ m) ∧
        q'.initial m = q.initial (σ m) ∧ q'.choice m = q.choice (σ m)
  ParametersIdentified_iff _ _ _ := Iff.rfl

end WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices
