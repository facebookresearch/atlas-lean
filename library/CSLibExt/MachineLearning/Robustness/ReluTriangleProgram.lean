/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Backpropagation
public import CSLibExt.MachineLearning.Robustness.ReluTriangleRelaxation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Triangle relaxation of a ReLU verification objective

The network has `h + 2` affine layers. The last layer has a pre-activation
but no ReLU. Bounds are fixed before the optimization variables are chosen.
-/

@[expose] public section

noncomputable section

namespace Cslib.MachineLearning.Robustness.ReluTriangleProgram

open Set Backpropagation

/-- A predicate on real vectors given by finitely many linear inequalities.
There is no sign restriction on the variables. -/
def FiniteHalfspaces {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → Prop) : Prop :=
  ∃ S : Set ((E →ₗ[ℝ] ℝ) × ℝ), S.Finite ∧ ∀ x, P x ↔ ∀ c ∈ S, c.1 x ≤ c.2

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P Q : E → Prop}

private theorem cut (f : E →ₗ[ℝ] ℝ) (b : ℝ) : FiniteHalfspaces (fun x => f x ≤ b) :=
  ⟨{(f, b)}, finite_singleton _, by simp⟩

private theorem lowerCut (f : E →ₗ[ℝ] ℝ) (b : ℝ) : FiniteHalfspaces (fun x => b ≤ f x) :=
  ⟨{(-f, -b)}, finite_singleton _, by simp⟩

private theorem both (hp : FiniteHalfspaces P) (hq : FiniteHalfspaces Q) :
    FiniteHalfspaces (fun x => P x ∧ Q x) := by
  obtain ⟨S, hs, h⟩ := hp
  obtain ⟨T, ht, g⟩ := hq
  exact ⟨S ∪ T, hs.union ht, fun x => by simp only [h, g, Set.forall_mem_union]⟩

private theorem allCuts {ι : Type*} [Finite ι] {R : ι → E → Prop}
    (hr : ∀ i, FiniteHalfspaces (R i)) : FiniteHalfspaces (fun x => ∀ i, R i x) := by
  unfold FiniteHalfspaces at hr
  choose S hs h using hr
  exact ⟨⋃ i, S i, finite_iUnion hs, fun x => by simp only [h, Set.forall_mem_iUnion]⟩

private theorem equation (f : E →ₗ[ℝ] ℝ) (b : ℝ) : FiniteHalfspaces (fun x => f x = b) := by
  simpa only [le_antisymm_iff] using both (cut f b) (lowerCut f b)

end

/-- The hidden pair `(t, s)` consists of a bounded pre-activation and its
relaxed activation. At upper endpoint zero the activation must be zero.

Source: H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, A convex relaxation barrier
to tight robustness verification of neural networks, NeurIPS 2019, proceedings version
https://proceedings.neurips.cc/paper_files/paper/2019/file/246a3c5544feb054f3ea718f61adfa16-Paper.pdf,
Section 3, problem (C) and equations (3), (4), and (6). (not read; unverified) -/
def Triangle (l u t s : ℝ) : Prop :=
  t ∈ Icc l u ∧
    if u ≤ 0 then s = 0
    else if 0 ≤ l then s = t
    else 0 ≤ s ∧ t ≤ s ∧ s ≤ u / (u - l) * (t - l)

private theorem triangle_cuts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l u : ℝ) (t s : E →ₗ[ℝ] ℝ) : FiniteHalfspaces (fun x => Triangle l u (t x) (s x)) := by
  unfold Triangle
  refine both (both (lowerCut t l) (cut t u)) ?_
  by_cases hu : u ≤ 0
  · simpa only [ite_eq_left hu] using equation s 0
  by_cases hl : 0 ≤ l
  · simpa only [ite_eq_right hu, ite_eq_left hl, LinearMap.sub_apply, sub_eq_zero] using
      equation (s - t) 0
  let a := u / (u - l)
  have h := both (lowerCut s 0) (both (cut (t - s) 0) (cut (s - a • t) (-(a * l))))
  have aux (x y z : ℝ) : x - y ≤ -z ↔ x ≤ y - z := by
    constructor <;> intro hxy <;> linarith
  simpa only [ite_eq_right hu, ite_eq_right hl, LinearMap.sub_apply, sub_nonpos,
    LinearMap.smul_apply, smul_eq_mul, aux, a, mul_sub] using h

/-- In the unstable case the constraint is the convex hull of the ReLU
graph, with the prescribed interval retained explicitly. This uses
`convexHull_reluGraph_eq_triangle`. -/
theorem triangle_iff_mem_convexHull {l u : ℝ} (hl : l < 0) (hu : 0 < u) (t s : ℝ) :
    Triangle l u t s ↔ t ∈ Icc l u ∧
      (t, s) ∈ convexHull ℝ ((Icc l u).graphOn fun z => max z 0) := by
  rw [(convexHull_reluGraph_eq_triangle hl hu).1]
  simp [Triangle, not_le.mpr hl, not_le.mpr hu]

private theorem triangle_exact {l u t : ℝ} (ht : t ∈ Icc l u) :
    Triangle l u t (max t 0) := by
  by_cases hu : u ≤ 0
  · exact ⟨ht, by rw [ite_eq_left hu, max_eq_right (ht.2.trans hu)]⟩
  by_cases hl : 0 ≤ l
  · exact ⟨ht, by rw [ite_eq_right hu, ite_eq_left hl, max_eq_left (hl.trans ht.1)]⟩
  exact (triangle_iff_mem_convexHull (lt_of_not_ge hl) (lt_of_not_ge hu) _ _).mpr
    ⟨ht, subset_convexHull ℝ _ ⟨t, ht, rfl⟩⟩

/-- A vector of width `d i`. -/
abbrev Vec (d : ℕ → ℕ) (i : ℕ) := Fin (d i) → ℝ

/-- The activation variables, from the input to the last hidden layer. -/
abbrev Activations (d : ℕ → ℕ) (h : ℕ) := (i : Fin (h + 2)) → Vec d i

/-- All real optimization variables. At index `i` the first family contains
the activation at layer `i`, and the second the pre-activation at layer `i + 1`. -/
abbrev Variables (d : ℕ → ℕ) (h : ℕ) :=
  Activations d h × ((i : Fin (h + 2)) → Vec d (i.val + 1))

/-- A network with `h + 2` affine layers of positive widths, a nonempty
compact convex input set and a linear objective on the output.
Positive widths and convexity are part of the problem specification
even though attainment uses only compactness and nonemptiness of the input
set together with the affine equations and sound hidden bounds.

Source: H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, A convex relaxation barrier
to tight robustness verification of neural networks, NeurIPS 2019, proceedings version
https://proceedings.neurips.cc/paper_files/paper/2019/file/246a3c5544feb054f3ea718f61adfa16-Paper.pdf,
Section 3, problem (C) and equations (3), (4), and (6). (not read; unverified) -/
structure Model (d : ℕ → ℕ) (h : ℕ) where
  /-- All widths through the output are positive. -/
  width_pos : ∀ i ≤ h + 2, 0 < d i
  /-- The matrix at index `i` takes layer `i` to layer `i + 1`. -/
  W : (i : Fin (h + 2)) → Matrix (Fin (d (i.val + 1))) (Fin (d i)) ℝ
  /-- Biases of the successive affine maps. -/
  b : (i : Fin (h + 2)) → Vec d (i.val + 1)
  /-- Permitted inputs. -/
  K : Set (Vec d 0)
  /-- There is at least one input. -/
  nonempty : K.Nonempty
  /-- The input set is compact. -/
  compact : IsCompact K
  /-- The input set is convex. -/
  convex : Convex ℝ K
  /-- Coefficients of the verification objective. -/
  c : Vec d (h + 2)

variable {d : ℕ → ℕ} {h : ℕ} (M : Model d h)

/-- All pre-activations, including the final output, from the given activations. -/
def Model.preact (a : Activations d h) (i : Fin (h + 2)) : Vec d (i.val + 1) :=
  (M.W i).mulVec (a i) + M.b i

/-- Exact evaluations on the input set. Each hidden activation is the
coordinatewise ReLU of the corresponding pre-activation. -/
def Model.Exact (v : Variables d h) : Prop :=
  v.1 0 ∈ M.K ∧ v.2 = M.preact v.1 ∧
    ∀ (i : Fin (h + 1)) j, v.1 i.succ j = max (v.2 i.castSucc j) 0

/-- The output is the final pre-activation, without a ReLU. -/
def output (v : Variables d h) : Vec d (h + 2) := v.2 (Fin.last (h + 1))

/-- Finite real bounds certified on every exact evaluation on the input set. -/
structure Bounds where
  /-- Lower pre-activation bounds at hidden layers. -/
  lower : (i : Fin (h + 1)) → Vec d (i.val + 1)
  /-- Upper pre-activation bounds at hidden layers. -/
  upper : (i : Fin (h + 1)) → Vec d (i.val + 1)
  /-- Every interval is ordered. -/
  ordered : ∀ i, lower i ≤ upper i
  /-- Every exact hidden pre-activation lies in its interval. -/
  sound : ∀ v, M.Exact v → ∀ i j, v.2 i.castSucc j ∈ Icc (lower i j) (upper i j)

variable {M} (B : Bounds M)

/-- Retain the input set, all affine equations and the bounded triangle
constraint at each hidden coordinate.

Source: H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, A convex relaxation barrier
to tight robustness verification of neural networks, NeurIPS 2019, proceedings version
https://proceedings.neurips.cc/paper_files/paper/2019/file/246a3c5544feb054f3ea718f61adfa16-Paper.pdf,
Section 3, problem (C) and equations (3), (4), and (6). (not read; unverified) -/
def Bounds.Feasible (v : Variables d h) : Prop :=
  v.1 0 ∈ M.K ∧ v.2 = M.preact v.1 ∧
    ∀ (i : Fin (h + 1)) j, Triangle (B.lower i j) (B.upper i j) (v.2 i.castSucc j) (v.1 i.succ j)

/-- Every exact assignment satisfies the triangle relaxation with sound bounds. -/
theorem Model.Exact.feasible {v : Variables d h} (he : M.Exact v) : B.Feasible v := by
  refine ⟨he.1, he.2.1, fun i j => ?_⟩
  rw [he.2.2 i j]
  exact triangle_exact (B.sound v he i j)

/-- The objective is the dot product of the coefficient vector with the
output pre-activation. -/
def Model.objective (M : Model d h) : Variables d h →ₗ[ℝ] ℝ where
  toFun v := M.c ⬝ᵥ output v
  map_add' x y := dotProduct_add M.c (output x) (output y)
  map_smul' r v := dotProduct_smul r M.c (output v)

/-- The triangle verification value is the attained minimum of the
linear objective over all feasible layer assignments.

Source: H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, A convex relaxation barrier
to tight robustness verification of neural networks, NeurIPS 2019, proceedings version
https://proceedings.neurips.cc/paper_files/paper/2019/file/246a3c5544feb054f3ea718f61adfa16-Paper.pdf,
Section 3, problem (C) and equations (3), (4), and (6). (not read; unverified) -/
def Bounds.IsMinimum (r : ℝ) : Prop :=
  IsLeast (M.objective '' {v | B.Feasible v}) r

private theorem layers_finite : FiniteHalfspaces (fun v : Variables d h =>
    v.2 = M.preact v.1 ∧ ∀ (i : Fin (h + 1)) j,
      Triangle (B.lower i j) (B.upper i j) (v.2 i.castSucc j) (v.1 i.succ j)) := by
  apply both
  · have he (v : Variables d h) : v.2 = M.preact v.1 ↔
        ∀ i j, v.2 i j - (M.W i).mulVec (v.1 i) j = M.b i j := by
      simp only [Model.preact, funext_iff, Pi.add_apply, sub_eq_iff_eq_add']
    simp_rw [he]
    refine allCuts fun i => allCuts fun j => ?_
    let f : Variables d h →ₗ[ℝ] ℝ :=
      { toFun := fun v => v.2 i j - (M.W i).mulVec (v.1 i) j
        map_add' := by
          intro x y
          simp [Matrix.mulVec_add, sub_add_sub_comm]
        map_smul' := by
          intro r v
          simp [Matrix.mulVec_smul, mul_sub] }
    exact equation f (M.b i j)
  · refine allCuts fun i => allCuts fun j => ?_
    exact triangle_cuts (B.lower i j) (B.upper i j)
      ⟨⟨fun v : Variables d h => v.2 i.castSucc j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      ⟨⟨fun v : Variables d h => v.1 i.succ j, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- If the input set is given by finitely many linear inequalities, the
feasible assignments are also given by finitely many linear inequalities.
Together with `Model.objective`, this gives a linear program. -/
theorem Bounds.finiteHalfspaces (hK : FiniteHalfspaces (fun x => x ∈ M.K)) :
    FiniteHalfspaces B.Feasible := by
  refine both ?_ (layers_finite B)
  obtain ⟨S, hs, hS⟩ := hK
  let input : Variables d h →ₗ[ℝ] Vec d 0 :=
    ⟨⟨fun v => v.1 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let lift (c : (Vec d 0 →ₗ[ℝ] ℝ) × ℝ) := (c.1.comp input, c.2)
  refine ⟨lift '' S, hs.image _, fun v => ?_⟩
  rw [Set.forall_mem_image]
  exact hS (v.1 0)

/-- A closed box in the input coordinates has a finite inequality description. -/
theorem finiteHalfspaces_box {n : ℕ} (l u : Fin n → ℝ) :
    FiniteHalfspaces (fun x => x ∈ Icc l u) := by
  refine both (allCuts fun i => lowerCut (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) (l i))
    (allCuts fun i => cut (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u i))

/-- The same affine and hidden ReLU maps as a `Backpropagation.Net`.
Only the first `h + 2` layers are used. Later layers are extended by zero. -/
def Model.toNet (M : Model d h) : Net d where
  layer i x :=
    if hi : i < h + 2 then
      WithLp.toLp 2 fun j =>
        let z := (M.W ⟨i, hi⟩).mulVec x j + M.b ⟨i, hi⟩ j
        if i + 1 < h + 2 then max z 0 else z
    else 0

/-- Layer variables computed by the existing `Net.forward` pass on input `x`. -/
def Model.forwardValues (M : Model d h) (x : Vec d 0) : Variables d h :=
  let a : Activations d h := fun i => (M.toNet.forward i (WithLp.toLp 2 x)).ofLp
  (a, M.preact a)

/-- The forward pass on any allowed input gives an exact assignment. -/
theorem Model.exact_forwardValues (M : Model d h) {x : Vec d 0} (hx : x ∈ M.K) :
    M.Exact (M.forwardValues x) := by
  refine ⟨hx, rfl, fun i j => ?_⟩
  change M.toNet.forward (i.val + 1) (WithLp.toLp 2 x) j = _
  rw [Net.forward]
  simp only [toNet, dite_eq_left (show i.val < h + 2 from i.castSucc.isLt), WithLp.ofLp_toLp,
    ite_eq_left (show i.val + 1 < h + 2 from i.succ.isLt)]
  rfl

/-- The output pre-activation agrees with the final `Net.forward` value. -/
theorem Model.output_forwardValues (M : Model d h) (x : Vec d 0) :
    output (M.forwardValues x) = (M.toNet.forward (h + 2) (WithLp.toLp 2 x)).ofLp := by
  rw [Net.forward]
  simp only [toNet, dite_eq_left (Nat.lt_succ_self (h + 1)), WithLp.ofLp_toLp,
    ite_eq_right (lt_irrefl (h + 2))]
  rfl

private theorem closed_of_finite {P : Variables d h → Prop} (hp : FiniteHalfspaces P) :
    IsClosed {v | P v} := by
  obtain ⟨S, _, hS⟩ := hp
  have he : {v | P v} = ⋂ c ∈ S, {v | c.1 v ≤ c.2} := by
    ext v
    simp only [mem_ofPred_eq, hS, mem_iInter]
  rw [he]
  exact isClosed_biInter fun c _ =>
    isClosed_le c.1.continuous_of_finiteDimensional continuous_const

private theorem activation_range {l u t s : ℝ} (hs : Triangle l u t s) :
    s ∈ Icc 0 (max u 0) := by
  rcases hs with ⟨⟨hl, hu⟩, hs⟩
  split at hs
  · exact hs.symm ▸ ⟨le_rfl, le_max_right _ _⟩
  · split at hs
    · next h => exact hs.symm ▸ ⟨h.trans hl, hu.trans (le_max_left _ _)⟩
    · obtain ⟨h₀, _, h⟩ := hs
      have hp : 0 < u - l := by linarith
      refine ⟨h₀, h.trans (le_trans ?_ (le_max_left _ _))⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

private def region (i : Fin (h + 2)) : Set (Vec d i) :=
  Fin.cases M.K (fun k => Icc 0 (fun j => max (B.upper k j) 0)) i

/-- The set of feasible layer assignments is compact for a compact
input set and finite hidden bounds. -/
theorem Bounds.isCompact_feasible : IsCompact {v | B.Feasible v} := by
  have hr (i : Fin (h + 2)) : IsCompact (region B i) := by
    cases i using Fin.cases with
    | zero => exact M.compact
    | succ k => exact isCompact_Icc
  have hc : Continuous (fun a : Activations d h => (a, M.preact a)) := by
    refine continuous_id.prodMk (continuous_pi fun i => ?_)
    unfold Model.preact
    fun_prop
  apply ((isCompact_pi_infinite hr).image hc).of_isClosed_subset
  · exact (M.compact.isClosed.preimage (show Continuous (fun v : Variables d h => v.1 0)
      from (continuous_apply _).comp continuous_fst)).inter (closed_of_finite (layers_finite B))
  · intro v hv
    refine ⟨v.1, ?_, Prod.ext rfl hv.2.1.symm⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hv.1
    | succ k =>
      exact ⟨fun j => (activation_range (hv.2.2 k j)).1,
        fun j => (activation_range (hv.2.2 k j)).2⟩

/-- The verification objective attains its minimum for every such model
and every choice of sound bounds. -/
theorem Bounds.exists_minimum : ∃ r, B.IsMinimum r := by
  obtain ⟨x, hx⟩ := M.nonempty
  have hn : {v | B.Feasible v}.Nonempty :=
    ⟨M.forwardValues x, (M.exact_forwardValues hx).feasible B⟩
  exact (B.isCompact_feasible.image M.objective.continuous_of_finiteDimensional).exists_isLeast
    (hn.image _)

end Cslib.MachineLearning.Robustness.ReluTriangleProgram
