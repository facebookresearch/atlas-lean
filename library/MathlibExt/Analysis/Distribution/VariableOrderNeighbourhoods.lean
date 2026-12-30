/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

/-!
# Variable-order neighbourhoods of test functions

On each compact support step an admissible radius tests only finitely many derivative
orders. Normalizing those evaluations by the radius gives a bounded family of jets.
The LF universal property makes this evaluation map continuous. Its open unit ball is the
prescribed ball at zero: on a compact support, each derivative is tested on a closed set,
so its normalized norm attains its maximum there.

Conversely, differences of successive smooth cutoffs decompose each test function into a
finite sum. On each cutoff support, finitely many coordinate derivatives control a given
continuous seminorm. A single continuous radius enforces all these bounds: take the distance
from the zero section to the complement of an open tube with the prescribed local heights.
-/

@[expose] public section

namespace MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted

open scoped ContDiff Topology BoundedContinuousFunction NNReal
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

/-- A positive continuous radius on the open set, continuously extended by zero. -/
def IsAdmissibleRadius {r : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (ε : EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  Continuous ε ∧ (∀ x ∈ Ω, 0 < ε x) ∧ ∀ x ∉ Ω, ε x = 0

/-- The mixed partial derivative for a multi-index, evaluated on repeated coordinate vectors. -/
noncomputable def mixedPartial {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : Fin r → ℕ) (f : EuclideanSpace ℝ (Fin r) → F) :
    EuclideanSpace ℝ (Fin r) → F :=
  let directions := (List.finRange r).flatMap (fun i => List.replicate (α i) i)
  fun x => iteratedFDeriv ℝ directions.length f x
    (fun j => EuclideanSpace.single (directions.get j) (1 : ℝ))

/-- The ball testing partial derivatives through the point-dependent order `1 / ε x`. For test
functions `f` and `g` on `Ω`, `g` lies in `variableOrderBall Ω f ε` exactly when, for every
`x ∈ Ω` and every multi-index `α` of total order `∑ i, α i ≤ 1 / ε x`, the norm of the mixed
partial derivative `mixedPartial α (g - f)` at `x` is strictly less than `ε x`. -/
noncomputable def variableOrderBall {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (f : TestFunction Ω F ⊤) (ε : EuclideanSpace ℝ (Fin r) → ℝ) :
    Set (TestFunction Ω F ⊤) :=
  {g | ∀ x ∈ Ω, ∀ α : Fin r → ℕ, (∑ i, α i : ℕ) ≤ (1 / ε x : ℝ) →
    ‖mixedPartial α (fun y => g y - f y) x‖ < ε x}

/-- Bundle the prerequisite predicate using Mathlib's test-function space. -/
def ofIsTestFunctionOn {r : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (f : EuclideanSpace ℝ (Fin r) → ℝ) (hf : IsTestFunctionOn Ω f) :
    TestFunction Ω ℝ ⊤ :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩

end MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted

end

namespace MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted

open Set TopologicalSpace Function
open scoped ContDiff Topology BoundedContinuousFunction NNReal

set_option autoImplicit false

private abbrev Euc (r : ℕ) : Type := EuclideanSpace ℝ (Fin r)

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens (Euc r)} {ε : Euc r → ℝ}

private def directions (α : Fin r → ℕ) :=
  (List.finRange r).flatMap fun i => List.replicate (α i) i

private theorem partial_bound (α : Fin r → ℕ) (g : Euc r → F) (x : Euc r) :
    ‖mixedPartial α g x‖ ≤ ‖iteratedFDeriv ℝ (directions α).length g x‖ := by
  let v : Fin (directions α).length → Euc r := fun j =>
    EuclideanSpace.single ((directions α).get j) 1
  change ‖(iteratedFDeriv ℝ (directions α).length g x) v‖ ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ (directions α).length g x‖ * ∏ i, ‖v i‖ :=
      (iteratedFDeriv ℝ (directions α).length g x).le_opNorm v
    _ = _ := by simp [v]

private theorem partial_continuous (α : Fin r → ℕ) (g : TestFunction Ω F ⊤) :
    Continuous (mixedPartial α g) := by
  have hc := g.contDiff.continuous_iteratedFDeriv (m := (directions α).length) (mod_cast le_top)
  let v : Fin (directions α).length → Euc r := fun j =>
    EuclideanSpace.single ((directions α).get j) 1
  exact (ContinuousMultilinearMap.uniformContinuous_eval_const
    (𝕜 := ℝ) (F := F) v).continuous.comp hc

private theorem partial_off (α : Fin r → ℕ) (g : Euc r → F) {x : Euc r} (hx : x ∉ tsupport g) :
    mixedPartial α g x = 0 := by
  have hz : iteratedFDeriv ℝ (directions α).length g x = 0 := by
    by_contra! hn
    exact hx (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := g) _ hn)
  change iteratedFDeriv ℝ (directions α).length g x _ = _
  rw [hz]; rfl

private noncomputable def partialLM (α : Fin r → ℕ) (x : Euc r) : TestFunction Ω F ⊤ →ₗ[ℝ] F where
  toFun g := mixedPartial α g x
  map_add' g h := by
    unfold mixedPartial
    rw [FunLike.coe_add, iteratedFDeriv_add_apply (g.contDiff.of_le (mod_cast le_top)).contDiffAt
      (h.contDiff.of_le (mod_cast le_top)).contDiffAt]
    rfl
  map_smul' c g := by
    unfold mixedPartial
    rw [FunLike.coe_smul, iteratedFDeriv_const_smul_apply
      (g.contDiff.of_le (mod_cast le_top)).contDiffAt]
    rfl

private structure Sample (Ω : Opens (Euc r)) (ε : Euc r → ℝ) where
  x : Euc r
  hx : x ∈ Ω
  α : Fin r → ℕ
  order_le : ((∑ i, α i : ℕ) : ℝ) ≤ 1 / ε x

private instance : TopologicalSpace (Sample Ω ε) := ⊥
private instance : DiscreteTopology (Sample Ω ε) := ⟨rfl⟩

private noncomputable def sampleValue (g : TestFunction Ω F ⊤) (j : Sample Ω ε) : F :=
  (ε j.x)⁻¹ • mixedPartial j.α g j.x

private theorem norm_sample (g : TestFunction Ω F ⊤)
    (j : Sample Ω ε) : ‖sampleValue g j‖ = ‖mixedPartial j.α g j.x‖ / ε j.x := by
  have h0 : 0 ≤ ε j.x := by
    by_contra h
    have h1 : 1 / ε j.x < 0 := one_div_neg.mpr (lt_of_not_ge h)
    have h2 : (0 : ℝ) ≤ ((∑ i, j.α i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [j.order_le]
  simp [sampleValue, norm_smul, abs_of_nonneg h0, div_eq_inv_mul]

private theorem compact_samples (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) {K : Set (Euc r)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ b > 0, ∃ s : Finset (Fin r → ℕ), ∀ j : Sample Ω ε, j.x ∈ K → b ≤ ε j.x ∧ j.α ∈ s := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, ∅, by simp⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hε.1.continuousOn
  have ha' := hε.2 a (hKΩ ha)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε a)
  let idx (v : Fin r → Fin (N + 1)) : Fin r → ℕ := fun i => v i
  refine ⟨ε a, ha', Finset.univ.image idx, fun j hj => ⟨hmin hj, ?_⟩⟩
  have hs : (∑ i, j.α i) ≤ N := by
    exact_mod_cast j.order_le.trans ((one_div_le_one_div_of_le ha' (hmin hj)).trans hN)
  have hi (i : Fin r) : j.α i ≤ N :=
    (Finset.single_le_sum (f := j.α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs
  exact Finset.mem_image.mpr ⟨fun i => ⟨j.α i, Nat.lt_succ_of_le (hi i)⟩, Finset.mem_univ _, rfl⟩

private theorem step_bound (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) (K : Compacts (Euc r))
    (hKΩ : (K : Set (Euc r)) ⊆ Ω) :
    ∃ s : Finset ℕ, ∃ C : ℝ≥0, ∀ g : ContDiffMapSupportedIn (Euc r) F ⊤ K,
      ∀ j : Sample Ω ε, ‖sampleValue (TestFunction.ofSupportedIn hKΩ g) j‖ ≤
        C * (s.sup (ContDiffMapSupportedIn.seminorm ℝ (Euc r) F ⊤ K)) g := by
  classical
  obtain ⟨b, hb, t, ht⟩ := compact_samples hε K.isCompact hKΩ
  let s := t.image fun α => (directions α).length
  let C : ℝ≥0 := ⟨b⁻¹, (inv_pos.mpr hb).le⟩
  refine ⟨s, C, fun g j => ?_⟩
  rw [norm_sample]
  by_cases hx : j.x ∈ K
  · obtain ⟨hbx, ha⟩ := ht j hx
    have hmem : (directions j.α).length ∈ s := Finset.mem_image_of_mem _ ha
    have h := partial_bound j.α (g : Euc r → F) j.x
    have h' := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      (i := (directions j.α).length) (f := g) (x := j.x)
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hb hbx)
      (h.trans (h'.trans (Finset.le_sup
        (f := ContDiffMapSupportedIn.seminorm ℝ (Euc r) F ⊤ K) hmem g)))
      (norm_nonneg _) (inv_pos.mpr hb).le
  · change ‖mixedPartial j.α (g : Euc r → F) j.x‖ / ε j.x ≤ _
    rw [partial_off _ (g : Euc r → F) (fun h => hx (g.tsupport_subset h)), norm_zero, zero_div]
    exact mul_nonneg C.2 (apply_nonneg _ _)

private theorem bounded_samples (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) (g : TestFunction Ω F ⊤) :
    ∃ C : ℝ, ∀ j : Sample Ω ε, ‖sampleValue g j‖ ≤ C := by
  let K : Compacts (Euc r) := ⟨tsupport g, g.hasCompactSupport⟩
  let f : ContDiffMapSupportedIn (Euc r) F ⊤ K := ⟨g, g.contDiff, fun _ hx =>
    image_eq_zero_of_notMem_tsupport hx⟩
  obtain ⟨s, C, h⟩ := step_bound (F := F) hε K g.tsupport_subset
  exact ⟨_, h f⟩

private noncomputable def jets (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) :
    TestFunction Ω F ⊤ →ₗ[ℝ] (Sample Ω ε →ᵇ F) where
  toFun g := ⟨⟨sampleValue g, continuous_of_discreteTopology⟩, by
    obtain ⟨C, hC⟩ := bounded_samples hε g
    exact ⟨C + C, fun i j => (dist_le_norm_add_norm _ _).trans (add_le_add (hC i) (hC j))⟩⟩
  map_add' g h := by
    ext j
    change (ε j.x)⁻¹ • partialLM j.α j.x (g + h) =
      (ε j.x)⁻¹ • partialLM j.α j.x g + (ε j.x)⁻¹ • partialLM j.α j.x h
    rw [map_add, smul_add]
  map_smul' c g := by
    ext j
    change (ε j.x)⁻¹ • partialLM j.α j.x (c • g) = c • ((ε j.x)⁻¹ • partialLM j.α j.x g)
    rw [map_smul, smul_comm]

private theorem jets_continuous (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) :
    Continuous (jets (F := F) hε) := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  let L := (jets (F := F) hε).comp (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  apply WithSeminorms.continuous_normedSpace_rng _
    (ContDiffMapSupportedIn.withSeminorms ℝ (Euc r) F ⊤ K) L
  obtain ⟨s, C, h⟩ := step_bound (F := F) hε K hK
  refine ⟨s, C, fun g => ?_⟩
  exact (BoundedContinuousFunction.norm_le (mul_nonneg C.2 (apply_nonneg _ _))).2 (h g)

private theorem uniform_strict (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) (g : TestFunction Ω F ⊤)
    (hg : ∀ j : Sample Ω ε, ‖mixedPartial j.α g j.x‖ < ε j.x) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ j : Sample Ω ε, ‖sampleValue g j‖ ≤ C := by
  classical
  let K := tsupport (g : Euc r → F)
  obtain ⟨_, _, s, hs⟩ := compact_samples hε g.hasCompactSupport g.tsupport_subset
  have hα (α : Fin r → ℕ) : ∃ C : ℝ, C < 1 ∧ ∀ j : Sample Ω ε,
      j.α = α → j.x ∈ K → ‖sampleValue g j‖ ≤ C := by
    let A := K ∩ {x : Euc r | ((∑ i, α i : ℕ) : ℝ) * ε x ≤ 1}
    have hc : IsCompact A := g.hasCompactSupport.inter_right
      (isClosed_le (continuous_const.mul hε.1) continuous_const)
    rcases A.eq_empty_or_nonempty with he | ha
    · refine ⟨0, zero_lt_one, fun j hj hx => ?_⟩
      have h : j.x ∈ A := ⟨hx, hj ▸ (le_div_iff₀ (hε.2 _ j.hx)).mp j.order_le⟩
      exact (he ▸ h : j.x ∈ (∅ : Set (Euc r))).elim
    let φ (x : Euc r) := ‖mixedPartial α g x‖ / ε x
    have hcφ : ContinuousOn φ A := (partial_continuous α g).norm.continuousOn.div
      hε.1.continuousOn (fun x hx => (hε.2 _ (g.tsupport_subset hx.1)).ne')
    obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ha hcφ
    have hxΩ := g.tsupport_subset hx.1
    let j₀ : Sample Ω ε := ⟨x, hxΩ, α, (le_div_iff₀ (hε.2 _ hxΩ)).2 hx.2⟩
    refine ⟨φ x, (div_lt_one (hε.2 _ hxΩ)).2 (hg j₀), fun j hj hxj => ?_⟩
    rw [norm_sample, hj]
    exact hmax ⟨hxj, hj ▸ (le_div_iff₀ (hε.2 _ j.hx)).mp j.order_le⟩
  have hfin (t : Finset (Fin r → ℕ)) : ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
      ∀ j : Sample Ω ε, j.α ∈ t → j.x ∈ K → ‖sampleValue g j‖ ≤ C := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, zero_lt_one, by simp⟩
    | insert a t _ ih =>
      obtain ⟨C, hC, hC', ht⟩ := ih
      obtain ⟨D, hD, ha⟩ := hα a
      refine ⟨max C D, hC.trans (le_max_left _ _), max_lt hC' hD, fun j hj hx => ?_⟩
      rcases Finset.mem_insert.mp hj with hj | hj
      · exact (ha j hj hx).trans (le_max_right _ _)
      · exact (ht j hj hx).trans (le_max_left _ _)
  obtain ⟨C, hC, hC', ht⟩ := hfin s
  refine ⟨C, hC, hC', fun j => ?_⟩
  by_cases hx : j.x ∈ K
  · exact ht j (hs j hx).2 hx
  · simpa [norm_sample, partial_off j.α (g : Euc r → F) hx] using hC

private theorem balls_open (hε : Continuous ε ∧ ∀ x ∈ Ω, 0 < ε x) (f : TestFunction Ω F ⊤) :
    IsOpen (variableOrderBall Ω f ε) := by
  have H : variableOrderBall Ω f ε = {g | ‖jets hε (g - f)‖ < 1} := by
    ext g
    constructor
    · intro hg
      obtain ⟨C, hC, hC', h⟩ := uniform_strict hε (g - f) (fun j => hg j.x j.hx j.α j.order_le)
      exact ((BoundedContinuousFunction.norm_le hC).2 h).trans_lt hC'
    · intro hg x hx α ha
      let j : Sample Ω ε := ⟨x, hx, α, ha⟩
      have h : ‖sampleValue (g - f) j‖ < 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm (jets hε (g - f)) j).trans_lt hg
      exact (div_lt_one (hε.2 x hx)).mp ((norm_sample (g - f) j) ▸ h)
  rw [H]
  exact isOpen_lt ((jets_continuous hε).comp (continuous_id.sub continuous_const)).norm
    continuous_const

private theorem center_mem (hε : ∀ x ∈ Ω, 0 < ε x) (f : TestFunction Ω F ⊤) :
    f ∈ variableOrderBall Ω f ε := by
  intro x hx α _
  have heq : (fun y => f y - f y) = ⇑(0 : TestFunction Ω F ⊤) := by ext; simp
  rw [heq]
  change ‖(partialLM α x : TestFunction Ω F ⊤ →ₗ[ℝ] F) 0‖ < ε x
  simpa only [map_zero, norm_zero] using hε x hx

open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)

-- A sequence of test functions that are eventually identically one near each compact set.
private theorem cutoff_sequence (Ω : Opens (Euc r)) :
    ∃ u : ℕ → TestFunction Ω ℝ ⊤, (∀ n x, 0 ≤ u n x) ∧
      ∀ K : Compacts (Euc r), (K : Set (Euc r)) ⊆ Ω →
        ∃ O : Set (Euc r), IsOpen O ∧ (K : Set (Euc r)) ⊆ O ∧
          ∃ N, ∀ n ≥ N, EqOn (u n) 1 O := by
  classical
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let A := CompactExhaustion.choice Ω
  let K (n : ℕ) : Set (Euc r) := Subtype.val '' (A n : Set Ω)
  have hK (n : ℕ) : IsCompact (K n) := (A.isCompact n).image continuous_subtype_val
  have hex (n : ℕ) : ∃ f : TestFunction Ω ℝ ⊤, (∀ x, 0 ≤ f x) ∧ EqOn f 1 (K n) := by
    have hU : K n ⊆ ⋃ _ : Unit, (Ω : Set (Euc r)) := by
      rintro x ⟨y, _, rfl⟩
      exact mem_iUnion.mpr ⟨(), y.property⟩
    obtain ⟨φ, hφ, hφΩ, hsum⟩ :=
      testFunction_partitionOfUnity (U := fun _ : Unit => Ω) (hK n) hU
    refine ⟨⟨φ (), (φ ()).contDiff, (φ ()).hasCompactSupport, hφΩ ()⟩, hφ (), fun x hx => ?_⟩
    simpa using hsum x hx
  choose u hu h1 using hex
  refine ⟨u, hu, fun L hL => ?_⟩
  let L' : Set Ω := Subtype.val ⁻¹' (L : Set (Euc r))
  let φ (z : L) : Ω := ⟨z, hL z.2⟩
  have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
  have hL' : L' = range φ := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.property
  have hc : IsCompact L' := hL' ▸ isCompact_range hφ
  obtain ⟨N, hN⟩ := A.exists_superset_of_isCompact hc
  let O : Set (Euc r) := Subtype.val '' interior (A (N + 1) : Set Ω)
  refine ⟨O, Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior, ?_, N + 1, fun n hn => ?_⟩
  · intro x hx
    let y : Ω := ⟨x, hL hx⟩
    exact ⟨y, A.subset_interior_succ _ (hN (show y ∈ L' from hx)), rfl⟩
  · rintro x ⟨y, hy, rfl⟩
    exact h1 n ⟨y, A.subset hn (interior_subset hy), rfl⟩


open scoped Distributions

private noncomputable def axis (i : Fin r) : Euc r := EuclideanSpace.single i 1

private noncomputable def along (i : Fin r) : TestFunction Ω F ⊤ →L[ℝ] TestFunction Ω F ⊤ :=
  TestFunction.lineDerivCLM ℝ (axis i)

private theorem along_apply (i : Fin r) (g : TestFunction Ω F ⊤) (x : Euc r) :
    along i g x = fderiv ℝ g x (axis i) := by
  rw [along, TestFunction.lineDerivCLM_eq_fderivCLM]
  simp [TestFunction.fderivCLM_apply]

private noncomputable def foldAlong (l : List (Fin r)) (g : TestFunction Ω F ⊤) :
    TestFunction Ω F ⊤ :=
  l.foldr (fun i h => along i h) g

private theorem fold_formula (l : List (Fin r)) (g : TestFunction Ω F ⊤) (x : Euc r) :
    foldAlong l g x = iteratedFDeriv ℝ l.length g x (fun j => axis (l.get j)) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change along i (foldAlong l g) x = _
    rw [along_apply]
    have h : (foldAlong l g : Euc r → F) =
        fun y => iteratedFDeriv ℝ l.length g y (fun j => axis (l.get j)) := funext ih
    rw [h]
    apply Eq.symm
    apply DifferentiableAt.iteratedFDeriv_succ_apply_left'
    exact (g.contDiff.differentiable_iteratedFDeriv (m := l.length)
      (by exact_mod_cast ENat.natCast_lt_top l.length)).differentiableAt

private theorem along_comm (i j : Fin r) (g : TestFunction Ω F ⊤) :
    along i (along j g) = along j (along i g) := by
  ext x
  change foldAlong [i, j] g x = foldAlong [j, i] g x
  rw [fold_formula, fold_formula]
  have h₂ : ContDiff ℝ 2 (g : Euc r → F) := g.contDiff.of_le (by norm_cast)
  have h := (h₂.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  convert! h.iteratedFDeriv_cons (v := axis i) (w := axis j) using 2 <;>
    funext k <;> fin_cases k <;> rfl

private theorem fold_perm {s t : List (Fin r)} (h : s.Perm t) (g : TestFunction Ω F ⊤) :
    foldAlong s g = foldAlong t g := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (along i) ih
  | swap i j l => exact along_comm _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem directions_count (α : Fin r → ℕ) (i : Fin r) :
    (directions α).count i = α i := by
  simp [directions, List.count_flatMap, List.finRange, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, List.count_replicate]

private theorem directions_length (α : Fin r → ℕ) : (directions α).length = ∑ i, α i := by
  simp [directions, List.length_flatMap, List.finRange, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]

private theorem coordinate_reorder (m : ℕ) (u : Fin m → Fin r) (g : TestFunction Ω F ⊤)
    (x : Euc r) : ∃ α : Fin r → ℕ, (∑ i, α i) = m ∧
      iteratedFDeriv ℝ m g x (fun j => axis (u j)) = mixedPartial α g x := by
  let l := List.ofFn u
  let α (i : Fin r) := l.count i
  have hp : l.Perm (directions α) := List.perm_iff_count.mpr fun i => (directions_count α i).symm
  refine ⟨α, ?_, ?_⟩
  · simpa [directions_length, l] using hp.length_eq.symm
  · have castEval (s : List (Fin r)) (n : ℕ) (e : s.length = n) (w : Fin n → Fin r)
        (he : ∀ j, s.get j = w (j.cast e)) :
        iteratedFDeriv ℝ s.length g x (fun j => axis (s.get j)) =
        iteratedFDeriv ℝ n g x (fun j => axis (w j)) := by
      subst n
      exact congrArg (iteratedFDeriv ℝ s.length g x) (funext fun j => congrArg axis (he j))
    have e : l.length = m := List.length_ofFn
    have h := congrArg (fun f : TestFunction Ω F ⊤ => f x) (fold_perm hp g)
    simp only [fold_formula] at h
    exact (castEval l m e u (fun j => by simp [l, Fin.cast])).symm.trans h


private theorem finite_lower (c : ℕ → ℝ) {N : ℕ} (hc : ∀ n < N, 0 < c n) :
    ∃ a > 0, a ≤ 1 ∧ ∀ n < N, a ≤ c n := by
  induction N with
  | zero => exact ⟨1, one_pos, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨a, ha, h1, h⟩ := ih fun n hn => hc n (hn.trans (Nat.lt_succ_self N))
    refine ⟨min a (c N), lt_min ha (hc N (Nat.lt_succ_self N)), (min_le_left _ _).trans h1,
      fun n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
    · exact (min_le_left _ _).trans (h _ hlt)
    · exact min_le_right _ _

-- Take distance to the complement of an open tube around the zero section. Above each
-- support its height is bounded by the prescribed constant, including at support boundaries.
private theorem shell_radius (S : ℕ → Set (Euc r)) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hloc : ∀ x ∈ Ω, ∃ W : Set (Euc r), IsOpen W ∧ x ∈ W ∧
      ∃ N, ∀ n ≥ N, ∀ y ∈ W, y ∉ S n) :
    ∃ ε, IsAdmissibleRadius Ω ε ∧ ∀ n x, x ∈ S n → ε x ≤ c n := by
  let A : Set (Euc r × ℝ) := {p | p.1 ∈ Ω ∧ |p.2| < 1 ∧ ∀ n, p.1 ∈ S n → |p.2| < c n}
  let B := (interior A)ᶜ
  let ε (x : Euc r) := Metric.infDist (x, (0 : ℝ)) B
  have hB : B.Nonempty := by
    refine ⟨(0, 1), fun h => ?_⟩
    exact (lt_irrefl (1 : ℝ)) (by simpa using (interior_subset h : (0, (1 : ℝ)) ∈ A).2.1)
  refine ⟨ε, ⟨(Metric.continuous_infDist_pt B).comp (continuous_id.prodMk continuous_const),
    fun x hx => ?_, fun x hx => Metric.infDist_zero_of_mem (fun h => hx (interior_subset h).1)⟩,
    fun n x hx => ?_⟩
  · apply (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hB).mp
    change ¬ (x, (0 : ℝ)) ∉ interior A
    apply not_not.mpr
    obtain ⟨W, hW, hxW, N, hN⟩ := hloc x hx
    obtain ⟨a, ha, h1, hcN⟩ := finite_lower c (N := N) fun n _ => hc n
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (((hW.inter Ω.isOpen).prod isOpen_Ioo).mem_nhds
      (show (x, (0 : ℝ)) ∈ (W ∩ (Ω : Set (Euc r))) ×ˢ Ioo (-a) a from
        ⟨⟨hxW, hx⟩, neg_lt_zero.mpr ha, ha⟩)) ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have ht' := abs_lt.mpr ht
    refine ⟨hy.2, ht'.trans_le h1, fun n hn => ?_⟩
    rcases lt_or_ge n N with hi | hi
    · exact ht'.trans_le (hcN _ hi)
    · exact (hN _ hi _ hy.1 hn).elim
  · have ht : (x, c n) ∈ B := fun h =>
      (not_lt_of_ge (le_abs_self _)) ((interior_subset h : (x, c n) ∈ A).2.2 n hx)
    simpa [ε, Prod.dist_eq, Real.dist_eq, abs_of_pos (hc n), (hc n).le] using
      (Metric.infDist_le_dist_of_mem (x := (x, (0 : ℝ))) ht)


private theorem coord_norm (g : TestFunction Ω F ⊤) (x : Euc r) (m : ℕ) {b : ℝ}
    (h : ∀ α : Fin r → ℕ, (∑ i, α i) = m → ‖mixedPartial α g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ (r : ℝ) ^ m * b := by
  classical
  let D := iteratedFDeriv ℝ m g x
  have hb' : 0 ≤ (r : ℝ) ^ m * b := by
    rcases isEmpty_or_nonempty (Fin m → Fin r) with hu | hu
    · rw [isEmpty_fun] at hu
      obtain ⟨⟨i⟩, hr⟩ := hu
      have hr0 : r = 0 := by
        by_contra hne
        exact hr.false ⟨0, Nat.pos_of_ne_zero hne⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact i.elim0
      simp [hr0, hm0]
    · obtain ⟨u⟩ := hu
      obtain ⟨α, hα, -⟩ := coordinate_reorder m u g x
      have hb : 0 ≤ b := (norm_nonneg _).trans (h α hα)
      positivity
  apply ContinuousMultilinearMap.opNorm_le_bound hb'
  intro v
  let w (i : Fin m) (j : Fin r) : Euc r := v i j • axis j
  have hv : (fun i => ∑ j, w i j) = v := by
    funext i
    simpa [w, axis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr (v i)
  have he : D v = ∑ u : Fin m → Fin r, D (fun i => w i (u i)) :=
    hv ▸ D.toMultilinearMap.map_sum w
  change ‖D v‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ u : Fin m → Fin r, ‖D (fun i => w i (u i))‖ := norm_sum_le _ _
    _ ≤ ∑ _u : Fin m → Fin r, (∏ i, ‖v i‖) * b := by
      apply Finset.sum_le_sum
      intro u _
      obtain ⟨α, hα, heval⟩ := coordinate_reorder m u g x
      have heq : D (fun i => w i (u i)) = (∏ i, v i (u i)) • D (fun i => axis (u i)) :=
        D.toMultilinearMap.map_smul_univ (fun i => v i (u i)) (fun i => axis (u i))
      rw [heq, norm_smul, norm_prod]
      have hp : (∏ i, ‖v i (u i)‖) ≤ ∏ i, ‖v i‖ := by
        gcongr with i
        exact PiLp.norm_apply_le (v i) (u i)
      exact mul_le_mul hp ((congrArg norm heval).le.trans (h α hα)) (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by simp; ring

private noncomputable def localize (g : TestFunction Ω F ⊤) :
    TestFunction Ω ℝ ⊤ →ₗ[ℝ] TestFunction Ω F ⊤ where
  toFun w := ⟨fun x => w x • g x, w.contDiff.smul g.contDiff,
    w.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans w.tsupport_subset⟩
  map_add' w v := by ext x; exact add_smul _ _ _
  map_smul' c w := by
    ext x
    change (c * w x) • g x = c • w x • g x
    exact mul_smul _ _ _

-- Control one localized summand of a continuous seminorm by finitely many partials.
private theorem local_control (p : Seminorm ℝ (TestFunction Ω F ⊤)) (hp : Continuous p)
    (w : TestFunction Ω ℝ ⊤) {t : ℝ} (ht : 0 < t) :
    ∃ M : ℕ, ∃ d > 0, ∀ g : TestFunction Ω F ⊤,
      (∀ x ∈ tsupport w, ∀ α : Fin r → ℕ, (∑ i, α i) ≤ M → ‖mixedPartial α g x‖ ≤ d) →
      p (localize g w) ≤ t := by
  classical
  let K : Compacts (Euc r) := ⟨tsupport w, w.hasCompactSupport⟩
  let incl : ContDiffMapSupportedIn (Euc r) F ⊤ K →L[ℝ] TestFunction Ω F ⊤ :=
    TestFunction.ofSupportedInCLM ℝ w.tsupport_subset
  let P := ContDiffMapSupportedIn.seminorm ℝ (Euc r) F ⊤ K
  obtain ⟨s, C, _, hs⟩ := Seminorm.bound_sum_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ (Euc r) F ⊤ K) (p.comp incl.toLinearMap)
    (hp.comp incl.continuous)
  let W : ContDiffMapSupportedIn (Euc r) ℝ ⊤ K :=
    ⟨w, w.contDiff, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  let a i := ContDiffMapSupportedIn.seminorm ℝ (Euc r) ℝ ⊤ K i W
  let B (i : ℕ) := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * a j * (r : ℝ) ^ (i - j)
  have hB i : 0 ≤ B i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (by positivity)
  let T : ℝ := C * ∑ i ∈ s, B i
  have hT : 0 ≤ T := mul_nonneg C.2 (Finset.sum_nonneg fun i _ => hB i)
  let d := t / (T + 1)
  have hd : 0 < d := div_pos ht (by linarith)
  refine ⟨s.sup id, d, hd, fun g hg => ?_⟩
  let f : ContDiffMapSupportedIn (Euc r) F ⊤ K :=
    ⟨fun x => w x • g x, w.contDiff.smul g.contDiff, fun x hx => by
      have hz : w x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hz]⟩
  have hP i (hi : i ∈ s) : P i f ≤ B i * d := by
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (mul_nonneg (hB i) hd.le) i f).mpr
    intro x hx
    refine (norm_iteratedFDeriv_smul_le w.contDiff g.contDiff x (n := i) (mod_cast le_top)).trans ?_
    rw [show B i * d = ∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * a j * (r : ℝ) ^ (i - j) * d by simp [B, Finset.sum_mul]]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc _ ((r : ℝ) ^ _) d]
    apply mul_le_mul _ _ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    · exact mul_le_mul_of_nonneg_left
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ (f := W))
        (Nat.cast_nonneg _)
    · exact coord_norm g x (i - j) fun α hα => hg x hx α
        (hα.le.trans ((Nat.sub_le _ _).trans (Finset.le_sup (f := id) hi)))
  have hq : p (localize g w) ≤ C * ∑ i ∈ s, P i f := by
    calc
      _ = (p.comp incl.toLinearMap) f := rfl
      _ ≤ _ := hs f
      _ = _ := by
        change (C : ℝ) * (∑ i ∈ s, P i) f = _
        rw [sum_apply]
  calc
    _ ≤ _ := hq
    _ ≤ (C : ℝ) * ∑ i ∈ s, B i * d := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum hP) C.2
    _ = T * d := by rw [← Finset.sum_mul, ← mul_assoc]
    _ ≤ (T + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ = t := by dsimp [d]; field_simp [show T + 1 ≠ 0 by linarith]


private theorem cofinal (p : Seminorm ℝ (TestFunction Ω F ⊤)) (hp : Continuous p) :
    ∃ ε, IsAdmissibleRadius Ω ε ∧ variableOrderBall Ω 0 ε ⊆ p.ball 0 1 := by
  classical
  obtain ⟨u, _, hu⟩ := cutoff_sequence Ω
  let v : ℕ → TestFunction Ω ℝ ⊤ | 0 => 0 | n + 1 => u n
  let w n := v (n + 1) - v n
  have hv (K : Compacts (Euc r)) (hK : (K : Set (Euc r)) ⊆ Ω) :
      ∃ O : Set (Euc r), IsOpen O ∧ (K : Set (Euc r)) ⊆ O ∧
        ∃ N, ∀ n ≥ N, EqOn (v n) 1 O := by
    obtain ⟨O, ho, hko, N, hN⟩ := hu K hK
    refine ⟨O, ho, hko, N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact hN n (by omega)
  let t (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  have ht n : 0 < t n := by dsimp [t]; positivity
  choose M d hd hstep using fun n => local_control p hp (w n) (ht n)
  let c (n : ℕ) := min (d n) (1 / ((M n : ℝ) + 1))
  have hc n : 0 < c n := lt_min (hd n) (by positivity)
  obtain ⟨ε, hε, hεw⟩ := shell_radius (Ω := Ω) (fun n => tsupport (w n)) c hc (by
    intro x hx
    let K : Compacts (Euc r) := ⟨{x}, isCompact_singleton⟩
    obtain ⟨O, ho, hko, N, hN⟩ := hv K (singleton_subset_iff.mpr hx)
    refine ⟨O, ho, hko (mem_singleton x), N, fun n hn y hy => ?_⟩
    intro hy'
    obtain ⟨z, hz, hzs⟩ := mem_closure_iff.mp hy' O ho hy
    apply hzs
    change v (n + 1) z - v n z = 0
    rw [hN (n + 1) (by omega) hz, hN n hn hz, sub_self])
  refine ⟨ε, hε, fun g hg => ?_⟩
  have hpart n : p (localize g (w n)) ≤ t n := hstep n g (by
    intro x hx α hα
    have hxΩ := (w n).tsupport_subset hx
    have he := hε.2.1 _ hxΩ
    have h₁ : ε x ≤ d n := (hεw n x hx).trans (min_le_left _ _)
    have h₂ : ε x ≤ 1 / ((M n : ℝ) + 1) := (hεw n x hx).trans (min_le_right _ _)
    have h₃ : (M n : ℝ) ≤ 1 / ε x := by
      apply (le_div_iff₀ he).mpr
      have H := (le_div_iff₀ (by positivity : 0 < (M n : ℝ) + 1)).mp h₂
      nlinarith
    have h' := hg x hxΩ α ((by exact_mod_cast hα : ((∑ i, α i : ℕ) : ℝ) ≤ M n).trans h₃)
    simpa using h'.le.trans h₁)
  let K : Compacts (Euc r) := ⟨tsupport g, g.hasCompactSupport⟩
  obtain ⟨_, _, hK, N, hN⟩ := hv K g.tsupport_subset
  have hsum : ∑ n ∈ Finset.range N, localize g (w n) = g := by
    rw [← map_sum]
    change localize g (∑ n ∈ Finset.range N, (v (n + 1) - v n)) = g
    rw [Finset.sum_range_sub]
    change localize g (v N - 0) = g
    rw [sub_zero]
    ext x
    change v N x • g x = g x
    by_cases hx : x ∈ K
    · rw [hN N le_rfl (hK hx)]; exact one_smul _ _
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hgeom (k : ℕ) : ∑ n ∈ Finset.range k, t n = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; simp only [t, pow_succ]; ring
  change p (g - 0) < 1
  rw [sub_zero, ← hsum]
  calc
    _ ≤ ∑ n ∈ Finset.range N, p (localize g (w n)) := Finset.map_sum_le_sum p _ _
    _ ≤ ∑ n ∈ Finset.range N, t n := Finset.sum_le_sum (fun n _ => hpart n)
    _ < 1 := by rw [hgeom]; exact sub_lt_self _ (by positivity)

private theorem zero_basis_of_cofinal :
    (𝓝 (0 : TestFunction Ω F ⊤)).HasBasis (IsAdmissibleRadius Ω) (variableOrderBall Ω 0) := by
  apply (PolynormableSpace.hasBasis_zero_ball ℝ (TestFunction Ω F ⊤)).to_hasBasis'
    (fun p hp => cofinal p hp)
  exact fun ε hε => (balls_open ⟨hε.1, hε.2.1⟩ _).mem_nhds (center_mem hε.2.1 _)

private theorem translated_basis (f : TestFunction Ω F ⊤) :
    (𝓝 f).HasBasis (IsAdmissibleRadius Ω) (variableOrderBall Ω f) := by
  let e := Homeomorph.addRight f
  have hm : Filter.map e (𝓝 0) = 𝓝 f := by simp [e]
  have him (ε : Euc r → ℝ) : e '' variableOrderBall Ω (0 : TestFunction Ω F ⊤) ε =
      variableOrderBall Ω f ε := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩ x hx α hα
      convert hh x hx α hα using 2; simp [e]
    · intro hg
      refine ⟨g - f, ?_, by simp [e]⟩
      intro x hx α hα
      simpa using hg x hx α hα
  rw [← hm]
  simpa only [him] using zero_basis_of_cofinal.map e

private theorem general_basis (f : TestFunction Ω F ⊤) :
    (𝓝 f).HasBasis (IsAdmissibleRadius Ω) (variableOrderBall Ω f) ∧
      ∀ ε, IsAdmissibleRadius Ω ε → IsOpen (variableOrderBall Ω f ε) :=
  ⟨translated_basis f, fun _ hε => balls_open ⟨hε.1, hε.2.1⟩ f⟩


open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

/-- **Variable-order neighbourhoods in the space of test functions.** Let `Ω` be an
open subset of real Euclidean space of dimension `r : ℕ` (neither `r ≥ 1` nor
nonemptiness of `Ω` is needed here; the earlier statement assumed both).
For real- or complex-valued smooth
functions with compact closed support contained in `Ω`, the balls `variableOrderBall f ε`,
where `ε` is positive on `Ω` and has a continuous zero extension, form an open neighbourhood
basis at every `f` for the canonical LF topology. This is the finest locally convex vector
topology over `ℝ` making all compact-support step inclusions continuous; each step carries
uniform convergence of every partial derivative.

The multi-index cutoff is point-dependent, includes order zero, and the bounds are strict.
In `mixedPartial`, each coordinate vector occurs `α i` times, so the derivative order is
`∑ i, α i`. Smoothness is infinite differentiability, not analyticity. Real test functions
are bundled from `IsTestFunctionOn`; the complex case uses the same canonical real LF topology.

See Frédéric Paulin, *Topologie, analyse et calcul différentiel* (ENS, 2008–09), §1.4,
Example (2) and Proposition 1.5; §2.2, Examples 3.2–3.3 and Proposition 2.2; and §2.5,
Propositions 2.11 and 2.13. -/
public theorem variableOrder_open_neighbourhood_basis
    (r : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))) :
    (∀ (f : EuclideanSpace ℝ (Fin r) → ℝ) (hf : IsTestFunctionOn Ω f),
      (𝓝 (ofIsTestFunctionOn Ω f hf)).HasBasis (IsAdmissibleRadius Ω)
        (variableOrderBall Ω (ofIsTestFunctionOn Ω f hf)) ∧
      ∀ ε, IsAdmissibleRadius Ω ε →
        IsOpen (variableOrderBall Ω (ofIsTestFunctionOn Ω f hf) ε)) ∧
    (∀ f : TestFunction Ω ℂ ⊤,
      (𝓝 f).HasBasis (IsAdmissibleRadius Ω) (variableOrderBall Ω f) ∧
      ∀ ε, IsAdmissibleRadius Ω ε → IsOpen (variableOrderBall Ω f ε)) :=
  ⟨fun f hf => general_basis (ofIsTestFunctionOn Ω f hf), general_basis⟩

end MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted
