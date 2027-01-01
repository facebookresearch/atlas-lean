/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# A convergence criterion for uniformly bounded operators on a Hilbert space

Let `A N` be uniformly bounded operators on a real Hilbert space, with adjoints `(A N)†`. If along
every ultrafilter finer than `atTop` the images of the vectors `(A N)† (A N f)` under the operators
`A K` stabilise as `K` grows, for all `f` in a dense set, then `A N f` is a Cauchy sequence for
every vector `f`.

## Main results

* `exists_weak_limit_ultrafilter`: bounded families in a Hilbert space converge weakly along
  ultrafilters.
* `cauchySeq_of_adjoint_comp_stable`: the criterion on a Hilbert space.
* `cauchySeq_of_formal_adjoint_comp_stable`: the criterion on a pre-Hilbert space, with formal
  adjoints.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

open Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded real function has a limit along every ultrafilter. -/
lemma exists_tendsto_ultrafilter_of_abs_le {ι : Type*} (U : Ultrafilter ι) {u : ι → ℝ} {B : ℝ}
    (hu : ∀ i, |u i| ≤ B) : ∃ l, Tendsto u U (𝓝 l) := by
  have hK : IsCompact (Set.Icc (-B) B) := isCompact_Icc
  obtain ⟨l, -, hl⟩ := hK.ultrafilter_le_nhds (U.map u) (by
    rw [le_principal_iff]
    exact Filter.mem_map.2 (Filter.Eventually.of_forall fun i => abs_le.1 (hu i)))
  exact ⟨l, hl⟩

/-- A bounded family of vectors of a Hilbert space converges weakly along every ultrafilter. -/
lemma exists_weak_limit_ultrafilter [CompleteSpace H] {ι : Type*} (U : Ultrafilter ι) {σ : ι → H}
    {B : ℝ} (hσ : ∀ i, ‖σ i‖ ≤ B) :
    ∃ s : H, ∀ x : H, Tendsto (fun i => ⟪σ i, x⟫_ℝ) U (𝓝 ⟪s, x⟫_ℝ) := by
  have hb : ∀ x i, |⟪σ i, x⟫_ℝ| ≤ B * ‖x‖ := fun x i =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hσ i) (norm_nonneg _))
  choose l hl using fun x => exists_tendsto_ultrafilter_of_abs_le U (hb x)
  let L : H →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun x y => tendsto_nhds_unique (hl (x + y)) (by
        simpa only [inner_add_right] using (hl x).add (hl y))
      map_smul' := fun c x => tendsto_nhds_unique (hl (c • x)) (by
        simpa only [real_inner_smul_right, smul_eq_mul, RingHom.id_apply] using
          (hl x).const_mul c) }
  have hL : ∀ x, ‖L x‖ ≤ B * ‖x‖ := fun x =>
    le_of_tendsto (hl x).norm (Eventually.of_forall fun i => hb x i)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (L.mkContinuous B hL), fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hl x

/-- The vectors along which a sequence of operators is Cauchy. -/
private def cauchySubmodule (A : ℕ → H →L[ℝ] H) : Submodule ℝ H where
  carrier := {f | CauchySeq fun N => A N f}
  add_mem' := by
    intro a b ha hb
    have h : CauchySeq ((fun N => A N a) + fun N => A N b) := CauchySeq.add ha hb
    have e : (fun N => A N (a + b)) = (fun N => A N a) + fun N => A N b := by
      funext N; simp
    change CauchySeq fun N => A N (a + b)
    rwa [e]
  zero_mem' := by simpa using cauchySeq_const (0 : H)
  smul_mem' := by
    intro c x hx
    have h : CauchySeq ((fun y : H => c • y) ∘ fun N => A N x) :=
      (uniformContinuous_const_smul c).comp_cauchySeq hx
    have e : (fun N => A N (c • x)) = (fun y : H => c • y) ∘ fun N => A N x := by
      funext N; simp
    change CauchySeq fun N => A N (c • x)
    rwa [e]

private lemma mem_cauchySubmodule {A : ℕ → H →L[ℝ] H} {f : H} :
    f ∈ cauchySubmodule A ↔ CauchySeq fun N => A N f := Iff.rfl

/-- For uniformly bounded operators, the vectors along which they are Cauchy form a closed set. -/
private lemma isClosed_cauchySubmodule {A : ℕ → H →L[ℝ] H} {C : ℝ} (hC : ∀ N f, ‖A N f‖ ≤ C * ‖f‖) :
    IsClosed (cauchySubmodule A : Set H) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  rw [SetLike.mem_coe, mem_cauchySubmodule, Metric.cauchySeq_iff]
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / (4 * (|C| + 1))) (by positivity)
  rw [SetLike.mem_coe, mem_cauchySubmodule, Metric.cauchySeq_iff] at hg
  obtain ⟨N₀, hN₀⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  have key : ∀ N, dist (A N f) (A N g) ≤ ε / 4 := by
    intro N
    rw [dist_eq_norm, ← map_sub]
    have h1 : C * ‖f - g‖ ≤ (|C| + 1) * (ε / (4 * (|C| + 1))) := by
      rw [dist_eq_norm] at hfg
      calc C * ‖f - g‖ ≤ (|C| + 1) * ‖f - g‖ :=
            mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hfg.le hC1.le
    have h2 : (|C| + 1) * (ε / (4 * (|C| + 1))) = ε / 4 := by field_simp
    exact (hC N _).trans (h1.trans h2.le)
  have h1 := key m
  have h2 := key n
  have h3 := hN₀ m hm n hn
  calc dist (A m f) (A n f)
      ≤ dist (A m f) (A m g) + dist (A m g) (A n g) + dist (A n g) (A n f) :=
        dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (A n g) (A n f)]; linarith

section Complete

variable [CompleteSpace H]

/-- **Convergence criterion.** Let `A N` be operators on a real Hilbert space, bounded by `C`.
Suppose that for every `f` in a dense set, every ultrafilter `U` on `ℕ` finer than `atTop` and
every `ε > 0`, for all sufficiently large `K` and `K'` the vectors `σ N = (A N)† (A N f)` satisfy
`‖A K (σ N) - A K' (σ N)‖ ≤ ε` for `U`-almost all `N`. Then `A N f` is a Cauchy sequence for
every `f`. -/
theorem cauchySeq_of_adjoint_comp_stable {A : ℕ → H →L[ℝ] H} {C : ℝ}
    (hC : ∀ N f, ‖A N f‖ ≤ C * ‖f‖) {D : Set H} (hD : Dense D)
    (key : ∀ f ∈ D, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ ε > 0, ∃ K₀, ∀ K ≥ K₀,
      ∀ K' ≥ K₀, ∀ᶠ N in (U : Filter ℕ),
        ‖A K ((A N).adjoint (A N f)) - A K' ((A N).adjoint (A N f))‖ ≤ ε) (f : H) :
    CauchySeq fun N => A N f := by
  have hclosed := isClosed_cauchySubmodule hC
  have : CompleteSpace (cauchySubmodule A) := hclosed.completeSpace_coe
  have : (cauchySubmodule A).HasOrthogonalProjection := inferInstance
  suffices h : (cauchySubmodule A)ᗮ = ⊥ by
    have h' : cauchySubmodule A = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 h
    have hf : f ∈ cauchySubmodule A := h' ▸ Submodule.mem_top
    exact hf
  rw [Submodule.eq_bot_iff]
  intro u hu
  suffices hu0 : Tendsto (fun N => A N u) atTop (𝓝 0) by
    have h1 : u ∈ cauchySubmodule A := hu0.cauchySeq
    have h2 : ⟪u, u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hu u h1
    exact inner_self_eq_zero.1 h2
  by_contra hcon
  -- extract an ultrafilter along which the images of `u` stay away from zero
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ N in atTop, ε ≤ ‖A N u‖ := by
    rw [Metric.tendsto_nhds] at hcon
    push Not at hcon
    obtain ⟨ε, hε, h⟩ := hcon
    exact ⟨ε, hε, h.mono fun N hN => by simpa using hN⟩
  have := (Filter.frequently_iff_neBot.1 hfreq)
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (atTop ⊓ 𝓟 {N | ε ≤ ‖A N u‖})
  have hUtop : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hUε : ∀ᶠ N in (U : Filter ℕ), ε ≤ ‖A N u‖ := by
    have := hU.trans inf_le_right
    exact le_principal_iff.1 this
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hC' : ∀ N f, ‖A N f‖ ≤ |C| * ‖f‖ := fun N f =>
    (hC N f).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  -- approximate `u` by an element of the dense set
  obtain ⟨g, hgD, hg⟩ := Metric.dense_iff.1 hD u (ε ^ 2 / (2 * (|C| ^ 2 * ‖u‖ + 1)))
    (by positivity)
  have hug : ‖u - g‖ < ε ^ 2 / (2 * (|C| ^ 2 * ‖u‖ + 1)) := by
    have := Metric.mem_ball.1 hgD
    rwa [dist_comm, dist_eq_norm] at this
  set σ : ℕ → H := fun N => (A N).adjoint (A N g) with hσdef
  have hadj : ∀ N h, ‖(A N).adjoint h‖ ≤ |C| * ‖h‖ := by
    intro N h
    have h1 : ‖(A N).adjoint‖ ≤ |C| := by
      rw [LinearIsometryEquiv.norm_map]
      exact (A N).opNorm_le_bound hC0 (hC' N)
    exact ((A N).adjoint.le_opNorm h).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hσb : ∀ N, ‖σ N‖ ≤ |C| * (|C| * ‖g‖) := fun N =>
    (hadj N _).trans (mul_le_mul_of_nonneg_left (hC' N g) hC0)
  obtain ⟨s, hs⟩ := exists_weak_limit_ultrafilter U hσb
  -- the weak limit is a vector along which the operators are Cauchy
  have hsV : s ∈ cauchySubmodule A := by
    rw [mem_cauchySubmodule, Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := key g hg U hUtop (δ / 2) (half_pos hδ)
    refine ⟨K₀, fun K hK K' hK' => ?_⟩
    have hev := hK₀ K hK K' hK'
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hδ)
    set T : H →L[ℝ] H := A K - A K' with hT
    have hlim : Tendsto (fun N => ⟪T (σ N), T s⟫_ℝ) U (𝓝 ⟪T s, T s⟫_ℝ) := by
      have := hs (T.adjoint (T s))
      simpa only [ContinuousLinearMap.adjoint_inner_right] using this
    have hle : ⟪T s, T s⟫_ℝ ≤ δ / 2 * ‖T s‖ := by
      refine le_of_tendsto hlim (hev.mono fun N hN => ?_)
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa [hT, hσdef] using hN
    rw [real_inner_self_eq_norm_mul_norm] at hle
    have : ‖T s‖ ≤ δ / 2 := by
      by_contra hc
      push Not at hc
      have hpos : 0 < ‖T s‖ := lt_trans (half_pos hδ) hc
      nlinarith [mul_lt_mul_of_pos_right hc hpos]
    simpa [hT] using this
  have h0 : ⟪s, u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hu s hsV
  have hlim0 : Tendsto (fun N => ⟪σ N, u⟫_ℝ) U (𝓝 0) := h0 ▸ hs u
  -- but the inner products with `u` are bounded below
  have hlow : ∀ᶠ N in (U : Filter ℕ), ε ^ 2 / 2 ≤ ⟪σ N, u⟫_ℝ := by
    refine hUε.mono fun N hN => ?_
    have e1 : ⟪σ N, u⟫_ℝ = ⟪A N g, A N u⟫_ℝ := by
      simp only [hσdef, ContinuousLinearMap.adjoint_inner_left]
    have e2 : ⟪A N g, A N u⟫_ℝ = ‖A N u‖ ^ 2 - ⟪A N (u - g), A N u⟫_ℝ := by
      rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have e3 : ⟪A N (u - g), A N u⟫_ℝ ≤ ε ^ 2 / 2 := by
      have b1 : ⟪A N (u - g), A N u⟫_ℝ ≤ (|C| * ‖u - g‖) * (|C| * ‖u‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul (hC' N _) (hC' N _) (norm_nonneg _) (by positivity))
      have b2 : (|C| * ‖u - g‖) * (|C| * ‖u‖) = (|C| ^ 2 * ‖u‖) * ‖u - g‖ := by ring
      have b3 : (|C| ^ 2 * ‖u‖) * ‖u - g‖
          ≤ (|C| ^ 2 * ‖u‖ + 1) * (ε ^ 2 / (2 * (|C| ^ 2 * ‖u‖ + 1))) :=
        mul_le_mul (by linarith) hug.le (norm_nonneg _) (by positivity)
      have b4 : (|C| ^ 2 * ‖u‖ + 1) * (ε ^ 2 / (2 * (|C| ^ 2 * ‖u‖ + 1))) = ε ^ 2 / 2 := by
        field_simp
      linarith
    have e4 : ε ^ 2 ≤ ‖A N u‖ ^ 2 := pow_le_pow_left₀ hε.le hN 2
    rw [e1, e2]
    linarith
  have : ε ^ 2 / 2 ≤ 0 := ge_of_tendsto hlim0 hlow
  have hε2 : 0 < ε ^ 2 := by positivity
  linarith

end Complete

/-- **Convergence criterion on a pre-Hilbert space.** Let `A N` be linear maps of a real inner
product space, not assumed complete, bounded by `C` and with formal adjoints `B N`. Suppose that
for every `f`, every ultrafilter `U` on `ℕ` finer than `atTop` and every `ε > 0`, for all
sufficiently large `K` and `K'` the vectors `σ N = B N (A N f)` satisfy
`‖A K (σ N) - A K' (σ N)‖ ≤ ε` for `U`-almost all `N`. Then `A N f` is a Cauchy sequence for
every `f`. -/
theorem cauchySeq_of_formal_adjoint_comp_stable {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : ℕ → E →ₗ[ℝ] E} {B : ℕ → E → E} {C : ℝ}
    (hC : ∀ N f, ‖A N f‖ ≤ C * ‖f‖) (hAB : ∀ N f h, ⟪A N f, h⟫_ℝ = ⟪f, B N h⟫_ℝ)
    (key : ∀ f, ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ ε > 0, ∃ K₀, ∀ K ≥ K₀,
      ∀ K' ≥ K₀, ∀ᶠ N in (U : Filter ℕ), ‖A K (B N (A N f)) - A K' (B N (A N f))‖ ≤ ε) (f : E) :
    CauchySeq fun N => A N f := by
  let T : ℕ → E →L[ℝ] E := fun N => (A N).mkContinuous C (hC N)
  let T' : ℕ → UniformSpace.Completion E →L[ℝ] UniformSpace.Completion E :=
    fun N => (T N).completion
  have hT : ∀ N (x : E), T' N (x : UniformSpace.Completion E) = (A N x : E) := fun N x => by
    simp [T', T]
  have hTC : ∀ N x, ‖T' N x‖ ≤ C * ‖x‖ := by
    intro N x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x =>
      rw [hT, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact hC N x
  have hTB : ∀ N (h : E), (T' N).adjoint (h : UniformSpace.Completion E) = (B N h : E) := by
    intro N h
    refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      rw [hT, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
      exact hAB N x h
  have hD : Dense (Set.range ((↑) : E → UniformSpace.Completion E)) :=
    UniformSpace.Completion.denseRange_coe
  have := cauchySeq_of_adjoint_comp_stable hTC hD (by
    rintro _ ⟨g, rfl⟩ U hU ε hε
    obtain ⟨K₀, hK₀⟩ := key g U hU ε hε
    refine ⟨K₀, fun K hK K' hK' => (hK₀ K hK K' hK').mono fun N hN => ?_⟩
    rw [hT, hTB, hT, hT, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
    exact hN) (f : UniformSpace.Completion E)
  rw [Metric.cauchySeq_iff] at this ⊢
  simpa only [hT, UniformSpace.Completion.dist_eq] using this

end MathlibExt.Dynamics.PolynomialAverages
