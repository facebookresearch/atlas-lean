/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Rigidity

/-!
# Exceptions to Littlewood's conjecture: the local structure of the action on lattices

On a compact set of unimodular lattices the action of `SL₃(ℝ)` is locally free and nearby lattices
are small translates of each other, uniformly. When `a` maps the compact set into itself, two
sufficiently close orbit segments starting there differ by a single translate whose conjugates stay
small along the segment (`exists_dist_lt_iterate_imp`). For `a = aG s t` and conjugates confined to
a fixed compact set, the middle conjugate is almost centralized by `a` on any prescribed finite time
horizon for sufficiently long segments (`exists_conj_mul_inv_mem`).

Distances between lattices are for `TopologicalSpace.metrizableSpaceMetric`, some metric that
defines the topology of the space of lattices.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped Matrix

/-- Every compact set of lattices is contained in the image of a compact set of matrices. -/
private theorem exists_isCompact_image_superset {K₀ : Set X} (hK₀ : IsCompact K₀) :
    ∃ L : Set G, IsCompact L ∧ K₀ ⊆ QuotientGroup.mk '' L := by
  classical
  choose C hCcomp hCnhds using fun g : G ↦ exists_compact_mem_nhds g
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover
    (fun g : G ↦ (QuotientGroup.mk '' interior (C g) : Set X))
    (fun g ↦ QuotientGroup.isOpenMap_coe _ isOpen_interior)
    (fun x _ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact Set.mem_iUnion.2 ⟨g, g, mem_interior_iff_mem_nhds.2 (hCnhds g), rfl⟩)
  refine ⟨⋃ g ∈ t, C g, t.isCompact_biUnion fun g _ ↦ hCcomp g, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 (ht hx)
  obtain ⟨y, hy, rfl⟩ := hxg
  exact ⟨y, Set.mem_iUnion₂.2 ⟨g, hg, interior_subset hy⟩, rfl⟩

/-- `SL₃(ℤ)` meets a neighbourhood of the identity only in the identity: it is discrete. -/
private theorem exists_nhds_one_inter_Γ : ∃ V ∈ 𝓝 (1 : G), ∀ γ ∈ Γ, γ ∈ V → γ = 1 := by
  have hd : DiscreteTopology Γ := Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRangeSL
  obtain ⟨V, hV, hVΓ⟩ := nhds_inter_eq_singleton_of_mem_discrete
    (SetLike.isDiscrete_iff_discreteTopology.2 hd) Γ.one_mem
  exact ⟨V, hV, fun γ hγ hγV ↦ hVΓ.subset ⟨hγV, hγ⟩⟩

/-- For a compact set `K₀` of lattices, there is a neighbourhood of the identity on which the orbit
map `g ↦ g • x` is injective for every `x ∈ K₀`. -/
theorem exists_nhds_smul_injective {K₀ : Set X} (hK₀ : IsCompact K₀) :
    ∃ W ∈ 𝓝 (1 : G), ∀ x ∈ K₀, ∀ g ∈ W, ∀ h ∈ W, g • x = h • x → g = h := by
  obtain ⟨V, hV, hVΓ⟩ := exists_nhds_one_inter_Γ
  obtain ⟨L, hL, hKL⟩ := exists_isCompact_image_superset hK₀
  have hconj : ∀ᶠ f in 𝓝 (1 : G), ∀ γ₀ ∈ L, γ₀⁻¹ * f * γ₀ ∈ V := by
    refine hL.eventually_forall_of_forall_eventually fun γ₀ _ ↦ ?_
    have hc : Continuous fun p : G × G ↦ p.2⁻¹ * p.1 * p.2 :=
      (continuous_snd.inv.mul continuous_fst).mul continuous_snd
    have : (fun p : G × G ↦ p.2⁻¹ * p.1 * p.2) (1, γ₀) = 1 := by simp
    have hmem : V ∈ 𝓝 ((fun p : G × G ↦ p.2⁻¹ * p.1 * p.2) (1, γ₀)) := by
      rw [this]
      exact hV
    exact hc.continuousAt.preimage_mem_nhds hmem
  have hdiff : Tendsto (fun p : G × G ↦ p.2⁻¹ * p.1) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
    have hc : Continuous fun p : G × G ↦ p.2⁻¹ * p.1 := continuous_snd.inv.mul continuous_fst
    have := hc.tendsto ((1 : G), (1 : G))
    simpa [nhds_prod_eq] using this
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.mem_prod_iff.1 (hdiff hconj)
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun x hx g hg h hh hgh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, rfl⟩ := hKL hx
  have hmem := hU (Set.mk_mem_prod hg.1 hh.2) γ₀ hγ₀
  have hΓ : γ₀⁻¹ * (h⁻¹ * g) * γ₀ ∈ Γ := by
    have h1 : (QuotientGroup.mk (g * γ₀) : X) = QuotientGroup.mk (h * γ₀) := hgh
    have h2 := QuotientGroup.eq.1 h1.symm
    have h3 : (h * γ₀)⁻¹ * (g * γ₀) = γ₀⁻¹ * (h⁻¹ * g) * γ₀ := by group
    rwa [h3] at h2
  have h4 := hVΓ _ hΓ hmem
  have h5 : h⁻¹ * g = 1 := by
    have : γ₀ * (γ₀⁻¹ * (h⁻¹ * g) * γ₀) * γ₀⁻¹ = h⁻¹ * g := by group
    rw [← this, h4]
    group
  exact (inv_mul_eq_one.1 h5).symm

/-- For a compact set `K₀` of lattices and a neighbourhood `W` of the identity there is `δ > 0` such
that every lattice at distance less than `δ` from some `x ∈ K₀` is `g • x` with `g ∈ W`. -/
theorem exists_dist_lt_imp_exists_smul {K₀ : Set X} (hK₀ : IsCompact K₀) {W : Set G}
    (hW : W ∈ 𝓝 (1 : G)) : ∃ δ > 0, ∀ x ∈ K₀, ∀ y : X,
      @dist X (TopologicalSpace.metrizableSpaceMetric X).toDist x y < δ →
        ∃ g ∈ W, y = g • x := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨W', hW', hW'W⟩ := exists_nhds_split_inv hW
  have h1U : (1 : G) ∈ interior W' := mem_interior_iff_mem_nhds.2 hW'
  have hopen : ∀ x : K₀, IsOpen ((fun g : G ↦ g • (x : X)) '' interior W') := fun x ↦
    isOpenMap_smul_of_sigmaCompact (x : X) _ isOpen_interior
  have hcov : K₀ ⊆ ⋃ x : K₀, (fun g : G ↦ g • (x : X)) '' interior W' := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, 1, h1U, one_smul _ _⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK₀ hopen hcov
  refine ⟨δ, hδ, fun x hx y hxy ↦ ?_⟩
  obtain ⟨x', hball⟩ := hleb x hx
  obtain ⟨g₁, hg₁, hg₁x⟩ := hball (Metric.mem_ball_self hδ)
  obtain ⟨g₂, hg₂, hg₂y⟩ := hball (by rw [Metric.mem_ball, dist_comm]; exact hxy)
  refine ⟨g₂ / g₁, hW'W _ (interior_subset hg₂) _ (interior_subset hg₁), ?_⟩
  rw [← hg₂y, ← hg₁x, smul_smul, div_mul_cancel]

/-- Orbits that stay close for `N` steps differ by one element whose conjugates by the first `N`
powers stay small: for a compact set `K₀` mapped into itself by `a` and a neighbourhood `W` of the
identity there is `δ > 0` such that, if `aⁱ x` and `aⁱ y` are `δ`-close for `i ≤ N` with
`x ∈ K₀`, then `y = f • x` with `aⁱ f a⁻ⁱ ∈ W` for `i ≤ N`. -/
theorem exists_dist_lt_iterate_imp {K₀ : Set X} (hK₀ : IsCompact K₀) (a : G)
    (hmaps : ∀ x ∈ K₀, a • x ∈ K₀) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ δ > 0, ∀ x ∈ K₀, ∀ y : X, ∀ N : ℕ,
      (∀ i ≤ N, @dist X (TopologicalSpace.metrizableSpaceMetric X).toDist
        ((a ^ i) • x) ((a ^ i) • y) < δ) →
      ∃ f : G, y = f • x ∧ ∀ i ≤ N, a ^ i * f * (a ^ i)⁻¹ ∈ W := by
  obtain ⟨Wi, hWi, hinj⟩ := exists_nhds_smul_injective hK₀
  have hconj : {f : G | a * f * a⁻¹ ∈ Wi} ∈ 𝓝 (1 : G) := by
    have hc : Continuous fun f : G ↦ a * f * a⁻¹ := (continuous_const.mul continuous_id).mul
      continuous_const
    have : (fun f : G ↦ a * f * a⁻¹) 1 = 1 := by simp
    have hmem : Wi ∈ 𝓝 ((fun f : G ↦ a * f * a⁻¹) 1) := by
      rw [this]
      exact hWi
    exact hc.continuousAt.preimage_mem_nhds hmem
  set W₁ : Set G := W ∩ Wi ∩ {f : G | a * f * a⁻¹ ∈ Wi} with hW₁
  have hW₁n : W₁ ∈ 𝓝 (1 : G) := Filter.inter_mem (Filter.inter_mem hW hWi) hconj
  obtain ⟨δ, hδ, hloc⟩ := exists_dist_lt_imp_exists_smul hK₀ hW₁n
  refine ⟨δ, hδ, fun x hx y N hclose ↦ ?_⟩
  have hpow : ∀ i : ℕ, (a ^ i) • x ∈ K₀ := fun i ↦ by
    rw [← smul_iterate_apply]
    exact Set.MapsTo.iterate (fun _ h ↦ hmaps _ h) i hx
  have hg : ∀ i ≤ N, ∃ g ∈ W₁, (a ^ i) • y = g • ((a ^ i) • x) := fun i hi ↦
    hloc _ (hpow i) _ (hclose i hi)
  choose! g hgW hgy using hg
  have hrec : ∀ i ≤ N, g i = a ^ i * g 0 * (a ^ i)⁻¹ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hi' : i ≤ N := by omega
      have heq : g (i + 1) • ((a ^ (i + 1)) • x) = (a * g i * a⁻¹) • ((a ^ (i + 1)) • x) :=
        calc g (i + 1) • ((a ^ (i + 1)) • x) = (a ^ (i + 1)) • y := (hgy (i + 1) hi).symm
          _ = a • ((a ^ i) • y) := by rw [pow_succ', mul_smul]
          _ = a • (g i • ((a ^ i) • x)) := by rw [hgy i hi']
          _ = (a * g i * a⁻¹) • ((a ^ (i + 1)) • x) := by
            rw [pow_succ', ← mul_smul, ← mul_smul, ← mul_smul]
            congr 1
            group
      have h := hinj _ (hpow (i + 1)) _ (hgW (i + 1) hi).1.2 _ (hgW i hi').2 heq
      rw [h, ih hi', pow_succ', mul_inv_rev]
      group
  refine ⟨g 0, ?_, fun i hi ↦ ?_⟩
  · have := hgy 0 (Nat.zero_le N)
    simpa using this
  · rw [← hrec i hi]
    exact (hgW i hi).1.1

/-- Two positive numbers whose powers are comparable up to a constant agree. -/
private theorem eq_of_pow_mul_le {u v x C : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    (h1 : ∀ i : ℕ, u ^ i * x ≤ C * v ^ i) (h2 : ∀ i : ℕ, v ^ i * x ≤ C * u ^ i) : u = v := by
  have key : ∀ {p q : ℝ}, 0 < p → 0 < q → (∀ i : ℕ, p ^ i * x ≤ C * q ^ i) → p ≤ q := by
    intro p q hp hq h
    by_contra! hlt
    have h1' : 1 < p / q := (one_lt_div hq).2 hlt
    obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1').eventually_gt_atTop (C / x)).exists
    rw [div_pow, div_lt_div_iff₀ hx (pow_pos hq i)] at hi
    linarith [h i]
  exact le_antisymm (key hu hv h1) (key hv hu h2)

/-- The diagonal entries of `aG s t`. -/
private noncomputable def dv (s t : ℝ) (k : Fin 3) : ℝ := Real.exp (ex s t k)

private theorem dv_pos (s t : ℝ) (k : Fin 3) : 0 < dv s t k := Real.exp_pos _

private theorem coe_aG_pow_eq_dv (s t : ℝ) (i : ℕ) :
    ((aG s t ^ i : G) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal fun k ↦ dv s t k ^ i := by
  simp only [coe_aG_pow, dv, Real.exp_nat_mul]

/-- An element all of whose conjugates by the powers of `aG s t`, positive and negative, stay in a
compact set commutes with `aG s t`. -/
private theorem commute_of_forall_conj_mem {s t : ℝ} {W : Set G} (hW : IsCompact W) {h : G}
    (hh : ∀ j : ℕ, aG s t ^ j * h * (aG s t ^ j)⁻¹ ∈ W ∧ (aG s t ^ j)⁻¹ * h * aG s t ^ j ∈ W) :
    Commute (aG s t) h := by
  have hbound : ∀ k l : Fin 3, ∃ C : ℝ, ∀ g ∈ W, |(g : Matrix (Fin 3) (Fin 3) ℝ) k l| ≤ C := by
    intro k l
    obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn (continuous_entry k l).continuousOn
    exact ⟨C, fun g hg ↦ hC g hg⟩
  have hentry : ∀ k l : Fin 3, (h : Matrix (Fin 3) (Fin 3) ℝ) k l ≠ 0 → dv s t k = dv s t l := by
    intro k l hkl
    obtain ⟨C, hC⟩ := hbound k l
    refine eq_of_pow_mul_le (C := C) (dv_pos s t k) (dv_pos s t l) (abs_pos.2 hkl) (fun i ↦ ?_)
      fun i ↦ ?_
    · set M := aG s t ^ i * h * (aG s t ^ i)⁻¹ with hM
      have hmul : M * aG s t ^ i = aG s t ^ i * h := by rw [hM, inv_mul_cancel_right]
      have he := congrFun (congrFun (congrArg
        (fun g : G ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) hmul) k) l
      simp only [Matrix.SpecialLinearGroup.coe_mul, coe_aG_pow_eq_dv, Matrix.mul_diagonal,
        Matrix.diagonal_mul] at he
      have h1 := hC M (hh i).1
      have h2 : dv s t k ^ i * |(h : Matrix (Fin 3) (Fin 3) ℝ) k l| =
          |(M : Matrix (Fin 3) (Fin 3) ℝ) k l| * dv s t l ^ i := by
        rw [← abs_of_pos (pow_pos (dv_pos s t k) i), ← abs_mul, ← he, abs_mul,
          abs_of_pos (pow_pos (dv_pos s t l) i)]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (pow_pos (dv_pos s t l) i).le
    · set M := (aG s t ^ i)⁻¹ * h * aG s t ^ i with hM
      have hmul : aG s t ^ i * M = h * aG s t ^ i := by
        rw [hM, mul_assoc, mul_inv_cancel_left]
      have he := congrFun (congrFun (congrArg
        (fun g : G ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) hmul) k) l
      simp only [Matrix.SpecialLinearGroup.coe_mul, coe_aG_pow_eq_dv, Matrix.mul_diagonal,
        Matrix.diagonal_mul] at he
      have h1 := hC M (hh i).2
      have h2 : dv s t l ^ i * |(h : Matrix (Fin 3) (Fin 3) ℝ) k l| =
          |(M : Matrix (Fin 3) (Fin 3) ℝ) k l| * dv s t k ^ i := by
        rw [mul_comm, mul_comm |(M : Matrix (Fin 3) (Fin 3) ℝ) k l|,
          ← abs_of_pos (pow_pos (dv_pos s t l) i), ← abs_mul, ← he, abs_mul,
          abs_of_pos (pow_pos (dv_pos s t k) i)]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (pow_pos (dv_pos s t k) i).le
  apply Subtype.ext
  ext k l
  have ha : ((aG s t : G) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (dv s t) := by
    simpa using coe_aG_pow_eq_dv s t 1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ha,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hkl : (h : Matrix (Fin 3) (Fin 3) ℝ) k l = 0
  · rw [hkl, mul_zero, zero_mul]
  · rw [hentry k l hkl, mul_comm]

/-- In the middle of a long time interval, an element whose conjugates by the powers of
`a = aG s t` stay in a compact set is almost centralized by `a`: for a neighbourhood `V` of the
identity and a time `N`, if `m` is large and `aⁱ f a⁻ⁱ ∈ W` for `i ≤ 2 m`, then conjugating
`aᵐ f a⁻ᵐ` further by `aⁿ`, `n ≤ N`, changes it by a factor in `V`. -/
theorem exists_conj_mul_inv_mem (s t : ℝ) {W V : Set G} (hW : IsCompact W) (hV : V ∈ 𝓝 (1 : G))
    (N : ℕ) : ∃ M : ℕ, ∀ m ≥ M, ∀ f : G,
      (∀ i ≤ 2 * m, aG s t ^ i * f * (aG s t ^ i)⁻¹ ∈ W) → ∀ n ≤ N,
        aG s t ^ (n + m) * f * (aG s t ^ (n + m))⁻¹ * (aG s t ^ m * f * (aG s t ^ m)⁻¹)⁻¹ ∈ V := by
  set a : G := aG s t with ha
  set C : ℕ → Set G := fun m ↦
    {h | ∀ j ≤ m, a ^ j * h * (a ^ j)⁻¹ ∈ W ∧ (a ^ j)⁻¹ * h * a ^ j ∈ W} with hC
  have hCclosed : ∀ m, IsClosed (C m) := by
    intro m
    have hset : C m = ⋂ (j : ℕ) (_ : j ≤ m), ((fun h : G ↦ a ^ j * h * (a ^ j)⁻¹) ⁻¹' W ∩
        (fun h : G ↦ (a ^ j)⁻¹ * h * a ^ j) ⁻¹' W) := by
      ext h
      simp [hC]
    rw [hset]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact (hW.isClosed.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter
      (hW.isClosed.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have hCW : ∀ m, C m ⊆ W := fun m h hh ↦ by simpa using (hh 0 (Nat.zero_le m)).1
  have hanti : Antitone C := fun m n hmn h hh j hj ↦ hh j (hj.trans hmn)
  set U : Set G := {h | ∀ n ≤ N, a ^ n * h * (a ^ n)⁻¹ * h⁻¹ ∈ V} with hU
  have hCU : U ∈ 𝓝ˢ (⋂ m, C m) := by
    refine mem_nhdsSet_iff_forall.2 fun h hh ↦ ?_
    have hcomm : Commute a h := commute_of_forall_conj_mem hW fun j ↦
      Set.mem_iInter.1 hh j j le_rfl
    have hset : U = ⋂ n ∈ Set.Iic N, (fun h : G ↦ a ^ n * h * (a ^ n)⁻¹ * h⁻¹) ⁻¹' V := by
      ext h
      simp [hU]
    rw [hset]
    refine (Filter.biInter_mem (Set.finite_Iic N)).2 fun n _ ↦ ?_
    have hc : Continuous fun h : G ↦ a ^ n * h * (a ^ n)⁻¹ * h⁻¹ :=
      ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv
    have h1 : a ^ n * h * (a ^ n)⁻¹ * h⁻¹ = 1 := by
      rw [(hcomm.pow_left n).eq]
      group
    exact hc.continuousAt.preimage_mem_nhds (by rw [h1]; exact hV)
  obtain ⟨M, hM⟩ := exists_subset_nhds_of_isCompact' hanti.directed_ge
    (fun m ↦ hW.of_isClosed_subset (hCclosed m) (hCW m)) hCclosed hCU
  refine ⟨M, fun m hm f hf n hn ↦ ?_⟩
  have hmem : a ^ m * f * (a ^ m)⁻¹ ∈ C M := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hj.trans hm)
    refine ⟨?_, ?_⟩
    · have h1 := hf (j + (j + k)) (by omega)
      have h2 : a ^ j * (a ^ (j + k) * f * (a ^ (j + k))⁻¹) * (a ^ j)⁻¹ =
          a ^ (j + (j + k)) * f * (a ^ (j + (j + k)))⁻¹ := by
        rw [pow_add a j (j + k), mul_inv_rev]
        simp only [mul_assoc]
      rwa [h2]
    · have h1 := hf k (by omega)
      have h2 : (a ^ j)⁻¹ * (a ^ (j + k) * f * (a ^ (j + k))⁻¹) * a ^ j =
          a ^ k * f * (a ^ k)⁻¹ := by
        rw [pow_add a j k, mul_inv_rev]
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rwa [h2]
  have h3 := hM hmem n hn
  have h4 : a ^ n * (a ^ m * f * (a ^ m)⁻¹) * (a ^ n)⁻¹ =
      a ^ (n + m) * f * (a ^ (n + m))⁻¹ := by
    rw [pow_add a n m, mul_inv_rev]
    simp only [mul_assoc]
  rwa [h4] at h3

/-- For compact sets `K₀` of lattices and `W` of matrices and for `ρ > 0`, there are neighbourhoods
`V` and `V'` of the identity such that `(v h g) • z` is at distance less than `ρ` from `h • z` for
all `v ∈ V`, `g ∈ V'`, `h ∈ W` and `z ∈ K₀`. -/
theorem exists_nhds_dist_smul_lt {K₀ : Set X} (hK₀ : IsCompact K₀) {W : Set G} (hW : IsCompact W)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ V ∈ 𝓝 (1 : G), ∃ V' ∈ 𝓝 (1 : G), ∀ v ∈ V, ∀ g ∈ V', ∀ h ∈ W,
      ∀ z ∈ K₀, @dist X (TopologicalSpace.metrizableSpaceMetric X).toDist
        ((v * h * g) • z) (h • z) < ρ := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hev : ∀ᶠ p in 𝓝 ((1 : G), (1 : G)), ∀ q ∈ W ×ˢ K₀,
      dist ((p.1 * q.1 * p.2) • q.2) (q.1 • q.2) < ρ := by
    refine (hW.prod hK₀).eventually_forall_of_forall_eventually ?_
    rintro ⟨h, z⟩ _
    have hc : Continuous fun p : (G × G) × (G × X) ↦
        dist ((p.1.1 * p.2.1 * p.1.2) • p.2.2) (p.2.1 • p.2.2) := by fun_prop
    exact (hc.tendsto (((1 : G), (1 : G)), (h, z))).eventually (gt_mem_nhds (by simpa using hρ))
  rw [nhds_prod_eq] at hev
  obtain ⟨V, hV, V', hV', hVV'⟩ := Filter.mem_prod_iff.1 hev
  exact ⟨V, hV, V', hV', fun v hv g hg h hh z hz ↦
    hVV' (Set.mk_mem_prod hv hg) (h, z) (Set.mk_mem_prod hh hz)⟩

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
