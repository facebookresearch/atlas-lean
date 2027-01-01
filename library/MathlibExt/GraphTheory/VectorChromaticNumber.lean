/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VectorColoring

/-!
# Vector colorings and the vector chromatic number

Vector colorings, their attained minima, and the semidefinite characterization of the
vector chromatic number.

The main result `SimpleGraph.vectorChromaticNumber_isLeast_and_sdp` shows that, for a
finite simple graph with at least one vertex and at least one edge, the vector and strict
vector chromatic numbers are the minima of their defining sets of parameters, and that
the vector-coloring semidefinite program attains its optimum at
`α = -1 / (vectorChromaticNumber G - 1)`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008.
-/

@[expose] public section

namespace SimpleGraph

/-- An edge joins two distinct vertices, so a graph with an edge has at least two
vertices. -/
private theorem two_le_card_of_exists_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : ∃ i j, G.Adj i j) : 2 ≤ Fintype.card V := by
  obtain ⟨i, j, hij⟩ := hE
  have hne : i ≠ j := G.ne_of_adj hij
  by_contra h
  exact hne (Fintype.card_le_one_iff.mp (by omega) i j)

/-- The inner product of two unit vectors is at least `-1`. -/
private theorem neg_one_le_inner_of_norm_eq_one {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ inner ℝ x y := by
  have habs := abs_real_inner_le_norm x y
  rw [hx, hy, mul_one] at habs
  exact neg_le_of_abs_le habs

/-- A parameter `k > 1` with `-1 ≤ -1 / (k - 1)` (from an edge bound) is at least `2`. -/
private theorem two_le_of_edge_bound {k t : ℝ} (hk1 : 1 < k) (ht : -1 ≤ t)
    (hle : t ≤ -1 / (k - 1)) : 2 ≤ k := by
  have hkpos : (0 : ℝ) < k - 1 := by linarith
  have h1 : (1 : ℝ) / (k - 1) ≤ 1 := by
    have h := ht.trans hle
    rw [neg_div] at h
    exact neg_le_neg_iff.mp h
  rw [div_le_one hkpos] at h1
  linarith

/-- Every vector-coloring parameter of a graph with an edge is at least `2`. -/
private theorem two_le_of_isVectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℝ} {u : V → EuclideanSpace ℝ (Fin (Fintype.card V))}
    (h : G.IsVectorColoring k u) (hE : ∃ i j, G.Adj i j) : 2 ≤ k := by
  obtain ⟨hk1, hnorm, hinner⟩ := h
  obtain ⟨i, j, hij⟩ := hE
  refine two_le_of_edge_bound hk1 ?_ (hinner i j hij)
  exact neg_one_le_inner_of_norm_eq_one (hnorm i) (hnorm j)

/-- Every strict vector-coloring parameter of a graph with an edge is at least `2`. -/
private theorem two_le_of_isStrictVectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℝ} {u : V → EuclideanSpace ℝ (Fin (Fintype.card V))}
    (h : G.IsStrictVectorColoring k u) (hE : ∃ i j, G.Adj i j) : 2 ≤ k := by
  obtain ⟨hk1, hnorm, hinner⟩ := h
  obtain ⟨i, j, hij⟩ := hE
  refine two_le_of_edge_bound hk1 ?_ (le_of_eq (hinner i j hij))
  exact neg_one_le_inner_of_norm_eq_one (hnorm i) (hnorm j)

/-- A strict vector coloring is a vector coloring. -/
private theorem isVectorColoring_of_isStrict {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℝ} {u : V → EuclideanSpace ℝ (Fin (Fintype.card V))}
    (h : G.IsStrictVectorColoring k u) : G.IsVectorColoring k u :=
  ⟨h.1, h.2.1, fun i j hij => le_of_eq (h.2.2 i j hij)⟩

/-- The regular simplex: with `n = Fintype.card V ≥ 2`, the centered and normalized
standard basis vectors form a strict vector `n`-coloring of any graph on `V`. -/
private theorem exists_strictVectorColoring_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) :
    ∃ u, G.IsStrictVectorColoring (Fintype.card V) u := by
  classical
  have hn : 2 ≤ Fintype.card V := two_le_card_of_exists_adj G hE
  have hnR : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt (by linarith)
  set e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have horth : Orthonormal ℝ
      (fun i : Fin (Fintype.card V) => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have hfab : ∀ a b : V, inner ℝ (EuclideanSpace.single (e a) (1 : ℝ))
      (EuclideanSpace.single (e b) (1 : ℝ)) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    have h := orthonormal_iff_ite.mp horth (e a) (e b)
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      rw [ite_eq_left rfl] at h
      exact h
    · rw [ite_eq_right hab]
      rw [ite_eq_right (fun hcon => hab (e.injective hcon))] at h
      exact h
  have hfac : ∀ a : V, inner ℝ (EuclideanSpace.single (e a) (1 : ℝ))
      ((Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ)) =
      (Fintype.card V : ℝ)⁻¹ := by
    intro a
    rw [real_inner_smul_right, inner_sum]
    simp_rw [hfab a]
    simp
  have hSS : inner ℝ (∑ v, EuclideanSpace.single (e v) (1 : ℝ))
      (∑ v, EuclideanSpace.single (e v) (1 : ℝ)) = Fintype.card V := by
    rw [sum_inner]
    simp_rw [inner_sum, hfab, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [Finset.sum_const, Finset.card_univ]
  have hcc : inner ℝ
      ((Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ))
      ((Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ)) =
      (Fintype.card V : ℝ)⁻¹ := by
    rw [real_inner_smul_left, real_inner_smul_right, hSS, inv_mul_cancel₀ hn0, mul_one]
  have hnorm2 : ∀ a : V, ‖EuclideanSpace.single (e a) (1 : ℝ) -
      (Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ)‖ ^ 2 =
      ((Fintype.card V : ℝ) - 1) / Fintype.card V := by
    intro a
    have hfa : ‖EuclideanSpace.single (e a) (1 : ℝ)‖ = 1 := by
      have h := hfab a a
      rw [ite_eq_left rfl] at h
      rw [real_inner_self_eq_norm_sq] at h
      have hnn := norm_nonneg (EuclideanSpace.single (e a) (1 : ℝ))
      nlinarith [sq_nonneg (‖EuclideanSpace.single (e a) (1 : ℝ)‖ - 1)]
    rw [norm_sub_sq_real, hfa, hfac a, ← real_inner_self_eq_norm_sq, hcc]
    field_simp
    ring
  set s : ℝ := Real.sqrt (((Fintype.card V : ℝ) - 1) / Fintype.card V)
  have hnpos : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) / Fintype.card V :=
    div_pos (by linarith) (by linarith)
  have hs2 : s ^ 2 = ((Fintype.card V : ℝ) - 1) / Fintype.card V :=
    Real.sq_sqrt hnpos.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hnpos
  have hwa : ∀ a : V, ‖EuclideanSpace.single (e a) (1 : ℝ) -
      (Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ)‖ = s := by
    intro a
    have h2 := hnorm2 a
    have h3 : Real.sqrt (‖EuclideanSpace.single (e a) (1 : ℝ) -
        (Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ)‖ ^ 2) =
        Real.sqrt (s ^ 2) := by rw [h2, hs2]
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hspos.le] at h3
  refine ⟨fun v => s⁻¹ • (EuclideanSpace.single (e v) (1 : ℝ) -
    (Fintype.card V : ℝ)⁻¹ • ∑ w, EuclideanSpace.single (e w) (1 : ℝ)), ?_, ?_, ?_⟩
  · have h1 : 1 < Fintype.card V := by omega
    exact_mod_cast h1
  · intro v
    rw [norm_smul, hwa v, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos),
      inv_mul_cancel₀ hspos.ne']
  · intro a b hab
    have hne : a ≠ b := G.ne_of_adj hab
    rw [real_inner_smul_left, real_inner_smul_right]
    have hsub : inner ℝ (EuclideanSpace.single (e a) (1 : ℝ) -
        (Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ))
        (EuclideanSpace.single (e b) (1 : ℝ) -
        (Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ)) =
        -((Fintype.card V : ℝ)⁻¹) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hfab a b, ite_eq_right hne,
        hfac a]
      have hcfb : inner ℝ
          ((Fintype.card V : ℝ)⁻¹ • ∑ v, EuclideanSpace.single (e v) (1 : ℝ))
          (EuclideanSpace.single (e b) (1 : ℝ)) = (Fintype.card V : ℝ)⁻¹ :=
        (real_inner_comm _ _).trans (hfac b)
      rw [hcfb, hcc]
      ring
    rw [hsub]
    have hnpos_ne : ((Fintype.card V : ℝ) - 1) / Fintype.card V ≠ 0 := hnpos.ne'
    have hnm1 : (Fintype.card V : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    have hss : s⁻¹ * s⁻¹ = (((Fintype.card V : ℝ) - 1) / Fintype.card V)⁻¹ := by
      rw [← mul_inv, ← pow_two, hs2]
    rw [← mul_assoc, hss]
    field_simp

/-- A nonempty set of reals bounded below admits a sequence converging to its infimum. -/
private theorem exists_seq_tendsto_sInf {S : Set ℝ} (hne : S.Nonempty)
    (hbdd : BddBelow S) :
    ∃ k : ℕ → ℝ, (∀ m, k m ∈ S) ∧ Filter.Tendsto k Filter.atTop (nhds (sInf S)) := by
  have hmem : ∀ m : ℕ, ∃ t ∈ S, t < sInf S + 1 / ((m : ℝ) + 1) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact (csInf_lt_iff hbdd hne).mp (lt_add_of_pos_right _ hpos)
  choose k hkS hklt using hmem
  refine ⟨k, hkS, ?_⟩
  have hsub : Filter.Tendsto (fun m => k m - sInf S) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun m => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hge : sInf S ≤ k m := csInf_le hbdd (hkS m)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hlt := hklt m
    linarith
  have h := hsub.add_const (sInf S)
  simpa using h

/-- For a finite vertex set and the unit sphere of a finite-dimensional Euclidean space, a sequence
of sphere-valued vertex labelings has a subsequence converging to a sphere-valued labeling. -/
private theorem exists_tendsto_subseq_sphere {V : Type*} [Fintype V] {n : ℕ}
    (u : ℕ → V → EuclideanSpace ℝ (Fin n)) (hu : ∀ m v, ‖u m v‖ = 1) :
    ∃ a : V → EuclideanSpace ℝ (Fin n), (∀ v, ‖a v‖ = 1) ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds a) := by
  have hcompact : IsCompact {w : V → EuclideanSpace ℝ (Fin n) | ∀ v, ‖w v‖ = 1} := by
    have h : {w : V → EuclideanSpace ℝ (Fin n) | ∀ v, ‖w v‖ = 1}
        = Set.univ.pi (fun _ : V => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      ext w
      simp [Set.mem_pi]
    rw [h]
    exact isCompact_univ_pi (fun _ => isCompact_sphere _ _)
  obtain ⟨a, ha_mem, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (fun m v => hu m v)
  exact ⟨a, ha_mem, φ, hφ, hlim⟩

/-- Convergence of a subsequence of labelings implies pointwise convergence. -/
private theorem tendsto_subseq_apply {V : Type*} [Fintype V] {n : ℕ}
    {u : ℕ → V → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    {a : V → EuclideanSpace ℝ (Fin n)}
    (hlim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds a)) (v : V) :
    Filter.Tendsto (fun m => u (φ m) v) Filter.atTop (nhds (a v)) :=
  (continuous_apply v).tendsto a |>.comp hlim

/-- The edge bound `-1 / (k - 1)` converges along parameters whose limit is different from `1`. -/
private theorem tendsto_neg_one_div_sub {S : Set ℝ} {k : ℕ → ℝ} {φ : ℕ → ℕ}
    (hklim : Filter.Tendsto (fun m => k (φ m)) Filter.atTop (nhds (sInf S)))
    (hne : sInf S - 1 ≠ 0) :
    Filter.Tendsto (fun m => (-1 : ℝ) / (k (φ m) - 1)) Filter.atTop
      (nhds ((-1 : ℝ) / (sInf S - 1))) :=
  tendsto_const_nhds.div (hklim.sub tendsto_const_nhds) hne

/-- For a finite simple graph with an edge, the vector chromatic number is the minimum of its
defining set of parameters. -/
private theorem isLeast_vectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : ∃ i j, G.Adj i j) :
    IsLeast {k : ℝ | ∃ u, G.IsVectorColoring k u}
      (sInf {k : ℝ | ∃ u, G.IsVectorColoring k u}) := by
  obtain ⟨u₀, hu₀⟩ := exists_strictVectorColoring_card G hE
  have hne : {k : ℝ | ∃ u, G.IsVectorColoring k u}.Nonempty :=
    ⟨_, _, isVectorColoring_of_isStrict G hu₀⟩
  have hbdd : BddBelow {k : ℝ | ∃ u, G.IsVectorColoring k u} := by
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨w, hw⟩ := hk
    exact le_of_lt hw.1
  obtain ⟨k, hkS, hklim_all⟩ := exists_seq_tendsto_sInf hne hbdd
  have hmem : ∀ m, ∃ w, G.IsVectorColoring (k m) w := fun m => hkS m
  choose u hu using hmem
  have hnorms : ∀ m v, ‖u m v‖ = 1 := fun m v => (hu m).2.1 v
  obtain ⟨a, ha_norm, φ, hφ, hlim⟩ := exists_tendsto_subseq_sphere u hnorms
  have hklim : Filter.Tendsto (fun m => k (φ m)) Filter.atTop
      (nhds (sInf {k : ℝ | ∃ u, G.IsVectorColoring k u})) :=
    hklim_all.comp hφ.tendsto_atTop
  have hge2 : 2 ≤ sInf {k : ℝ | ∃ u, G.IsVectorColoring k u} :=
    le_csInf hne (fun t ht => by
      obtain ⟨w, hw⟩ := ht
      exact two_le_of_isVectorColoring G hw hE)
  have hlim_coloring : G.IsVectorColoring (sInf {k : ℝ | ∃ u, G.IsVectorColoring k u}) a := by
    refine ⟨by linarith, ha_norm, fun i j hij => ?_⟩
    have hi := tendsto_subseq_apply hlim i
    have hj := tendsto_subseq_apply hlim j
    have hinner_lim : Filter.Tendsto (fun m => inner ℝ (u (φ m) i) (u (φ m) j))
        Filter.atTop (nhds (inner ℝ (a i) (a j))) := hi.inner hj
    have hbound : Filter.Tendsto (fun m => (-1 : ℝ) / (k (φ m) - 1)) Filter.atTop
        (nhds ((-1 : ℝ) / (sInf {k : ℝ | ∃ u, G.IsVectorColoring k u} - 1))) :=
      tendsto_neg_one_div_sub hklim (by linarith)
    have hedge : ∀ m, inner ℝ (u (φ m) i) (u (φ m) j) ≤ (-1 : ℝ) / (k (φ m) - 1) :=
      fun m => (hu (φ m)).2.2 i j hij
    have hsub := hinner_lim.sub hbound
    have h0 := le_of_tendsto hsub
      (Filter.Eventually.of_forall (fun m => sub_nonpos.mpr (hedge m)))
    linarith
  have hmemS : sInf {k : ℝ | ∃ u, G.IsVectorColoring k u} ∈
      {k : ℝ | ∃ u, G.IsVectorColoring k u} := ⟨a, hlim_coloring⟩
  exact ⟨hmemS, fun t ht => csInf_le hbdd ht⟩

/-- For a finite simple graph with an edge, the strict vector chromatic number is the minimum of its
defining set. -/
private theorem isLeast_strictVectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : ∃ i j, G.Adj i j) :
    IsLeast {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}
      (sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}) := by
  obtain ⟨u₀, hu₀⟩ := exists_strictVectorColoring_card G hE
  have hne : {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}.Nonempty := ⟨_, u₀, hu₀⟩
  have hbdd : BddBelow {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} := by
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨w, hw⟩ := hk
    exact le_of_lt hw.1
  obtain ⟨k, hkS, hklim_all⟩ := exists_seq_tendsto_sInf hne hbdd
  have hmem : ∀ m, ∃ w, G.IsStrictVectorColoring (k m) w := fun m => hkS m
  choose u hu using hmem
  have hnorms : ∀ m v, ‖u m v‖ = 1 := fun m v => (hu m).2.1 v
  obtain ⟨a, ha_norm, φ, hφ, hlim⟩ := exists_tendsto_subseq_sphere u hnorms
  have hklim : Filter.Tendsto (fun m => k (φ m)) Filter.atTop
      (nhds (sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u})) :=
    hklim_all.comp hφ.tendsto_atTop
  have hge2 : 2 ≤ sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} :=
    le_csInf hne (fun t ht => by
      obtain ⟨w, hw⟩ := ht
      exact two_le_of_isStrictVectorColoring G hw hE)
  have hlim_coloring :
      G.IsStrictVectorColoring (sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}) a := by
    refine ⟨by linarith, ha_norm, fun i j hij => ?_⟩
    have hi := tendsto_subseq_apply hlim i
    have hj := tendsto_subseq_apply hlim j
    have hinner_lim : Filter.Tendsto (fun m => inner ℝ (u (φ m) i) (u (φ m) j))
        Filter.atTop (nhds (inner ℝ (a i) (a j))) := hi.inner hj
    have hbound : Filter.Tendsto (fun m => (-1 : ℝ) / (k (φ m) - 1)) Filter.atTop
        (nhds ((-1 : ℝ) / (sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} - 1))) :=
      tendsto_neg_one_div_sub hklim (by linarith)
    have hedge : ∀ m, inner ℝ (u (φ m) i) (u (φ m) j) = (-1 : ℝ) / (k (φ m) - 1) :=
      fun m => (hu (φ m)).2.2 i j hij
    have hcongr : (fun m => inner ℝ (u (φ m) i) (u (φ m) j)) =
        fun m => (-1 : ℝ) / (k (φ m) - 1) := funext hedge
    have h' : Filter.Tendsto (fun m => (-1 : ℝ) / (k (φ m) - 1)) Filter.atTop
        (nhds (inner ℝ (a i) (a j))) := by
      rw [← hcongr]
      exact hinner_lim
    exact tendsto_nhds_unique h' hbound
  have hmemS : sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} ∈
      {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} := ⟨a, hlim_coloring⟩
  exact ⟨hmemS, fun t ht => csInf_le hbdd ht⟩

/-- For a finite simple graph with an edge, the vector-coloring SDP attains its minimum at
`α = -1 / (χᵥ(G) - 1)`. -/
private theorem isLeast_vectorColoringSDP {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : ∃ i j, G.Adj i j) :
    IsLeast {α : ℝ | ∃ M, G.VectorColoringSDPFeasible α M}
      (-1 / (G.vectorChromaticNumber - 1)) := by
  have hvec := isLeast_vectorColoring G hE
  obtain ⟨uχ, huχ⟩ := hvec.1
  obtain ⟨hχ1, hχnorm, hχinner⟩ := huχ
  refine ⟨?_, ?_⟩
  · refine ⟨Matrix.gram ℝ uχ, ⟨Matrix.posSemidef_gram ℝ uχ, fun i => ?_⟩,
      fun i j hij => ?_⟩
    · rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hχnorm i, one_pow]
    · rw [Matrix.gram_apply]
      exact hχinner i j hij
  · intro α hα
    obtain ⟨M, hMfeas, hMle⟩ := hα
    obtain ⟨hMpsd, hMdiag⟩ := hMfeas
    by_cases hα0 : α < 0
    · obtain ⟨v, hvnorm, hgram⟩ :=
        (MathlibExt.Combinatorics.Optimization.GoemansWilliamson.sdpFeasible_iff_exists_unit_vectors
          (le_refl (Fintype.card V)) M).mp ⟨hMpsd, hMdiag⟩
      have hαne : α ≠ 0 := ne_of_lt hα0
      have h1α : (1 : ℝ) / α < 0 := one_div_neg.mpr hα0
      have hk1 : (1 : ℝ) < 1 - 1 / α := by linarith
      have heq : (-1 : ℝ) / ((1 - 1 / α) - 1) = α := by
        field_simp
        ring
      have hmem : (1 - 1 / α) ∈ {k : ℝ | ∃ u, G.IsVectorColoring k u} := by
        refine ⟨v, hk1, hvnorm, fun i j hij => ?_⟩
        have hMij := hMle i j hij
        rw [← hgram, Matrix.gram_apply] at hMij
        rw [heq]
        exact hMij
      have hle := hvec.2 hmem
      have hA : (0 : ℝ) < sInf {k : ℝ | ∃ u, G.IsVectorColoring k u} - 1 := by
        linarith [hχ1]
      have hB : (0 : ℝ) < (1 - 1 / α) - 1 := by linarith
      have hAB : sInf {k : ℝ | ∃ u, G.IsVectorColoring k u} - 1 ≤ (1 - 1 / α) - 1 := by
        linarith
      have hdiv := one_div_le_one_div_of_le hA hAB
      have heq2 : (-1 : ℝ) / ((1 - 1 / α) - 1) = α := heq
      rw [neg_div, ← heq2, neg_div]
      exact neg_le_neg hdiv
    · have hαnn : 0 ≤ α := not_lt.mp hα0
      have hχ1' : (1 : ℝ) < G.vectorChromaticNumber := hχ1
      have hneg : (-1 : ℝ) / (G.vectorChromaticNumber - 1) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by linarith)
      linarith

/-- For a finite simple graph with at least one vertex and at least one edge, the vector
and strict vector chromatic numbers are the smallest real parameters admitting their
respective colorings, and both minima are attained. The SDP minimizing `α` over positive
semidefinite matrices with unit diagonal and edge entries at most `α` attains its minimum
at `α = -1 / (vectorChromaticNumber G - 1)`. The vectors have dimension `Fintype.card V`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008. -/
public theorem vectorChromaticNumber_isLeast_and_sdp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 1 ≤ Fintype.card V) (hE : ∃ i j, G.Adj i j) :
    IsLeast {k : ℝ | ∃ u, G.IsVectorColoring k u} G.vectorChromaticNumber ∧
      IsLeast {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} G.strictVectorChromaticNumber ∧
      IsLeast {α : ℝ | ∃ M, G.VectorColoringSDPFeasible α M}
        (-1 / (G.vectorChromaticNumber - 1)) := by
  have _ : 1 ≤ Fintype.card V := hV
  have hvec := isLeast_vectorColoring G hE
  have hstrict := isLeast_strictVectorColoring G hE
  have hsdp := isLeast_vectorColoringSDP G hE
  exact ⟨hvec, hstrict, hsdp⟩

end SimpleGraph
