/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.TestPair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The exponential moment of the panel sum at one site

For test pairs in one tree with pairwise disjoint edge sets, the panel sum
`V = ∑_i α_i ŝ_{y_i} ŝ_{z_i}` at one site satisfies
`E[e^{-λ V}] ≤ exp(-λ ∑_{near} μ_i + λ² I/2 + |far| (e^{|λ|} - 1) q)`,
where `μ_i` is the mean of the `i`-th term, a pair is near when its roots are closer than
`γ_t`, and `q` bounds the probability that the designated hat of a far pair is entirely open
in the random-cluster representation. Conditionally on the states of the designated hats, the
terms of far pairs with a closed hat peel off one at a time, deepest first (each contributes at
most `cosh λ`), the near terms are independent, and each far pair with an open hat contributes
at most `e^{|λ|}`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] [Fintype X]

section

variable {T : UTree X} {I : ℕ} (P : Fin I → TestPair T) (α : Fin I → ℝ) (γt : ℕ) {f : ℝ}

-- The `i`-th term of the panel sum.
noncomputable def Ustat (i : Fin I) (σ : X → Bool) : ℝ :=
  α i * sHat (P i).RY σ * sHat (P i).RZ σ

-- The edge set of the `i`-th pair.
def Fpair (i : Fin I) : Finset (List Bool) :=
  pairF T γt (P i).y (P i).z (P i).SY (P i).SZ

-- The near pairs (roots closer than `γ_t`) and the far ones.
def nearSet : Finset (Fin I) := Finset.univ.filter fun i => gdist (P i).y (P i).z < γt

def farSet : Finset (Fin I) := Finset.univ.filter fun i => ¬gdist (P i).y (P i).z < γt

-- The union of the designated hats of the far pairs.
def Hset : Finset (List Bool) := (farSet P γt).biUnion fun i => dhat γt (P i).y (P i).z

theorem sgn_three (x : ℝ) : sgn x = -1 ∨ sgn x = 0 ∨ sgn x = 1 := by
  unfold sgn; split_ifs <;> simp

omit [Fintype X] in
theorem Ustat_three (hα : ∀ i, α i = 1 ∨ α i = -1) (i : Fin I) (σ : X → Bool) :
    Ustat P α i σ = -1 ∨ Ustat P α i σ = 0 ∨ Ustat P α i σ = 1 := by
  unfold Ustat sHat
  rcases hα i with h | h <;>
  rcases sgn_three ((margU (P i).RY true (projS (P i).RY.labels.toFinset σ)).toReal -
    (margU (P i).RY false (projS (P i).RY.labels.toFinset σ)).toReal) with h1 | h1 | h1 <;>
  rcases sgn_three ((margU (P i).RZ true (projS (P i).RZ.labels.toFinset σ)).toReal -
    (margU (P i).RZ false (projS (P i).RZ.labels.toFinset σ)).toReal) with h2 | h2 | h2 <;>
  simp [h, h1, h2]

omit [Fintype X] in
theorem Ustat_mem_Icc (hα : ∀ i, α i = 1 ∨ α i = -1) (i : Fin I) (σ : X → Bool) :
    Ustat P α i σ ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Ustat_three P α hα i σ with h | h | h <;> rw [h] <;> norm_num

omit [Fintype X] in
theorem Hset_subset_uaddrs : Hset P γt ⊆ (uaddrs T).toFinset := by
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  have hfar : ¬gdist (P i).y (P i).z < γt := (Finset.mem_filter.mp hi).2
  exact pathE_subset_uaddrs (P i).hy (P i).hz
    (dhat_subset_pathE (P i).y_ne_nil (P i).z_ne_nil (by omega) he)

/-! ### Flips -/

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
theorem Ustat_flip_odd (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (i : Fin I) {B : Finset X}
    (h : ((P i).SY ⊆ B ∧ Disjoint (P i).SZ B) ∨ ((P i).SZ ⊆ B ∧ Disjoint (P i).SY B))
    (σ : X → Bool) : Ustat P α i (flipS B σ) = -Ustat P α i σ := by
  have hY := sHat_flipS_below ((P i).RY_lengths hT) (B := B) σ
  have hZ := sHat_flipS_below ((P i).RZ_lengths hT) (B := B) σ
  rw [(P i).hSY] at hY
  rw [(P i).hSZ] at hZ
  unfold Ustat
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hY.1 h1, hZ.2 h2]; ring
  · rw [hY.2 h2, hZ.1 h1]; ring

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
theorem Ustat_flip_even (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (i : Fin I) {B : Finset X}
    (h : (P i).SY ∪ (P i).SZ ⊆ B ∨ Disjoint ((P i).SY ∪ (P i).SZ) B)
    (σ : X → Bool) : Ustat P α i (flipS B σ) = Ustat P α i σ := by
  have hY := sHat_flipS_below ((P i).RY_lengths hT) (B := B) σ
  have hZ := sHat_flipS_below ((P i).RZ_lengths hT) (B := B) σ
  rw [(P i).hSY] at hY
  rw [(P i).hSZ] at hZ
  unfold Ustat
  rcases h with h | h
  · rw [hY.1 (Finset.subset_union_left.trans h), hZ.1 (Finset.subset_union_right.trans h)]; ring
  · rw [hY.2 (Finset.disjoint_of_subset_left Finset.subset_union_left h),
      hZ.2 (Finset.disjoint_of_subset_left Finset.subset_union_right h)]

omit [Fintype X] in
theorem Ustat_dep (i : Fin I) {σ σ' : X → Bool}
    (h : ∀ x ∈ (P i).SY ∪ (P i).SZ, σ x = σ' x) : Ustat P α i σ = Ustat P α i σ' := by
  unfold Ustat
  rw [sHat_congr (P i).RY fun x hx => h x (Finset.mem_union_left _
      ((P i).hSY ▸ List.mem_toFinset.mpr hx)),
    sHat_congr (P i).RZ fun x hx => h x (Finset.mem_union_right _
      ((P i).hSZ ▸ List.mem_toFinset.mpr hx))]

omit [Fintype X] in
theorem mem_Fpair_of_near {i : Fin I} (hi : i ∈ nearSet P γt) :
    Fpair P γt i = edgesBelow T (P i).y (P i).SY ∪ edgesBelow T (P i).z (P i).SZ ∪
      pathE (P i).y (P i).z := by
  unfold Fpair pairF; simp only [(Finset.mem_filter.mp hi).2, ite_true]

omit [Fintype X] in
theorem edgesBelow_subset_Fpair (i : Fin I) :
    edgesBelow T (P i).y (P i).SY ∪ edgesBelow T (P i).z (P i).SZ ⊆ Fpair P γt i := by
  unfold Fpair pairF
  split_ifs
  · exact Finset.subset_union_left
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)

omit [Fintype X] in
theorem Hset_subset_Fpair {e : List Bool} (he : e ∈ Hset P γt) :
    ∃ i ∈ farSet P γt, e ∈ Fpair P γt i := by
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  exact ⟨i, hi, dhat_subset_pairF T (Finset.mem_filter.mp hi).2 he⟩

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- The flip at a closed edge of the designated hat of a deepest closed-hat pair: that pair's
term is odd; the other closed-hat terms and all near terms are unchanged. -/
theorem peel_hyp (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup)
    (hF : ∀ i j, i ≠ j → Disjoint (Fpair P γt i) (Fpair P γt j))
    (ω : Hset P γt → Bool) (C' : Finset (Fin I))
    (hC' : ∀ i ∈ C', i ∈ farSet P γt ∧ ∃ e ∈ dhat γt (P i).y (P i).z, θω T (Hset P γt) ω e = 0)
    (hne : C'.Nonempty) :
    ∃ i ∈ C', ∃ h ∈ uaddrs T, θω T (Hset P γt) ω h = 0 ∧
      (∀ σ, Ustat P α i (flipS (ubelow T h) σ) = -Ustat P α i σ) ∧
      (∀ j ∈ C', j ≠ i → ∀ σ, Ustat P α j (flipS (ubelow T h) σ) = Ustat P α j σ) ∧
      (∀ k ∈ nearSet P γt, ∀ σ, Ustat P α k (flipS (ubelow T h) σ) = Ustat P α k σ) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image C'
    (fun i => depth (deeper (P i).y (P i).z)) hne
  obtain ⟨hfar, h, hh, h0⟩ := hC' i hi
  have hfar' : ¬gdist (P i).y (P i).z < γt := (Finset.mem_filter.mp hfar).2
  have hhH : h ∈ Hset P γt := Finset.mem_biUnion.mpr ⟨i, hfar, hh⟩
  have hU : h ∈ uaddrs T := List.mem_toFinset.mp (Hset_subset_uaddrs P γt hhH)
  obtain ⟨h1, h2, -⟩ := (mem_uaddrs_iff T h).mp hU
  have hp : h ∈ pathE (P i).y (P i).z :=
    dhat_subset_pathE (P i).y_ne_nil (P i).z_ne_nil (by omega) hh
  have hFi : h ∈ Fpair P γt i := dhat_subset_pairF T hfar' hh
  refine ⟨i, hi, h, hU, h0, fun σ => Ustat_flip_odd P α hT i
    (sides_of_mem_pathE (P i).y_ne_nil (P i).z_ne_nil hnd ((P i).bY hnd) ((P i).bZ hnd)
      (P i).hco hp) σ, ?_, ?_⟩
  · intro j hj hji σ
    have hjfar : ¬gdist (P j).y (P j).z < γt := (Finset.mem_filter.mp (hC' j hj).1).2
    have hnp : h ∉ pathE (P j).y (P j).z := fun hp' =>
      Finset.disjoint_left.mp (dhat_disjoint_pathE (P i).y_ne_nil (P i).z_ne_nil
        (P j).y_ne_nil (P j).z_ne_nil hfar' hjfar (hF i j (Ne.symm hji)) (hmax j hj)) hh hp'
    have hnE : h ∉ edgesBelow T (P j).y (P j).SY ∪ edgesBelow T (P j).z (P j).SZ := fun he =>
      Finset.disjoint_left.mp (hF i j (Ne.symm hji)) hFi (edgesBelow_subset_Fpair P γt j he)
    refine Ustat_flip_even P α hT j (sides_of_notMem_linkage (P j).y_ne_nil (P j).z_ne_nil hnd
      ((P j).bY hnd) ((P j).bZ hnd) h1 h2 ?_) σ
    simp only [Finset.mem_union, not_or] at hnE ⊢
    exact ⟨hnE, hnp⟩
  · intro k hk σ
    have hki : k ≠ i := fun h' => by
      rw [h'] at hk; exact hfar' (Finset.mem_filter.mp hk).2
    have hnF : h ∉ Fpair P γt k := fun hk' => Finset.disjoint_left.mp (hF i k (Ne.symm hki)) hFi hk'
    rw [mem_Fpair_of_near P γt hk] at hnF
    exact Ustat_flip_even P α hT k (sides_of_notMem_linkage (P k).y_ne_nil (P k).z_ne_nil hnd
      ((P k).bY hnd) ((P k).bZ hnd) h1 h2 hnF) σ

/-! ### Near pairs -/

omit [Fintype X] in
theorem near_disjoint (hnd : T.labels.Nodup) (hS : ∀ i, Disjoint (P i).SY (P i).SZ)
    (hF : ∀ i j, i ≠ j → Disjoint (Fpair P γt i) (Fpair P γt j))
    {i j : Fin I} (hi : i ∈ nearSet P γt) (hj : j ∈ nearSet P γt) (hij : i ≠ j) :
    Disjoint ((P i).SY ∪ (P i).SZ) ((P j).SY ∪ (P j).SZ) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have h1 := (P i).pend_mem_linkage hnd (hS i) hxi
  have h2 := (P j).pend_mem_linkage hnd (hS j) hxj
  rw [← mem_Fpair_of_near P γt hi] at h1
  rw [← mem_Fpair_of_near P γt hj] at h2
  exact Finset.disjoint_left.mp (hF i j hij) h1 h2

omit [Fintype X] in
theorem near_mem_Fpair_of_splits (hnd : T.labels.Nodup) {i : Fin I} (hi : i ∈ nearSet P γt)
    {e : List Bool} (he : e ∈ uaddrs T) (hsp : Splits (ubelow T e) ((P i).SY ∪ (P i).SZ)) :
    e ∈ Fpair P γt i := by
  obtain ⟨h1, h2, -⟩ := (mem_uaddrs_iff T e).mp he
  rw [mem_Fpair_of_near P γt hi]
  exact mem_linkage_of_splits hnd (P i).y_ne_nil (P i).z_ne_nil ((P i).bY hnd) ((P i).bZ hnd)
    h1 h2 hsp

/- Near terms keep their law under the random-cluster correlations on the designated hats. -/
theorem near_pmfExp_θω (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup)
    (hL : ∀ x : X, x ∈ T.labels) (hF : ∀ i j, i ≠ j → Disjoint (Fpair P γt i) (Fpair P γt j))
    (ω : Hset P γt → Bool) {i : Fin I} (hi : i ∈ nearSet P γt) (φ : ℝ → ℝ) :
    pmfExp (ulawθ T (θω T (Hset P γt) ω)) (fun σ => φ (Ustat P α i σ)) =
      pmfExp (leafLaw T) (fun σ => φ (Ustat P α i σ)) := by
  rw [leafLaw_eq_ulawθ hT hnd hL]
  refine pmfExp_ulawθ_congr_of_flipInv (θω_mem hT _ ω) (θ₀_mem hT) hnd hL
    (S := (P i).SY ∪ (P i).SZ) (fun σ σ' h => by rw [Ustat_dep P α i h])
    (fun σ => by rw [Ustat_flip_even P α hT i (Or.inl le_rfl)]) ?_
  intro e he hsp
  have heF := near_mem_Fpair_of_splits P γt hnd hi he hsp
  have heH : e ∉ Hset P γt := by
    intro heH
    obtain ⟨j, hj, hej⟩ := Hset_subset_Fpair P γt heH
    have hji : j ≠ i := fun h' => by
      rw [h'] at hj; exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
    exact Finset.disjoint_left.mp (hF j i hji) hej heF
  simp only [θω, heH, dite_false]

/-! ### Open designated hats -/

omit [DecidableEq X] [Fintype X] in
theorem θω_zero_or_one {H : Finset (List Bool)} (ω : H → Bool) {e : List Bool} (he : e ∈ H) :
    θω T H ω e = 0 ∨ θω T H ω e = 1 := by
  simp only [θω, he, dite_true]; split_ifs <;> simp

omit [DecidableEq X] [Fintype X] in
theorem θ₀_le_exp {T : UTree X} {f : ℝ} (hT : ∀ w ∈ utreeEdgeLengths T, f ≤ w) {e : List Bool}
    (he : e ∈ uaddrs T) : θ₀ T e ≤ Real.exp (-f) :=
  Real.exp_le_exp.mpr (by linarith [hT _ (uw_mem he)])

omit [Fintype X] in
/- **The exponential moment of the number of open designated hats.** -/
theorem sum_bernH_open (hT : ∀ w ∈ utreeEdgeLengths T, f ≤ w) (hf0 : 0 ≤ f)
    (hF : ∀ i j, i ≠ j → Disjoint (Fpair P γt i) (Fpair P γt j)) (c : ℝ) (hc : 0 ≤ c) :
    ∑ ω : Hset P γt → Bool, (bernH (Hset P γt) (θ₀ T)
        (θ₀_mem fun w hw => hf0.trans (hT w hw)) ω).toReal *
      ∏ i ∈ farSet P γt, (1 + c * ∏ e ∈ dhat γt (P i).y (P i).z, θω T (Hset P γt) ω e) ≤
      Real.exp ((farSet P γt).card * c * Real.exp (-f * ((γt + 1) / 2 : ℕ))) := by
  have hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w := fun w hw => hf0.trans (hT w hw)
  have hdisj : ∀ i ∈ farSet P γt, ∀ j ∈ farSet P γt, i ≠ j →
      Disjoint (dhat γt (P i).y (P i).z) (dhat γt (P j).y (P j).z) := fun i hi j hj hij =>
    Finset.disjoint_of_subset_left (dhat_subset_pairF T (Finset.mem_filter.mp hi).2)
      (Finset.disjoint_of_subset_right (dhat_subset_pairF T (Finset.mem_filter.mp hj).2)
        (hF i j hij))
  simp only [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hJ : ∀ J ∈ (farSet P γt).powerset, ∑ ω : Hset P γt → Bool,
      (bernH (Hset P γt) (θ₀ T) (θ₀_mem hT0) ω).toReal *
        ∏ i ∈ J, (c * ∏ e ∈ dhat γt (P i).y (P i).z, θω T (Hset P γt) ω e) =
      ∏ i ∈ J, (c * ∏ e ∈ dhat γt (P i).y (P i).z, θ₀ T e) := by
    intro J hJ
    have hJf := Finset.mem_powerset.mp hJ
    simp only [Finset.prod_mul_distrib, Finset.prod_const]
    have hsub : J.biUnion (fun i => dhat γt (P i).y (P i).z) ⊆ Hset P γt := fun e he => by
      obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨i, hJf hi, he⟩
    have hpd : Set.PairwiseDisjoint (↑J) (fun i => dhat γt (P i).y (P i).z) :=
      fun i hi j hj hij => hdisj i (hJf hi) j (hJf hj) hij
    simp only [← Finset.prod_biUnion hpd]
    rw [← sum_bernH_prod_θω hT0 hsub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [Finset.sum_congr rfl hJ, ← Finset.prod_one_add]
  calc ∏ i ∈ farSet P γt, (1 + c * ∏ e ∈ dhat γt (P i).y (P i).z, θ₀ T e)
      ≤ ∏ i ∈ farSet P γt, Real.exp (c * Real.exp (-f * ((γt + 1) / 2 : ℕ))) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_
        · have : 0 ≤ ∏ e ∈ dhat γt (P i).y (P i).z, θ₀ T e :=
            Finset.prod_nonneg fun e _ => (θ₀_mem hT0 e).1
          positivity
        · have hfar : ¬gdist (P i).y (P i).z < γt := (Finset.mem_filter.mp hi).2
          have hcard := card_dhat (P i).y_ne_nil (P i).z_ne_nil (γt := γt) (by omega)
          have hp : ∏ e ∈ dhat γt (P i).y (P i).z, θ₀ T e ≤ Real.exp (-f * ((γt + 1) / 2 : ℕ)) :=
            calc ∏ e ∈ dhat γt (P i).y (P i).z, θ₀ T e
                ≤ ∏ e ∈ dhat γt (P i).y (P i).z, Real.exp (-f) :=
                  Finset.prod_le_prod₀ (fun e _ => (θ₀_mem hT0 e).1) fun e he =>
                    θ₀_le_exp hT (List.mem_toFinset.mp (Hset_subset_uaddrs P γt
                      (Finset.mem_biUnion.mpr ⟨i, hi, he⟩)))
              _ = Real.exp (-f * ((γt + 1) / 2 : ℕ)) := by
                  rw [Finset.prod_const, hcard, ← Real.exp_nat_mul]; ring_nf
          calc 1 + c * ∏ e ∈ dhat γt (P i).y (P i).z, θ₀ T e
              ≤ 1 + c * Real.exp (-f * ((γt + 1) / 2 : ℕ)) := by gcongr
            _ ≤ Real.exp (c * Real.exp (-f * ((γt + 1) / 2 : ℕ))) := by
                have := Real.add_one_le_exp (c * Real.exp (-f * ((γt + 1) / 2 : ℕ))); linarith
      _ = Real.exp ((farSet P γt).card * c * Real.exp (-f * ((γt + 1) / 2 : ℕ))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf

/-! ### The exponential moment at one site -/

/- **The exponential moment of the panel sum at one site.** -/
theorem siteMGF (hT : ∀ w ∈ utreeEdgeLengths T, f ≤ w) (hf0 : 0 ≤ f) (hnd : T.labels.Nodup)
    (hL : ∀ x : X, x ∈ T.labels) (hα : ∀ i, α i = 1 ∨ α i = -1)
    (hS : ∀ i, Disjoint (P i).SY (P i).SZ)
    (hF : ∀ i j, i ≠ j → Disjoint (Fpair P γt i) (Fpair P γt j)) (l : ℝ) :
    pmfExp (leafLaw T) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ)) ≤
      Real.exp (-l * ∑ i ∈ nearSet P γt, pmfExp (leafLaw T) (Ustat P α i) + l ^ 2 * I / 2 +
        (farSet P γt).card * (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ))) := by
  have hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w := fun w hw => hf0.trans (hT w hw)
  set H := Hset P γt
  set N := nearSet P γt
  set Fr := farSet P γt
  set μ : Fin I → ℝ := fun i => pmfExp (leafLaw T) (Ustat P α i)
  set c := Real.exp |l| - 1
  have hc : 0 ≤ c := by have := Real.one_le_exp (abs_nonneg l); linarith
  -- the open designated hats, as `0/1` products
  set o : (H → Bool) → Fin I → ℝ := fun ω i => ∏ e ∈ dhat γt (P i).y (P i).z, θω T H ω e
  have hdH : ∀ i ∈ Fr, dhat γt (P i).y (P i).z ⊆ H := fun i hi e he =>
    Finset.mem_biUnion.mpr ⟨i, hi, he⟩
  have ho01 : ∀ ω, ∀ i ∈ Fr, (o ω i = 1 ∧ ∀ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 1) ∨
      (o ω i = 0 ∧ ∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0) := by
    intro ω i hi
    by_cases h : ∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0
    · exact Or.inr ⟨Finset.prod_eq_zero_iff.mpr h, h⟩
    · push Not at h
      have h1 : ∀ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 1 := fun e he =>
        (θω_zero_or_one ω (hdH i hi he)).resolve_left (h e he)
      exact Or.inl ⟨Finset.prod_eq_one h1, h1⟩
  -- the per-state bound
  have hstate : ∀ ω : H → Bool,
      pmfExp (ulawθ T (θω T H ω)) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ)) ≤
        (∏ i ∈ Fr, (1 + c * o ω i)) * Real.cosh l ^ Fr.card *
          ∏ i ∈ N, Real.exp (-l * μ i + l ^ 2 / 2) := by
    intro ω
    set Cl := Fr.filter fun i => ∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0
    set G : (X → Bool) → ℝ := fun σ => ∏ i ∈ N, Real.exp (-l * Ustat P α i σ)
    have hG0 : ∀ σ, 0 ≤ G σ := fun σ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    -- pointwise: open far terms are at most `e^{|l|}`
    have hpt : ∀ σ, Real.exp (-l * ∑ i, Ustat P α i σ) ≤
        (∏ i ∈ Fr, (1 + c * o ω i)) * ((∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ)) * G σ) := by
      intro σ
      have hsplit : (Finset.univ : Finset (Fin I)) = N ∪ Fr :=
        (Finset.filter_union_filter_not_eq _ _).symm
      have hNF : Disjoint N Fr := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [Finset.mul_sum, Real.exp_sum, hsplit, Finset.prod_union hNF]
      have hFr : ∏ i ∈ Fr, Real.exp (-l * Ustat P α i σ) ≤
          (∏ i ∈ Fr, (1 + c * o ω i)) * ∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Fr
          (fun i => ∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0)]
        rw [← Finset.prod_filter_mul_prod_filter_not Fr
          (fun i => ∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0) (f := fun i => 1 + c * o ω i)]
        have hcl : ∏ i ∈ Cl, (1 + c * o ω i) = 1 := Finset.prod_eq_one fun i hi => by
          rcases ho01 ω i (Finset.mem_filter.mp hi).1 with ⟨-, h⟩ | ⟨h, -⟩
          · exfalso
            obtain ⟨e, he, he0⟩ := (Finset.mem_filter.mp hi).2
            rw [h e he] at he0; exact one_ne_zero he0
          · rw [h]; ring
        have hop : ∏ i ∈ Fr.filter (fun i => ¬∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0),
            Real.exp (-l * Ustat P α i σ) ≤
            ∏ i ∈ Fr.filter (fun i => ¬∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0),
              (1 + c * o ω i) := by
          refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
          obtain ⟨hiF, hno⟩ := Finset.mem_filter.mp hi
          rcases ho01 ω i hiF with ⟨h, -⟩ | ⟨-, h⟩
          · rw [h, mul_one]
            have hU := Ustat_mem_Icc P α hα i σ
            have : -l * Ustat P α i σ ≤ |l| := by
              have h1 : |(-l) * Ustat P α i σ| ≤ |l| := by
                rw [abs_mul, abs_neg]
                exact mul_le_of_le_one_right (abs_nonneg l) (abs_le.mpr ⟨hU.1, hU.2⟩)
              exact (le_abs_self _).trans h1
            simp only [c]; linarith [Real.exp_le_exp.mpr this]
          · exact absurd h hno
        rw [hcl, one_mul]
        calc (∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ)) *
              ∏ i ∈ Fr.filter (fun i => ¬∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0),
                Real.exp (-l * Ustat P α i σ)
            ≤ (∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ)) *
              ∏ i ∈ Fr.filter (fun i => ¬∃ e ∈ dhat γt (P i).y (P i).z, θω T H ω e = 0),
                (1 + c * o ω i) :=
              mul_le_mul_of_nonneg_left hop (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          _ = _ := by ring
      have hGN : ∏ i ∈ N, Real.exp (-l * Ustat P α i σ) = G σ := rfl
      rw [hGN]
      calc G σ * ∏ i ∈ Fr, Real.exp (-l * Ustat P α i σ)
          ≤ G σ * ((∏ i ∈ Fr, (1 + c * o ω i)) * ∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ)) :=
            mul_le_mul_of_nonneg_left hFr (hG0 σ)
        _ = _ := by ring
    have hθ := θω_mem hT0 H ω
    -- peel the closed-hat terms
    have hpeel := pmfExp_peel hθ hnd hL (Ustat P α) (Ustat_three P α hα) G hG0 l Cl (by
      intro C' hC' hne
      obtain ⟨i, hi, h, hU, h0, hodd, hrest, hnear⟩ := peel_hyp P α γt hT0 hnd hF ω C'
        (fun i hi => Finset.mem_filter.mp (hC' hi)) hne
      exact ⟨i, hi, h, hU, h0, hodd, hrest, fun σ => Finset.prod_congr rfl fun k hk => by
        rw [hnear k hk σ]⟩)
    -- the near terms are independent
    have hind : pmfExp (ulawθ T (θω T H ω)) G =
        ∏ i ∈ N, pmfExp (ulawθ T (θω T H ω)) (fun σ => Real.exp (-l * Ustat P α i σ)) :=
      pmfExp_ulawθ_prod_of_flipInv hθ hnd hL (fun i => (P i).SY ∪ (P i).SZ)
        (fun i σ => Real.exp (-l * Ustat P α i σ)) N
        (fun i hi j hj hij => near_disjoint P γt hnd hS hF hi hj hij)
        (fun e he i hi j hj hij hsp => Finset.disjoint_left.mp (hF i j hij)
          (near_mem_Fpair_of_splits P γt hnd hi he hsp.1)
          (near_mem_Fpair_of_splits P γt hnd hj he hsp.2))
        (fun i _ σ σ' h => by rw [Ustat_dep P α i h])
        (fun i _ σ => by rw [Ustat_flip_even P α hT0 i (Or.inl le_rfl)])
    have hfac : ∀ i ∈ N, pmfExp (ulawθ T (θω T H ω)) (fun σ => Real.exp (-l * Ustat P α i σ)) ≤
        Real.exp (-l * μ i + l ^ 2 / 2) := by
      intro i hi
      rw [near_pmfExp_θω P α γt hT0 hnd hL hF ω hi (fun u => Real.exp (-l * u))]
      have := pmfExp_exp_le (leafLaw T) (Ustat P α i) (Ustat_mem_Icc P α hα i) (-l)
      simpa [neg_sq] using this
    have hGle : pmfExp (ulawθ T (θω T H ω)) G ≤ ∏ i ∈ N, Real.exp (-l * μ i + l ^ 2 / 2) := by
      rw [hind]
      exact Finset.prod_le_prod₀ (fun i _ => pmfExp_nonneg' _ fun _ => (Real.exp_pos _).le)
        hfac
    have hGnn : 0 ≤ pmfExp (ulawθ T (θω T H ω)) G := pmfExp_nonneg' _ hG0
    have hO : 0 ≤ ∏ i ∈ Fr, (1 + c * o ω i) := Finset.prod_nonneg fun i hi => by
      rcases ho01 ω i hi with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    have hcosh1 : 1 ≤ Real.cosh l := Real.one_le_cosh l
    have hCl : Cl.card ≤ Fr.card := Finset.card_filter_le _ _
    calc pmfExp (ulawθ T (θω T H ω)) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ))
        ≤ pmfExp (ulawθ T (θω T H ω)) (fun σ => (∏ i ∈ Fr, (1 + c * o ω i)) *
            ((∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ)) * G σ)) := pmfExp_mono' _ hpt
      _ = (∏ i ∈ Fr, (1 + c * o ω i)) * pmfExp (ulawθ T (θω T H ω))
            (fun σ => (∏ i ∈ Cl, Real.exp (-l * Ustat P α i σ)) * G σ) := pmfExp_const_mul _ _ _
      _ ≤ (∏ i ∈ Fr, (1 + c * o ω i)) * (Real.cosh l ^ Cl.card *
            pmfExp (ulawθ T (θω T H ω)) G) := mul_le_mul_of_nonneg_left hpeel hO
      _ ≤ (∏ i ∈ Fr, (1 + c * o ω i)) * (Real.cosh l ^ Fr.card *
            ∏ i ∈ N, Real.exp (-l * μ i + l ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hcosh1 hCl) hGle hGnn
            (by positivity)) hO
      _ = _ := by ring
  -- average over the random-cluster states
  rw [leafLaw_eq_mix hT0 hnd hL (Hset_subset_uaddrs P γt), pmfExp_bind]
  have hsum := sum_bernH_open P γt hT hf0 hF c hc
  calc ∑ ω, (bernH H (θ₀ T) (θ₀_mem hT0) ω).toReal *
        pmfExp (ulawθ T (θω T H ω)) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ))
      ≤ ∑ ω, (bernH H (θ₀ T) (θ₀_mem hT0) ω).toReal * ((∏ i ∈ Fr, (1 + c * o ω i)) *
          Real.cosh l ^ Fr.card * ∏ i ∈ N, Real.exp (-l * μ i + l ^ 2 / 2)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstate ω) ENNReal.toReal_nonneg
    _ = (∑ ω, (bernH H (θ₀ T) (θ₀_mem hT0) ω).toReal * ∏ i ∈ Fr, (1 + c * o ω i)) *
          (Real.cosh l ^ Fr.card * ∏ i ∈ N, Real.exp (-l * μ i + l ^ 2 / 2)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ Real.exp (Fr.card * c * Real.exp (-f * ((γt + 1) / 2 : ℕ))) *
          (Real.exp (l ^ 2 / 2) ^ Fr.card * ∏ i ∈ N, Real.exp (-l * μ i + l ^ 2 / 2)) := by
        refine mul_le_mul hsum (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (Real.cosh_pos l).le (Real.cosh_le_exp_half_sq l) _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (by positivity) (by positivity)
    _ = _ := by
        have hcard : N.card + Fr.card = I := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin I)))
            (fun i => gdist (P i).y (P i).z < γt)
          simpa [N, Fr, nearSet, farSet] using this
        rw [← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have : (I : ℝ) = N.card + Fr.card := by exact_mod_cast hcard.symm
        rw [this]; ring

end

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
