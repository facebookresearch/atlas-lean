/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SampleGenealogy
public import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.Order.Antichain

/-!
# Living labels in a branching population

Replacing a member of a prefix antichain by its children preserves the antichain
property, even for zero or one child. For the chain from one ancestor, almost surely
under `stepLaw Λ`, every living label has a unique living prefix at each earlier or
equal jump index.
-/

public section

open MeasureTheory Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace ProbabilityTheory.SizeDependentBranching

variable {A B : Finset (List ℕ)} {u v w : List ℕ} {j : ℕ}

private lemma eq_of_common_descendant (h : IsAntichain (@List.IsPrefix ℕ) ↑A) (hu : u ∈ A)
    (hv : v ∈ A) (hu' : u <+: w) (hv' : v <+: w) : u = v := by
  exact (List.prefix_or_prefix_of_prefix hu' hv').elim (h.eq hu hv) (h.eq' hu hv)

private lemma prefix_child (hv : v ∈ children u j) : u <+: v := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  exact List.prefix_append _ _

/-- If `A` is a prefix antichain and `u ∈ A`, then `A.erase u` is disjoint from the `j` children
of `u` for every `j`. -/
lemma disjoint_erase_children (h : IsAntichain (@List.IsPrefix ℕ) ↑A) (hu : u ∈ A) (j : ℕ) :
    Disjoint (A.erase u) (children u j) := by
  refine disjoint_left.mpr fun v hv hv' ↦ ?_
  obtain ⟨hne, hv⟩ := mem_erase.mp hv
  exact h hu hv hne.symm (prefix_child hv')

/-- For every label `u` and natural number `j`, `children u j` has exactly `j` members. -/
lemma card_children (u : List ℕ) (j : ℕ) : (children u j).card = j := by
  rw [children, card_image_of_injective _ (fun _ _ h ↦ List.singleton_inj.mp
    (List.append_cancel_left h)), card_range]

/-- If `A` is a prefix antichain and `u ∈ A`, replacing `u` by `j` children gives a population
of size `A.card - 1 + j`. -/
lemma card_replace (h : IsAntichain (@List.IsPrefix ℕ) ↑A) (hu : u ∈ A) (j : ℕ) :
    (replace A u j).card = A.card - 1 + j := by
  rw [replace, card_union_of_disjoint (disjoint_erase_children h hu j), card_erase_of_mem hu,
    card_children]

/-- If `A` is a prefix antichain and `u ∈ A`, replacing `u` by any number of children preserves
the prefix antichain property. -/
lemma isAntichain_replace (h : IsAntichain (@List.IsPrefix ℕ) ↑A) (hu : u ∈ A) (j : ℕ) :
    IsAntichain (@List.IsPrefix ℕ) ↑(replace A u j) := by
  intro v hv w hw hne hp
  rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
  · exact h (mem_erase.mp hv).2 (mem_erase.mp hw).2 hne hp
  · obtain ⟨hne', hv⟩ := mem_erase.mp hv
    exact hne' (eq_of_common_descendant h hv hu hp (prefix_child hw))
  · obtain ⟨hne', hw⟩ := mem_erase.mp hw
    exact h hu hw hne'.symm ((prefix_child hv).trans hp)
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨k, _, rfl⟩ := mem_image.mp hw
    exact hne (hp.eq_of_length (by simp))

/-- If `B` belongs to the support of `jumpPMF Λ A`, either `B = A` or there exist `u ∈ A` and an
offspring count `j` with `Λ A.card j ≠ 0` such that replacing `u` by `j` children in `A` gives
`B`. -/
lemma eq_or_replace_of_mem_support {Λ : ℕ → ℕ → NNReal} (h : B ∈ (jumpPMF Λ A).support) :
    B = A ∨ ∃ u ∈ A, ∃ j, Λ A.card j ≠ 0 ∧ replace A u j = B := by
  classical
  by_cases ha : IsActive Λ A
  · right
    simp only [jumpPMF, ha, ↓reduceDIte, PMF.support_bind, Set.mem_iUnion, PMF.support_map] at h
    obtain ⟨u, hu, j, hj, rfl⟩ := h
    refine ⟨u, ?_, j, ?_, rfl⟩
    · by_contra hn
      simp [PMF.mem_support_iff, PMF.uniformFinset_apply, hn] at hu
    · have hmem := (PMF.support_normalize (f := fun i ↦ (Λ A.card i : ENNReal)) ha.2.1
        ha.2.2).subset hj
      simpa [Function.mem_support] using hmem
  · left
    simpa [jumpPMF_of_not_isActive ha] using h

/-- For the chain from one ancestor, almost surely under `stepLaw Λ`, each label alive
at jump `k` has a unique prefix alive at jump `i` for every `i ≤ k`. -/
theorem ae_unique_ancestor (Λ : ℕ → ℕ → NNReal) :
    ∀ᵐ ω ∂stepLaw Λ, ∀ i k : ℕ, i ≤ k → ∀ v ∈ ctmcJumpChain {[]} ω k,
      ∃! u, u ∈ ctmcJumpChain {[]} ω i ∧ u <+: v := by
  filter_upwards [JumpHold.ae_step_mem_support (jumpPMF Λ)] with ω hω
  have ha (i : ℕ) : IsAntichain (@List.IsPrefix ℕ) ↑(ctmcJumpChain {[]} ω i) := by
    induction i with
    | zero => simp [ctmcJumpChain, IsAntichain]
    | succ i ih =>
      rw [ctmcJumpChain]
      rcases eq_or_replace_of_mem_support (hω i (ctmcJumpChain {[]} ω i)) with e | ⟨u, hu, j, _, e⟩
      · rwa [e]
      · rw [← e]
        exact isAntichain_replace ih hu j
  intro i k hik
  induction k, hik using Nat.le_induction with
  | base =>
    intro v hv
    exact ⟨v, ⟨hv, List.prefix_refl v⟩, fun _ hw ↦
      eq_of_common_descendant (ha i) hw.1 hv hw.2 (List.prefix_refl v)⟩
  | succ k _ ih =>
    intro v hv
    rw [ctmcJumpChain] at hv
    rcases eq_or_replace_of_mem_support (hω k (ctmcJumpChain {[]} ω k)) with e | ⟨u, hu, j, _, e⟩
    · exact ih v (e ▸ hv)
    rw [← e] at hv
    rcases mem_union.mp hv with hv | hv
    · exact ih v (mem_erase.mp hv).2
    obtain ⟨w, ⟨hw, hp⟩, _⟩ := ih u hu
    have hp' := hp.trans (prefix_child hv)
    exact ⟨w, ⟨hw, hp'⟩, fun _ hx ↦ eq_of_common_descendant (ha i) hx.1 hw hx.2 hp'⟩

/-! ## Observations of a finite prefix -/

/-- Information from the first `n` driving steps, excluding the step at index `n`. -/
noncomputable abbrev stepPast : Filtration ℕ (inferInstance : MeasurableSpace Steps) :=
  observationFiltration ((Finset (List ℕ) → Finset (List ℕ)) × ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Finset (List ℕ)} {ω : Ω → Steps}

private lemma measurable_next {f : Ω → Finset (List ℕ) → Finset (List ℕ)}
    (hf : Measurable f) (hX : Measurable X) : Measurable fun z ↦ f z (X z) := by
  have he : Measurable fun p : Finset (List ℕ) × (Finset (List ℕ) → Finset (List ℕ)) ↦
      p.2 p.1 := measurable_from_prod_countable_right fun a ↦ measurable_pi_apply a
  exact he.comp (hX.prodMk hf)

/-- For any initial population `A` and index `n`, the jump chain at index `n` is measurable with
respect to the first `n` driving steps. -/
lemma measurable_chain (A : Finset (List ℕ)) (n : ℕ) :
    Measurable[stepPast n] (fun ω : Steps ↦ ctmcJumpChain A ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact @measurable_next Steps (stepPast (n + 1)) _ _
      (measurable_coord_observationFiltration (Nat.lt_succ_self n)).fst
      (ih.mono (stepPast.mono n.le_succ) le_rfl)

variable (L : ℕ → ℕ → NNReal)

/-- For any rates `L`, initial population `A`, and index `n`, the jump time at index `n` is
measurable with respect to the first `n` driving steps. -/
lemma measurable_jumpTime (A : Finset (List ℕ)) (n : ℕ) :
    Measurable[stepPast n] (fun ω : Steps ↦ JumpHold.jumpTime (holdRate L) A ω n) := by
  refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
  have hkn := mem_range.mp hk
  exact (measurable_coord_observationFiltration hkn).snd.div
    ((measurable_of_countable (holdRate L)).comp
      ((measurable_chain A k).mono (stepPast.mono hkn.le) le_rfl))

/-- For fixed rates `L` and index `n`, suppose the real time `s`, initial population `X`, and
each driving step of `ω` with index below `n` are measurable on a common measurable space. Then
the state computed by `JumpHold.stateAt` from these inputs is measurable. -/
lemma measurable_stateAt {n : ℕ} {s : Ω → ℝ} (hs : Measurable s) (hX : Measurable X)
    (hω : ∀ k < n, Measurable fun z ↦ ω z k) :
    Measurable fun z ↦ JumpHold.stateAt (holdRate L) n (X z) (s z) (ω z) := by
  induction n generalizing X s ω with
  | zero => exact hX
  | succ n ih =>
    have h := hω 0 (Nat.succ_pos _)
    have hw := h.snd.div ((measurable_of_countable (holdRate L)).comp hX)
    simp only [JumpHold.stateAt]
    exact Measurable.ite (measurableSet_lt hs hw) hX
      (ih (ω := fun z ↦ ctmcShift 1 (ω z)) (hs.sub hw) (measurable_next h.fst hX)
        (fun k hk ↦ hω (1 + k) (by omega)))

/-- For fixed rates `L` and initial population `A`, if the nonnegative time `s` and driving
sequence `ω` are measurable on a common measurable space, then the jump–hold path evaluated at
`s` using `ω` is measurable. -/
lemma measurable_path (A : Finset (List ℕ)) {s : Ω → NNReal} (hs : Measurable s)
    (hω : Measurable ω) :
    Measurable fun z ↦ JumpHold.path (holdRate L) A (ω z) (s z) := by
  let E (n : ℕ) := {z | (s z : ℝ) < JumpHold.jumpTime (holdRate L) A (ω z) n}
  have hm (n) : MeasurableSet (E n) := measurableSet_lt hs.coe_nnreal_real
    (((measurable_jumpTime L A n).mono (stepPast.le n) le_rfl).comp hω)
  intro U hU
  let F (n : ℕ) := {z | JumpHold.stateAt (holdRate L) n A (s z) (ω z) ∈ U}
  have hf (n) : MeasurableSet (F n) :=
    measurable_stateAt L hs.coe_nnreal_real measurable_const
      (fun k _ ↦ (measurable_pi_apply k).comp hω) hU
  let G : Set Ω := (fun _ ↦ A) ⁻¹' U
  have he : (fun z ↦ JumpHold.path (holdRate L) A (ω z) (s z)) ⁻¹' U =
      (⋃ n, E n ∩ F n) ∪ ((⋃ n, E n)ᶜ ∩ G) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases h : ∃ n, z ∈ E n
    · obtain ⟨n, hn⟩ := h
      refine ⟨fun hz ↦ Or.inl ⟨n, hn, ?_⟩, ?_⟩
      · change JumpHold.stateAt _ _ _ _ _ ∈ U
        rwa [JumpHold.stateAt_eq_path (s z).coe_nonneg hn]
      · rintro (⟨k, hk, hz⟩ | ⟨h, _⟩)
        · rwa [← JumpHold.stateAt_eq_path (s z).coe_nonneg hk]
        · exact (h ⟨n, hn⟩).elim
    · have h' : ¬ ∃ n, (s z : ℝ) < JumpHold.jumpTime (holdRate L) A (ω z) n := h
      simp only [JumpHold.path, h', ↓reduceDIte, h, not_false_eq_true, true_and]
      exact ⟨fun hz ↦ Or.inr hz, fun hz ↦ hz.elim (fun ⟨k, hk, _⟩ ↦ (h ⟨k, hk⟩).elim) id⟩
  rw [he]
  exact (MeasurableSet.iUnion fun n ↦ (hm n).inter (hf n)).union
    ((MeasurableSet.iUnion hm).compl.inter (measurable_const hU))

/-- For any rates `L` and measurable nonnegative time `s` on the step space, the population at
`s` is measurable as a function of the driving steps. -/
lemma measurable_population {s : Steps → NNReal} (hs : Measurable s) :
    Measurable fun ω ↦ population L ω (s ω) := measurable_path L {[]} hs measurable_id

/-- Fix rates `L`, observation times `t`, and partitions `γ`. If the nonnegative sampling time
`s` is measurable on the step space, then `sampleTreeProb` for the population with rates `L` at
that sampling time is measurable as a function of the steps. -/
lemma measurable_sampleTreeProb {s : Steps → NNReal} (hs : Measurable s) {m r : ℕ}
    (t : Fin (r + 1) → NNReal) (γ : Fin (r + 1) → Finpartition (univ : Finset (Fin m))) :
    Measurable fun ω ↦ sampleTreeProb (population L ω) (s ω) t γ := by
  let F (p : Finset (List ℕ) × (Fin (r + 1) → Finset (List ℕ))) :=
    (Nat.card {x : Fin m ↪ p.1 // ∀ k, ancestralPartition (p.2 k) (fun i ↦ (x i).val) = γ k} : ℝ) /
      Nat.card (Fin m ↪ p.1)
  have hm : Measurable (fun ω ↦ fun k ↦ population L ω (t k)) :=
    Measurable.of_eval fun k ↦ measurable_population L (measurable_const (a := t k))
  have hf := (measurable_of_countable F).comp ((measurable_population L hs).prodMk hm)
  exact hf

/-- Under `IsGeneralizedLogistic Λ ρ T`, the sampling time `T κ` is measurable on the step space
for each `κ`. -/
lemma IsGeneralizedLogistic.measurable_samplingTime {Λ : ℕ → ℕ → ℕ → NNReal} {ρ : ℕ → NNReal}
    {T : ℕ → Steps → NNReal} (h : IsGeneralizedLogistic Λ ρ T) (κ : ℕ) : Measurable (T κ) := by
  have hm (t) : naturalSigma (Λ κ) t ≤ (inferInstance : MeasurableSpace Steps) :=
    iSup_le fun s ↦ iSup_le fun _ ↦
      (measurable_population (Λ κ) (measurable_const (a := s))).comap_le
  exact measurable_of_Iic fun t ↦ hm t _ (h.isStoppingTime κ t)

end ProbabilityTheory.SizeDependentBranching
