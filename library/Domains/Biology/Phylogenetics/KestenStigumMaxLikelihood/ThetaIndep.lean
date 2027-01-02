/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.ThetaLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Symmetry and independence for the law with edge correlations

* Below a closed edge (correlation `0`) the states are a uniform flip away from the rest, so the
  law is unchanged when every state below that edge is flipped.
* Statistics of label sets no two of which are split by a common edge, each unchanged when the
  states of its own set are flipped, are independent (the character argument of
  `pmfExp_prod_of_flipInv`, with the product moment formula).
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] [Fintype X]

omit [Fintype X] in
theorem chi_flipS_eq (S A : Finset X) (σ : X → Bool) :
    chi A (flipS S σ) = (-1) ^ (A ∩ S).card * chi A σ := by
  unfold chi
  rw [← Finset.prod_inter_mul_prod_sdiff A S, ← Finset.prod_inter_mul_prod_sdiff A S
    (f := fun i => spin (σ i))]
  have h1 : ∏ x ∈ A ∩ S, spin (flipS S σ x) = (-1) ^ (A ∩ S).card * ∏ x ∈ A ∩ S, spin (σ x) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have : x ∈ S := (Finset.mem_inter.mp hx).2
    cases h : σ x <;> simp [flipS, this, h, spin]
  have h2 : ∏ x ∈ A \ S, spin (flipS S σ x) = ∏ x ∈ A \ S, spin (σ x) :=
    Finset.prod_congr rfl fun x hx => by simp [flipS, (Finset.mem_sdiff.mp hx).2]
  rw [h1, h2]; ring

/- **Flip symmetry below a closed edge.** If the edge `h` of a tree with distinct labels has
correlation `0`, flipping every state below `h` does not change the law. -/
theorem pmfExp_ulawθ_flipS {T : UTree X} {θ : List Bool → ℝ} (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels) {h : List Bool}
    (hh : h ∈ uaddrs T) (h0 : θ h = 0) (f : (X → Bool) → ℝ) :
    pmfExp (ulawθ T θ) (fun σ => f (flipS (ubelow T h) σ)) = pmfExp (ulawθ T θ) f := by
  have hmap : (ulawθ T θ).map (flipS (ubelow T h)) = ulawθ T θ := by
    refine pmf_ext_of_chi fun A => ?_
    have hA : A ⊆ labelSet T := fun x _ => List.mem_toFinset.mpr (hL x)
    rw [pmfExp_map]
    simp only [Function.comp_def, chi_flipS_eq, pmfExp_const_mul, pmfExp_ulawθ_chi T θ hθ hnd A hA]
    by_cases hodd : Odd (A ∩ ubelow T h).card
    · rw [hodd.neg_one_pow]
      split_ifs with hev
      · have : oddPU θ T A = 0 := by
          unfold oddPU
          exact List.prod_eq_zero (List.mem_map.mpr ⟨h, hh, by simp [hodd, h0]⟩)
        rw [this]; ring
      · ring
    · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow, one_mul]
  conv_rhs => rw [← hmap]
  rw [pmfExp_map]
  rfl

omit [Fintype X] in
theorem oddPU_union {θ : List Bool → ℝ} {T : UTree X} {A B : Finset X} (hAB : Disjoint A B)
    (h : ∀ e ∈ uaddrs T, ¬(Odd (A ∩ ubelow T e).card ∧ Odd (B ∩ ubelow T e).card)) :
    oddPU θ T (A ∪ B) = oddPU θ T A * oddPU θ T B := by
  unfold oddPU
  rw [← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hcard : ((A ∪ B) ∩ ubelow T e).card = (A ∩ ubelow T e).card + (B ∩ ubelow T e).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hAB))]
  rw [hcard]
  have hne := h e he
  by_cases hA : Odd (A ∩ ubelow T e).card <;> by_cases hB : Odd (B ∩ ubelow T e).card
  · exact absurd ⟨hA, hB⟩ hne
  · have hB' := Nat.not_odd_iff_even.mp hB
    simp [hA, hA.add_even hB', hB]
  · have hA' := Nat.not_odd_iff_even.mp hA
    simp [hB, hA'.add_odd hB, hA]
  · rw [Nat.not_odd_iff_even] at hA hB
    simp [Nat.not_odd_iff_even.mpr (hA.add hB), Nat.not_odd_iff_even.mpr hA,
      Nat.not_odd_iff_even.mpr hB]

theorem pmfExp_ulawθ_chi_union {T : UTree X} {θ : List Bool → ℝ} (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels) {A B : Finset X} (hAB : Disjoint A B)
    (hA : Even A.card)
    (h : ∀ e ∈ uaddrs T, ¬(Odd (A ∩ ubelow T e).card ∧ Odd (B ∩ ubelow T e).card)) :
    pmfExp (ulawθ T θ) (chi (A ∪ B)) =
      pmfExp (ulawθ T θ) (chi A) * pmfExp (ulawθ T θ) (chi B) := by
  have hsub : ∀ C : Finset X, C ⊆ labelSet T := fun C x _ => List.mem_toFinset.mpr (hL x)
  rw [pmfExp_ulawθ_chi T θ hθ hnd _ (hsub _), pmfExp_ulawθ_chi T θ hθ hnd _ (hsub _),
    pmfExp_ulawθ_chi T θ hθ hnd _ (hsub _), Finset.card_union_of_disjoint hAB]
  simp only [hA, ite_true]
  by_cases hB : Even B.card
  · simp only [hA.add hB, hB, ite_true, oddPU_union hAB h]
  · have : ¬Even (A.card + B.card) := fun h' => hB ((Nat.even_add.mp h').mp hA)
    simp [this, hB]

theorem pmfExp_ulawθ_prod_of_flipInv {ι : Type*} {T : UTree X} {θ : List Bool → ℝ}
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels)
    (S : ι → Finset X) (h : ι → (X → Bool) → ℝ) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hsplit : ∀ e ∈ uaddrs T, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ¬(Splits (ubelow T e) (S i) ∧ Splits (ubelow T e) (S j)))
    (hdep : ∀ i ∈ s, ∀ σ σ' : X → Bool, (∀ x ∈ S i, σ x = σ' x) → h i σ = h i σ')
    (hinv : ∀ i ∈ s, ∀ σ, h i (flipS (S i) σ) = h i σ) :
    pmfExp (ulawθ T θ) (fun σ => ∏ i ∈ s, h i σ) = ∏ i ∈ s, pmfExp (ulawθ T θ) (h i) := by
  classical
  -- strengthen: allow a character factor on a set separated from all `S i`
  suffices key : ∀ B : Finset X, (∀ i ∈ s, Disjoint B (S i)) →
      (∀ e ∈ uaddrs T, Odd (B ∩ ubelow T e).card → ∀ i ∈ s, ¬Splits (ubelow T e) (S i)) →
      pmfExp (ulawθ T θ) (fun σ => chi B σ * ∏ i ∈ s, h i σ) =
        pmfExp (ulawθ T θ) (chi B) * ∏ i ∈ s, pmfExp (ulawθ T θ) (h i) by
    have h0 := key ∅ (fun i _ => Finset.disjoint_empty_left _) (fun e _ hodd => by simp at hodd)
    have hchi0 : chi (∅ : Finset X) = fun _ => 1 := by funext σ; simp [chi]
    simp only [hchi0, one_mul, pmfExp_const] at h0
    exact h0
  induction s using Finset.induction_on with
  | empty =>
    intro B _ _
    simp only [Finset.prod_empty, mul_one]
  | insert a s ha ih =>
    intro B hBd hBodd
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j) := fun i hi j hj =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hsplit' : ∀ e ∈ uaddrs T, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        ¬(Splits (ubelow T e) (S i) ∧ Splits (ubelow T e) (S j)) := fun e he i hi j hj =>
      hsplit e he i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hdep' : ∀ i ∈ s, ∀ σ σ' : X → Bool, (∀ x ∈ S i, σ x = σ' x) → h i σ = h i σ' :=
      fun i hi => hdep i (Finset.mem_insert_of_mem hi)
    have hinv' : ∀ i ∈ s, ∀ σ, h i (flipS (S i) σ) = h i σ :=
      fun i hi => hinv i (Finset.mem_insert_of_mem hi)
    have ih' := ih hdisj' hsplit' hdep' hinv'
    have haS := hdep a (Finset.mem_insert_self a s)
    have hainv := hinv a (Finset.mem_insert_self a s)
    -- expand `h a` in characters of even subsets of `S a`
    have hexp : ∀ σ, chi B σ * ∏ i ∈ insert a s, h i σ =
        ∑ A ∈ (S a).powerset, chiCoeff (S a) (h a) A *
          (chi (B ∪ A) σ * ∏ i ∈ s, h i σ) := by
      intro σ
      rw [Finset.prod_insert ha, eq_sum_chiCoeff (S a) haS σ, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hBA : Disjoint B A := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hA)
        (hBd a (Finset.mem_insert_self a s))
      rw [chi_union_eq_mul hBA]
      ring
    simp only [hexp]
    rw [pmfExp_finset_sum]
    simp only [pmfExp_const_mul]
    rw [Finset.prod_insert ha, pmfExp_eq_sum_chiCoeff (ulawθ T θ) (S a) haS, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS : A ⊆ S a := Finset.mem_powerset.mp hA
    by_cases hodd : Odd A.card
    · rw [chiCoeff_eq_zero_of_odd (S a) hainv hAS hodd]; ring
    have hev : Even A.card := Nat.not_odd_iff_even.mp hodd
    have hBA : Disjoint B A :=
      Finset.disjoint_of_subset_right hAS (hBd a (Finset.mem_insert_self a s))
    -- edges meeting `A` oddly split `S a` only
    have hAodd : ∀ e ∈ uaddrs T, Odd (A ∩ ubelow T e).card → Splits (ubelow T e) (S a) := by
      intro e _ ho
      by_contra hns
      exact Nat.not_even_iff_odd.mpr ho (even_inter_of_not_splits hns hAS hev)
    have hBA_odd : ∀ e ∈ uaddrs T, ¬(Odd (A ∩ ubelow T e).card ∧ Odd (B ∩ ubelow T e).card) := by
      rintro e he ⟨hoA, hoB⟩
      exact hBodd e he hoB a (Finset.mem_insert_self a s) (hAodd e he hoA)
    rw [ih' (B ∪ A) ?_ ?_]
    · rw [Finset.union_comm, pmfExp_ulawθ_chi_union hθ hnd hL hBA.symm hev hBA_odd]
      ring
    · intro i hi
      refine Finset.disjoint_union_left.mpr ⟨hBd i (Finset.mem_insert_of_mem hi), ?_⟩
      exact Finset.disjoint_of_subset_left hAS
        (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h' => ha (h' ▸ hi)))
    · intro e he hoBA i hi
      have hcard : ((B ∪ A) ∩ ubelow T e).card = (B ∩ ubelow T e).card + (A ∩ ubelow T e).card := by
        rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left hBA))]
      rw [hcard] at hoBA
      by_cases hoB : Odd (B ∩ ubelow T e).card
      · exact hBodd e he hoB i (Finset.mem_insert_of_mem hi)
      · have hoA : Odd (A ∩ ubelow T e).card := by
          have hBe : Even (B ∩ ubelow T e).card := Nat.not_odd_iff_even.mp hoB
          rcases Nat.even_or_odd (A ∩ ubelow T e).card with h1 | h1
          · exact absurd (hBe.add h1) (Nat.not_even_iff_odd.mpr hoBA)
          · exact h1
        intro hsi
        exact hsplit e he a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h' => ha (h' ▸ hi)) ⟨hAodd e he hoA, hsi⟩

/-! ### Peeling closed-hat terms off an exponential moment -/

theorem exp_neg_mul_three {u : ℝ} (hu : u = -1 ∨ u = 0 ∨ u = 1) (l : ℝ) :
    Real.exp (-l * u) = 1 - u * Real.sinh l + u ^ 2 * (Real.cosh l - 1) := by
  rcases hu with rfl | rfl | rfl
  · rw [Real.cosh_eq, Real.sinh_eq]; simp; ring
  · simp
  · rw [Real.cosh_eq, Real.sinh_eq]; simp; ring

theorem pmfExp_nonneg' {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExp p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a)

theorem pmfExp_mono' {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    pmfExp p f ≤ pmfExp p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/- **Peeling.** Let three-valued statistics `U_i` (`i ∈ C`) and `G ≥ 0` be such that every
nonempty `C' ⊆ C` has a member `i*` and a closed edge `h` with `U_{i*}` odd and the other `U_i`
(`i ∈ C'`) and `G` unchanged under flipping every state below `h`. Then
`E[∏_{i ∈ C} e^{-λ U_i} · G] ≤ (cosh λ)^{|C|} E[G]`. -/
theorem pmfExp_peel {ι : Type*} {T : UTree X} {θ : List Bool → ℝ}
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels)
    (U : ι → (X → Bool) → ℝ) (hU : ∀ i σ, U i σ = -1 ∨ U i σ = 0 ∨ U i σ = 1)
    (G : (X → Bool) → ℝ) (hG : ∀ σ, 0 ≤ G σ) (l : ℝ) (C : Finset ι)
    (hflip : ∀ C' ⊆ C, C'.Nonempty → ∃ i ∈ C', ∃ h ∈ uaddrs T, θ h = 0 ∧
      (∀ σ, U i (flipS (ubelow T h) σ) = -U i σ) ∧
      (∀ j ∈ C', j ≠ i → ∀ σ, U j (flipS (ubelow T h) σ) = U j σ) ∧
      (∀ σ, G (flipS (ubelow T h) σ) = G σ)) :
    pmfExp (ulawθ T θ) (fun σ => (∏ i ∈ C, Real.exp (-l * U i σ)) * G σ) ≤
      Real.cosh l ^ C.card * pmfExp (ulawθ T θ) G := by
  classical
  induction C using Finset.strongInduction with
  | H C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i, hi, h, hh, h0, hodd, hrest, hGinv⟩ := hflip C le_rfl hne
    set R : (X → Bool) → ℝ := fun σ => (∏ j ∈ C.erase i, Real.exp (-l * U j σ)) * G σ with hR
    have hRnn : ∀ σ, 0 ≤ R σ := fun σ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (hG σ)
    have hsplit : ∀ σ, (∏ j ∈ C, Real.exp (-l * U j σ)) * G σ =
        R σ - U i σ * R σ * Real.sinh l + U i σ ^ 2 * R σ * (Real.cosh l - 1) := by
      intro σ
      rw [← Finset.mul_prod_erase C _ hi, exp_neg_mul_three (hU i σ) l]
      simp only [hR]; ring
    have hRinv : ∀ σ, R (flipS (ubelow T h) σ) = R σ := fun σ => by
      simp only [hR, hGinv]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [hrest j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)]
    -- the odd term vanishes
    have hzero : pmfExp (ulawθ T θ) (fun σ => U i σ * R σ) = 0 := by
      have hflipE := pmfExp_ulawθ_flipS hθ hnd hL hh h0 (fun σ => U i σ * R σ)
      simp only [hodd, hRinv, neg_mul] at hflipE
      rw [show (fun σ => -(U i σ * R σ)) = fun σ => -1 * (U i σ * R σ) from by
        funext σ; ring, pmfExp_const_mul] at hflipE
      linarith
    have hsq : pmfExp (ulawθ T θ) (fun σ => U i σ ^ 2 * R σ) ≤ pmfExp (ulawθ T θ) R :=
      pmfExp_mono' _ fun σ => by
        have : U i σ ^ 2 ≤ 1 := by rcases hU i σ with h' | h' | h' <;> rw [h'] <;> norm_num
        nlinarith [hRnn σ]
    have hcosh : 0 ≤ Real.cosh l - 1 := by linarith [Real.one_le_cosh l]
    have hstep : pmfExp (ulawθ T θ) (fun σ => (∏ j ∈ C, Real.exp (-l * U j σ)) * G σ) ≤
        Real.cosh l * pmfExp (ulawθ T θ) R := by
      simp only [hsplit]
      have e1 : pmfExp (ulawθ T θ) (fun σ => R σ - U i σ * R σ * Real.sinh l +
          U i σ ^ 2 * R σ * (Real.cosh l - 1)) = pmfExp (ulawθ T θ) R -
          Real.sinh l * pmfExp (ulawθ T θ) (fun σ => U i σ * R σ) +
          (Real.cosh l - 1) * pmfExp (ulawθ T θ) (fun σ => U i σ ^ 2 * R σ) := by
        simp only [pmfExp, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
      rw [e1, hzero]
      nlinarith [mul_le_mul_of_nonneg_left hsq hcosh]
    have hih := ih (C.erase i) (Finset.erase_ssubset hi) (fun C' hC' hne' =>
      hflip C' (hC'.trans (Finset.erase_subset _ _)) hne')
    rw [Finset.card_erase_of_mem hi] at hih
    have hcpos : 0 ≤ Real.cosh l := (Real.cosh_pos l).le
    calc _ ≤ Real.cosh l * pmfExp (ulawθ T θ) R := hstep
      _ ≤ Real.cosh l * (Real.cosh l ^ (C.card - 1) * pmfExp (ulawθ T θ) G) :=
          mul_le_mul_of_nonneg_left hih hcpos
      _ = Real.cosh l ^ C.card * pmfExp (ulawθ T θ) G := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          have := Finset.card_pos.mpr hne
          omega

/- A statistic of the states on `S`, unchanged by flipping them, has the same expectation under
two families of edge correlations that agree on the edges splitting `S`. -/
theorem pmfExp_ulawθ_congr_of_flipInv {T : UTree X} {θ θ' : List Bool → ℝ}
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (hθ' : ∀ e, 0 ≤ θ' e ∧ θ' e ≤ 1) (hnd : T.labels.Nodup)
    (hL : ∀ x : X, x ∈ T.labels) {S : Finset X} {F : (X → Bool) → ℝ}
    (hdep : ∀ σ σ' : X → Bool, (∀ x ∈ S, σ x = σ' x) → F σ = F σ')
    (hinv : ∀ σ, F (flipS S σ) = F σ)
    (hagree : ∀ e ∈ uaddrs T, Splits (ubelow T e) S → θ e = θ' e) :
    pmfExp (ulawθ T θ) F = pmfExp (ulawθ T θ') F := by
  rw [pmfExp_eq_sum_chiCoeff _ S hdep, pmfExp_eq_sum_chiCoeff _ S hdep]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAS := Finset.mem_powerset.mp hA
  by_cases hodd : Odd A.card
  · rw [chiCoeff_eq_zero_of_odd S hinv hAS hodd]; ring
  congr 1
  have hAL : A ⊆ labelSet T := fun x _ => List.mem_toFinset.mpr (hL x)
  rw [pmfExp_ulawθ_chi T θ hθ hnd A hAL, pmfExp_ulawθ_chi T θ' hθ' hnd A hAL]
  have hev := Nat.not_odd_iff_even.mp hodd
  simp only [hev, ite_true]
  unfold oddPU
  congr 1
  refine List.map_congr_left fun e he => ?_
  split_ifs with ho
  · refine hagree e he ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp ho.pos
      exact ⟨x, hAS (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    · by_contra hall
      push Not at hall
      have : A ∩ ubelow T e = A := Finset.inter_eq_left.mpr fun x hx => hall x (hAS hx)
      rw [this] at ho
      exact Nat.not_even_iff_odd.mpr ho hev
  · rfl

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
