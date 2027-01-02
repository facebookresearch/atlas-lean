/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BoosterFamily
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Cascade

import MathlibExt.GraphTheory.HamiltonCyclePacking.StepSetLocal
import Mathlib.Tactic

/-!
# Pivots in a sparse reserve
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- Under the stated degree, load, locality and growth bounds there is a good pivot set with upper
threshold `(1 + ε) θ M`. -/
theorem exists_good_pivots {n : ℕ} {Ea T : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} {L : Fin n → ℕ} {θ M c lam g ε : ℝ} {r d₀ d m s : ℕ} (hlam : 0 ≤ lam)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (hM0 : 0 < M) (hd0 : 0 < d) (hr0 : 0 < r)
    (hr : ∀ v, #{p | s(v, p) ∈ Ea} ≤ r)
    (hd' : ∀ v ∉ X, d₀ ≤ #{p | s(v, p) ∈ Ea ∧ p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X}) (hdd : d ≤ d₀)
    (hd : ∀ v ∉ X, d ≤ #{p | (s(v, p) ∈ Ea ∧ s(v, p) ∉ T) ∧ p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X})
    (hM : ∀ v ∉ X, (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ M)
    (hdc : 4 * c ≤ ε ^ 2 * (θ * d)) (hMc : 4 * c ≤ ε ^ 2 * (θ * M))
    (hc : 8 * ((r : ℝ) * (3 * r) + 1) * Real.exp (-c) ≤ 1)
    (hm : (m : ℝ) + 2 ≤ (1 - ε) * (θ * d))
    (hs : (s : ℝ) * r ≤ ((n : ℝ) - #X) * ((1 - ε) * (θ * d₀)))
    (hg : Real.exp (3 * θ * Real.exp (2 * lam)) ≤ g * (1 - 12 * (3 * r) * Real.exp (-c)))
    (hg1 : 12 * (3 * (r : ℝ)) * Real.exp (-c) < 1) :
    ∃ S, GoodPivots Ea X T σ L lam g m s ((1 + ε) * (θ * M)) S := by
  classical
  let G₀ : Finset (Fin n) := {p | p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X}
  let I := {v : Fin n // v ∉ X}
  let Lo₁ : I → Finset (Fin n) := fun v => {p | (s(v.1, p) ∈ Ea ∧ s(v.1, p) ∉ T) ∧
    p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X}
  let Lo₂ : I → Finset (Fin n) := fun v => {p | s(v.1, p) ∈ Ea ∧ p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X}
  let Lo : I ⊕ I → Finset (Fin n) := Sum.elim Lo₁ Lo₂
  let Hi : I → Finset (Fin n) := fun v => {p | s(v.1, p) ∈ Ea ∧ s(v.1, p) ∈ T}
  have hLod : ∀ v : I ⊕ I, d ≤ #(Lo v) := by
    rintro (v | v)
    · exact hd v.1 v.2
    · exact hdd.trans (hd' v.1 v.2)
  have hsymm : ∀ p, #{v : I | s(v.1, p) ∈ Ea} ≤ r := by
    intro p
    refine le_trans ?_ (hr p)
    refine card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun v _ w _ h => Subtype.ext h
    have h1 := (mem_filter.mp hv).2
    rw [Sym2.eq_swap] at h1
    exact mem_filter.mpr ⟨mem_univ _, h1⟩
  obtain ⟨S, h1, h2, h3⟩ := exists_step_set_local (r := r) (m := 3 * r) (c := c) (t := 2 * lam)
    (ε := ε) (by positivity) hθ0 hθ1 hM0 hε0 hε1 Lo Hi
    (fun v => hdc.trans (by
      have : (d : ℝ) ≤ #(Lo v) := by exact_mod_cast hLod v
      gcongr)) (fun v => hd0.trans_le (hLod v)) (fun v => hM v.1 v.2) hMc
    (fun v => by
      rcases v with v | v
      · exact (card_le_card fun p hp => mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hp).2.1.1⟩).trans (hr v.1)
      · exact (card_le_card fun p hp => mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hp).2.1⟩).trans (hr v.1))
    (fun v => (card_le_card fun p hp => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hp).2.1⟩).trans (hr v.1))
    (fun p => by
      have h4 : #{i | p ∈ Lo i} ≤ r + r := by
        rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
        refine Nat.add_le_add ?_ ?_
        · exact (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp (mem_filter.mp hv).2).2.1.1⟩).trans (hsymm p)
        · exact (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp (mem_filter.mp hv).2).2.1⟩).trans (hsymm p)
      have h5 : #{i | p ∈ Hi i} ≤ r := (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_filter.mp hv).2).2.1⟩).trans (hsymm p)
      omega) (by push_cast; exact hc) (fun v => {v, σ v, σ⁻¹ v}) (fun v => card_le_three)
    (fun v => Real.exp (lam * L v)) (fun v => (Real.exp_pos _).le)
  have hε2 : 0 ≤ 1 - ε := by linarith
  have hlow : ∀ v (hv : v ∉ X), (1 - ε) * (θ * d) ≤
      #{p ∈ S ∩ G₀ | s(v, p) ∈ Ea ∧ s(v, p) ∉ T} := by
    intro v hv
    have h4 := h1 (.inl ⟨v, hv⟩)
    have h5 : (d : ℝ) ≤ #(Lo (.inl ⟨v, hv⟩)) := by exact_mod_cast hLod (.inl ⟨v, hv⟩)
    have h6 : S ∩ Lo (.inl ⟨v, hv⟩) = {p ∈ S ∩ G₀ | s(v, p) ∈ Ea ∧ s(v, p) ∉ T} := by
      ext p
      simp only [Lo, Lo₁, G₀, Sum.elim_inl, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [h6] at h4
    refine le_trans ?_ h4
    gcongr
  have hall : ∀ v (hv : v ∉ X), (1 - ε) * (θ * d₀) ≤ #{p ∈ S ∩ G₀ | s(v, p) ∈ Ea} := by
    intro v hv
    have h4 := h1 (.inr ⟨v, hv⟩)
    have h5 : (d₀ : ℝ) ≤ #(Lo (.inr ⟨v, hv⟩)) := by exact_mod_cast hd' v hv
    have h6 : S ∩ Lo (.inr ⟨v, hv⟩) = {p ∈ S ∩ G₀ | s(v, p) ∈ Ea} := by
      ext p
      simp only [Lo, Lo₂, G₀, Sum.elim_inr, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [h6] at h4
    refine le_trans ?_ h4
    gcongr
  refine ⟨S ∩ G₀, ?_, fun p hp => (mem_filter.mp (mem_inter.mp hp).2).2, fun v hv => ?_,
    fun v hv => ?_, ?_⟩
  · -- the number of pivots
    have h4 : ((n : ℝ) - #X) * ((1 - ε) * (θ * d₀)) ≤
        ((∑ v ∈ Xᶜ, #{p ∈ S ∩ G₀ | s(v, p) ∈ Ea} : ℕ) : ℝ) := by
      have h5 : (n : ℝ) - #X = #Xᶜ := by
        have := card_add_card_compl X
        rw [Fintype.card_fin] at this
        have h6 : (#X : ℝ) + #Xᶜ = n := by exact_mod_cast this
        linarith
      rw [h5]
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => hall v (mem_compl.mp hv)
    have h5 : ∑ v ∈ Xᶜ, #{p ∈ S ∩ G₀ | s(v, p) ∈ Ea} ≤ #(S ∩ G₀) * r := by
      have h6 : ∑ v ∈ Xᶜ, #{p ∈ S ∩ G₀ | s(v, p) ∈ Ea} =
          ∑ p ∈ S ∩ G₀, #{v ∈ Xᶜ | s(v, p) ∈ Ea} := by
        simp only [card_filter]
        exact sum_comm
      rw [h6, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun p _ => (card_le_card fun v hv => ?_).trans (hr p)
      have h7 := (mem_filter.mp hv).2
      rw [Sym2.eq_swap] at h7
      exact mem_filter.mpr ⟨mem_univ _, h7⟩
    have h6 : (s : ℝ) * r ≤ #(S ∩ G₀) * r := by
      refine hs.trans (h4.trans ?_)
      exact_mod_cast h5
    have h7 : (s : ℝ) ≤ #(S ∩ G₀) := le_of_mul_le_mul_right h6 (by exact_mod_cast hr0)
    exact_mod_cast h7
  · have h4 := hlow v hv
    have h5 : (m : ℝ) + 2 ≤ #{p ∈ S ∩ G₀ | s(v, p) ∈ Ea ∧ s(v, p) ∉ T} := by linarith
    exact_mod_cast h5
  · refine le_trans ?_ (h2 ⟨v, hv⟩)
    refine Nat.cast_le.mpr (card_le_card fun p hp => ?_)
    obtain ⟨h4, h5⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨(mem_inter.mp h4).1, mem_filter.mpr ⟨mem_univ _, h5⟩⟩
  · have h4 : ∑ v, Real.exp (lam * L v) * Real.exp (2 * lam * #((S ∩ G₀) ∩ {v, σ v, σ⁻¹ v})) ≤
        ∑ v, Real.exp (lam * L v) * Real.exp (2 * lam * #(S ∩ {v, σ v, σ⁻¹ v})) := by
      refine sum_le_sum fun v _ => ?_
      gcongr
      exact inter_subset_left
    refine h4.trans ?_
    push_cast at h3
    have h5 : 0 < 1 - 12 * (3 * (r : ℝ)) * Real.exp (-c) := by linarith
    have h6 : 0 ≤ ∑ v, Real.exp (lam * L v) := sum_nonneg fun v _ => (Real.exp_pos _).le
    refine le_of_mul_le_mul_left (h3.trans ?_) h5
    calc Real.exp (3 * θ * Real.exp (2 * lam)) * ∑ v, Real.exp (lam * L v) ≤
        g * (1 - 12 * (3 * r) * Real.exp (-c)) * ∑ v, Real.exp (lam * L v) := by gcongr
      _ = _ := by ring

/-- The sparse reserve, designation, degree and growth conditions imply the reserve data for a
family of `a` permutations. -/
theorem reserveData_of_sparse {n : ℕ} {Ea E : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)} {X : Finset (Fin n)}
    {lam g β τ₀ θ c Lmax ε : ℝ} {a r d₀ d m M₁ μ h b lD Mu : ℕ}
    (fix : ∀ i < a, ∀ x, σ i x ≠ x) (sq : ∀ i < a, ∀ x, σ i (σ i x) ≠ x)
    (dis : ∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j)
    (offEa : ∀ i < a, ∀ x, s(x, σ i x) ∉ Ea) (offE : ∀ i < a, ∀ x, s(x, σ i x) ∉ E)
    (cyc : ∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x)
    (act : ∀ i < a, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X)
    (up : UpperPairs (fun x y => s(x, y) ∈ Ea) β τ₀) (β0 : 0 ≤ β) (τ0 : 0 ≤ τ₀)
    (sep : Disjoint Ea E) (small : 5 * β * M₁ + 6 * τ₀ < m) (mid : β * μ + 2 * τ₀ < m)
    (large : ∀ H C : Finset (Fin n), M₁ < #H → μ < #C → (1 + ε) * (θ * Mu) * #H <
      (pairCount (fun x y => s(x, y) ∈ Ea) H C : ℝ))
    (pool : ∀ F : Finset (Sym2 (Fin n)), h * h ≤ 2 * #F →
      (∀ e ∈ F, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∉ X) → b + ∑ i ∈ range a, #(Ds i) ≤ #(F ∩ E))
    (total : b + ∑ i ∈ range a, #(Ds i) ≤ #E) (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMu : 0 < Mu) (hd0 : 0 < d) (hr0 : 0 < r) (hdd : d + Mu ≤ d₀)
    (hr : ∀ v, #{p | s(v, p) ∈ Ea} ≤ r)
    (hdeg : ∀ i < a, ∀ v ∉ X, d₀ ≤
      #{p | s(v, p) ∈ Ea ∧ p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X})
    (hlD : ∀ v ∉ X, ∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
      if (σ i)⁻¹ v ∈ Ds i then 1 else 0) ≤ lD)
    (hg1 : 1 ≤ g) (hLmax : (n : ℝ) * g ^ a ≤ Real.exp (lam * Lmax)) (hMuL : Lmax + lD ≤ Mu)
    (hdc : 4 * c ≤ ε ^ 2 * (θ * d)) (hMc : 4 * c ≤ ε ^ 2 * (θ * Mu))
    (hc : 8 * ((r : ℝ) * (3 * r) + 1) * Real.exp (-c) ≤ 1)
    (hm : (m : ℝ) + 2 ≤ (1 - ε) * (θ * d))
    (hs : ((3 * h + 2 * μ + 2 : ℕ) : ℝ) * r ≤ ((n : ℝ) - #X) * ((1 - ε) * (θ * d₀)))
    (hg : Real.exp (3 * θ * Real.exp (2 * lam)) ≤ g * (1 - 12 * (3 * r) * Real.exp (-c)))
    (hg2 : 12 * (3 * (r : ℝ)) * Real.exp (-c) < 1) :
    ReserveData Ea E σ Ds X lam g ((1 + ε) * (θ * Mu)) β τ₀ a m M₁ μ h b := by
  refine ⟨fix, sq, dis, offEa, offE, cyc, act, up, β0, τ0, by linarith, sep, small, mid, large,
    pool, total, fun i hi τ L Z hZ hst => ?_⟩
  -- the numbers of used reserve pairs
  have hLv : ∀ v, (L v : ℝ) ≤ Lmax := by
    intro v
    have h1 : Real.exp (lam * L v) ≤ ∑ v, Real.exp (lam * L v) :=
      single_le_sum (f := fun v => Real.exp (lam * L v)) (fun _ _ => (Real.exp_pos _).le)
        (mem_univ v)
    have h2 : (n : ℝ) * g ^ i ≤ n * g ^ a := by gcongr
    exact le_of_mul_le_mul_left
      (Real.exp_le_exp.mp (h1.trans (hst.pot.trans (h2.trans hLmax)))) hlam
  have hused : ∀ v ∉ X, #{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i} ≤ Mu := by
    intro v hv
    have h1 := (hst.load v).trans (Nat.add_le_add_left ((sum_le_sum_of_subset
      (range_subset_range.mpr hi.le)).trans (hlD v hv)) _)
    have h2 : ((L v + lD : ℕ) : ℝ) ≤ Mu := by push_cast; linarith [hLv v]
    exact h1.trans (by exact_mod_cast h2)
  refine exists_good_pivots (r := r) (d₀ := d₀) (d := d) (c := c) (M := (Mu : ℝ)) hlam.le hθ0 hθ1
    hε0 hε1 (by exact_mod_cast hMu) hd0 hr0 hr (fun v hv => hdeg i hi v hv) (by omega)
    (fun v hv => ?_) (fun v hv => by exact_mod_cast hused v hv) hdc hMc hc hm hs hg hg2
  have h1 := hdeg i hi v hv
  have h2 := hused v hv
  have h3 : #{p | s(v, p) ∈ Ea ∧ p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X} ≤
      #{p | (s(v, p) ∈ Ea ∧ s(v, p) ∉ usedPairs τ i) ∧ p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X} +
        #{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i} := by
    refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
    have h4 := (mem_filter.mp hp).2
    rw [mem_union, mem_filter, mem_filter]
    by_cases h5 : s(v, p) ∈ usedPairs τ i
    · exact .inr ⟨mem_univ _, h4.1, h5⟩
    · exact .inl ⟨mem_univ _, ⟨h4.1, h5⟩, h4.2⟩
  omega

/-- If the original permutation arcs lie in `W`, a disjoint family of full cycles using those arcs
and the two allowed extra pair sets gives `a` Hamilton cycles in their union with `W`. -/
theorem hasCycles_of_family {n a : ℕ} {W Ea S : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} (hσ : ∀ i < a, ∀ x, s(x, σ i x) ∈ W)
    (h : ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < a, IsFullCycle (τ i)) ∧
      (∀ i < a, ∀ x, (∃ y, s(y, σ i y) = s(x, τ i x)) ∨ s(x, τ i x) ∈ Ea ∨ s(x, τ i x) ∈ S) ∧
      ∀ i < a, ∀ j < a, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y) :
    HasCycles (W ∪ (Ea ∪ S)) a := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  refine ⟨τ, h1, fun i hi x => ?_, h3⟩
  rw [mem_union, mem_union]
  rcases h2 i hi x with ⟨y, hy⟩ | h | h
  · exact .inl (hy ▸ hσ i hi y)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end MathlibExt.GraphTheory.HamiltonCyclePacking
