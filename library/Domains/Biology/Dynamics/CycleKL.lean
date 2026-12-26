/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Factors
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Cycle-KL decomposition for complex-balanced reaction networks

`MathlibExt.Biology.Dynamics.ComplexBalanced.exists_cycle_kl_decomposition`
decomposes the descaled generator of a complex-balanced network into directed cycles and
expresses its relaxation and escape entropy rates using the two cyclic shifts of KL divergence.
Matrix entries use target-row, source-column orientation.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace MathlibExt.Biology.Dynamics.ComplexBalanced

namespace ReactionNetwork

/-- The complex generator descaled by the equilibrium source monomials. -/
noncomputable def descaledAdjacency {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (cstar : S → ℝ) :
    Matrix N.complexes N.complexes ℝ :=
  fun j i => ∑ r, N.rate k cstar r *
    ((if N.src r = i.val ∧ N.prod r = j.val then 1 else 0) -
      (if N.src r = i.val ∧ i = j then 1 else 0))

/-- Relative complex activity `exp ⟨log c - log cstar, Y_i⟩`. -/
noncomputable def complexActivity {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (cstar c : S → ℝ) (i : N.complexes) : ℝ :=
  Real.exp (∑ s, (Real.log (c s) - Real.log (cstar s)) * (i.val s : ℝ))

/-- Escape field: minus the transpose of the descaled complex generator, pushed to species. -/
noncomputable def escapeField {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) [Fintype N.complexes]
    (k : ρ → ℝ) (cstar c : S → ℝ) (s : S) : ℝ :=
  -∑ j, (j.val s : ℝ) *
    ∑ i, N.descaledAdjacency k cstar i j * N.complexActivity cstar c i

end ReactionNetwork

/-- The partial generator `P_V - I_V`; the cycle condition is stated separately. -/
noncomputable def cycleAdjacency {C : Type*} [DecidableEq C]
    (V : Finset C) (σ : Equiv.Perm C) :
    Matrix C C ℝ :=
  fun j i => if i ∈ V then
    (if σ i = j then 1 else 0) - (if i = j then 1 else 0) else 0

/-- Activity normalized on a finite cycle, extended by zero off its vertices. -/
noncomputable def cycleProbability {C : Type*} [DecidableEq C]
    (V : Finset C) (a : C → ℝ) : C → ℝ :=
  fun i => if i ∈ V then a i / (∑ j ∈ V, a j) else 0

/-- Mathlib's KL divergence between normalized activity and its permuted distribution,
on the discrete measurable space of complexes. -/
noncomputable def cycleKL {C : Type*} [Fintype C] [DecidableEq C]
    (V : Finset C) (a : C → ℝ) (σ : Equiv.Perm C) : ℝ≥0∞ :=
  letI : MeasurableSpace C := ⊤
  let p := cycleProbability V a
  let μ : Measure C := ∑ i, ENNReal.ofReal (p i) • Measure.dirac i
  let ν : Measure C := ∑ i, ENNReal.ofReal (p (σ i)) • Measure.dirac i
  InformationTheory.klDiv μ ν

section Circulation

open Equiv.Perm

variable {C : Type*} [Fintype C] [DecidableEq C]

private lemma sum_mul_cycleAdjacency (V : Finset C) (σ : Equiv.Perm C) (b : C → ℝ) (i : C) :
    ∑ j, b j * cycleAdjacency V σ j i = if i ∈ V then b (σ i) - b i else 0 := by
  by_cases hi : i ∈ V
  · simp [cycleAdjacency, hi, mul_sub, sum_sub_distrib, eq_comm]
  · simp [cycleAdjacency, hi]

omit [Fintype C] in
private lemma cycleAdjacency_transpose {V : Finset C} {σ : Equiv.Perm C}
    (hσ : σ.IsCycleOn (↑V : Set C)) :
    (cycleAdjacency V σ).transpose = cycleAdjacency V σ.symm := by
  ext j i
  have hmem (x : C) : σ x ∈ V ↔ x ∈ V := hσ.apply_mem_iff
  have he : σ j = i ↔ σ.symm i = j := by
    rw [Equiv.symm_apply_eq, eq_comm]
  by_cases hi : i ∈ V <;> by_cases hj : j ∈ V
  · simp [cycleAdjacency, hi, hj, he, eq_comm]
  · have hne : σ j ≠ i := fun h => hj ((hmem j).mp (h.symm ▸ hi))
    have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [cycleAdjacency, hi, hj, ← he, hne, hji.symm]
  · have hne : σ j ≠ i := fun h => hi (h ▸ (hmem j).mpr hj)
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [cycleAdjacency, hi, hj, hne, hji]
  · simp [cycleAdjacency, hi, hj]

private noncomputable def positiveEdges (A : Matrix C C ℝ) : Finset (C × C) := by
  classical
  exact univ.filter fun e => e.1 ≠ e.2 ∧ 0 < A e.2 e.1

private lemma mem_positiveEdges {A : Matrix C C ℝ} {i j : C} :
    (i, j) ∈ positiveEdges A ↔ i ≠ j ∧ 0 < A j i := by
  classical
  simp [positiveEdges]

private lemma exists_supported_cycle {A : Matrix C C ℝ}
    (hn : ∀ i j, i ≠ j → 0 ≤ A j i)
    (hcol : ∀ i, ∑ j, A j i = 0) (hrow : ∀ j, ∑ i, A j i = 0)
    (hE : (positiveEdges A).Nonempty) :
    ∃ σ : Equiv.Perm C, σ.IsCycle ∧ (∀ i ∈ σ.supportFinset, 0 < A (σ i) i) ∧
      (A.transpose = A → σ.supportFinset.card = 2 ∧ σ.symm = σ) := by
  classical
  obtain ⟨⟨u, v⟩, huv⟩ := hE
  obtain ⟨hne, huv⟩ := mem_positiveEdges.mp huv
  by_cases hs : A.transpose = A
  · refine ⟨Equiv.swap u v, isCycle_swap hne, ?_, fun _ => ⟨card_support_swap hne, by simp⟩⟩
    intro i hi
    rw [support_swap hne] at hi
    rcases mem_insert.mp hi with rfl | hi
    · simpa using huv
    · have hv : i = v := mem_singleton.mp hi
      subst i
      have hentry : A v u = A u v := congrFun (congrFun hs u) v
      simpa using (hentry ▸ huv : 0 < A u v)
  let P (i : C) := ∃ j, i ≠ j ∧ 0 < A j i
  have next (i j : C) (hij : i ≠ j) (h : 0 < A j i) : P j := by
    have hin : 0 < ∑ l ∈ univ.erase j, A j l :=
      sum_pos' (fun l hl => hn l j (mem_erase.mp hl).1) ⟨i, by simp [hij], h⟩
    have h₁ := sum_erase_add (f := fun l => A j l) univ (mem_univ j)
    have h₂ := sum_erase_add (f := fun l => A l j) univ (mem_univ j)
    rw [hrow j] at h₁
    rw [hcol j] at h₂
    have hout : 0 < ∑ l ∈ univ.erase j, A l j := by linarith
    by_contra hj
    apply (not_lt_of_ge (sum_nonpos fun l hl => le_of_not_gt fun hp =>
      hj ⟨l, (mem_erase.mp hl).1.symm, hp⟩)) hout
  let f (i : C) : C := if h : P i then h.choose else i
  have hf (i : C) (hi : P i) : i ≠ f i ∧ 0 < A (f i) i := by
    simpa only [f, dite_eq_left hi] using hi.choose_spec
  have hfP (i : C) (hi : P i) : P (f i) := next i (f i) (hf i hi).1 (hf i hi).2
  have hiter (n : ℕ) : P (f^[n] u) := by
    induction n with
    | zero => exact ⟨v, hne, huv⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact hfP _ ih
  obtain ⟨l, r, hlr, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => f^[n] u) (fun _ => Set.mem_univ _)
  let x := f^[l] u
  have hx : x ∈ Function.periodicPts f := by
    apply Function.mk_mem_periodicPts (n := r - l) (Nat.sub_pos_of_lt hlr)
    change f^[r - l] (f^[l] u) = f^[l] u
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlr.le]
    exact heq.symm
  let τ : Equiv.Perm C := Equiv.Perm.ofSubtype ((Function.bijOn_periodicPts f).equiv f)
  have ht (i : C) (hi : i ∈ Function.periodicPts f) : τ i = f i :=
    Equiv.Perm.ofSubtype_apply_of_mem _ hi
  have htx : τ x ≠ x := by rw [ht x hx]; exact (hf x (hiter l)).1.symm
  refine ⟨τ.cycleOf x, τ.isCycle_cycleOf htx, ?_, fun h => (hs h).elim⟩
  intro i hi
  have hmove := mem_support.mp (support_cycleOf_le τ x hi)
  have hi' : i ∈ Function.periodicPts f := by
    by_contra h
    exact hmove (Equiv.Perm.ofSubtype_apply_of_not_mem _ h)
  have hPi : P i := by
    by_contra h
    exact hmove (by rw [ht i hi']; simp [f, h])
  rw [((mem_support_cycleOf_iff' htx).mp hi).cycleOf_apply, ht i hi']
  exact (hf i hPi).2

-- Subtract the least current on a supported cycle. At least one edge disappears.
private lemma decompose_circulation (A : Matrix C C ℝ)
    (hn : ∀ i j, i ≠ j → 0 ≤ A j i)
    (hcol : ∀ i, ∑ j, A j i = 0) (hrow : ∀ j, ∑ i, A j i = 0) :
    ∃ (m : ℕ) (V : Fin m → Finset C) (σ : Fin m → Equiv.Perm C) (w : Fin m → ℝ),
      (∀ a, 0 < w a) ∧
      (∀ a, 2 ≤ (V a).card ∧ (σ a).IsCycleOn (↑(V a)) ∧
        (∀ i, i ∉ V a → σ a i = i) ∧ (∀ i ∈ V a, i ≠ σ a i ∧ 0 < A (σ a i) i)) ∧
      A = ∑ a, w a • cycleAdjacency (V a) (σ a) ∧
      (A.transpose = A → ∀ a, (V a).card = 2) := by
  classical
  by_cases hE : (positiveEdges A).Nonempty
  · obtain ⟨τ, ht, hedge, hsym⟩ := exists_supported_cycle hn hcol hrow hE
    let V := τ.supportFinset
    have hV : V.Nonempty := card_pos.mp (zero_lt_two.trans_le ht.two_le_card_support)
    have hcycle : τ.IsCycleOn (↑V : Set C) := by
      simpa only [V, coe_supportFinset_eq_support] using ht.isCycleOn
    obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image V (fun i => A (τ i) i) hV
    let w := A (τ i₀) i₀
    let D := cycleAdjacency V τ
    let B := A - w • D
    have hw : 0 < w := hedge i₀ hi₀
    have hentry (i j : C) (hij : i ≠ j) :
        B j i = A j i - if i ∈ V ∧ τ i = j then w else 0 := by
      by_cases he : i ∈ V ∧ τ i = j
      · simp [B, D, cycleAdjacency, hij, he.1, he.2]
      · by_cases hi : i ∈ V
        · have hj : τ i ≠ j := fun h => he ⟨hi, h⟩
          simp [B, D, cycleAdjacency, hi, hj, hij]
        · simp [B, D, cycleAdjacency, hi]
    have hnonneg (i j : C) (hij : i ≠ j) : 0 ≤ B j i := by
      rw [hentry i j hij]
      split_ifs with h
      · rw [← h.2]
        exact sub_nonneg.mpr (hmin i h.1)
      · simpa using hn i j hij
    have hle (i j : C) (hij : i ≠ j) : B j i ≤ A j i := by
      rw [hentry i j hij]
      split_ifs <;> linarith
    have hDcol (i : C) : ∑ j, D j i = 0 := by
      simpa [D] using sum_mul_cycleAdjacency V τ (fun _ => 1) i
    have hDrow (j : C) : ∑ i, D j i = 0 := by
      have he (i : C) : D j i = cycleAdjacency V τ.symm i j :=
        congrFun (congrFun (cycleAdjacency_transpose hcycle) i) j
      simp_rw [he]
      simpa using sum_mul_cycleAdjacency V τ.symm (fun _ => 1) j
    have hBcol (i : C) : ∑ j, B j i = 0 := by
      simp [B, sum_sub_distrib, ← mul_sum, hcol, hDcol]
    have hBrow (j : C) : ∑ i, B j i = 0 := by
      simp [B, sum_sub_distrib, ← mul_sum, hrow, hDrow]
    have hlt : (positiveEdges B).card < (positiveEdges A).card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · rintro ⟨i, j⟩ he
        obtain ⟨hij, hp⟩ := mem_positiveEdges.mp he
        exact mem_positiveEdges.mpr ⟨hij, hp.trans_le (hle i j hij)⟩
      · intro h
        have hne : i₀ ≠ τ i₀ := (mem_support.mp hi₀).symm
        have hz : B (τ i₀) i₀ = 0 := by
          rw [hentry _ _ hne, ite_eq_left ⟨hi₀, rfl⟩, sub_self]
        have he : (i₀, τ i₀) ∈ positiveEdges B :=
          h ▸ (mem_positiveEdges.mpr ⟨hne, hw⟩ : (i₀, τ i₀) ∈ positiveEdges A)
        exact (mem_positiveEdges.mp he).2.ne' hz
    obtain ⟨m, W, σ, c, hc, hσ, hB, htwo⟩ := decompose_circulation B hnonneg hBcol hBrow
    refine ⟨m + 1, Fin.cons V W, Fin.cons τ σ, Fin.cons w c, ?_, ?_, ?_, ?_⟩
    · exact Fin.cases hw hc
    · refine Fin.cases ?_ (fun a => ?_)
      · exact ⟨ht.two_le_card_support, hcycle, fun i hi => not_not.mp (mt mem_support.mpr hi),
          fun i hi => ⟨(mem_support.mp hi).symm, hedge i hi⟩⟩
      · obtain ⟨hcard, hcyc, hfix, he⟩ := hσ a
        exact ⟨hcard, hcyc, hfix, fun i hi =>
          ⟨(he i hi).1, (he i hi).2.trans_le (hle _ _ (he i hi).1)⟩⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero]
      simp only [Fin.cons_succ]
      change A = w • D + ∑ a, c a • cycleAdjacency (W a) (σ a)
      rw [← hB, add_comm]
      exact (sub_add_cancel A (w • D)).symm
    · intro hs
      have hDt : D.transpose = D := (cycleAdjacency_transpose hcycle).trans
        (congrArg (cycleAdjacency V) (hsym hs).2)
      have hBt : B.transpose = B := by
        simp [B, Matrix.transpose_sub, Matrix.transpose_smul, hs, hDt]
      exact Fin.cases (hsym hs).1 (htwo hBt)
  · have hoff (i j : C) (hij : i ≠ j) : A j i = 0 :=
      le_antisymm (le_of_not_gt fun hp => hE ⟨(i, j), mem_positiveEdges.mpr ⟨hij, hp⟩⟩)
        (hn i j hij)
    have hz : A = 0 := by
      ext j i
      by_cases hij : i = j
      · subst j
        change A i i = 0
        rw [← hcol i, sum_eq_single i]
        · intro j _ hj
          exact hoff i j hj.symm
        · simp
      · exact hoff i j hij
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0,
      fun a => a.elim0, ?_, fun _ a => a.elim0⟩
    simp [hz]
termination_by (positiveEdges A).card

end Circulation

section Network

variable {S ρ : Type*} [Fintype S] [Fintype ρ]
variable (N : ReactionNetwork S ρ) [Fintype N.complexes]

private def sourceComplex (r : ρ) : N.complexes := ⟨N.src r, Or.inl ⟨r, rfl⟩⟩

private def productComplex (r : ρ) : N.complexes := ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩

private lemma descaled_column (k : ρ → ℝ) (cstar : S → ℝ) (b : N.complexes → ℝ)
    (i : N.complexes) :
    ∑ j, b j * N.descaledAdjacency k cstar j i =
      ∑ r, if N.src r = i.val then N.rate k cstar r * (b (productComplex N r) - b i) else 0 := by
  classical
  simp only [ReactionNetwork.descaledAdjacency, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have hprod (j : N.complexes) : N.prod r = j.val ↔ productComplex N r = j := by
    change (productComplex N r).val = j.val ↔ productComplex N r = j
    exact Subtype.ext_iff.symm
  by_cases h : N.src r = i.val
  · simp [h, hprod, mul_sub, sub_mul, sum_sub_distrib, mul_ite, eq_comm, mul_comm]
  · simp [h]

private lemma descaled_row (k : ρ → ℝ) (cstar : S → ℝ)
    (hcb : N.IsComplexBalanced k cstar) (j : N.complexes) :
    ∑ i, N.descaledAdjacency k cstar j i = 0 := by
  classical
  simp only [ReactionNetwork.descaledAdjacency]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_sub_distrib]
  have h₁ (r : ρ) :
      (∑ i : N.complexes, if N.src r = i.val ∧ N.prod r = j.val then (1 : ℝ) else 0) =
        if N.prod r = j.val then 1 else 0 := by
    have hsrc (i : N.complexes) : N.src r = i.val ↔ sourceComplex N r = i := by
      change (sourceComplex N r).val = i.val ↔ sourceComplex N r = i
      exact Subtype.ext_iff.symm
    by_cases h : N.prod r = j.val <;> simp [h, hsrc, eq_comm]
  have h₂ (r : ρ) :
      (∑ i : N.complexes, if N.src r = i.val ∧ i = j then (1 : ℝ) else 0) =
        if N.src r = j.val then 1 else 0 := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp only [h₁, h₂, mul_sub, sum_sub_distrib, sub_eq_zero]
  exact N.sum_rate_mul_prod_eq hcb (fun z => if z = j.val then 1 else 0)

omit [Fintype N.complexes] in
private lemma descaled_offdiag (k : ρ → ℝ) (cstar : S → ℝ)
    (hk : ∀ r, 0 < k r) (hcstar : ∀ s, 0 < cstar s) {i j : N.complexes} (hij : i ≠ j) :
    0 ≤ N.descaledAdjacency k cstar j i := by
  simp only [ReactionNetwork.descaledAdjacency, hij, and_false, ite_false, sub_zero]
  refine sum_nonneg fun r _ => mul_nonneg ?_ (by split_ifs <;> norm_num)
  exact mul_nonneg (hk r).le (prod_nonneg fun s _ => pow_nonneg (hcstar s).le _)

omit [Fintype N.complexes] in
private lemma reacts_of_descaled_pos {k : ρ → ℝ} {cstar : S → ℝ} {i j : N.complexes}
    (hij : i ≠ j) (h : 0 < N.descaledAdjacency k cstar j i) : N.Reacts i.val j.val := by
  by_contra hr
  have he (r : ρ) : ¬ (N.src r = i.val ∧ N.prod r = j.val) := fun h => hr ⟨r, h⟩
  simp [ReactionNetwork.descaledAdjacency, hij, he] at h

omit [Fintype ρ] [Fintype N.complexes] in
private lemma rate_eq_mul_activity {k : ρ → ℝ} {cstar c : S → ℝ}
    (hcstar : ∀ s, 0 < cstar s) (hc : ∀ s, 0 < c s) (r : ρ) :
    N.rate k c r = N.rate k cstar r * N.complexActivity cstar c (sourceComplex N r) := by
  simp only [ReactionNetwork.rate, ReactionNetwork.complexActivity, sourceComplex, Real.exp_sum,
    mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [mul_comm _ (N.src r s : ℝ), Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hc s),
    Real.exp_log (hcstar s), ← mul_pow, mul_div_cancel₀ _ (hcstar s).ne']

private lemma massActionField_eq_descaled (k : ρ → ℝ) {cstar c : S → ℝ}
    (hcstar : ∀ s, 0 < cstar s) (hc : ∀ s, 0 < c s) (s : S) :
    N.massActionField k c s =
      ∑ j, (j.val s : ℝ) * ∑ i, N.descaledAdjacency k cstar j i * N.complexActivity cstar c i := by
  classical
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm (s := (univ : Finset N.complexes))]
  simp_rw [← sum_mul, descaled_column]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single (sourceComplex N r)]
  · simp only [sourceComplex, productComplex, ite_true]
    change N.rate k c r * _ = N.rate k cstar r * ((N.prod r s : ℝ) - N.src r s) *
      N.complexActivity cstar c (sourceComplex N r)
    rw [rate_eq_mul_activity N hcstar hc]
    ring
  · intro i _ hi
    have hne : N.src r ≠ i.val := fun h => hi (Subtype.ext h).symm
    simp [hne]
  · simp

omit [Fintype ρ] [Fintype N.complexes] in
private lemma hasDerivAt_normalizedHelmholtz (cstar : S → ℝ) {x : ℝ → S → ℝ}
    {v : S → ℝ} {t : ℝ} (hx : HasDerivAt x v t) (hpos : ∀ s, 0 < x t s) :
    HasDerivAt (fun u => ReactionNetwork.pseudoHelmholtz cstar (x u) + ∑ s, cstar s)
      (∑ s, (Real.log (x t s) - Real.log (cstar s)) * v s) t := by
  apply HasDerivAt.add_const
  unfold ReactionNetwork.pseudoHelmholtz
  refine HasDerivAt.fun_sum fun s _ => ?_
  have hs := hasDerivAt_pi.mp hx s
  have hl := ((hs.log (hpos s).ne').sub_const (Real.log (cstar s))).sub_const 1
  convert hs.mul hl using 1
  rw [mul_div_cancel₀ _ (hpos s).ne']
  ring

end Network

section Entropy

open InformationTheory

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
private lemma cycle_mass_pos {V : Finset C} (hV : V.Nonempty)
    {a : C → ℝ} (ha : ∀ i, 0 < a i) : 0 < ∑ i ∈ V, a i :=
  sum_pos (fun i _ => ha i) hV

private lemma cycleProbability_sum {V : Finset C} (hV : V.Nonempty)
    {a : C → ℝ} (ha : ∀ i, 0 < a i) :
    ∑ i, cycleProbability V a i = 1 := by
  change (∑ i : C, if i ∈ V then a i / (∑ j ∈ V, a j) else 0) = 1
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  exact div_self (cycle_mass_pos hV ha).ne'

private lemma cycleKL_eq_log_sum {V : Finset C} (hV : V.Nonempty)
    {a : C → ℝ} (ha : ∀ i, 0 < a i) {σ : Equiv.Perm C}
    (hσ : σ.IsCycleOn (↑V : Set C)) :
    cycleKL V a σ ≠ ⊤ ∧
      (∑ i ∈ V, a i * Real.log (a i / a (σ i))) =
        (∑ i ∈ V, a i) * (cycleKL V a σ).toReal := by
  classical
  let : MeasurableSpace C := ⊤
  let p := cycleProbability V a
  let μ : Measure C := Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac i
  let ν : Measure C := Measure.sum fun i => ENNReal.ofReal (p (σ i)) • Measure.dirac i
  have hkl : cycleKL V a σ = klDiv μ ν := by
    simp only [cycleKL, μ, ν, Measure.sum_fintype, p]
  let Z := ∑ i ∈ V, a i
  have hZ : 0 < Z := cycle_mass_pos hV ha
  have hp (i : C) : 0 ≤ p i := by
    by_cases hi : i ∈ V
    · rw [show p i = a i / Z from ite_eq_left hi]
      exact div_nonneg (ha i).le hZ.le
    · simp [p, cycleProbability, hi]
  have hmem (i : C) : σ i ∈ V ↔ i ∈ V := hσ.apply_mem_iff
  have hzero (i : C) (hi : ENNReal.ofReal (p (σ i)) = 0) : ENNReal.ofReal (p i) = 0 := by
    by_cases hv : i ∈ V
    · have hp' : 0 < p (σ i) := by
        rw [show p (σ i) = a (σ i) / Z from ite_eq_left ((hmem i).2 hv)]
        exact div_pos (ha _) hZ
      exact ((ENNReal.ofReal_pos.mpr hp').ne' hi).elim
    · simp [p, cycleProbability, hv]
  have hμν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    rw [Measure.sum_apply_eq_zero] at hs ⊢
    simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hs ⊢
    exact fun i => (hs i).imp (hzero i) id
  have hmass : μ Set.univ = ν Set.univ := by
    simpa [μ, ν] using Fintype.sum_equiv σ.symm
      (fun i => ENNReal.ofReal (p i)) (fun i => ENNReal.ofReal (p (σ i))) (fun i => by simp)
  have : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.sum_lt_top]⟩
  have : IsFiniteMeasure ν := ⟨by rw [← hmass]; exact measure_lt_top μ _⟩
  rw [hkl]
  refine ⟨klDiv_ne_top hμν Integrable.of_finite, ?_⟩
  rw [toReal_klDiv_eq_sum hμν hmass]
  have hμ (i : C) : μ.real {i} = p i := by
    rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hp i)]
  have hν (i : C) : ν.real {i} = p (σ i) := by
    rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hp _)]
  simp_rw [hμ, hν]
  rw [← sum_subset (subset_univ V) (f := fun i => p i * Real.log (p i / p (σ i))) (by
    intro i _ hi
    simp [p, cycleProbability, hi])]
  change _ = Z * _
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [p, cycleProbability, ite_eq_left hi, ite_eq_left ((hmem i).2 hi)]
  change _ = Z * (a i / Z * Real.log (a i / Z / (a (σ i) / Z)))
  rw [div_div_div_cancel_right₀ hZ.ne', ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hZ.ne']

-- Pair the field with log activity after collecting the species sum at each complex.
private noncomputable def entropyPairing (a b : C → ℝ) (A : Matrix C C ℝ) : ℝ :=
  ∑ i, (∑ j, b j * A j i) * a i

omit [DecidableEq C] in
private lemma entropyPairing_species {S : Type*} [Fintype S]
    (y : C → S → ℝ) (a : C → ℝ) (θ : S → ℝ) (A : Matrix C C ℝ) :
    (∑ s, θ s * ∑ j, y j s * ∑ i, A j i * a i) =
      entropyPairing a (fun j => ∑ s, θ s * y j s) A := by
  unfold entropyPairing
  simp only [mul_sum, sum_mul, mul_assoc]
  conv_lhs =>
    rw [sum_comm]
    enter [2, j]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]

private lemma entropyPairing_cycle_sum {ι : Type*} [Fintype ι]
    (a : C → ℝ) (ha : ∀ i, 0 < a i)
    (V : ι → Finset C) (σ : ι → Equiv.Perm C) (w : ι → ℝ) :
    entropyPairing a (fun j => Real.log (a j)) (∑ α, w α • cycleAdjacency (V α) (σ α)) =
      -(∑ α, w α * ∑ i ∈ V α, a i * Real.log (a i / a (σ α i))) := by
  have hcycle (α : ι) :
      entropyPairing a (fun j => Real.log (a j)) (cycleAdjacency (V α) (σ α)) =
        -(∑ i ∈ V α, a i * Real.log (a i / a (σ α i))) := by
    unfold entropyPairing
    simp_rw [sum_mul_cycleAdjacency, ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_div (ha i).ne' (ha (σ α i)).ne']
    ring
  calc
    _ = ∑ α, w α * entropyPairing a (fun j => Real.log (a j)) (cycleAdjacency (V α) (σ α)) := by
      unfold entropyPairing
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, sum_mul]
      conv_lhs =>
        enter [2, i]
        rw [sum_comm]
      conv_lhs => rw [sum_comm]
      refine sum_congr rfl fun α _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by simp only [hcycle, mul_neg, sum_neg_distrib]

end Entropy

/-- **Cycle-KL decomposition of entropy change.** A finite mass-action network with
positive rate constants and a positive complex-balanced equilibrium has a finite
decomposition of its descaled generator into directed cycle generators with positive
stationary currents. The decomposition is independent of the current concentrations;
the cycle family may be empty. Under detailed balance the decomposition uses only two-cycles.

At every positive concentration, the Horn–Jackson entropy rate is the negative sum
of the cycle logarithmic sums, equivalently the cycle masses times their normalized
KL divergences. Every relaxation contribution is nonpositive. Escape uses the inverse
shift and every contribution is nonnegative; detailed balance makes the rates opposite.
KL finiteness and probability normalization are included explicitly.

Adding `∑ s, cstar s` to `ReactionNetwork.pseudoHelmholtz cstar` gives the normalized
Poisson relative entropy and does not change its derivative. Smith's discussion of antisymmetric
gradients and integer hyperflows outside complex balance is contextual; the result
here concerns the complex-balanced cycle decomposition and its time reversal.

Source: E. Smith, "Intrinsic and extrinsic thermodynamics for stochastic population
processes with multi-level large-deviation structure", *Entropy* 22(10) (2020), 1137,
https://doi.org/10.3390/e22101137, §§4.1–4.1.3 and 5.1–5.1.3, especially Eqs. 50–59. -/
public theorem exists_cycle_kl_decomposition
    {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) [Fintype N.complexes]
    (k : ρ → ℝ) (cstar : S → ℝ)
    (hk : ∀ r, 0 < k r) (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) :
    let A := N.descaledAdjacency k cstar
    (∀ i, ∑ j, A j i = 0) ∧
    (∀ j, ∑ i, A j i = 0) ∧
    (∀ (x : ℝ → S → ℝ) (t : ℝ),
      HasDerivAt x (N.massActionField k (x t)) t → (∀ s, 0 < x t s) →
      HasDerivAt (fun u => ReactionNetwork.pseudoHelmholtz cstar (x u) + ∑ s, cstar s)
        (N.helmholtzRate k cstar (x t)) t) ∧
    (∀ (x : ℝ → S → ℝ) (t : ℝ),
      HasDerivAt x (N.escapeField k cstar (x t)) t → (∀ s, 0 < x t s) →
      HasDerivAt (fun u => ReactionNetwork.pseudoHelmholtz cstar (x u) + ∑ s, cstar s)
        (∑ s, (Real.log (x t s) - Real.log (cstar s)) *
          N.escapeField k cstar (x t) s) t) ∧
    ∃ (m : ℕ) (V : Fin m → Finset N.complexes)
      (σ : Fin m → Equiv.Perm N.complexes) (current : Fin m → ℝ),
      (∀ α, 0 < current α) ∧
      (∀ α, 2 ≤ (V α).card ∧ (σ α).IsCycleOn (↑(V α)) ∧
        (∀ i, i ∉ V α → σ α i = i) ∧
        (∀ i ∈ V α, N.Reacts i.val (σ α i).val)) ∧
      A = ∑ α, current α • cycleAdjacency (V α) (σ α) ∧
      (A.transpose = A → ∀ α, (V α).card = 2) ∧
      ∀ (c : S → ℝ), (∀ s, 0 < c s) →
        let a := N.complexActivity cstar c
        let Z := fun α => ∑ i ∈ V α, a i
        let rel := N.helmholtzRate k cstar c
        let esc := ∑ s, (Real.log (c s) - Real.log (cstar s)) *
          N.escapeField k cstar c s
        (∀ s, N.massActionField k c s =
          ∑ j, (j.val s : ℝ) * ∑ i, A j i * a i) ∧
        (∀ α, 0 < Z α ∧
          (∀ i ∈ V α, 0 < cycleProbability (V α) a i) ∧
          (∑ i, cycleProbability (V α) a i) = 1 ∧
          cycleKL (V α) a (σ α) ≠ ⊤ ∧
          cycleKL (V α) a (σ α).symm ≠ ⊤ ∧
          (∑ i ∈ V α, a i * Real.log (a i / a (σ α i))) =
            Z α * (cycleKL (V α) a (σ α)).toReal ∧
          (∑ i ∈ V α, a i * Real.log (a i / a ((σ α).symm i))) =
            Z α * (cycleKL (V α) a (σ α).symm).toReal ∧
          -(current α * Z α * (cycleKL (V α) a (σ α)).toReal) ≤ 0 ∧
          0 ≤ current α * Z α * (cycleKL (V α) a (σ α).symm).toReal) ∧
        rel = -∑ α, current α *
          ∑ i ∈ V α, a i * Real.log (a i / a (σ α i)) ∧
        rel = -∑ α, current α * Z α * (cycleKL (V α) a (σ α)).toReal ∧
        rel ≤ 0 ∧
        esc = ∑ α, current α *
          ∑ i ∈ V α, a i * Real.log (a i / a ((σ α).symm i)) ∧
        esc = ∑ α, current α * Z α * (cycleKL (V α) a (σ α).symm).toReal ∧
        0 ≤ esc ∧
        (A.transpose = A → esc = -rel)
    := by
  classical
  dsimp only
  let A := N.descaledAdjacency k cstar
  have hcol (i : N.complexes) : ∑ j, A j i = 0 := by
    simpa using descaled_column N k cstar (fun _ => 1) i
  have hrow := descaled_row N k cstar hcb
  refine ⟨hcol, hrow, fun _ _ hx hp => (N.hasDerivAt_pseudoHelmholtz cstar hx hp).add_const _,
    fun _ _ hx hp => hasDerivAt_normalizedHelmholtz cstar hx hp, ?_⟩
  obtain ⟨m, V, σ, current, hcurrent, hcycles, hA, htwo⟩ :=
    decompose_circulation A (fun i j => descaled_offdiag N k cstar hk hcstar (i := i) (j := j))
      hcol hrow
  refine ⟨m, V, σ, current, hcurrent, ?_, hA, htwo, ?_⟩
  · intro α
    obtain ⟨hcard, hcyc, hfix, he⟩ := hcycles α
    exact ⟨hcard, hcyc, hfix, fun i hi => reacts_of_descaled_pos N (he i hi).1 (he i hi).2⟩
  · intro c hc
    let a := N.complexActivity cstar c
    let Z := fun α => ∑ i ∈ V α, a i
    let θ := fun s => Real.log (c s) - Real.log (cstar s)
    let rel := N.helmholtzRate k cstar c
    let esc := ∑ s, θ s * N.escapeField k cstar c s
    have ha (i : N.complexes) : 0 < a i := Real.exp_pos _
    have hV (α : Fin m) : (V α).Nonempty :=
      card_pos.mp (zero_lt_two.trans_le (hcycles α).1)
    have hZ (α : Fin m) : 0 < Z α := cycle_mass_pos (hV α) ha
    have hforward (α : Fin m) := cycleKL_eq_log_sum (hV α) ha (hcycles α).2.1
    have hreverse (α : Fin m) :=
      cycleKL_eq_log_sum (hV α) ha (σ := (σ α).symm) (hcycles α).2.1.inv
    have hfield := massActionField_eq_descaled N k hcstar hc
    have hlog : (fun j => Real.log (a j)) = fun j => ∑ s, θ s * (j.val s : ℝ) := by
      funext j
      exact Real.log_exp _
    have hrel : rel = entropyPairing a (fun j => Real.log (a j)) A := by
      simp only [rel, ReactionNetwork.helmholtzRate, hfield, hlog]
      exact entropyPairing_species (fun j s => (j.val s : ℝ)) a θ A
    have hesc : esc = -entropyPairing a (fun j => Real.log (a j)) A.transpose := by
      simp only [esc, ReactionNetwork.escapeField, mul_neg, sum_neg_distrib, hlog, neg_inj]
      exact entropyPairing_species (fun j s => (j.val s : ℝ)) a θ A.transpose
    have hAt : A.transpose = ∑ α, current α • cycleAdjacency (V α) (σ α).symm := by
      have htrans (α : Fin m) := cycleAdjacency_transpose (hcycles α).2.1
      rw [hA]
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, htrans]
    have hrelLog : rel = -∑ α, current α * ∑ i ∈ V α, a i * Real.log (a i / a (σ α i)) := by
      rw [hrel, hA]
      exact entropyPairing_cycle_sum a ha V σ current
    have hescLog :
        esc = ∑ α, current α * ∑ i ∈ V α, a i * Real.log (a i / a ((σ α).symm i)) := by
      rw [hesc, hAt, entropyPairing_cycle_sum a ha V (fun α => (σ α).symm) current, neg_neg]
    have hrelKL : rel = -∑ α, current α * Z α * (cycleKL (V α) a (σ α)).toReal := by
      rw [hrelLog]
      congr 1
      exact sum_congr rfl fun α _ => by rw [(hforward α).2, mul_assoc]
    have hescKL : esc = ∑ α, current α * Z α * (cycleKL (V α) a (σ α).symm).toReal := by
      rw [hescLog]
      exact sum_congr rfl fun α _ => by rw [(hreverse α).2, mul_assoc]
    have hnonneg (α : Fin m) (τ : Equiv.Perm N.complexes) :
        0 ≤ current α * Z α * (cycleKL (V α) a τ).toReal :=
      mul_nonneg (mul_pos (hcurrent α) (hZ α)).le ENNReal.toReal_nonneg
    refine ⟨hfield, ?_, hrelLog, hrelKL, ?_, hescLog, hescKL, ?_, ?_⟩
    · intro α
      refine ⟨hZ α, fun i hi => ?_, cycleProbability_sum (hV α) ha,
        (hforward α).1, (hreverse α).1, (hforward α).2, (hreverse α).2,
        neg_nonpos.mpr (hnonneg α (σ α)), hnonneg α (σ α).symm⟩
      rw [cycleProbability, ite_eq_left hi]
      exact div_pos (ha i) (hZ α)
    · change rel ≤ 0
      rw [hrelKL, neg_nonpos]
      exact sum_nonneg fun α _ => hnonneg α (σ α)
    · change 0 ≤ esc
      rw [hescKL]
      exact sum_nonneg fun α _ => hnonneg α (σ α).symm
    · intro hs
      change A.transpose = A at hs
      change esc = -rel
      rw [hesc, hs, ← hrel]

end MathlibExt.Biology.Dynamics.ComplexBalanced
