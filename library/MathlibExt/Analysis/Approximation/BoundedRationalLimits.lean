/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-! # Pointwise limits of rational functions of bounded type -/

public section

open Set Filter Metric
open scoped Topology

namespace Polynomial

private lemma continuous_eval_ofFn {𝕜 : Type*} [Semiring 𝕜] [DecidableEq 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] (d : ℕ) (x : 𝕜) :
    Continuous (fun v : Fin (d + 1) → 𝕜 => (ofFn (d + 1) v).eval x) := by
  classical
  simp_rw [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

/-- **A polynomial identity for pointwise limits of bounded-type rational functions.** Let $S$
be any subset of a nontrivially normed field in which closed balls are compact, such as the real
or complex numbers. Suppose $P_k/Q_k$ converges pointwise to $f$ on $S$, where for all large $k$
the polynomials $P_k,Q_k$ have degrees at most $m,n$, respectively, and at each point of $S$ the
values $Q_k$ are nonzero for all large $k$. Then there are polynomials $P,Q$ of degrees at most
$m,n$, respectively, with $Q$ not identically zero, such that $P(x)=f(x)Q(x)$ throughout $S$.
The case of an infinite subset of the real or complex numbers, with the degree bounds for every
$k$ and every $Q_k$ nonzero at every point of $S$, is a special case.

Source: proved here. -/
theorem exists_cross_of_tendsto_bounded_quotients {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] {S : Set 𝕜}
    {f : 𝕜 → 𝕜} {m n : ℕ} {p q : ℕ → 𝕜[X]} (hp : ∀ᶠ k in atTop, (p k).natDegree ≤ m)
    (hq : ∀ᶠ k in atTop, (q k).natDegree ≤ n)
    (hden : ∀ x ∈ S, ∀ᶠ k in atTop, (q k).eval x ≠ 0)
    (hlim : ∀ x ∈ S, Tendsto (fun k => (p k).eval x / (q k).eval x) atTop (𝓝 (f x))) :
    ∃ P Q : 𝕜[X], P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
      ∀ x ∈ S, P.eval x = f x * Q.eval x := by
  classical
  -- Few sample points: interpolate `f` with denominator `1`.
  by_cases hsmall : ∃ T : Finset 𝕜, (T : Set 𝕜) = S ∧ T.card ≤ m
  · obtain ⟨T, rfl, hT⟩ := hsmall
    have hdeg := Lagrange.degree_interpolate_lt (s := T) (v := id) f (Set.injOn_id _)
    refine ⟨Lagrange.interpolate T id f, 1, ?_, by simp, one_ne_zero, fun x hx => ?_⟩
    · exact natDegree_le_iff_degree_le.mpr (hdeg.le.trans (by exact_mod_cast hT))
    · have := Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id _) (Finset.mem_coe.mp hx)
      simpa using this
  -- Many sample points: a polynomial of degree `≤ m` vanishing on `S` is zero.
  have hbig : ∀ P : 𝕜[X], P.natDegree ≤ m → (∀ x ∈ S, P.eval x = 0) → P = 0 := by
    intro P hP hz
    by_cases hfin : S.Finite
    · refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P hfin.toFinset
        (fun x hx => hz x (by simpa using hx)) ?_
      by_contra h
      exact hsmall ⟨hfin.toFinset, by simp, by omega⟩
    · exact P.eq_zero_of_infinite_isRoot (Set.Infinite.mono (fun x hx => hz x hx) hfin)
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hsmall ⟨∅, by simp [h], by simp⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hp.and hq).and (hden x₀ hx₀))
  -- Shift to the tail on which the bounds hold.
  set p' : ℕ → 𝕜[X] := fun k => p (k + N) with hp'
  set q' : ℕ → 𝕜[X] := fun k => q (k + N) with hq'
  have hp₁ (k : ℕ) : (p' k).natDegree ≤ m := (hN (k + N) (by omega)).1.1
  have hq₁ (k : ℕ) : (q' k).natDegree ≤ n := (hN (k + N) (by omega)).1.2
  have hx₀' (k : ℕ) : (q' k).eval x₀ ≠ 0 := (hN (k + N) (by omega)).2
  have hden' : ∀ x ∈ S, ∀ᶠ k in atTop, (q' k).eval x ≠ 0 := fun x hx =>
    (tendsto_add_atTop_nat N).eventually (hden x hx)
  have hlim' : ∀ x ∈ S, Tendsto (fun k => (p' k).eval x / (q' k).eval x) atTop (𝓝 (f x)) :=
    fun x hx => (hlim x hx).comp (tendsto_add_atTop_nat N)
  let V := (Fin (m + 1) → 𝕜) × (Fin (n + 1) → 𝕜)
  let w (k : ℕ) : V := (toFn _ (p' k), toFn _ (q' k))
  have hw (k : ℕ) : w k ≠ 0 := by
    intro he
    have h := congrArg (fun v : V => (ofFn (n+1) v.2).eval x₀) he
    apply hx₀' k
    simpa [w, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq₁ k))] using h
  -- Rescale each pair into a fixed shell (no real scalars needed).
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hshell (k : ℕ) := rescale_to_shell hc one_pos (hw k)
  choose d _ hd₁ hd₂ _ using hshell
  let v (k : ℕ) : V := d k • w k
  have hs (k : ℕ) : v k ∈ closedBall (0 : V) 1 := by
    simpa [v] using (hd₁ k).le
  obtain ⟨z, -, φ, hφ, hconv⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq hs
  have hz : 1 / ‖c‖ ≤ ‖z‖ :=
    ge_of_tendsto ((continuous_norm.tendsto z).comp hconv)
      (Eventually.of_forall fun k => hd₂ (φ k))
  let P := ofFn (m+1) z.1
  let Q := ofFn (n+1) z.2
  have hcross (x : 𝕜) (hx : x ∈ S) : P.eval x = f x * Q.eval x := by
    have h₁ := (((continuous_eval_ofFn m x).comp continuous_fst).tendsto z).comp hconv
    have h₂ := (((continuous_eval_ofFn n x).comp continuous_snd).tendsto z).comp hconv
    apply tendsto_nhds_unique_of_eventuallyEq h₁ (((hlim' x hx).comp hφ.tendsto_atTop).mul h₂)
    filter_upwards [hφ.tendsto_atTop.eventually (hden' x hx)] with k hk
    change (ofFn (m+1) (d (φ k) • toFn _ (p' (φ k)))).eval x =
      (p' (φ k)).eval x / (q' (φ k)).eval x * (ofFn (n+1) (d (φ k) • toFn _ (q' (φ k)))).eval x
    rw [map_smul, map_smul, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hp₁ _)),
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq₁ _)), eval_smul, eval_smul,
      smul_eq_mul, smul_eq_mul]
    field_simp [hk]
  refine ⟨P, Q, Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _),
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _), ?_, hcross⟩
  intro hQ
  have hP : P = 0 := hbig P (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _))
    fun x hx => by simpa [hQ] using hcross x hx
  have hzero : z = 0 := Prod.ext ((injective_ofFn (m+1)) (by simpa [P] using hP))
    ((injective_ofFn (n+1)) (by simpa [Q] using hQ))
  have hcpos : 0 < 1 / ‖c‖ := by have := (zero_lt_one.trans hc); positivity
  rw [hzero, norm_zero] at hz
  linarith

private lemma remove_poles {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] {S : Set 𝕜} (hs : Preperfect S) {f : 𝕜 → 𝕜}
    (hf : ContinuousOn f S)
    (P Q : 𝕜[X]) (hq : Q ≠ 0) (he : ∀ x ∈ S, P.eval x = f x * Q.eval x) :
    ∃ A B : 𝕜[X], A.natDegree ≤ P.natDegree ∧ B.natDegree ≤ Q.natDegree ∧
      (∀ x ∈ S, B.eval x ≠ 0) ∧ ∀ x ∈ S, f x = A.eval x / B.eval x := by
  classical
  by_cases hb : ∀ x ∈ S, Q.eval x ≠ 0
  · exact ⟨P, Q, le_rfl, le_rfl, hb, fun x hx => (eq_div_iff (hb x hx)).mpr (he x hx).symm⟩
  push Not at hb; obtain ⟨z, hz, hQ⟩ := hb
  obtain ⟨A, hA⟩ := dvd_iff_isRoot.mpr (show P.IsRoot z by simp [IsRoot, he z hz, hQ])
  obtain ⟨B, hB⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot z from hQ)
  have hB₀ : B ≠ 0 := by intro h; simp [hB, h] at hq
  have hdB : Q.natDegree = 1 + B.natDegree := by
    rw [hB, natDegree_mul (X_sub_C_ne_zero z) hB₀, natDegree_X_sub_C]
  have hdA : A.natDegree ≤ P.natDegree := by
    by_cases h : A = 0
    · simp [h]
    · rw [hA, natDegree_mul (X_sub_C_ne_zero z) h, natDegree_X_sub_C]; omega
  have he' : EqOn (fun x => A.eval x) (fun x => f x * B.eval x) (S \ {z}) := by
    intro x hx
    have h := he x hx.1; rw [hA, hB, eval_mul, eval_mul, eval_sub, eval_X, eval_C] at h
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show x ≠ z from hx.2)); linear_combination h
  have hfull := he'.of_subset_closure A.continuous.continuousOn (hf.mul B.continuous.continuousOn)
    sdiff_subset (show S ⊆ closure (S \ {z}) by
      intro x hx; by_cases h : x = z
      · subst x; exact mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp (hs z hz))
      · exact subset_closure ⟨hx, h⟩)
  obtain ⟨A', B', h₁, h₂, h₃, h₄⟩ := remove_poles hs hf A B hB₀ (fun x hx => hfull hx)
  exact ⟨A', B', h₁.trans hdA, h₂.trans (by omega), h₃, h₄⟩
termination_by Q.natDegree
decreasing_by omega

/-- **Continuous pointwise limits of rational functions of fixed degree bounds.** Let $S$ be a
subset with no isolated points of a nontrivially normed field in which closed balls are compact,
such as the real or complex numbers. Suppose the rational functions $P_k/Q_k$ converge pointwise
on $S$ to a continuous function $f$, where for all large $k$ the polynomials $P_k,Q_k$ have
degree at most $m,n$, respectively; a quotient with zero denominator is read as $0$, so the
$Q_k$ may vanish on $S$. Then $f$ itself agrees on $S$ with $P/Q$ with the same degree bounds
and $Q$ nowhere zero on $S$. The case of an infinite subset of the real or complex numbers, with
the degree bounds for every $k$ and every $Q_k$ nowhere zero on $S$, is a special case.

Source: proved here. -/
theorem exists_quotient_of_tendsto_of_continuousOn {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] {S : Set 𝕜}
    (hs : Preperfect S) {f : 𝕜 → 𝕜} (hf : ContinuousOn f S) {m n : ℕ} {p q : ℕ → 𝕜[X]}
    (hp : ∀ᶠ k in atTop, (p k).natDegree ≤ m) (hq : ∀ᶠ k in atTop, (q k).natDegree ≤ n)
    (hlim : ∀ x ∈ S, Tendsto (fun k => (p k).eval x / (q k).eval x) atTop (𝓝 (f x))) :
    ∃ P Q : 𝕜[X], P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ (∀ x ∈ S, Q.eval x ≠ 0) ∧
      ∀ x ∈ S, f x = P.eval x / Q.eval x := by
  classical
  -- Removing finitely many points keeps `S` inside the closure.
  have hdense : ∀ F : Set 𝕜, F.Finite → S ⊆ closure (S \ F) := by
    intro F hF x hx
    rw [mem_closure_iff_frequently]
    have h1 : ∃ᶠ y in 𝓝 x, y ≠ x ∧ y ∈ S := accPt_iff_frequently.mp (hs x hx)
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ (F \ {x})ᶜ :=
      ((hF.subset sdiff_subset).isClosed).compl_mem_nhds (by simp)
    exact (h1.and_eventually h2).mono fun y ⟨⟨hyx, hyS⟩, hyF⟩ =>
      ⟨hyS, fun hyF' => hyF ⟨hyF', hyx⟩⟩
  by_cases hf0 : ∀ x ∈ S, f x = 0
  · exact ⟨0, 1, by simp, by simp, fun x _ => by simp, fun x hx => by simp [hf0 x hx]⟩
  push Not at hf0
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf0
  have hev0 : ∀ᶠ k in atTop, (q k).eval x₀ ≠ 0 := by
    filter_upwards [(hlim x₀ hx₀).eventually (isOpen_ne.mem_nhds hfx₀)] with k hk h
    simp [h] at hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hp.and hq).and hev0)
  set p' : ℕ → 𝕜[X] := fun k => p (k + N) with hp'
  set q' : ℕ → 𝕜[X] := fun k => q (k + N) with hq'
  have hp₁ (k : ℕ) : (p' k).natDegree ≤ m := (hN (k + N) (by omega)).1.1
  have hq₁ (k : ℕ) : (q' k).natDegree ≤ n := (hN (k + N) (by omega)).1.2
  have hx₀' (k : ℕ) : (q' k).eval x₀ ≠ 0 := (hN (k + N) (by omega)).2
  have hlim' : ∀ x ∈ S, Tendsto (fun k => (p' k).eval x / (q' k).eval x) atTop (𝓝 (f x)) :=
    fun x hx => (hlim x hx).comp (tendsto_add_atTop_nat N)
  let V := (Fin (m + 1) → 𝕜) × (Fin (n + 1) → 𝕜)
  let w (k : ℕ) : V := (toFn _ (p' k), toFn _ (q' k))
  have hw (k : ℕ) : w k ≠ 0 := by
    intro he
    have h := congrArg (fun v : V => (ofFn (n+1) v.2).eval x₀) he
    apply hx₀' k
    simpa [w, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq₁ k))] using h
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hshell (k : ℕ) := rescale_to_shell hc one_pos (hw k)
  choose d _ hd₁ hd₂ _ using hshell
  let v (k : ℕ) : V := d k • w k
  have hs' (k : ℕ) : v k ∈ closedBall (0 : V) 1 := by
    simpa [v] using (hd₁ k).le
  obtain ⟨z, -, φ, hφ, hconv⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq hs'
  have hz : 1 / ‖c‖ ≤ ‖z‖ :=
    ge_of_tendsto ((continuous_norm.tendsto z).comp hconv)
      (Eventually.of_forall fun k => hd₂ (φ k))
  let P := ofFn (m+1) z.1
  let Q := ofFn (n+1) z.2
  have hPm : P.natDegree ≤ m := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  have hQn : Q.natDegree ≤ n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  have hq_eval (x : 𝕜) (k : ℕ) :
      (ofFn (n+1) (v (φ k)).2).eval x = d (φ k) * (q' (φ k)).eval x := by
    change (ofFn (n+1) (d (φ k) • toFn _ (q' (φ k)))).eval x = _
    rw [map_smul, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq₁ _)), eval_smul,
      smul_eq_mul]
  -- Points where the denominators eventually do not vanish: the cross identity.
  have hA : ∀ x ∈ S, (∀ᶠ k in atTop, (q' (φ k)).eval x ≠ 0) →
      P.eval x = f x * Q.eval x := by
    intro x hx hev
    have h₁ := (((continuous_eval_ofFn m x).comp continuous_fst).tendsto z).comp hconv
    have h₂ := (((continuous_eval_ofFn n x).comp continuous_snd).tendsto z).comp hconv
    apply tendsto_nhds_unique_of_eventuallyEq h₁ (((hlim' x hx).comp hφ.tendsto_atTop).mul h₂)
    filter_upwards [hev] with k hk
    change (ofFn (m+1) (d (φ k) • toFn _ (p' (φ k)))).eval x =
      (p' (φ k)).eval x / (q' (φ k)).eval x * (ofFn (n+1) (d (φ k) • toFn _ (q' (φ k)))).eval x
    rw [map_smul, map_smul, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hp₁ _)),
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hq₁ _)), eval_smul, eval_smul,
      smul_eq_mul, smul_eq_mul]
    field_simp [hk]
  -- Points where they vanish frequently: there `f = 0` and `Q = 0`.
  have hB : ∀ x ∈ S, (∃ᶠ k in atTop, (q' (φ k)).eval x = 0) → f x = 0 ∧ Q.eval x = 0 := by
    intro x hx hfr
    constructor
    · refine tendsto_nhds_unique_of_frequently_eq ((hlim' x hx).comp hφ.tendsto_atTop)
        tendsto_const_nhds (hfr.mono fun k hk => ?_)
      simp [hk]
    · have h₂ := (((continuous_eval_ofFn n x).comp continuous_snd).tendsto z).comp hconv
      refine tendsto_nhds_unique_of_frequently_eq h₂ tendsto_const_nhds (hfr.mono fun k hk => ?_)
      simp only [Function.comp_apply]
      rw [hq_eval x k, hk, mul_zero]
  have hcases : ∀ x ∈ S, P.eval x = f x * Q.eval x ∨ (f x = 0 ∧ Q.eval x = 0) := by
    intro x hx
    by_cases h : ∀ᶠ k in atTop, (q' (φ k)).eval x ≠ 0
    · exact Or.inl (hA x hx h)
    · refine Or.inr (hB x hx ?_)
      rw [Filter.not_eventually] at h
      simpa using h
  have hQ : Q ≠ 0 := by
    intro hQ
    have hP : P ≠ 0 := by
      intro hP
      have hzero : z = 0 := Prod.ext ((injective_ofFn (m+1)) (by simpa [P] using hP))
        ((injective_ofFn (n+1)) (by simpa [Q] using hQ))
      have hcpos : 0 < 1 / ‖c‖ := by have := (zero_lt_one.trans hc); positivity
      rw [hzero, norm_zero] at hz
      linarith
    have hzero : EqOn f 0 (S \ {x | IsRoot P x}) := by
      rintro x ⟨hx, hxP⟩
      rcases hcases x hx with h | h
      · simp only [hQ, eval_zero, mul_zero] at h
        exact absurd h hxP
      · exact h.1
    exact hfx₀ (hzero.of_subset_closure hf continuousOn_const sdiff_subset
      (hdense _ (finite_setOfPred_isRoot hP)) hx₀)
  have hid : EqOn (fun x => P.eval x) (fun x => f x * Q.eval x) (S \ {x | IsRoot Q x}) := by
    rintro x ⟨hx, hxQ⟩
    rcases hcases x hx with h | h
    · exact h
    · exact absurd h.2 hxQ
  have hall := hid.of_subset_closure P.continuous.continuousOn
    (hf.mul Q.continuous.continuousOn) sdiff_subset (hdense _ (finite_setOfPred_isRoot hQ))
  obtain ⟨A, B, hA', hB', h₁, h₂⟩ := remove_poles hs hf P Q hQ (fun x hx => hall hx)
  exact ⟨A, B, hA'.trans hPm, hB'.trans hQn, h₁, h₂⟩

end Polynomial
