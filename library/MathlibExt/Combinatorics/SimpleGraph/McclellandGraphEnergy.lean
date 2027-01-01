/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Graph energy and McClelland's bounds

For a finite simple graph `G` with adjacency matrix `A` over `ℝ` and real eigenvalues `λ_v`,
the graph energy is `E(G) = ∑_v |λ_v|`. We prove McClelland's lower and upper bounds

$$\sqrt{2m + n(n - 1)\,|\det A|^{2/n}} \le E(G) \le \sqrt{2mn}$$

together with their exact cases of equality: the upper bound is tight iff `m = 0` or `G` is
1-regular, and the lower bound is tight iff `n ≤ 2`, `m = 0`, or `G` is 1-regular.
-/

@[expose] public section

namespace SimpleGraph

open Matrix

/-- The energy `∑ v, |λ v|` of a finite simple graph `G`, where `λ` are the eigenvalues of
its real adjacency matrix `G.adjMatrix ℝ` counted with multiplicity. -/
noncomputable def energy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ v, |(G.isHermitian_adjMatrix ℝ).eigenvalues v|

section SpectralHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma adjMatrix_mul_self_apply (u w : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) u w =
      ∑ x : V, if G.Adj u x ∧ G.Adj x w then (1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp_all

omit [DecidableEq V] in
private lemma adjMatrix_mul_self_diag (u : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) u u = (G.degree u : ℝ) := by
  rw [adjMatrix_mul_self_apply]
  have h : (∑ x : V, if G.Adj u x ∧ G.Adj x u then (1 : ℝ) else 0) =
      ∑ x : V, if G.Adj u x then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases hadj : G.Adj u x
      · simp [hadj, hadj.symm]
      · simp [hadj]
  rw [h, Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hf : Finset.univ.filter (fun x => G.Adj u x) = G.neighborFinset u := by
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [hf]

private lemma spectral_adjMatrix :
    let hA := G.isHermitian_adjMatrix ℝ
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    let ev : V → ℝ := hA.eigenvalues
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ G.adjMatrix ℝ = U * diagonal ev * Uᵀ := by
  intro hA U ev
  refine ⟨?_, ?_, ?_⟩
  · simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hA.eigenvectorUnitary.property.1
  · simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hA.eigenvectorUnitary.property.2
  · simpa only [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem

private lemma sum_adjEigenvalues_eq_zero :
    ∑ v, (G.isHermitian_adjMatrix ℝ).eigenvalues v = 0 := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let ev : V → ℝ := hA.eigenvalues
  obtain ⟨hUtU, -, hspec⟩ := spectral_adjMatrix G
  have htr1 : (G.adjMatrix ℝ).trace = ∑ v, ev v := by
    rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, one_mul, Matrix.trace_diagonal]
  have htr2 : (G.adjMatrix ℝ).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [SimpleGraph.adjMatrix_apply]
  linarith

private lemma sum_adjEigenvalues_sq_eq_twice_card_edges :
    ∑ v, (G.isHermitian_adjMatrix ℝ).eigenvalues v ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let ev : V → ℝ := hA.eigenvalues
  obtain ⟨hUtU, -, hspec⟩ := spectral_adjMatrix G
  have hsq : G.adjMatrix ℝ * G.adjMatrix ℝ = U * diagonal (fun v => ev v ^ 2) * Uᵀ := by
    calc G.adjMatrix ℝ * G.adjMatrix ℝ
        = (U * diagonal ev * Uᵀ) * (U * diagonal ev * Uᵀ) := by rw [hspec]
      _ = U * diagonal ev * (Uᵀ * U) * diagonal ev * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal ev * diagonal ev) * Uᵀ := by
          rw [hUtU, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun v => ev v ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [sq]
  have htr1 : (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = ∑ v, ev v ^ 2 := by
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, one_mul, Matrix.trace_diagonal]
  have htr2 : (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
    rw [Matrix.trace]
    have hdiag : ∑ u : V, (G.adjMatrix ℝ * G.adjMatrix ℝ) u u =
        ∑ u : V, (G.degree u : ℝ) :=
      Finset.sum_congr rfl fun u _ => adjMatrix_mul_self_diag G u
    change ∑ u : V, (G.adjMatrix ℝ * G.adjMatrix ℝ) u u = _
    rw [hdiag, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private lemma prod_abs_adjEigenvalues_eq_abs_det :
    ∏ v, |(G.isHermitian_adjMatrix ℝ).eigenvalues v| = |(G.adjMatrix ℝ).det| := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let ev : V → ℝ := hA.eigenvalues
  obtain ⟨hUtU, -, hspec⟩ := spectral_adjMatrix G
  have hdetU : U.det * U.det = 1 := by
    have := congrArg Matrix.det hUtU
    simpa only [det_mul, det_transpose, det_one] using this
  have hdet : (G.adjMatrix ℝ).det = ∏ v, ev v := by
    rw [hspec, det_mul, det_mul, det_transpose, det_diagonal]
    calc U.det * (∏ v, ev v) * U.det = (U.det * U.det) * ∏ v, ev v := by ring
      _ = ∏ v, ev v := by rw [hdetU, one_mul]
  rw [hdet, Finset.abs_prod]

private lemma isRegularOfDegree_one_of_forall_abs_ev_eq {r : ℝ} (hr : 0 < r)
    (heq : ∀ v, |(G.isHermitian_adjMatrix ℝ).eigenvalues v| = r) :
    G.IsRegularOfDegree 1 := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let ev : V → ℝ := hA.eigenvalues
  obtain ⟨hUtU, hUUt, hspec⟩ := spectral_adjMatrix G
  have hsq : G.adjMatrix ℝ * G.adjMatrix ℝ = r ^ 2 • (1 : Matrix V V ℝ) := by
    have hdiag : diagonal (fun v => ev v ^ 2) = r ^ 2 • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hi : ev i ^ 2 = r ^ 2 := by rw [← sq_abs (ev i), heq i]
        simp [hi]
      · simp [hij]
    calc G.adjMatrix ℝ * G.adjMatrix ℝ
        = (U * diagonal ev * Uᵀ) * (U * diagonal ev * Uᵀ) := by rw [hspec]
      _ = U * diagonal ev * (Uᵀ * U) * diagonal ev * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal ev * diagonal ev) * Uᵀ := by
          rw [hUtU, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun v => ev v ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
      _ = U * (r ^ 2 • (1 : Matrix V V ℝ)) * Uᵀ := by rw [hdiag]
      _ = r ^ 2 • (U * Uᵀ) := by simp
      _ = r ^ 2 • (1 : Matrix V V ℝ) := by rw [hUUt]
  intro u
  have hdeg_pos : 0 < G.degree u := by
    have hdu : (G.degree u : ℝ) = r ^ 2 := by
      have := congrFun (congrFun hsq u) u
      simpa only [adjMatrix_mul_self_diag, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        mul_one] using this
    exact_mod_cast (hdu ▸ sq_pos_of_pos hr : (0 : ℝ) < (G.degree u : ℝ))
  by_contra hne
  have hgt : 1 < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp hgt
  rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
  have hzero : (G.adjMatrix ℝ * G.adjMatrix ℝ) v₁ v₂ = 0 := by
    have := congrFun (congrFun hsq v₁) v₂
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne12, mul_zero] using this
  have hge1 : (1 : ℝ) ≤ (G.adjMatrix ℝ * G.adjMatrix ℝ) v₁ v₂ := by
    rw [adjMatrix_mul_self_apply]
    have hmem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hterm : (if G.Adj v₁ u ∧ G.Adj u v₂ then (1 : ℝ) else 0) = 1 := by
      simp [hv₁.symm, hv₂]
    calc (1 : ℝ) = if G.Adj v₁ u ∧ G.Adj u v₂ then 1 else 0 := hterm.symm
      _ ≤ ∑ x : V, if G.Adj v₁ x ∧ G.Adj x v₂ then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun x : V => if G.Adj v₁ x ∧ G.Adj x v₂ then (1 : ℝ) else 0)
            (fun x _ => by by_cases hx : G.Adj v₁ x ∧ G.Adj x v₂ <;> simp [hx]) hmem
  linarith

private lemma forall_abs_ev_eq_one_of_isRegularOfDegree_one (hreg : G.IsRegularOfDegree 1) :
    ∀ v, |(G.isHermitian_adjMatrix ℝ).eigenvalues v| = 1 := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let ev : V → ℝ := hA.eigenvalues
  obtain ⟨hUtU, hUUt, hspec⟩ := spectral_adjMatrix G
  have hsq_one : G.adjMatrix ℝ * G.adjMatrix ℝ = 1 := by
    ext u w
    by_cases huw : u = w
    · subst huw
      rw [adjMatrix_mul_self_diag, hreg u, Nat.cast_one, Matrix.one_apply_eq]
    · rw [adjMatrix_mul_self_apply, Matrix.one_apply_ne huw]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hcond : G.Adj u x ∧ G.Adj x w
      · exfalso
        have hcard : (G.neighborFinset x).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
        have hu : u ∈ G.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset G x u).mpr hcond.1.symm
        have hw : w ∈ G.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset G x w).mpr hcond.2
        have hgt : 1 < (G.neighborFinset x).card :=
          Finset.one_lt_card.mpr ⟨u, hu, w, hw, huw⟩
        omega
      · simp [hcond]
  have hdiag_one : diagonal (fun v => ev v ^ 2) = (1 : Matrix V V ℝ) := by
    have hmul : U * diagonal (fun v => ev v ^ 2) * Uᵀ = 1 := by
      have hsq_spec : G.adjMatrix ℝ * G.adjMatrix ℝ = U * diagonal (fun v => ev v ^ 2) * Uᵀ :=
        calc G.adjMatrix ℝ * G.adjMatrix ℝ
            = (U * diagonal ev * Uᵀ) * (U * diagonal ev * Uᵀ) := by rw [hspec]
          _ = U * diagonal ev * (Uᵀ * U) * diagonal ev * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (diagonal ev * diagonal ev) * Uᵀ := by
              rw [hUtU, mul_one]; simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun v => ev v ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
      rw [← hsq_spec, hsq_one]
    have h := congrArg (fun M => Uᵀ * M * U) hmul
    have hUtU' : Uᵀ * U = 1 := hUtU
    simp only [Matrix.mul_assoc, mul_one] at h
    rw [← Matrix.mul_assoc Uᵀ U, hUtU', one_mul] at h
    rw [mul_one] at h
    exact h
  intro v
  have hv : ev v ^ 2 = 1 := by
    have := congrFun (congrFun hdiag_one v) v
    simpa only [diagonal_apply_eq, Matrix.one_apply_eq] using this
  have habs : |ev v| ^ 2 = 1 := by rw [sq_abs, hv]
  nlinarith [abs_nonneg (ev v)]

private lemma off_diag_eq_biUnion {α : Type*} [Fintype α] [DecidableEq α] :
    Finset.univ.filter (fun p : α × α => p.1 ≠ p.2) =
      Finset.univ.biUnion (fun a : α => (Finset.univ.erase a).map
        ⟨fun b => (a, b), fun _ _ h => congrArg Prod.snd h⟩) := by
  ext ⟨a, b⟩
  constructor
  · intro hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
    exact Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩
  · intro h
    obtain ⟨a', -, hmem⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b', hb', heq⟩ := Finset.mem_map.mp hmem
    have hne : b' ≠ a' := (Finset.mem_erase.mp hb').1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp [hne.symm]

private lemma off_diag_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α] :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset α))
      (fun a : α => (Finset.univ.erase a).map
        ⟨fun b => (a, b), fun _ _ h => congrArg Prod.snd h⟩) := by
  intro a _ b _ hab
  change Disjoint _ _
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ hxa hxb
  obtain ⟨_, -, h1⟩ := Finset.mem_map.mp hxa
  obtain ⟨_, -, h2⟩ := Finset.mem_map.mp hxb
  exact hab ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

private lemma prod_off_diag {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    ∏ p ∈ Finset.univ.filter (fun p : α × α => p.1 ≠ p.2), (f p.1 * f p.2) =
      (∏ a : α, f a) ^ (2 * (Fintype.card α - 1)) := by
  let off := Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ p ∈ off, f p.1 = (∏ a : α, f a) ^ (Fintype.card α - 1) := by
    have hsplit : ∏ p ∈ off, f p.1 = ∏ a : α, ∏ _b ∈ Finset.univ.erase a, f a := by
      change ∏ p ∈ Finset.univ.filter (fun p : α × α => p.1 ≠ p.2), f p.1 = _
      rw [off_diag_eq_biUnion, Finset.prod_biUnion off_diag_pairwiseDisjoint]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Finset.prod_map]
      rfl
    rw [hsplit]
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Finset.prod_pow]
  have h2 : ∏ p ∈ off, f p.2 = ∏ p ∈ off, f p.1 := by
    refine Finset.prod_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro p _
      rfl
  rw [h2, h1, ← pow_add, ← two_mul]

private lemma card_off_diag {α : Type*} [Fintype α] [DecidableEq α] :
    (Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)).card =
      Fintype.card α * (Fintype.card α - 1) := by
  rw [off_diag_eq_biUnion, Finset.card_biUnion off_diag_pairwiseDisjoint]
  simp

private lemma am_gm_pos_with_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹) ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ∧
      ((∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹) = (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ↔
        ∀ i ∈ s, ∀ j ∈ s, f i = f j) := by
  have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  set μ : ℝ := (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i
  have hsum_pos : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  have hμ_pos : 0 < μ := mul_pos (inv_pos.mpr hcard_pos) hsum_pos
  have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  have hterm (i : ι) (hi : i ∈ s) : Real.log (f i / μ) ≤ f i / μ - 1 := by
    have := Real.add_one_le_exp (Real.log (f i / μ))
    rw [Real.exp_log (div_pos (hf i hi) hμ_pos)] at this
    linarith
  have hsum_eq_zero : ∑ i ∈ s, (f i / μ - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∑ i ∈ s, f i = (s.card : ℝ) * μ := by
      simp only [μ, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
    rw [this, mul_div_cancel_right₀ _ hμ_pos.ne', sub_self]
  have hlog_sum : ∑ i ∈ s, Real.log (f i / μ) ≤ 0 := by
    calc ∑ i ∈ s, Real.log (f i / μ)
        ≤ ∑ i ∈ s, (f i / μ - 1) := Finset.sum_le_sum hterm
      _ = 0 := hsum_eq_zero
  have hlog_lhs : ∑ i ∈ s, Real.log (f i / μ) =
      Real.log (∏ i ∈ s, f i) - (s.card : ℝ) * Real.log μ := by
    calc ∑ i ∈ s, Real.log (f i / μ)
        = ∑ i ∈ s, (Real.log (f i) - Real.log μ) :=
          Finset.sum_congr rfl fun i hi => Real.log_div (hf i hi).ne' hμ_pos.ne'
      _ = ∑ i ∈ s, Real.log (f i) - ∑ _i ∈ s, Real.log μ := Finset.sum_sub_distrib _ _
      _ = Real.log (∏ i ∈ s, f i) - (s.card : ℝ) * Real.log μ := by
          rw [← Real.log_prod (fun i hi => (hf i hi).ne'), Finset.sum_const, nsmul_eq_mul]
  have hgm_pos : 0 < (∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹) := Real.rpow_pos_of_pos hprod_pos _
  have hlog_gm : Real.log ((∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹)) =
      (s.card : ℝ)⁻¹ * Real.log (∏ i ∈ s, f i) := Real.log_rpow hprod_pos _
  have hlog_le : Real.log ((∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹)) ≤ Real.log μ := by
    rw [hlog_gm]
    have : Real.log (∏ i ∈ s, f i) ≤ (s.card : ℝ) * Real.log μ := by linarith
    calc (s.card : ℝ)⁻¹ * Real.log (∏ i ∈ s, f i)
        ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * Real.log μ) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hcard_pos.le)
      _ = Real.log μ := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  constructor
  · exact (Real.log_le_log_iff hgm_pos hμ_pos).mp hlog_le
  · constructor
    · intro heq
      have hlog_eq : ∑ i ∈ s, Real.log (f i / μ) = 0 := by
        rw [hlog_lhs]
        have h1 : Real.log ((∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹)) = Real.log μ :=
          congrArg _ heq
        rw [hlog_gm] at h1
        have h2 : Real.log (∏ i ∈ s, f i) = (s.card : ℝ) * Real.log μ := by
          have := congrArg ((s.card : ℝ) * ·) h1
          rwa [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at this
        linarith
      have hsum_diff : ∑ i ∈ s, ((f i / μ - 1) - Real.log (f i / μ)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq_zero, hlog_eq, sub_zero]
      have hall_eq_μ : ∀ i ∈ s, f i = μ := by
        intro i hi
        have h0 : (f i / μ - 1) - Real.log (f i / μ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sub_nonneg.mpr (hterm j hj))).mp
            hsum_diff i hi
        have hlog0 : Real.log (f i / μ) = 0 := by
          by_contra hne
          have hlt : Real.log (f i / μ) + 1 < Real.exp (Real.log (f i / μ)) :=
            Real.add_one_lt_exp hne
          rw [Real.exp_log (div_pos (hf i hi) hμ_pos)] at hlt
          linarith
        have hdiv1 : f i / μ = 1 := by linarith
        exact (div_eq_one_iff_eq hμ_pos.ne').mp hdiv1
      intro i hi j hj
      rw [hall_eq_μ i hi, hall_eq_μ j hj]
    · intro hall
      obtain ⟨i₀, hi₀⟩ := hs
      have hfi (i : ι) (hi : i ∈ s) : f i = f i₀ := hall i hi i₀ hi₀
      have hprod_eq : ∏ i ∈ s, f i = f i₀ ^ s.card := by
        calc ∏ i ∈ s, f i = ∏ _i ∈ s, f i₀ := Finset.prod_congr rfl hfi
          _ = f i₀ ^ s.card := Finset.prod_const _
      have hsum_eq : ∑ i ∈ s, f i = (s.card : ℝ) * f i₀ := by
        calc ∑ i ∈ s, f i = ∑ _i ∈ s, f i₀ := Finset.sum_congr rfl hfi
          _ = (s.card : ℝ) * f i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hprod_eq, show μ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i from rfl, hsum_eq,
        ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul,
        ← Real.rpow_natCast (f i₀) s.card, ← Real.rpow_mul (hf i₀ hi₀).le,
        mul_inv_cancel₀ hcard_pos.ne', Real.rpow_one]

end SpectralHelpers

/-- **McClelland's bounds on graph energy.** Let `G` be a finite simple graph with `n` vertices,
`m` edges, adjacency matrix `A`, and energy `E(G) = ∑ v, |λ v|`. Then

$$\sqrt{2m + n(n - 1)\,|\det A|^{2/n}} \le E(G) \le \sqrt{2mn},$$

where `|\det A|^{2/n}` is a real power (read as `1` when `n = 0`). Equality holds in the upper
bound iff `m = 0` or `G` is 1-regular, and in the lower bound iff `n ≤ 2`, `m = 0`, or `G` is
1-regular. -/
public theorem mcclelland_energy_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
          |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (Fintype.card V : ℝ))) ≤ G.energy ∧
      G.energy ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) ∧
      (G.energy = Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) ↔
        G.edgeFinset.card = 0 ∨ G.IsRegularOfDegree 1) ∧
      (Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
            |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (Fintype.card V : ℝ))) = G.energy ↔
        Fintype.card V ≤ 2 ∨ G.edgeFinset.card = 0 ∨ G.IsRegularOfDegree 1) := by
  let ev : V → ℝ := (G.isHermitian_adjMatrix ℝ).eigenvalues
  let n : ℕ := Fintype.card V
  let m : ℕ := G.edgeFinset.card
  let E : ℝ := G.energy
  let L : ℝ := 2 * (m : ℝ) + (n : ℝ) * ((n : ℝ) - 1) *
    |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (n : ℝ))
  let U : ℝ := 2 * (m : ℝ) * (n : ℝ)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hsum_ev : ∑ v, ev v = 0 := sum_adjEigenvalues_eq_zero G
  have hsum_sq : ∑ v, ev v ^ 2 = 2 * (m : ℝ) := sum_adjEigenvalues_sq_eq_twice_card_edges G
  have hsum_abs_sq : ∑ v, |ev v| ^ 2 = 2 * (m : ℝ) := by
    simpa only [sq_abs] using hsum_sq
  have hdet_eq : |(G.adjMatrix ℝ).det| = ∏ v, |ev v| :=
    (prod_abs_adjEigenvalues_eq_abs_det G).symm
  have hL_nn : 0 ≤ L := by
    refine add_nonneg (by positivity) ?_
    refine mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    by_cases hn : n = 0
    · simp [hn]
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
  have hU_nn : 0 ≤ U := by positivity
  -- Variance identity for the upper bound (Cauchy-Schwarz).
  have hvar : 2 * (U - E ^ 2) = ∑ u : V, ∑ v : V, (|ev u| - |ev v|) ^ 2 := by
    have hE_def : E = ∑ v : V, |ev v| := rfl
    have hexp : ∑ u : V, ∑ v : V, (|ev u| - |ev v|) ^ 2 =
        2 * (n : ℝ) * (∑ v : V, |ev v| ^ 2) - 2 * (∑ v : V, |ev v|) ^ 2 := by
      have hsub (u v : V) : (|ev u| - |ev v|) ^ 2 =
          |ev u| ^ 2 - 2 * |ev u| * |ev v| + |ev v| ^ 2 := by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp only [n]
      ring
    rw [hexp, hsum_abs_sq, ← hE_def]
    simp only [U]
    ring
  have hE_sq_le_U : E ^ 2 ≤ U := by
    have hnn : 0 ≤ ∑ u : V, ∑ v : V, (|ev u| - |ev v|) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    linarith
  have hupper : E ≤ Real.sqrt U := Real.le_sqrt_of_sq_le hE_sq_le_U
  have hupper_eq : E = Real.sqrt U ↔ m = 0 ∨ G.IsRegularOfDegree 1 := by
    constructor
    · intro heq
      have hsq_eq : E ^ 2 = U := by rw [heq, Real.sq_sqrt hU_nn]
      have hzero : ∑ u : V, ∑ v : V, (|ev u| - |ev v|) ^ 2 = 0 := by linarith
      have hall_eq : ∀ u v : V, |ev u| = |ev v| := by
        intro u v
        have h1 : ∑ v' : V, (|ev u| - |ev v'|) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
            Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hzero u (Finset.mem_univ u)
        have h2 : (|ev u| - |ev v|) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp h1 v (Finset.mem_univ v)
        linarith [sq_eq_zero_iff.mp h2]
      by_cases hemp : IsEmpty V
      · left
        have hm0 : 2 * (m : ℝ) = 0 := by
          rw [← hsum_abs_sq]
          exact Finset.sum_eq_zero fun v _ => (hemp.false v).elim
        exact_mod_cast (by linarith : (m : ℝ) = 0)
      · have : Nonempty V := not_isEmpty_iff.mp hemp
        obtain ⟨v₀⟩ := this
        by_cases hz : |ev v₀| = 0
        · left
          have hm0 : 2 * (m : ℝ) = 0 := by
            rw [← hsum_abs_sq]
            refine Finset.sum_eq_zero fun v _ => ?_
            rw [hall_eq v v₀, hz, zero_pow two_ne_zero]
          exact_mod_cast (by linarith : (m : ℝ) = 0)
        · right
          have hr : 0 < |ev v₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
          exact isRegularOfDegree_one_of_forall_abs_ev_eq G hr fun v => hall_eq v v₀
    · rintro (hm0 | hreg)
      · have hm_real : (m : ℝ) = 0 := by exact_mod_cast hm0
        have hU0 : U = 0 := by simp [U, hm_real]
        have hsq0 : E ^ 2 = 0 := by
          have : ∑ v : V, |ev v| ^ 2 = 0 := by rw [hsum_abs_sq, hm_real, mul_zero]
          have hall0 : ∀ v : V, |ev v| = 0 := fun v =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
              (fun w _ => sq_nonneg _)).mp this v (Finset.mem_univ v))
          have hE0 : E = 0 := Finset.sum_eq_zero fun v _ => hall0 v
          simp [hE0]
        rw [hU0, Real.sqrt_zero]
        nlinarith
      · have hall1 : ∀ v : V, |ev v| = 1 :=
          forall_abs_ev_eq_one_of_isRegularOfDegree_one G hreg
        have hE_eq_n : E = (n : ℝ) := by
          change ∑ v : V, |ev v| = (n : ℝ)
          simp [hall1, n]
        have h2m_eq_n : 2 * (m : ℝ) = (n : ℝ) := by
          rw [← hsum_abs_sq]
          simp [hall1, n]
        have hU_eq : U = (n : ℝ) ^ 2 := by
          simp only [U, h2m_eq_n, sq]
        rw [hE_eq_n, hU_eq, Real.sqrt_sq (by positivity)]
  -- Expansion of E^2 into diagonal and off-diagonal terms.
  let off : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)
  have hE_sq_split : E ^ 2 = 2 * (m : ℝ) + ∑ p ∈ off, |ev p.1| * |ev p.2| := by
    have h1 : E ^ 2 = ∑ u : V, ∑ v : V, |ev u| * |ev v| := by
      change (∑ v : V, |ev v|) ^ 2 = _
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [h1, ← Fintype.sum_prod_type']
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (V × V)))
      (p := fun p => p.1 ≠ p.2) (f := fun p => |ev p.1| * |ev p.2|)
    have hdiag :
        ∑ p ∈ Finset.univ.filter (fun p : V × V => ¬p.1 ≠ p.2), |ev p.1| * |ev p.2| =
        2 * (m : ℝ) := by
      rw [← hsum_abs_sq]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp₁ hp₂
        exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂))
      · intro v _
        exact ⟨(v, v), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        rw [hp, sq]
    linarith [hpart, hdiag]
  -- Lower bound and its equality case.
  have hlower_and_eq :
      L ≤ E ^ 2 ∧ (L = E ^ 2 ↔ n ≤ 2 ∨ m = 0 ∨ G.IsRegularOfDegree 1) := by
    by_cases hn2 : n ≤ 2
    · have hEq : L = E ^ 2 := by
        rw [hE_sq_split]
        simp only [L]
        congr 1
        interval_cases hn_val : n
        · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn_val
          have hoff_empty : off = ∅ := Finset.eq_empty_of_forall_notMem fun p _ => hemp.false p.1
          simp [hoff_empty]
        · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          have hoff_empty : off = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
            simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp (Subsingleton.elim p.1 p.2)
          simp [hoff_empty]
        · have hprod_off : ∏ p ∈ off, |ev p.1| * |ev p.2| = |(G.adjMatrix ℝ).det| ^ 2 := by
            have h := prod_off_diag (fun v : V => |ev v|)
            change ∏ p ∈ off, |ev p.1| * |ev p.2| = (∏ v : V, |ev v|) ^ (2 * (n - 1)) at h
            rw [h, hn_val, ← hdet_eq]
          have hcard_off : off.card = 2 := by
            have h : off.card = n * (n - 1) := card_off_diag
            rw [h, hn_val]
          have hpair : ∃ a b : V, a ≠ b ∧ off = {(a, b), (b, a)} := by
            have hne : off.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨⟨a, b⟩, hab⟩ := hne
            simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hab
            refine ⟨a, b, hab, ?_⟩
            symm
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro p hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> simp [off, hab, hab.symm]
            · rw [hcard_off, Finset.card_pair]
              intro heq
              exact hab (congrArg Prod.fst heq)
          obtain ⟨a, b, hab, hoff_eq⟩ := hpair
          have hsum_pair : ∑ p ∈ off, |ev p.1| * |ev p.2| = 2 * (|ev a| * |ev b|) := by
            rw [hoff_eq, Finset.sum_pair]
            · ring
            · intro heq; exact hab (congrArg Prod.fst heq)
          have hprod_pair : |(G.adjMatrix ℝ).det| = |ev a| * |ev b| := by
            have h2 : ∏ p ∈ off, |ev p.1| * |ev p.2| = (|ev a| * |ev b|) ^ 2 := by
              rw [hoff_eq, Finset.prod_pair]
              · ring
              · intro heq; exact hab (congrArg Prod.fst heq)
            rw [h2] at hprod_off
            nlinarith [abs_nonneg (G.adjMatrix ℝ).det,
              mul_nonneg (abs_nonneg (ev a)) (abs_nonneg (ev b))]
          rw [hsum_pair, hprod_pair]
          norm_num
      exact ⟨hEq.le, ⟨fun _ => Or.inl hn2, fun _ => hEq⟩⟩
    · have hn3 : 3 ≤ n := by omega
      have hcard_off : off.card = n * (n - 1) := card_off_diag
      have hoff_ne : off.Nonempty :=
        Finset.card_pos.mp (by rw [hcard_off]; exact Nat.mul_pos (by omega) (by omega))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        linarith
      have hcard_real : (off.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [hcard_off, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      by_cases hdet0 : (G.adjMatrix ℝ).det = 0
      · have hrpow0 : |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (n : ℝ)) = 0 := by
          rw [hdet0, abs_zero, Real.zero_rpow (by positivity)]
        have hL_eq : L = 2 * (m : ℝ) := by simp [L, hrpow0]
        have hsum_nn : 0 ≤ ∑ p ∈ off, |ev p.1| * |ev p.2| :=
          Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        refine ⟨by linarith [hE_sq_split, hL_eq], ?_⟩
        constructor
        · intro hEq
          have hsum0 : ∑ p ∈ off, |ev p.1| * |ev p.2| = 0 := by linarith [hE_sq_split, hL_eq]
          have hprod0 : ∀ u v : V, u ≠ v → ev u = 0 ∨ ev v = 0 := by
            intro u v huv
            have hp : (u, v) ∈ off := by simp [off, huv]
            have h0 : |ev u| * |ev v| = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
                mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp hsum0 (u, v) hp
            rcases mul_eq_zero.mp h0 with h | h
            · exact Or.inl (abs_eq_zero.mp h)
            · exact Or.inr (abs_eq_zero.mp h)
          have hall0 : ∀ v : V, ev v = 0 := by
            intro v
            by_cases hv : ev v = 0
            · exact hv
            · have hothers : ∀ u : V, u ≠ v → ev u = 0 := fun u huv =>
                (hprod0 u v huv).resolve_right hv
              have : ∑ u : V, ev u = ev v := by
                rw [Finset.sum_eq_single v (fun u _ huv => hothers u huv) (by simp)]
              linarith [hsum_ev]
          have hm0 : 2 * (m : ℝ) = 0 := by
            rw [← hsum_sq]
            exact Finset.sum_eq_zero fun v _ => by rw [hall0 v, zero_pow two_ne_zero]
          exact Or.inr (Or.inl (by exact_mod_cast (by linarith : (m : ℝ) = 0)))
        · rintro (h | hm0 | hreg)
          · omega
          · have hm_real : (m : ℝ) = 0 := by exact_mod_cast hm0
            have hsq0 : ∑ v : V, |ev v| ^ 2 = 0 := by rw [hsum_abs_sq, hm_real, mul_zero]
            have hall0 : ∀ v : V, |ev v| = 0 := fun v =>
              sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
                (fun w _ => sq_nonneg _)).mp hsq0 v (Finset.mem_univ v))
            have hE0 : E = 0 := Finset.sum_eq_zero fun v _ => hall0 v
            simp [hL_eq, hm_real, hE0]
          · have hall1 : ∀ v : V, |ev v| = 1 :=
              forall_abs_ev_eq_one_of_isRegularOfDegree_one G hreg
            have hdet1 : |(G.adjMatrix ℝ).det| = 1 := by rw [hdet_eq]; simp [hall1]
            rw [hdet0, abs_zero] at hdet1
            norm_num at hdet1
      · have hall_pos : ∀ v : V, 0 < |ev v| := by
          intro v
          by_contra h
          push Not at h
          have hv0 : ev v = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
          have : |(G.adjMatrix ℝ).det| = 0 := by
            rw [hdet_eq]
            exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hv0, abs_zero])
          exact hdet0 (abs_eq_zero.mp this)
        have hfp : ∀ p ∈ off, 0 < |ev p.1| * |ev p.2| := fun p _ =>
          mul_pos (hall_pos p.1) (hall_pos p.2)
        obtain ⟨hamgm, hamgm_eq⟩ :=
          am_gm_pos_with_eq off hoff_ne (fun p => |ev p.1| * |ev p.2|) hfp
        have hprod_off : ∏ p ∈ off, |ev p.1| * |ev p.2| =
            |(G.adjMatrix ℝ).det| ^ (2 * (n - 1)) := by
          rw [prod_off_diag (fun v => |ev v|), ← hdet_eq]
        have hgm_eq : (∏ p ∈ off, |ev p.1| * |ev p.2|) ^ ((off.card : ℝ)⁻¹) =
            |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (n : ℝ)) := by
          rw [hprod_off, ← Real.rpow_natCast |(G.adjMatrix ℝ).det| (2 * (n - 1)),
            ← Real.rpow_mul (abs_nonneg _), hcard_real]
          congr 1
          have hcast : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hcast]
          field_simp [hn_pos.ne', hn1_pos.ne']
        have hscale :
            (n : ℝ) * ((n : ℝ) - 1) * |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (n : ℝ)) ≤
            ∑ p ∈ off, |ev p.1| * |ev p.2| := by
          rw [hgm_eq] at hamgm
          have := mul_le_mul_of_nonneg_left hamgm (mul_nonneg hn_pos.le hn1_pos.le)
          have hcard_ne : (off.card : ℝ) ≠ 0 := by positivity
          rwa [← hcard_real, ← mul_assoc, mul_inv_cancel₀ hcard_ne,
            one_mul, hcard_real] at this
        refine ⟨by linarith [hE_sq_split], ?_⟩
        constructor
        · intro hEq
          have hmul_eq : (off.card : ℝ)⁻¹ * ∑ p ∈ off, |ev p.1| * |ev p.2| =
              (∏ p ∈ off, |ev p.1| * |ev p.2|) ^ ((off.card : ℝ)⁻¹) := by
            rw [hgm_eq, hcard_real]
            have hsum_eq : ∑ p ∈ off, |ev p.1| * |ev p.2| =
                (n : ℝ) * ((n : ℝ) - 1) *
                  |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (n : ℝ)) := by
              linarith [hE_sq_split]
            rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (mul_pos hn_pos hn1_pos).ne', one_mul]
          have hall_pair := hamgm_eq.mp hmul_eq.symm
          have hall_ev_eq : ∀ u v : V, |ev u| = |ev v| := by
            intro u v
            by_cases huv : u = v
            · rw [huv]
            · have hcard3 : 2 < (Finset.univ : Finset V).card := by
                rw [Finset.card_univ]; omega
              have hne_rem : ((Finset.univ.erase u).erase v).Nonempty := by
                refine Finset.card_pos.mp ?_
                have hmem_v : v ∈ (Finset.univ : Finset V).erase u :=
                  Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
                rw [Finset.card_erase_of_mem hmem_v,
                  Finset.card_erase_of_mem (Finset.mem_univ u)]
                omega
              obtain ⟨w, hw⟩ := hne_rem
              have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
              have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
              have hpair := hall_pair (u, w) (by simp [off, Ne.symm hwu])
                (v, w) (by simp [off, Ne.symm hwv])
              exact mul_right_cancel₀ (hall_pos w).ne' hpair
          have hne_v : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨v₀⟩ := hne_v
          exact Or.inr (Or.inr (isRegularOfDegree_one_of_forall_abs_ev_eq G
            (hall_pos v₀) fun v => hall_ev_eq v v₀))
        · rintro (h | hm0 | hreg)
          · omega
          · have hm_real : (m : ℝ) = 0 := by exact_mod_cast hm0
            have hsq0 : ∑ v : V, |ev v| ^ 2 = 0 := by rw [hsum_abs_sq, hm_real, mul_zero]
            have hne_v : Nonempty V := Fintype.card_pos_iff.mp (by omega)
            obtain ⟨v₀⟩ := hne_v
            have hv0 : |ev v₀| = 0 :=
              sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
                (fun w _ => sq_nonneg _)).mp hsq0 v₀ (Finset.mem_univ v₀))
            linarith [hall_pos v₀]
          · have hall1 : ∀ v : V, |ev v| = 1 :=
              forall_abs_ev_eq_one_of_isRegularOfDegree_one G hreg
            have hE_eq_n : E = (n : ℝ) := by
              change ∑ v : V, |ev v| = (n : ℝ)
              simp [hall1, n]
            have h2m_eq_n : 2 * (m : ℝ) = (n : ℝ) := by
              rw [← hsum_abs_sq]
              simp [hall1, n]
            have hdet1 : |(G.adjMatrix ℝ).det| = 1 := by
              rw [hdet_eq]; simp [hall1]
            simp only [L, hdet1, Real.one_rpow, mul_one, h2m_eq_n, hE_eq_n]
            ring
  refine ⟨Real.sqrt_le_iff.mpr ⟨hE_nn, hlower_and_eq.1⟩, hupper, hupper_eq, ?_⟩
  constructor
  · intro heq
    have hL_eq_sqrt : Real.sqrt L = E := heq
    have hsq_eq : L = E ^ 2 := by rw [← hL_eq_sqrt, Real.sq_sqrt hL_nn]
    exact hlower_and_eq.2.mp hsq_eq
  · intro hcond
    have hsq_eq : L = E ^ 2 := hlower_and_eq.2.mpr hcond
    change Real.sqrt L = E
    rw [hsq_eq, Real.sqrt_sq hE_nn]

end SimpleGraph
