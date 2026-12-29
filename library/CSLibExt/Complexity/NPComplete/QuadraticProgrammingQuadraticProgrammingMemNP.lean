/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticProgrammingDefs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import MathlibExt.Computability.TuringMachine.Composition

/-!
# QUADRATIC PROGRAMMING belongs to NP

`MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming.quadraticProgramming_mem_NP` states that
`MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming.quadraticProgrammingDec` belongs to
`Cslib.Complexity.NP`. The certificate is a list of codes of rational numbers, the coordinates of a
point. The verifier checks the constraints and the bound on the objective by exact arithmetic on
the codes.

A feasible instance has a point with coordinates of polynomial bit length. The data are scaled to
integers by a common denominator, and the box `|yⱼ| ≤ L` is added to the constraints, for an
integer `L` that is at least an explicit threshold `T` and for which the box contains a given
feasible point. Among the maximizers of the objective over this compact polyhedron, take one with
the most tight constraints. It solves a linear system, given by the tight constraints and by the
gradient of the objective being a combination of a linearly independent family of tight rows with
the same span. The system is nonsingular: along a direction in its kernel the objective is
constant, so moving along the direction reaches another maximizer with more tight constraints. By
Cramer's rule the maximizer is `(p + L q) / Δ` with integers `p`, `q` and `Δ` whose length is
bounded independently of `L`. After multiplication by a power of `Δ`, the constraints and the bound
on the objective are inequalities of degree at most two in `L` with integer coefficients. The
threshold `T` exceeds the sum of the absolute values of the two lower coefficients of each, so they
hold at `T` because they hold at `L`, and `(p + T q) / Δ` is a short certificate.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming.quadraticProgramming_mem_NP`:
  QUADRATIC PROGRAMMING belongs to NP.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP2] QUADRATIC PROGRAMMING
(not read; unverified);
S. A. Vavasis, "Quadratic programming is in NP", Information Processing Letters 36 (1990),
73-77 (membership in NP) (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming

/-! ### A maximizer with a nonsingular optimality system -/

open Matrix Filter Topology

/-- The objective `∑ⱼ (cⱼ yⱼ² + dⱼ yⱼ)` over a commutative ring. -/
private def obj {R : Type} [CommRing R] {m : ℕ} (c d y : Fin m → R) : R :=
  ∑ j, (c j * y j ^ 2 + d j * y j)

private theorem obj_add_smul {R : Type} [CommRing R] {m : ℕ} (c d y w : Fin m → R) (t : R) :
    obj c d (y + t • w) = obj c d y + t * ((fun j => 2 * c j * y j + d j) ⬝ᵥ w) +
      t ^ 2 * ∑ j, c j * w j ^ 2 := by
  simp only [obj, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The matrix of the system stating that the gradient of `obj c d` is a combination of the rows
`a k` with `k ∈ J`, that these rows are tight, and that the multipliers off `J` vanish. -/
private def kkt {R K : Type} [CommRing R] [DecidableEq K] {m : ℕ} (c : Fin m → R)
    (a : K → Fin m → R) (J : Finset K) : Matrix (Fin m ⊕ K) (Fin m ⊕ K) R :=
  .fromBlocks (.diagonal fun j => 2 * c j) (.of fun j k => if k ∈ J then a k j else 0)
    (.of fun k j => if k ∈ J then a k j else 0) (.diagonal fun k => if k ∈ J then 0 else 1)

private theorem kkt_mulVec {R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {m : ℕ}
    (c : Fin m → R) (a : K → Fin m → R) (J : Finset K) (y : Fin m → R) (u : K → R) :
    kkt c a J *ᵥ Sum.elim y u = Sum.elim (fun j => 2 * c j * y j + ∑ k ∈ J, u k * a k j)
      (fun k => if k ∈ J then a k ⬝ᵥ y else u k) := by
  rw [kkt, fromBlocks_mulVec]
  congr 1
  · funext j
    simp only [Pi.add_apply, mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp [mulVec, dotProduct, mul_comm]
  · funext k
    simp only [Pi.add_apply, mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases hk : k ∈ J <;> simp [mulVec, dotProduct, hk]

/-- If the polyhedron `a k ⬝ᵥ y ≤ β k` is nonempty and compact and no nonzero direction stays
in it, then some
maximizer of the objective solves a nonsingular optimality system. It is a maximizer with the most
tight constraints. -/
private theorem exists_kkt {K : Type} [Fintype K] [DecidableEq K] {m : ℕ} (a : K → Fin m → ℝ)
    (β : K → ℝ) (c d : Fin m → ℝ) (hcomp : IsCompact {y | ∀ k, a k ⬝ᵥ y ≤ β k})
    (hdir : ∀ w, w ≠ 0 → ∃ k, 0 < a k ⬝ᵥ w) {y₀ : Fin m → ℝ} (h₀ : ∀ k, a k ⬝ᵥ y₀ ≤ β k) :
    ∃ y, (∀ k, a k ⬝ᵥ y ≤ β k) ∧ obj c d y₀ ≤ obj c d y ∧ ∃ (J : Finset K) (u : K → ℝ),
      (kkt c a J).det ≠ 0 ∧
        kkt c a J *ᵥ Sum.elim y u = Sum.elim (-d) (fun k => if k ∈ J then β k else 0) := by
  classical
  let S (y : Fin m → ℝ) : Prop :=
    (∀ k, a k ⬝ᵥ y ≤ β k) ∧ ∀ z, (∀ k, a k ⬝ᵥ z ≤ β k) → obj c d z ≤ obj c d y
  let act (y : Fin m → ℝ) : Finset K := Finset.univ.filter fun k => a k ⬝ᵥ y = β k
  have hS : ∃ y, S y := by
    obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn ⟨y₀, h₀⟩ (f := obj c d)
      (by unfold obj; fun_prop)
    exact ⟨y, hy, fun z hz => hmax hz⟩
  obtain ⟨y, ⟨hy, hmax⟩, hact⟩ := exists_minimalFor_of_wellFoundedLT S
    (fun y => Fintype.card K - (act y).card) hS
  set g : Fin m → ℝ := fun j => 2 * c j * y j + d j with hg
  -- No direction orthogonal to the tight rows increases the objective.
  have hgrad : ∀ w, (∀ k ∈ act y, a k ⬝ᵥ w = 0) → g ⬝ᵥ w ≤ 0 := by
    intro w hw
    by_contra! hpos
    have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g ⬝ᵥ w + t * ∑ j, c j * w j ^ 2 := by
      have h : Tendsto (fun t : ℝ => g ⬝ᵥ w + t * ∑ j, c j * w j ^ 2) (𝓝 0)
          (𝓝 (g ⬝ᵥ w + 0 * ∑ j, c j * w j ^ 2)) := Continuous.tendsto (by fun_prop) 0
      exact (h.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using hpos))
    have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k, a k ⬝ᵥ (y + t • w) ≤ β k := by
      refine eventually_all.2 fun k => ?_
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hk : a k ⬝ᵥ y = β k
      · refine Eventually.of_forall fun t => ?_
        rw [hw k (by simpa [act] using hk), mul_zero, add_zero]
        exact hy k
      · have h : Tendsto (fun t : ℝ => a k ⬝ᵥ y + t * (a k ⬝ᵥ w)) (𝓝 0)
            (𝓝 (a k ⬝ᵥ y + 0 * (a k ⬝ᵥ w))) := Continuous.tendsto (by fun_prop) 0
        exact ((h.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by simpa using lt_of_le_of_ne (hy k) hk))).mono fun _ => le_of_lt
    obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
    have hle := hmax _ ht₂
    rw [obj_add_smul] at hle
    have := mul_pos (show (0 : ℝ) < t from ht) ht₁
    nlinarith
  -- Along a direction on which the objective is constant, a maximizer gains a tight constraint.
  have hker : ∀ w, (∀ k ∈ act y, a k ⬝ᵥ w = 0) → ∑ j, c j * w j ^ 2 = 0 → w = 0 := by
    intro w hw hq
    by_contra hne
    have hgw : g ⬝ᵥ w = 0 := by
      refine le_antisymm (hgrad w hw) ?_
      have := hgrad (-w) fun k hk => by rw [dotProduct_neg, hw k hk, neg_zero]
      rw [dotProduct_neg] at this
      linarith
    obtain ⟨k₀, hk₀⟩ := hdir w hne
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun k => 0 < a k ⬝ᵥ w) (fun k => (β k - a k ⬝ᵥ y) / (a k ⬝ᵥ w))
      ⟨k₀, by simpa using hk₀⟩
    replace hk : 0 < a k ⬝ᵥ w := by simpa using hk
    set t := (β k - a k ⬝ᵥ y) / (a k ⬝ᵥ w) with ht
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.2 (hy k)) hk.le
    have hobj : obj c d (y + t • w) = obj c d y := by rw [obj_add_smul, hgw, hq]; ring
    have hP : ∀ l, a l ⬝ᵥ (y + t • w) ≤ β l := by
      intro l
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rcases lt_or_ge 0 (a l ⬝ᵥ w) with hl | hl
      · have := (le_div_iff₀ hl).1 (hmin l (by simpa using hl))
        linarith
      · have := mul_nonpos_of_nonneg_of_nonpos ht₀ hl
        linarith [hy l]
    have hlt : (act y).card < (act (y + t • w)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩)
      · intro l hl
        have hl' : a l ⬝ᵥ y = β l := by simpa [act] using hl
        simp [act, dotProduct_add, dotProduct_smul, hw l hl, hl']
      · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_add,
          dotProduct_smul, smul_eq_mul, ht]
        field_simp
        ring
      · exact fun h => hk.ne' (hw k h)
    have := hact ⟨hP, fun z hz => hobj ▸ hmax z hz⟩ (Nat.sub_le_sub_left hlt.le _)
    have := Finset.card_le_univ (act (y + t • w))
    simp only at *
    omega
  -- The gradient lies in the span of the tight rows.
  have hspan : g ∈ Submodule.span ℝ (a '' (act y : Set K)) := by
    by_contra hns
    obtain ⟨φ, hφ, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hns inferInstance
    let w : Fin m → ℝ := fun j => φ fun l => if j = l then 1 else 0
    have hφw (v : Fin m → ℝ) : φ v = v ⬝ᵥ w := by
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp [dotProduct, w]
    have hw : ∀ k ∈ act y, a k ⬝ᵥ (φ g • w) = 0 := by
      intro k hk
      have : φ (a k) ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨k, hk, rfl⟩)
      rw [dotProduct_smul, ← hφw, (Submodule.mem_bot ℝ).1 this, smul_zero]
    have := hgrad _ hw
    rw [dotProduct_smul, ← hφw, smul_eq_mul] at this
    exact absurd (mul_self_pos.2 hφ) (not_lt.2 this)
  -- Select a linearly independent family of tight rows with the same span.
  obtain ⟨b, hb, -, hbspan, hind⟩ := exists_linearIndepOn_extension (v := a)
    (linearIndepOn_empty ℝ a) (Set.empty_subset (act y : Set K))
  obtain ⟨J, rfl⟩ : ∃ J : Finset K, (J : Set K) = b := ⟨b.toFinset, by simp⟩
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_image_finset_iff_exists_fun' ℝ |>.1
    (Submodule.span_le.2 hbspan hspan)
  refine ⟨y, hy, hmax _ h₀, J, fun k => if k ∈ J then -μ k else 0, fun hdet => ?_, ?_⟩
  · obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨w, u, rfl⟩ : ∃ w u, v = Sum.elim w u := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
    rw [kkt_mulVec] at hMv
    have h₁ (j : Fin m) : 2 * c j * w j + ∑ k ∈ J, u k * a k j = 0 := congrFun hMv (.inl j)
    have h₂ (k : K) : (if k ∈ J then a k ⬝ᵥ w else u k) = 0 := congrFun hMv (.inr k)
    have hJ : ∀ k ∈ J, a k ⬝ᵥ w = 0 := fun k hk => by simpa [hk] using h₂ k
    have hI : ∀ k ∈ act y, a k ⬝ᵥ w = 0 := by
      intro k hk
      obtain ⟨ν, hν⟩ := Submodule.mem_span_image_finset_iff_exists_fun' ℝ |>.1
        (hbspan ⟨k, hk, rfl⟩)
      rw [← hν, sum_dotProduct]
      exact Finset.sum_eq_zero fun l hl => by rw [smul_dotProduct, hJ l hl, smul_zero]
    have hq : ∑ j, c j * w j ^ 2 = 0 := by
      have h : ∑ j, (2 * c j * w j + ∑ k ∈ J, u k * a k j) * w j = 0 := by simp [h₁]
      have hs : ∑ j, (∑ k ∈ J, u k * a k j) * w j = 0 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk => ?_
        have := hJ k hk
        simp only [dotProduct] at this
        simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]
      simp only [add_mul, Finset.sum_add_distrib, hs, add_zero] at h
      have h' : 2 * ∑ j, c j * w j ^ 2 = 0 := by
        rw [Finset.mul_sum, ← h]
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hw₀ := hker w hI hq
    have hu : ∀ k ∈ J, u k = 0 := linearIndepOn_finset_iff.1 hind u (by
      funext j
      simpa [hw₀] using h₁ j)
    refine hv (funext fun x => ?_)
    rcases x with j | k
    · exact congrFun hw₀ j
    · by_cases hk : k ∈ J
      · exact hu k hk
      · simpa [hk] using h₂ k
  · rw [kkt_mulVec]
    congr 1
    · funext j
      have h := congrFun hμ j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg] at h
      have hs : ∑ k ∈ J, (if k ∈ J then -μ k else 0) * a k j = -∑ k ∈ J, μ k * a k j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk, neg_mul]
      rw [hs, h, Pi.neg_apply]
      ring
    · funext k
      by_cases hk : k ∈ J
      · simpa [hk, act] using hb hk
      · simp [hk]

/-! ### Short solutions of the optimality system -/

private theorem abs_sum_le {ι : Type} [Fintype ι] {f : ι → ℤ} {X : ℤ} (h : ∀ j, |f j| ≤ X) :
    |∑ j, f j| ≤ Fintype.card ι * X := by
  refine (Finset.abs_sum_le_sum_abs f _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ X fun j _ => h j

private theorem abs_det_le {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℤ} {N h : ℕ}
    (hN : Fintype.card ι ≤ N) (hT : ∀ i j, |T i j| ≤ 2 ^ h) :
    |T.det| ≤ 2 ^ (N * N + h * N) := by
  have hd := Matrix.det_le (abv := AbsoluteValue.abs) hT
  have hf : ((Fintype.card ι).factorial : ℤ) ≤ 2 ^ (N * N) := by
    have h₁ := (Nat.factorial_le_pow (Fintype.card ι)).trans
      (Nat.pow_le_pow_left (hN.trans Nat.lt_two_pow_self.le) _)
    have h₂ := h₁.trans (Nat.pow_le_pow_right (by positivity) hN)
    rw [← pow_mul] at h₂
    exact_mod_cast h₂
  have hp : ((2 : ℤ) ^ h) ^ Fintype.card ι ≤ 2 ^ (h * N) := by
    rw [pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hN
  rw [nsmul_eq_mul] at hd
  rw [pow_add]
  exact hd.trans (mul_le_mul hf hp (by positivity) (by positivity))

/-- The number of bits allowed for a Cramer solution of an optimality system of order at most
`N` whose data have at most `n` bits. -/
private def cramerBits (n N : ℕ) : ℕ := 2 * (N * N + (n + 1) * N) + N + n

/-- Cramer's rule: a nonsingular optimality system with right-hand side `β₀ + L β₁` has its
solution of the form `(p + L q) / Δ`, where `p`, `q` and `Δ` are short integers. -/
private theorem exists_param {K : Type} [Fintype K] [DecidableEq K] {m n N : ℕ}
    {c d : Fin m → ℤ} {a : K → Fin m → ℤ} {β₀ β₁ : K → ℤ} (hN : m + Fintype.card K ≤ N)
    (hc : ∀ j, |c j| ≤ 2 ^ n) (hd : ∀ j, |d j| ≤ 2 ^ n) (ha : ∀ k j, |a k j| ≤ 2 ^ n)
    (h₀ : ∀ k, |β₀ k| ≤ 2 ^ n) (h₁ : ∀ k, |β₁ k| ≤ 2 ^ n)
    {L : ℤ} {J : Finset K} {y : Fin m → ℝ} {u : K → ℝ}
    (hdet : (kkt (fun j => (c j : ℝ)) (fun k j => (a k j : ℝ)) J).det ≠ 0)
    (hsol : kkt (fun j => (c j : ℝ)) (fun k j => (a k j : ℝ)) J *ᵥ Sum.elim y u =
      Sum.elim (-fun j => (d j : ℝ)) (fun k => if k ∈ J then (β₀ k + L * β₁ k : ℝ) else 0)) :
    ∃ (p q : Fin m → ℤ) (Δ : ℤ), 0 < Δ ∧ Δ ≤ 2 ^ cramerBits n N ∧
      (∀ j, |p j| ≤ 2 ^ cramerBits n N) ∧ (∀ j, |q j| ≤ 2 ^ cramerBits n N) ∧
      ∀ j, (Δ : ℝ) * y j = p j + L * q j := by
  set M : Matrix (Fin m ⊕ K) (Fin m ⊕ K) ℤ := kkt c a J with hM
  let f := Int.castRingHom ℝ
  have hmap : kkt (fun j => (c j : ℝ)) (fun k j => (a k j : ℝ)) J = f.mapMatrix M := by
    ext (i | i) (j | j) <;>
      simp only [hM, kkt, f, RingHom.mapMatrix_apply, Matrix.map_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply, of_apply,
        eq_intCast] <;>
      split_ifs <;> simp
  let r₀ : Fin m ⊕ K → ℤ := Sum.elim (-d) fun k => if k ∈ J then β₀ k else 0
  let r₁ : Fin m ⊕ K → ℤ := Sum.elim 0 fun k => if k ∈ J then β₁ k else 0
  have hr : Sum.elim (-fun j => (d j : ℝ))
      (fun k => if k ∈ J then (β₀ k + L * β₁ k : ℝ) else 0) = f ∘ (r₀ + L • r₁) := by
    ext (j | k)
    · simp [r₀, r₁, f]
    · by_cases hk : k ∈ J <;> simp [r₀, r₁, f, hk]
  have hδ : M.det ≠ 0 := fun h => hdet (by rw [hmap, ← RingHom.map_det, h, map_zero])
  have hcard : Fintype.card (Fin m ⊕ K) ≤ N := by simpa using hN
  have hone : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hent : ∀ i j, |M i j| ≤ 2 ^ (n + 1) := by
    rintro (i | i) (j | j) <;>
      simp only [hM, kkt, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, diagonal_apply, of_apply] <;>
      split_ifs <;> simp only [pow_succ, abs_mul, abs_zero, abs_one, abs_two] <;>
      first
        | positivity
        | linarith [hc i]
        | linarith [ha j i]
        | linarith [ha i j]
        | linarith
  have hadj : ∀ i j, |M.adjugate i j| ≤ 2 ^ (N * N + (n + 1) * N) := by
    intro i j
    rw [adjugate_apply]
    refine abs_det_le hcard fun r s => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · rw [abs_one]; exact one_le_pow₀ (by norm_num)
    · rw [abs_zero]; positivity
    · exact hent r s
  have hvec (r : Fin m ⊕ K → ℤ) (hr : ∀ i, |r i| ≤ 2 ^ n) (j : Fin m) :
      |M.det * (M.adjugate *ᵥ r) (.inl j)| ≤ 2 ^ cramerBits n N := by
    have hs : |(M.adjugate *ᵥ r) (.inl j)| ≤ 2 ^ N * (2 ^ (N * N + (n + 1) * N) * 2 ^ n) := by
      refine (abs_sum_le (X := 2 ^ (N * N + (n + 1) * N) * 2 ^ n) fun l => ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul (hadj _ _) (hr l) (abs_nonneg _) (by positivity)
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard.trans Nat.lt_two_pow_self.le
    rw [abs_mul]
    refine (mul_le_mul (abs_det_le hcard hent) hs (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add, ← pow_add, ← pow_add, cramerBits]
    congr 1
    ring
  refine ⟨fun j => M.det * (M.adjugate *ᵥ r₀) (.inl j),
    fun j => M.det * (M.adjugate *ᵥ r₁) (.inl j), M.det ^ 2, by positivity, ?_,
    hvec r₀ ?_, hvec r₁ ?_, fun j => ?_⟩
  · rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_det_le hcard hent) 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold cramerBits; omega)
  · rintro (j | k)
    · simpa [r₀] using hd j
    · by_cases hk : k ∈ J <;> simp [r₀, hk, h₀ k]
  · rintro (j | k)
    · simp [r₁]
    · by_cases hk : k ∈ J <;> simp [r₁, hk, h₁ k]
  · have h := congrArg (fun v => (f.mapMatrix M).adjugate *ᵥ v) hsol
    simp only [hmap, hr, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
    have hj := congrFun h (.inl j)
    rw [← RingHom.map_adjugate, ← RingHom.map_det, RingHom.mapMatrix_apply,
      ← RingHom.map_mulVec, mulVec_add, mulVec_smul] at hj
    simp only [Pi.smul_apply, Sum.elim_inl, smul_eq_mul, f, eq_intCast, Pi.add_apply] at hj
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow] at hj ⊢
    linear_combination (M.det : ℝ) * hj

/-- A quadratic polynomial with integer coefficients that is nonnegative at one integer above the
sum of the absolute values of its two lower coefficients is nonnegative at all of them. -/
private theorem nonneg_of_large {α β γ L T : ℤ} (hL : |α| + |β| < L) (hT : |α| + |β| < T)
    (h : 0 ≤ α + L * β + L ^ 2 * γ) : 0 ≤ α + T * β + T ^ 2 * γ := by
  have hα := abs_nonneg α
  have hβ := abs_nonneg β
  have hα₁ := neg_abs_le α
  have hα₂ := le_abs_self α
  have hβ₁ := neg_abs_le β
  have hβ₂ := le_abs_self β
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · exfalso
    have e₁ : L * β ≤ L * |β| := mul_le_mul_of_nonneg_left hβ₂ (by linarith)
    have e₂ : L ^ 2 * γ ≤ L ^ 2 * (-1) := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg L)
    have e₃ : L * (|α| + |β| + 1) ≤ L * L := mul_le_mul_of_nonneg_left (by omega) (by linarith)
    have e₄ : 0 ≤ (L - 1) * |α| := mul_nonneg (by linarith) hα
    nlinarith
  · simp only [mul_zero, add_zero] at h ⊢
    rcases lt_trichotomy β 0 with hb | rfl | hb
    · exfalso
      have : L * β ≤ L * (-1) := mul_le_mul_of_nonneg_left (by omega) (by linarith)
      linarith
    · simpa using h
    · have : T * 1 ≤ T * β := mul_le_mul_of_nonneg_left (by omega) (by linarith)
      linarith
  · have e₁ : T * (-|β|) ≤ T * β := mul_le_mul_of_nonneg_left hβ₁ (by linarith)
    have e₂ : T ^ 2 * 1 ≤ T ^ 2 * γ := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg T)
    have e₃ : T * (|α| + |β| + 1) ≤ T * T := mul_le_mul_of_nonneg_left (by omega) (by linarith)
    have e₄ : 0 ≤ (T - 1) * |α| := mul_nonneg (by linarith) hα
    nlinarith

/-- The number of bits allowed for the numerators and the common denominator of a short point of a
program with at most `n` variables, at most `n` constraints and integer data of at most `n`
bits. -/
private def pointBits (n : ℕ) : ℕ := 2 * n + 3 * cramerBits n (4 * n) + 4

/-- A feasible integer program data set with a real point reaching the bound `B` has a rational
point `z / Δ` reaching `B` with short `z` and `Δ`. The optimality system is solved in the box
`|yⱼ| ≤ L`, and the threshold `T` replaces `L` afterwards. -/
private theorem exists_short_point {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n)
    {A : Fin k → Fin m → ℤ} {b : Fin k → ℤ} {c d : Fin m → ℤ} {B : ℤ}
    (hA : ∀ i j, |A i j| ≤ 2 ^ n) (hb : ∀ i, |b i| ≤ 2 ^ n) (hc : ∀ j, |c j| ≤ 2 ^ n)
    (hd : ∀ j, |d j| ≤ 2 ^ n) (hB : |B| ≤ 2 ^ n) {x : Fin m → ℝ}
    (hx : ∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x ≤ b i)
    (hxB : (B : ℝ) ≤ obj (fun j => (c j : ℝ)) (fun j => (d j : ℝ)) x) :
    ∃ (z : Fin m → ℤ) (Δ : ℤ), 0 < Δ ∧ Δ ≤ 2 ^ pointBits n ∧ (∀ j, |z j| ≤ 2 ^ pointBits n) ∧
      (∀ i, A i ⬝ᵥ z ≤ b i * Δ) ∧ B * Δ ^ 2 ≤ obj c (Δ • d) z := by
  set ω := cramerBits n (4 * n) with hω
  set T : ℤ := 2 ^ (2 * n + 2 * ω + 3) with hT
  set X : ℤ := 2 ^ (n + 2 * ω) with hXdef
  obtain ⟨l, hl⟩ := exists_nat_ge (∑ j, |x j|)
  set L : ℤ := T + l with hL
  let a : Fin k ⊕ (Fin m ⊕ Fin m) → Fin m → ℤ :=
    Sum.elim A (Sum.elim (fun i => Pi.single i 1) fun i => -Pi.single i 1)
  let β₀ : Fin k ⊕ (Fin m ⊕ Fin m) → ℤ := Sum.elim b 0
  let β₁ : Fin k ⊕ (Fin m ⊕ Fin m) → ℤ := Sum.elim 0 1
  have hpos (y : Fin m → ℝ) (i : Fin m) : (fun j => (a (.inr (.inl i)) j : ℝ)) ⬝ᵥ y = y i := by
    simp [a, dotProduct, Pi.single_apply]
  have hneg (y : Fin m → ℝ) (i : Fin m) : (fun j => (a (.inr (.inr i)) j : ℝ)) ⬝ᵥ y = -y i := by
    simp [a, dotProduct, Pi.single_apply]
  have hiff (y : Fin m → ℝ) : (∀ i, (fun j => (a i j : ℝ)) ⬝ᵥ y ≤ β₀ i + L * β₁ i) ↔
      (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ y ≤ b i) ∧ ∀ j, |y j| ≤ L := by
    simp only [Sum.forall, hpos, hneg, abs_le, forall_and]
    simp only [a, β₀, β₁, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply, Int.cast_zero,
      Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
    refine and_congr_right fun _ => ⟨fun h => ⟨fun j => ?_, h.1⟩, fun h => ⟨h.2, fun j => ?_⟩⟩
    · linarith [h.2 j]
    · linarith [h.1 j]
  have hcomp : IsCompact {y : Fin m → ℝ |
      ∀ i, (fun j => (a i j : ℝ)) ⬝ᵥ y ≤ β₀ i + L * β₁ i} := by
    refine (isCompact_Icc (a := fun _ : Fin m => -(L : ℝ))
      (b := fun _ => (L : ℝ))).of_isClosed_subset ?_ fun y hy => ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (by unfold dotProduct; fun_prop) continuous_const
    · have h := ((hiff y).1 hy).2
      exact ⟨fun j => (abs_le.1 (h j)).1, fun j => (abs_le.1 (h j)).2⟩
  have hdir : ∀ w : Fin m → ℝ, w ≠ 0 → ∃ i, 0 < (fun j => (a i j : ℝ)) ⬝ᵥ w := by
    intro w hw
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨.inr (.inr j), by rw [hneg]; simpa using h⟩
    · exact ⟨.inr (.inl j), by rw [hpos]; simpa using h⟩
  have hT₀ : 0 < T := by positivity
  have hxL (j : Fin m) : |x j| ≤ L := by
    have h₁ := Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h₂ : (0 : ℝ) < T := by exact_mod_cast hT₀
    have h₃ : (L : ℝ) = T + l := by rw [hL]; push_cast; ring
    linarith
  obtain ⟨y, hy, hyx, J, u, hdet, hsol⟩ := exists_kkt (fun i j => (a i j : ℝ))
    (fun i => β₀ i + L * β₁ i) (fun j => (c j : ℝ)) (fun j => (d j : ℝ)) hcomp hdir
    ((hiff x).2 ⟨hx, hxL⟩)
  have hone : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have honeω : |(1 : ℤ)| ≤ 2 ^ ω := by rw [abs_one]; exact one_le_pow₀ (by norm_num)
  obtain ⟨p, q, Δ, hΔ, hΔω, hp, hq, hpq⟩ := exists_param (N := 4 * n) (n := n) (a := a)
    (β₀ := β₀) (β₁ := β₁) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) hc hd (by
      rintro (i | i | i) j
      · exact hA i j
      · simp only [a, Sum.elim_inl, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp [hone]
      · simp only [a, Sum.elim_inr, Pi.neg_apply, Pi.single_apply, abs_neg]
        split_ifs <;> simp [hone]) (by
      rintro (i | i)
      · exact hb i
      · simp [β₀]) (by
      rintro (i | i)
      · simp [β₁]
      · simp [β₁, hone]) hdet hsol
  rw [← hω] at hΔω hp hq
  have hΔ' : |Δ| ≤ 2 ^ ω := by rwa [abs_of_pos hΔ]
  have hpq' : (Δ : ℝ) • y = fun j => ((p + L • q) j : ℝ) := by
    ext j
    simp [hpq j]
  -- The conditions on `(p + t q) / Δ` are quadratic in `t`, and they hold at `t = L`.
  have hΔ₀ : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hrow (i : Fin k) : 0 ≤ (b i * Δ - A i ⬝ᵥ p) + L * -(A i ⬝ᵥ q) + L ^ 2 * 0 := by
    have h := mul_le_mul_of_nonneg_left (((hiff y).1 hy).1 i) hΔ₀.le
    rw [← smul_eq_mul, ← dotProduct_smul, hpq'] at h
    have h' : A i ⬝ᵥ (p + L • q) ≤ Δ * b i := by
      rw [← Int.cast_le (R := ℝ)]
      simpa [dotProduct] using h
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h'
    linarith
  have hval : 0 ≤ (obj c (Δ • d) p - B * Δ ^ 2) +
      L * ((fun j => 2 * c j * p j + (Δ • d) j) ⬝ᵥ q) + L ^ 2 * ∑ j, c j * q j ^ 2 := by
    have h₁ : ((obj c (Δ • d) (p + L • q) : ℤ) : ℝ) =
        Δ ^ 2 * obj (fun j => (c j : ℝ)) (fun j => (d j : ℝ)) y := by
      simp only [obj, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := congrFun hpq' j
      simp only [Pi.smul_apply, smul_eq_mul] at h
      simp only [Int.cast_add (R := ℝ) (c j * _), Int.cast_mul, Int.cast_pow, ← h, Pi.smul_apply,
        smul_eq_mul]
      ring
    have h₂ : B * Δ ^ 2 ≤ obj c (Δ • d) (p + L • q) := by
      rw [← Int.cast_le (R := ℝ), h₁]
      have := mul_le_mul_of_nonneg_left (hxB.trans hyx) (sq_nonneg (Δ : ℝ))
      push_cast
      linarith
    rw [obj_add_smul] at h₂
    linarith
  -- The threshold exceeds the two lower coefficients.
  have hX (v₁ v₂ v₃ : ℤ) (h₁ : |v₁| ≤ 2 ^ n) (h₂ : |v₂| ≤ 2 ^ ω) (h₃ : |v₃| ≤ 2 ^ ω) :
      |v₁ * v₂ * v₃| ≤ X := by
    rw [abs_mul, abs_mul, hXdef, two_mul, ← add_assoc, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)) h₃ (abs_nonneg _)
      (by positivity)
  have hX₀ : 0 < X := by positivity
  have hXT : (5 * m + 1) * X < T := by
    rw [hT, show 2 * n + 2 * ω + 3 = (n + 3) + (n + 2 * ω) by ring, pow_add]
    refine mul_lt_mul_of_pos_right ?_ hX₀
    have : n < 2 ^ n := Nat.lt_two_pow_self
    have h : 5 * m + 1 < 2 ^ (n + 3) := by rw [pow_add]; omega
    exact_mod_cast h
  have hmX : 0 ≤ (m : ℤ) * X := by positivity
  have hdot (i : Fin k) (v : Fin m → ℤ) (hv : ∀ j, |v j| ≤ 2 ^ ω) : |A i ⬝ᵥ v| ≤ m * X := by
    have h := abs_sum_le (f := fun j => A i j * v j) (X := X) fun j => by
      have := hX (A i j) (v j) 1 (hA i j) (hv j) honeω
      rwa [mul_one] at this
    rwa [Fintype.card_fin] at h
  have hrowT (i : Fin k) : |b i * Δ - A i ⬝ᵥ p| + |-(A i ⬝ᵥ q)| < T := by
    have h₁ := hX (b i) Δ 1 (hb i) hΔ' honeω
    rw [mul_one] at h₁
    have h₂ := abs_sub (b i * Δ) (A i ⬝ᵥ p)
    rw [abs_neg]
    linarith [hdot i p hp, hdot i q hq]
  have hvalT : |obj c (Δ • d) p - B * Δ ^ 2| +
      |(fun j => 2 * c j * p j + (Δ • d) j) ⬝ᵥ q| < T := by
    have h₁ : |obj c (Δ • d) p| ≤ m * (2 * X) := by
      have h := abs_sum_le (f := fun j => c j * p j ^ 2 + (Δ • d) j * p j) (X := 2 * X) fun j => by
        have e₁ := hX (c j) (p j) (p j) (hc j) (hp j) (hp j)
        have e₂ := hX (d j) Δ (p j) (hd j) hΔ' (hp j)
        have e := abs_add_le (c j * p j * p j) (d j * Δ * p j)
        rw [show c j * p j ^ 2 + (Δ • d) j * p j = c j * p j * p j + d j * Δ * p j by
          simp only [Pi.smul_apply, smul_eq_mul]; ring]
        linarith
      rwa [Fintype.card_fin] at h
    have h₂ : |(fun j => 2 * c j * p j + (Δ • d) j) ⬝ᵥ q| ≤ m * (3 * X) := by
      have h := abs_sum_le (f := fun j => (2 * c j * p j + (Δ • d) j) * q j) (X := 3 * X)
        fun j => by
          have e₁ := hX (c j) (p j) (q j) (hc j) (hp j) (hq j)
          have e₂ := hX (d j) Δ (q j) (hd j) hΔ' (hq j)
          have e := abs_add_le (2 * (c j * p j * q j)) (d j * Δ * q j)
          rw [abs_mul 2, abs_two] at e
          rw [show (2 * c j * p j + (Δ • d) j) * q j = 2 * (c j * p j * q j) + d j * Δ * q j by
            simp only [Pi.smul_apply, smul_eq_mul]; ring]
          linarith
      rwa [Fintype.card_fin] at h
    have h₃ := hX B Δ Δ hB hΔ' hΔ'
    have h₄ := abs_sub (obj c (Δ • d) p) (B * Δ ^ 2)
    rw [show B * Δ ^ 2 = B * Δ * Δ by ring] at h₄ ⊢
    linarith
  have hTL : T ≤ L := by rw [hL]; exact le_add_of_nonneg_right (Int.natCast_nonneg l)
  refine ⟨p + T • q, Δ, hΔ, hΔω.trans (pow_le_pow_right₀ (by norm_num) ?_), fun j => ?_,
    fun i => ?_, ?_⟩
  · rw [pointBits, ← hω]; omega
  · have h₁ : |T * q j| ≤ T * 2 ^ ω := by
      rw [abs_mul, abs_of_pos hT₀]
      exact mul_le_mul_of_nonneg_left (hq j) hT₀.le
    have h₂ : (2 : ℤ) ^ ω ≤ T * 2 ^ ω := le_mul_of_one_le_left (by positivity) hT₀
    have h₃ : (2 : ℤ) ^ pointBits n = 2 * (T * 2 ^ ω) := by
      rw [hT, pointBits, ← hω, ← pow_add, ← pow_succ']
      congr 1
      ring
    have h₄ := abs_add_le (p j) (T * q j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hp j]
  · have h := nonneg_of_large ((hrowT i).trans_le hTL) (hrowT i) (hrow i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  · have h := nonneg_of_large (hvalT.trans_le hTL) hvalT hval
    rw [obj_add_smul]
    linarith

/-! ### Exact arithmetic on codes of rational numbers -/

open MetaMathlibExt BitstringEncoding ComplexityTheory

private abbrev Inst := QuadraticProgrammingInstance

private def add (x y : RatCode) : RatCode :=
  ((x.1.1 * y.2 + y.1.1 * x.2, x.1.2 * y.2 + y.1.2 * x.2), x.2 * y.2)

private def mul (x y : RatCode) : RatCode :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2, x.1.1 * y.1.2 + x.1.2 * y.1.1), x.2 * y.2)

private def le (x y : RatCode) : Bool :=
  !decide (y.1.1 * x.2 + x.1.2 * y.2 < x.1.1 * y.2 + y.1.2 * x.2)

/-- The dot product of two lists of codes. -/
private def dot (u v : List RatCode) : RatCode :=
  ((u.zip v).map fun p => mul p.1 p.2).foldl add ((0, 0), 1)

/-- Whether a list consists of `m` codes with positive denominators. -/
private def isTuple (m : ℕ) (l : List RatCode) : Bool :=
  decide (l.length = m) && l.all fun q => decide (0 < q.2)

private theorem isTuple_iff {m : ℕ} {l : List RatCode} :
    isTuple m l = true ↔ l.length = m ∧ ∀ q ∈ l, 0 < q.2 := by
  simp [isTuple]

private theorem ratVal_mul (x y : RatCode) : ratVal (mul x y) = ratVal x * ratVal y := by
  simp only [ratVal, mul, div_mul_div_comm]
  push_cast
  congr 1
  ring

private theorem ratVal_add {x y : RatCode} (hx : 0 < x.2) (hy : 0 < y.2) :
    ratVal (add x y) = ratVal x + ratVal y := by
  have hx' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [ratVal, add]
  push_cast
  field_simp
  ring

private theorem le_iff {x y : RatCode} (hx : 0 < x.2) (hy : 0 < y.2) :
    le x y = true ↔ ratVal x ≤ ratVal y := by
  have hx' : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y.2 := by exact_mod_cast hy
  rw [ratVal, ratVal, div_le_div_iff₀ hx' hy']
  simp only [le, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

private theorem foldl_add (l : List RatCode) (hl : ∀ q ∈ l, 0 < q.2) (s : RatCode)
    (hs : 0 < s.2) : 0 < (l.foldl add s).2 ∧
      ratVal (l.foldl add s) = ratVal s + (l.map ratVal).sum := by
  induction l generalizing s with
  | nil => simp [hs]
  | cons q l ih =>
    have hq := hl q (by simp)
    obtain ⟨h₁, h₂⟩ := ih (fun r hr => hl r (by simp [hr])) (add s q) (Nat.mul_pos hs hq)
    refine ⟨h₁, ?_⟩
    rw [List.foldl_cons, h₂, ratVal_add hs hq, List.map_cons, List.sum_cons, add_assoc]

private theorem dot_spec {m : ℕ} {u v : List RatCode} (hu : isTuple m u = true)
    (hv : isTuple m v = true) : 0 < (dot u v).2 ∧ ratVal (dot u v) =
      ∑ j : Fin m, ratVal (u.getD j ((0, 0), 1)) * ratVal (v.getD j ((0, 0), 1)) := by
  rw [isTuple_iff] at hu hv
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨hv, hv'⟩ := hv
  obtain ⟨h₁, h₂⟩ := foldl_add ((u.zip v).map fun p => mul p.1 p.2) (by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ ⟨x, y⟩ hxy rfl
    exact Nat.mul_pos (hu' x (List.of_mem_zip hxy).1) (hv' y (List.of_mem_zip hxy).2))
    ((0, 0), 1) Nat.one_pos
  refine ⟨h₁, h₂.trans ?_⟩
  clear h₁ h₂ hu' hv'
  rw [show ratVal ((0, 0), 1) = 0 by simp [ratVal], zero_add]
  subst hu
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    cases v with
    | nil => simp at hv
    | cons y v =>
      have := ih (v := v) (by simpa using hv)
      rw [List.length_cons, Fin.sum_univ_succ]
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ratVal_mul, Fin.val_zero,
        List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [this]

/-! ### The verifier -/

private def wellFormed (i : Inst) : Bool :=
  (i.2.1.all fun r => isTuple i.1 r.1 && decide (0 < r.2.2)) &&
    (isTuple i.1 i.2.2.1 && (isTuple i.1 i.2.2.2.1 && decide (0 < i.2.2.2.2.2)))

private theorem wellFormed_iff (i : Inst) : wellFormed i = true ↔ WellFormed i := by
  simp only [wellFormed, WellFormed, Bool.and_eq_true, List.all_eq_true, isTuple_iff,
    decide_eq_true_eq, and_assoc]

/-- The certificate check: the instance is well formed, and the point coded by the list `p.2`
satisfies the constraints and reaches the bound. -/
private def check (p : Inst × List RatCode) : Bool :=
  (wellFormed p.1 && isTuple p.1.1 p.2) &&
    ((p.1.2.1.all fun r => le (dot r.1 p.2) r.2) &&
      le p.1.2.2.2.2 (add (dot p.1.2.2.1 (p.2.map fun q => mul q q)) (dot p.1.2.2.2.1 p.2)))

private theorem check_iff (i : Inst) (w : List RatCode) : check (i, w) = true ↔
    WellFormed i ∧ isTuple i.1 w = true ∧
      (∀ xb ∈ i.2.1, ∑ j : Fin i.1, ratVal (xb.1.getD j ((0, 0), 1)) *
        ratVal (w.getD j ((0, 0), 1)) ≤ ratVal xb.2) ∧
      ratVal i.2.2.2.2 ≤ ∑ j : Fin i.1, (ratVal (i.2.2.1.getD j ((0, 0), 1)) *
        ratVal (w.getD j ((0, 0), 1)) ^ 2 +
          ratVal (i.2.2.2.1.getD j ((0, 0), 1)) * ratVal (w.getD j ((0, 0), 1))) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, wellFormed_iff, and_assoc]
  refine and_congr_right fun hi => and_congr_right fun hw => ?_
  obtain ⟨hX, hc, hc', hd, hd', hB⟩ := hi
  have hsq : isTuple i.1 (w.map fun q => mul q q) = true := by
    obtain ⟨h₁, h₂⟩ := isTuple_iff.1 hw
    refine isTuple_iff.2 ⟨by simpa using h₁, ?_⟩
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ q hq rfl
    exact Nat.mul_pos (h₂ q hq) (h₂ q hq)
  refine and_congr (forall₂_congr fun r hr => ?_) ?_
  · obtain ⟨h₁, h₂, h₃⟩ := hX r hr
    obtain ⟨e₁, e₂⟩ := dot_spec (isTuple_iff.2 ⟨h₁, h₂⟩) hw
    rw [le_iff e₁ h₃, e₂]
  · obtain ⟨e₁, e₂⟩ := dot_spec (isTuple_iff.2 ⟨hc, hc'⟩) hsq
    obtain ⟨e₃, e₄⟩ := dot_spec (isTuple_iff.2 ⟨hd, hd'⟩) hw
    rw [le_iff hB (Nat.mul_pos e₁ e₃), ratVal_add e₁ e₃, e₂, e₄, ← Finset.sum_add_distrib]
    have hs (j : ℕ) : ratVal ((w.map fun q => mul q q).getD j ((0, 0), 1)) =
        ratVal (w.getD j ((0, 0), 1)) ^ 2 := by
      rw [pow_two, ← ratVal_mul]
      exact congrArg ratVal (List.getD_map (l := w) (d := ((0, 0), 1)) fun q => mul q q)
    simp only [hs]

/-! ### Lengths of codes -/

/-- All three numbers of the code are below `2 ^ n`. -/
private def Below (n : ℕ) (q : RatCode) : Prop := q.1.1 < 2 ^ n ∧ q.1.2 < 2 ^ n ∧ q.2 < 2 ^ n

private theorem Below.mono {n n' : ℕ} {q : RatCode} (h : Below n q) (hn : n ≤ n') : Below n' q := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hn
  exact ⟨h.1.trans_le this, h.2.1.trans_le this, h.2.2.trans_le this⟩

private theorem length_code (q : RatCode) :
    (bitEncode q).length = 4 * q.1.1.size + 2 * q.1.2.size + q.2.size + 3 := by
  rw [show bitEncode q = bitEncode (q.1, q.2) from rfl, PolyTime.len_pair,
    BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.length_bitEncode]
  ring

private theorem below_length (q : RatCode) : Below (bitEncode q).length q := by
  rw [length_code]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Nat.size_le] <;> omega

private theorem Below.length_le {n : ℕ} {q : RatCode} (h : Below n q) :
    (bitEncode q).length ≤ 7 * n + 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [← Nat.size_le] at h₁ h₂ h₃
  rw [length_code]
  omega

private theorem Below.add {n n' : ℕ} {x y : RatCode} (hx : Below n x) (hy : Below n' y) :
    Below (n + n' + 1) (add x y) := by
  have h {a b c d : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n') (hc : c < 2 ^ n') (hd : d < 2 ^ n) :
      a * b + c * d < 2 ^ (n + n' + 1) := by
    have h₁ := Nat.mul_lt_mul'' ha hb
    have h₂ := Nat.mul_lt_mul'' hd hc
    rw [pow_succ, pow_add, Nat.mul_comm c d]
    omega
  refine ⟨h hx.1 hy.2.2 hy.1 hx.2.2, h hx.2.1 hy.2.2 hy.2.1 hx.2.2, ?_⟩
  exact (Nat.le_add_right _ (0 * 0)).trans_lt
    (h hx.2.2 hy.2.2 (Nat.two_pow_pos n') (Nat.two_pow_pos n))

private theorem Below.foldl_add {n : ℕ} {s : RatCode} (l : List RatCode) (hs : Below n s) :
    Below (n + (bitEncode l).length) (l.foldl QuadraticProgramming.add s) := by
  induction l generalizing n s with
  | nil => simpa [PolyTime.len_nil] using hs
  | cons q l ih =>
    refine (ih (hs.add (below_length q))).mono ?_
    rw [PolyTime.len_cons]
    omega

open Cslib.Complexity.PolynomialEncoding

/-! ### The verifier runs in polynomial time -/

private theorem polyMul : PolyRaw fun p : RatCode × RatCode => mul p.1 p.2 := by
  have x := PolyRaw.fst (α := RatCode) (β := RatCode)
  have y := PolyRaw.snd (α := RatCode) (β := RatCode)
  have xn := x.comp PolyRaw.fst
  have yn := y.comp PolyRaw.fst
  exact ((((xn.comp .fst).natMul (yn.comp .fst)).natAdd ((xn.comp .snd).natMul (yn.comp .snd))).pair
    (((xn.comp .fst).natMul (yn.comp .snd)).natAdd ((xn.comp .snd).natMul (yn.comp .fst)))).pair
      ((x.comp .snd).natMul (y.comp .snd))

private theorem polyAdd : PolyRaw fun p : RatCode × RatCode => add p.1 p.2 := by
  have x := PolyRaw.fst (α := RatCode) (β := RatCode)
  have y := PolyRaw.snd (α := RatCode) (β := RatCode)
  have xn := x.comp PolyRaw.fst
  have yn := y.comp PolyRaw.fst
  have xd := x.comp PolyRaw.snd
  have yd := y.comp PolyRaw.snd
  exact ((((xn.comp .fst).natMul yd).natAdd ((yn.comp .fst).natMul xd)).pair
    (((xn.comp .snd).natMul yd).natAdd ((yn.comp .snd).natMul xd))).pair (xd.natMul yd)

private theorem polyLe : PolyRaw fun p : RatCode × RatCode => le p.1 p.2 := by
  have x := PolyRaw.fst (α := RatCode) (β := RatCode)
  have y := PolyRaw.snd (α := RatCode) (β := RatCode)
  have xn := x.comp PolyRaw.fst
  have yn := y.comp PolyRaw.fst
  have xd := x.comp PolyRaw.snd
  have yd := y.comp PolyRaw.snd
  have h := ((((yn.comp .fst).natMul xd).natAdd ((xn.comp .snd).natMul yd)).pair
    (((xn.comp .fst).natMul yd).natAdd ((yn.comp .snd).natMul xd))).comp PolyRaw.natLt
  exact h.boolOp (fun b _ => !b) h

private theorem polyDot : PolyRaw fun p : List RatCode × List RatCode => dot p.1 p.2 := by
  have hs := PolyRaw.foldl polyAdd (Polynomial.C 7 * Polynomial.X + Polynomial.C 3) fun s l => by
    refine ((below_length s).foldl_add l).length_le.trans ?_
    rw [PolyTime.len_pair s l]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ((PolyRaw.const ((0, 0), 1)).pair
    (PolyRaw.zip.listMap (PolyRaw.comp .snd polyMul))).comp hs

/-- A test of all entries of a list, given with a parameter `a`. It compares the number of entries
that pass with the length of the list. -/
private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {l : α → List β}
    {ok : α → β → Bool} (hl : PolyRaw l) (hok : PolyRaw fun p : α × β => ok p.1 p.2) :
    PolyRaw fun a => (l a).all (ok a) := by
  have hpass := PolyRaw.listFlatMap (f := fun a b => if ok a b then [true] else []) hl
    (hok.ite (.const [true]) .nil)
  have hcount (a : α) (bs : List β) :
      (bs.flatMap fun b => if ok a b then [true] else []).length = bs.countP (ok a) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.countP_cons, Nat.add_comm]
      cases ok a b <;> rfl
  refine (((hpass.comp .length).pair (hl.comp .length)).comp .natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp only [hcount, decide_eq_true_eq, List.countP_eq_length]

private theorem polyPos {α : Type} [BitstringEncoding α] {f : α → RatCode} (hf : PolyRaw f) :
    PolyRaw fun a => decide (0 < (f a).2) :=
  ((PolyRaw.const 0).pair (hf.comp .snd)).comp .natLt

private theorem polyIsTuple : PolyRaw fun p : ℕ × List RatCode => isTuple p.1 p.2 :=
  .boolOp (· && ·) (((PolyRaw.snd.comp .length).pair .fst).comp .natEq)
    (polyAll (ok := fun (_ : ℕ × List RatCode) (q : RatCode) => decide (0 < q.2)) .snd
      (polyPos .snd))

private theorem polyCheck : PolyRaw check := by
  have i := PolyRaw.fst (α := Inst) (β := List RatCode)
  have w := PolyRaw.snd (α := Inst) (β := List RatCode)
  have m := i.comp .fst
  have X := i.comp PolyRaw.snd_fst
  have c := (i.comp PolyRaw.snd_snd).comp .fst
  have d := (i.comp PolyRaw.snd_snd).comp PolyRaw.snd_fst
  have B := (i.comp PolyRaw.snd_snd).comp PolyRaw.snd_snd
  have r := PolyRaw.snd (α := Inst × List RatCode) (β := List RatCode × RatCode)
  have p := PolyRaw.fst (α := Inst × List RatCode) (β := List RatCode × RatCode)
  have hwf : PolyRaw fun q : Inst × List RatCode => wellFormed q.1 :=
    .boolOp (· && ·)
      (polyAll (ok := fun (q : Inst × List RatCode) (r : List RatCode × RatCode) =>
        isTuple q.1.1 r.1 && decide (0 < r.2.2)) X
        (.boolOp (· && ·) (((p.comp m).pair (r.comp .fst)).comp polyIsTuple)
          (polyPos (r.comp .snd))))
      (.boolOp (· && ·) ((m.pair c).comp polyIsTuple)
        (.boolOp (· && ·) ((m.pair d).comp polyIsTuple) (polyPos B)))
  have hsq : PolyRaw fun q : Inst × List RatCode => q.2.map fun x => mul x x :=
    w.listMap (f := fun _ x => mul x x) ((PolyRaw.snd.pair .snd).comp polyMul)
  exact .boolOp (· && ·) (.boolOp (· && ·) hwf ((m.pair w).comp polyIsTuple))
    (.boolOp (· && ·)
      (polyAll (ok := fun (q : Inst × List RatCode) (r : List RatCode × RatCode) =>
        le (dot r.1 q.2) r.2) X
        (((((r.comp .fst).pair (p.comp w)).comp polyDot).pair (r.comp .snd)).comp polyLe))
      ((B.pair ((((c.pair hsq).comp polyDot).pair ((d.pair w).comp polyDot)).comp polyAdd)).comp
        polyLe))

private theorem canonicalInst : PolyCanonical Inst :=
  have q := polyCanonical_prod (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    polyCanonical_nat
  have l := polyCanonical_list q
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod l q)) (polyCanonical_prod l (polyCanonical_prod l q)))

private theorem decodableInst : FrameLoop.PolyDecodable Inst :=
  have q := FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    FrameLoop.polyDecodable_nat) FrameLoop.polyDecodable_nat
  have l := FrameLoop.polyDecodable_list q
  FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
    (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod l q))
      (FrameLoop.polyDecodable_prod l (FrameLoop.polyDecodable_prod l q)))

/-- The verifier reads the instance and the list of codes from one bit string and runs `check`;
it rejects when decoding fails. -/
private def verifier (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst × List RatCode) (delimit p.1 ++ p.2)).elim false check

private theorem polyVerifier : IsPolyTime verifier := by
  have hc := polyCanonical_prod canonicalInst (polyCanonical_list
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat polyCanonical_nat) polyCanonical_nat))
  have hd := FrameLoop.polyDecodable_prod decodableInst (FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      FrameLoop.polyDecodable_nat) FrameLoop.polyDecodable_nat))
  exact (PolyTime.comp2 (PolyTime.fst.comp StreamScan.polyDelimit) PolyTime.snd
    PolyTime.append).comp (polyCheck.decodeElim hc hd false)

private theorem verifier_eq (x w : List Bool) : verifier (x, w) =
    (bitDecode (α := Inst) x).elim false fun i =>
      (bitDecode (α := List RatCode) w).elim false fun l => check (i, l) := by
  rw [verifier, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some]
  cases bitDecode (α := Inst) x <;> cases bitDecode (α := List RatCode) w <;> rfl

/-! ### Short certificates -/

/-- All codes of rational numbers in an instance. -/
private def codes (i : Inst) : List RatCode :=
  (i.2.1.flatMap fun r => r.2 :: r.1) ++ (i.2.2.1 ++ (i.2.2.2.1 ++ [i.2.2.2.2]))

private theorem length_codes (i : Inst) :
    (bitEncode (codes i)).length ≤ 2 * (bitEncode i).length := by
  obtain ⟨m, X, c, d, B⟩ := i
  have hX : (bitEncode (X.flatMap fun r => r.2 :: r.1)).length ≤ (bitEncode X).length := by
    induction X with
    | nil => simp [PolyTime.len_nil]
    | cons r X ih =>
      obtain ⟨u, b⟩ := r
      rw [List.flatMap_cons, PolyTime.len_append, PolyTime.len_cons, PolyTime.len_cons,
        PolyTime.len_pair u b]
      dsimp only
      omega
  simp only [codes, PolyTime.len_append, PolyTime.len_cons, PolyTime.len_nil]
  rw [PolyTime.len_pair m (X, c, d, B), PolyTime.len_pair X (c, d, B), PolyTime.len_pair c (d, B),
    PolyTime.len_pair d B]
  omega

/-- The product of the denominators is a short common denominator. -/
private theorem denominators (l : List RatCode) :
    (l.map Prod.snd).prod ≤ 2 ^ (bitEncode l).length ∧
      ∀ q ∈ l, q.2 ∣ (l.map Prod.snd).prod ∧ Below (bitEncode l).length q := by
  refine ⟨?_, fun q hq => ⟨List.dvd_prod (List.mem_map_of_mem hq), ?_⟩⟩
  · induction l with
    | nil => exact Nat.one_le_two_pow
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, PolyTime.len_cons]
      refine (Nat.mul_le_mul (below_length q).2.2.le ih).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (below_length q).mono ?_
    induction l with
    | nil => simp at hq
    | cons r l ih =>
      rw [PolyTime.len_cons]
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · have := ih hq
        omega

/-- The integer `D · ratVal q` for a multiple `D` of the denominator of `q`. -/
private def scaled (D : ℕ) (q : RatCode) : ℤ := ((q.1.1 : ℤ) - q.1.2) * (D / q.2 : ℕ)

private theorem cast_scaled {D : ℕ} {q : RatCode} (hq : 0 < q.2) (hD : q.2 ∣ D) :
    (scaled D q : ℚ) = D * ratVal q := by
  obtain ⟨e, rfl⟩ := hD
  have : (q.2 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [scaled, Nat.mul_div_cancel_left _ hq, ratVal]
  push_cast
  field_simp

private theorem abs_scaled_le {D h n : ℕ} {q : RatCode} (hD : D ≤ 2 ^ h) (hq : Below h q)
    (hn : 2 * h ≤ n) : |scaled D q| ≤ 2 ^ n := by
  have h₁ : |(q.1.1 : ℤ) - q.1.2| ≤ 2 ^ h := by
    have e₁ : (q.1.1 : ℤ) < 2 ^ h := by exact_mod_cast hq.1
    have e₂ : (q.1.2 : ℤ) < 2 ^ h := by exact_mod_cast hq.2.1
    rw [abs_le]
    constructor <;> linarith [Int.natCast_nonneg q.1.1, Int.natCast_nonneg q.1.2]
  have h₂ : |((D / q.2 : ℕ) : ℤ)| ≤ 2 ^ h := by
    rw [Nat.abs_cast]
    exact_mod_cast (Nat.div_le_self _ _).trans hD
  rw [scaled, abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- One integer turns all codes of a well-formed instance into short integers. -/
private theorem exists_scale {i : Inst} (hi : WellFormed i) {n : ℕ}
    (hn : 4 * (bitEncode i).length ≤ n) : ∃ D : ℕ, (0 : ℚ) < D ∧
      ∀ q ∈ codes i, (scaled D q : ℚ) = D * ratVal q ∧ |scaled D q| ≤ 2 ^ n := by
  obtain ⟨hX, -, hc, -, hd, hB⟩ := hi
  obtain ⟨hD, hl⟩ := denominators (codes i)
  have hlen := length_codes i
  have hpos : ∀ q ∈ codes i, 0 < q.2 := by
    simp only [codes, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (⟨r, hr, rfl | hq⟩ | hq | hq | rfl)
    · exact (hX r hr).2.2
    · exact (hX r hr).2.1 q hq
    · exact hc q hq
    · exact hd q hq
    · exact hB
  refine ⟨((codes i).map Prod.snd).prod, ?_, fun q hq => ⟨cast_scaled (hpos q hq) (hl q hq).1,
    abs_scaled_le hD (hl q hq).2 (by omega)⟩⟩
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero (List.prod_ne_zero fun h => ?_))
  obtain ⟨q, hq, h₀⟩ := List.mem_map.1 h
  exact (hpos q hq).ne' h₀

private theorem getD_mem {m : ℕ} {u : List RatCode} (hu : u.length = m) (j : Fin m) :
    u.getD j ((0, 0), 1) ∈ u := by
  rw [List.getD_eq_getElem _ _ (by rw [hu]; exact j.isLt)]
  exact List.getElem_mem _

private theorem row_mem {i : Inst} {r : List RatCode × RatCode} (hr : r ∈ i.2.1) {q : RatCode}
    (hq : q ∈ r.2 :: r.1) : q ∈ codes i :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, hq⟩)

private theorem sum_div_le {m : ℕ} {α ζ : Fin m → ℚ} {b D Δ : ℚ} (hD : 0 < D) (hΔ : 0 < Δ)
    (h : ∑ j, D * α j * ζ j ≤ D * b * Δ) : ∑ j, α j * (ζ j / Δ) ≤ b := by
  simp only [← mul_div_assoc, ← Finset.sum_div]
  simp only [mul_assoc, ← Finset.mul_sum] at h
  exact (div_le_iff₀ hΔ).2 (le_of_mul_le_mul_left h hD)

private theorem le_sum_div {m : ℕ} {γ δ ζ : Fin m → ℚ} {b D Δ : ℚ} (hD : 0 < D) (hΔ : 0 < Δ)
    (h : D * b * Δ ^ 2 ≤ ∑ j, (D * γ j * ζ j ^ 2 + Δ * (D * δ j) * ζ j)) :
    b ≤ ∑ j, (γ j * (ζ j / Δ) ^ 2 + δ j * (ζ j / Δ)) := by
  have hs : ∑ j, (D * γ j * ζ j ^ 2 + Δ * (D * δ j) * ζ j) =
      D * Δ ^ 2 * ∑ j, (γ j * (ζ j / Δ) ^ 2 + δ j * (ζ j / Δ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hs, mul_right_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- The certificate that lists the codes of the coordinates `z j / Δ`. -/
private def pointCode {m : ℕ} (z : Fin m → ℤ) (Δ : ℤ) : List RatCode :=
  List.ofFn fun j => (((z j).toNat, (-z j).toNat), Δ.toNat)

private theorem ratVal_pointCode {m : ℕ} (z : Fin m → ℤ) {Δ : ℤ} (hΔ : 0 < Δ) (j : Fin m) :
    ratVal ((pointCode z Δ).getD j ((0, 0), 1)) = z j / Δ := by
  have h₁ : (((z j).toNat : ℕ) : ℚ) - (((-z j).toNat : ℕ) : ℚ) = z j := by
    have h : ((z j).toNat : ℤ) - ((-z j).toNat : ℤ) = z j := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) h
  have h₂ : ((Δ.toNat : ℕ) : ℚ) = Δ := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hΔ.le)
  rw [pointCode, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [ratVal, h₁, h₂]

private theorem length_pointCode {m s : ℕ} {z : Fin m → ℤ} {Δ : ℤ} (hΔ : Δ ≤ 2 ^ s)
    (hz : ∀ j, |z j| ≤ 2 ^ s) : (bitEncode (pointCode z Δ)).length ≤ m * (14 * s + 21) := by
  have hs : (2 : ℤ) ^ s < 2 ^ (s + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hb (v : ℤ) (hv : v ≤ 2 ^ s) : v.toNat < 2 ^ (s + 1) := by
    rw [Int.toNat_lt_of_ne_zero (by positivity)]
    push_cast
    exact hv.trans_lt hs
  have h := MinimumEquivalentDigraph.length_encode_list_le (pointCode z Δ) (7 * (s + 1) + 3)
    (List.forall_mem_ofFn_iff.2 fun j => Below.length_le
      ⟨hb _ (abs_le.1 (hz j)).2, hb _ (by linarith [(abs_le.1 (hz j)).1]), hb _ hΔ⟩)
  refine h.trans_eq ?_
  rw [pointCode, List.length_ofFn]
  ring

/-- A feasible well-formed instance has a short certificate. -/
private theorem exists_certificate {i : Inst} (hi : WellFormed i)
    (hf : QuadraticProgrammingFeasible i) {n : ℕ} (hn : 4 * (bitEncode i).length ≤ n) :
    ∃ w, check (i, w) = true ∧ (bitEncode w).length ≤ n * (14 * pointBits n + 21) := by
  obtain ⟨y, hy, hyB⟩ := hf
  obtain ⟨D, hD, hq⟩ := exists_scale hi hn
  obtain ⟨hX, hc, -, hd, -, -⟩ := id hi
  have hmA (r : Fin i.2.1.length) (j : Fin i.1) := hq _ (row_mem (List.getElem_mem r.isLt)
    (List.mem_cons_of_mem _ (getD_mem (hX _ (List.getElem_mem r.isLt)).1 j)))
  have hmb (r : Fin i.2.1.length) := hq _ (row_mem (List.getElem_mem r.isLt) List.mem_cons_self)
  have hmc (j : Fin i.1) := hq (i.2.2.1.getD j ((0, 0), 1))
    (List.mem_append_right _ (List.mem_append_left _ (getD_mem hc j)))
  have hmd (j : Fin i.1) := hq (i.2.2.2.1.getD j ((0, 0), 1))
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (getD_mem hd j))))
  have hmB := hq i.2.2.2.2 (by simp [codes])
  have hlen : i.1 ≤ n ∧ i.2.1.length ≤ n := by
    have h₁ := PolyTime.length_le_len i.2.2.1
    have h₂ := PolyTime.length_le_len i.2.1
    have h₃ := PolyTime.len_pair i.1 i.2
    have h₄ := PolyTime.len_pair i.2.1 i.2.2
    have h₅ := PolyTime.len_pair i.2.2.1 i.2.2.2
    simp only [Prod.mk.eta] at h₃ h₄ h₅
    omega
  obtain ⟨z, Δ, hΔ, hΔs, hzs, hzA, hzB⟩ := exists_short_point hlen.1 hlen.2
    (fun r j => (hmA r j).2) (fun r => (hmb r).2) (fun j => (hmc j).2) (fun j => (hmd j).2) hmB.2
    (x := fun j => (y j : ℝ)) (fun r => by
      have h := (Rat.cast_le (K := ℝ)).2
        (mul_le_mul_of_nonneg_left (hy _ (List.getElem_mem r.isLt)) hD.le)
      rw [← (hmb r).1, Finset.mul_sum] at h
      simp only [← mul_assoc, ← (hmA r _).1] at h
      push_cast at h
      exact h) (by
      have h := (Rat.cast_le (K := ℝ)).2 (mul_le_mul_of_nonneg_left hyB hD.le)
      rw [← hmB.1, Finset.mul_sum] at h
      simp only [mul_add, ← mul_assoc, ← (hmc _).1, ← (hmd _).1] at h
      push_cast at h
      exact h)
  have hΔ₀ : (0 : ℚ) < Δ := Int.cast_pos.2 hΔ
  refine ⟨pointCode z Δ, (check_iff i _).2 ⟨hi, isTuple_iff.2 ⟨by simp [pointCode], ?_⟩,
    fun r hr => ?_, ?_⟩, (length_pointCode hΔs hzs).trans (Nat.mul_le_mul_right _ hlen.1)⟩
  · exact List.forall_mem_ofFn_iff.2 fun j => Int.pos_iff_toNat_pos.1 hΔ
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hr
    have h := (Int.cast_le (R := ℚ)).2 (hzA ⟨s, hs⟩)
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, (hmA ⟨s, hs⟩ _).1, (hmb ⟨s, hs⟩).1] at h
    simp only [ratVal_pointCode z hΔ]
    exact sum_div_le hD hΔ₀ h
  · have h := (Int.cast_le (R := ℚ)).2 hzB
    simp only [obj, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_add, Int.cast_mul,
      Int.cast_pow, (hmc _).1, (hmd _).1, hmB.1] at h
    simp only [ratVal_pointCode z hΔ]
    exact le_sum_div hD hΔ₀ h

/-! ### Membership in NP -/

/-- The bound on the length of a certificate, as a polynomial in the length of an instance. -/
private noncomputable def certificateBound : Polynomial ℕ :=
  let n := 4 * Polynomial.X
  let N := 4 * n
  let ω := 2 * (N * N + (n + 1) * N) + N + n
  n * (14 * (2 * n + 3 * ω + 4) + 21)

private theorem certificateBound_eval (l : ℕ) :
    certificateBound.eval l = 4 * l * (14 * pointBits (4 * l) + 21) := by
  simp [certificateBound, pointBits, cramerBits]

/-- **QUADRATIC PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quadraticProgramming_mem_NP :
    quadraticProgrammingDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨C, hC, hCe⟩ := canonicalInst
  obtain ⟨q, hq⟩ := hC.length_bound
  refine ⟨certificateBound.comp q, verifier, polyVerifier, fun x => ?_⟩
  rw [Polynomial.eval_comp, certificateBound_eval]
  simp only [verifier_eq]
  cases hx : bitDecode (α := Inst) x with
  | none => simp [quadraticProgrammingDec, hx]
  | some i =>
    simp only [quadraticProgrammingDec, hx, decide_eq_true_eq, Option.elim_some]
    constructor
    · rintro ⟨hi, hf⟩
      have hl := hq x
      rw [hCe x i hx] at hl
      obtain ⟨w, hw, hlen⟩ := exists_certificate hi hf (Nat.mul_le_mul_left 4 hl)
      exact ⟨bitEncode w, hlen, by simpa using hw⟩
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := List RatCode) w with
      | none => simp [hc] at hw
      | some l =>
        obtain ⟨hi, -, h₁, h₂⟩ := (check_iff i l).1 (by simpa [hc] using hw)
        exact ⟨hi, fun j => ratVal (l.getD j ((0, 0), 1)), h₁, h₂⟩

end MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming
