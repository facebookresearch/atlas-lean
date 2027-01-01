/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.BVAlgebra.DerivedBracket
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Range

import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Formal solutions of the Maurer–Cartan equation in dGBV algebras

Let `G` be a differential Batalin–Vilkovisky algebra (`MathlibExt.DGBVAlgebra`) over a commutative
semiring in which `2` and `3` are invertible. Assume the `dΔ`-condition
`(ker d ∩ ker Δ) ∩ (im d + im Δ) ⊆ im (d ∘ Δ)`
(the reverse inclusion always holds, `DGBVAlgebra.range_d_comp_delta_le`). Then every element
`φ₁` of degree `2` with `dφ₁ = Δφ₁ = 0` is the first term of a sequence `φ₀ = 0, φ₁, φ₂, …` of
`Δ`-closed elements of degree `2` solving the Maurer–Cartan equation order by order:
`2 dφₖ + ∑_{i + j = k} [φᵢ, φⱼ] = 0` for every `k`
(`DGBVAlgebra.exists_maurerCartan_seq`). In terms of the formal series `Φ = ∑ φₖ tᵏ`, this is the
equation `dΦ + ½ [Φ, Φ] = 0`.

The sequence is built one term at a time. At order `k`, the obstruction
`Oₖ = ∑_{i + j = k} [φᵢ, φⱼ]` is `Δ`-exact, since `[φᵢ, φⱼ] = -Δ(φᵢ φⱼ)` for `Δ`-closed `φᵢ` of even
degree, and `d`-closed (`DGBVAlgebra.d_obstruction`). For the latter, odd antisymmetry and the lower
order equations give `dOₖ = T`, where `T` is the sum of the `[φₐ, [φ_b, φ_c]]` over
`a + b + c = k`. The graded Jacobi identity and a reindexing of this triple sum give `3 • T = 0`, so
`T = 0` because multiplication by `3` is injective; this step needs no condition on `2`. By the
`dΔ`-condition, `-Oₖ = dΔz`, where `z` may be replaced by its component of degree `3`, and
`φₖ = ½ Δz` solves the equation of order `k`.

This is the recursion for a single seed `φ₁` of degree `2`, not the whole of Huybrechts'
Proposition 6.A.12 (which builds one solution `Φ ∈ 𝒜 ⊗ ℂ[H(𝒜)*]` over all of the cohomology);
convergence of the series, and the geometric setting where the `dΔ`-condition comes from the
`∂∂̄`-lemma, are not treated.

## Main declarations

* `MathlibExt.DGBVAlgebra.obstruction`, `DGBVAlgebra.d_obstruction` and
  `DGBVAlgebra.obstruction_mem_range_delta`.
* `MathlibExt.DGBVAlgebra.exists_maurerCartan_seq`.
* Brackets of elements of even degree: `DGBVAlgebra.bracket_comm_of_even`,
  `DGBVAlgebra.bracket_bracket_of_even`, `DGBVAlgebra.bracket_eq_neg_delta_mul`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Appendix 6.A.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Finset

namespace MathlibExt

namespace DGBVAlgebra

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] (G : DGBVAlgebra 𝒜)

/-! ### Brackets of elements of even degree -/

/-- The bracket is symmetric on elements of even degree. -/
theorem bracket_comm_of_even {m n : ℤ} (hm : Even m) (hn : Even n) {x y : A} (hx : x ∈ 𝒜 m)
    (hy : y ∈ 𝒜 n) : G.bracket x y = G.bracket y x := by
  rw [G.bracket_antisymm hx hy, Int.negOnePow_odd _ (hm.add_one.mul hn.add_one), Units.neg_smul,
    one_smul, neg_neg]

/-- `[u, y] = -[y, u]` for `u` of odd degree and any `y`, homogeneous or not. -/
theorem bracket_eq_neg_of_odd {p : ℤ} (hp : Odd p) {u y : A}
    (hu : u ∈ 𝒜 p) : G.bracket u y = -G.bracket y u := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous y =>
    rw [G.bracket_antisymm hu y.2, Int.negOnePow_even _ (Int.even_mul.2 (Or.inl hp.add_one)),
      one_smul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, neg_add]

/-- The Jacobi identity for two elements of even degree and any third element:
`[x, [y, z]] = -[z, [x, y]] - [y, [x, z]]`. -/
theorem bracket_bracket_of_even {m n : ℤ} (hm : Even m) (hn : Even n)
    {x y z : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 n) :
    G.bracket x (G.bracket y z) = -G.bracket z (G.bracket x y) - G.bracket y (G.bracket x z) := by
  rw [G.bracket_bracket hx hy, Int.negOnePow_odd _ (hm.add_one.mul hn.add_one), Units.neg_smul,
    one_smul, G.bracket_eq_neg_of_odd ((hm.add hn).sub_odd odd_one)
      (G.bracket_mem hx hy), sub_eq_add_neg]

/-- For `x` of even degree, `d[x, y] = [dx, y] - [x, dy]`. -/
theorem d_bracket_of_even {m : ℤ} (hm : Even m) {x : A} (hx : x ∈ 𝒜 m) (y : A) :
    G.d (G.bracket x y) = G.bracket (G.d x) y - G.bracket x (G.d y) := by
  rw [G.d_bracket hx, Int.negOnePow_even _ hm, one_smul]

/-- For `Δ`-closed `x` of even degree, `[x, y] = -Δ(x y)` when `Δy = 0`. -/
theorem bracket_eq_neg_delta_mul {m : ℤ} (hm : Even m) {x y : A} (hx : x ∈ 𝒜 m)
    (hΔx : G.delta x = 0) (hΔy : G.delta y = 0) : G.bracket x y = -G.delta (x * y) := by
  rw [G.bracket_eq hx, Int.negOnePow_even _ hm, one_smul, one_smul, hΔx, hΔy, mul_zero,
    zero_mul, zero_add, zero_sub]

/-! ### Triple sums over `a + b + c = k` -/

/-- The sum of `F a b c` over `a + b + c = k`, as an iterated sum over antidiagonals. -/
private def tripleSum (k : ℕ) (F : ℕ → ℕ → ℕ → A) : A :=
  ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.2, F p.1 q.1 q.2

private theorem tripleSum_eq_sigma (k : ℕ) (F : ℕ → ℕ → ℕ → A) :
    tripleSum k F = ∑ x ∈ (antidiagonal k).sigma fun p => antidiagonal p.2,
      F x.1.1 x.2.1 x.2.2 := by
  rw [tripleSum, sum_sigma]

private theorem tripleSum_swap (k : ℕ) (F : ℕ → ℕ → ℕ → A) :
    tripleSum k (fun a b c => F b a c) = tripleSum k F := by
  rw [tripleSum_eq_sigma, tripleSum_eq_sigma]
  refine sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a, m⟩, ⟨b, c⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, m⟩, ⟨b, c⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, m⟩, ⟨b, c⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, true_and, and_true]
    omega
  · rintro ⟨⟨a, m⟩, ⟨b, c⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, true_and, and_true]
    omega

private theorem tripleSum_cycle (k : ℕ) (F : ℕ → ℕ → ℕ → A) :
    tripleSum k (fun a b c => F c a b) = tripleSum k F := by
  -- swapping the last two indices reduces the cycle to `tripleSum_swap`
  calc tripleSum k (fun a b c => F c a b)
      _ = tripleSum k (fun a b c => F b a c) :=
        sum_congr rfl fun p _ => Nat.sum_antidiagonal_swap (f := fun q => F q.1 p.1 q.2)
      _ = tripleSum k F := tripleSum_swap k F

/-! ### The obstruction -/

/-- The obstruction of order `k` for a sequence `φ`: `∑_{i + j = k} [φᵢ, φⱼ]`. The Maurer–Cartan
equation of order `k` is `2 dφₖ + obstruction φ k = 0`. -/
def obstruction (φ : ℕ → A) (k : ℕ) : A :=
  ∑ p ∈ antidiagonal k, G.bracket (φ p.1) (φ p.2)

variable {G}

/-- The obstruction of order `k` only depends on the terms of order at most `k`. -/
theorem obstruction_congr {φ ψ : ℕ → A} {k : ℕ} (h : ∀ i ≤ k, φ i = ψ i) :
    G.obstruction φ k = G.obstruction ψ k :=
  sum_congr rfl fun p hp => by
    rw [mem_antidiagonal] at hp
    rw [h p.1 (by omega), h p.2 (by omega)]

/-- The obstruction of a sequence of degree `2` has degree `3`. -/
theorem obstruction_mem {φ : ℕ → A} (hφ : ∀ i, φ i ∈ 𝒜 2) (k : ℕ) :
    G.obstruction φ k ∈ 𝒜 3 :=
  Submodule.sum_mem _ fun _ _ => G.bracket_mem (hφ _) (hφ _)

/-- If `φ₀ = 0`, the obstructions of orders `0` and `1` vanish. -/
theorem obstruction_eq_zero_of_le_one {φ : ℕ → A} (h0 : φ 0 = 0) {k : ℕ} (hk : k ≤ 1) :
    G.obstruction φ k = 0 :=
  sum_eq_zero fun p hp => by
    rw [mem_antidiagonal] at hp
    rcases (by omega : p.1 = 0 ∨ p.2 = 0) with h | h <;> simp [h, h0]

/-- For `Δ`-closed `φᵢ` of degree `2`, the obstruction is `Δ`-exact:
`∑ [φᵢ, φⱼ] = Δ(-∑ φᵢ φⱼ)`. -/
theorem obstruction_eq_delta {φ : ℕ → A} (hφ : ∀ i, φ i ∈ 𝒜 2)
    (hΔ : ∀ i, G.delta (φ i) = 0) (k : ℕ) :
    G.obstruction φ k = G.delta (-∑ p ∈ antidiagonal k, φ p.1 * φ p.2) := by
  simp only [obstruction, map_neg, map_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => G.bracket_eq_neg_delta_mul even_two (hφ _) (hΔ _) (hΔ _)

/-- The obstruction of a `Δ`-closed sequence of degree `2` lies in the image of `Δ`. -/
theorem obstruction_mem_range_delta {φ : ℕ → A} (hφ : ∀ i, φ i ∈ 𝒜 2)
    (hΔ : ∀ i, G.delta (φ i) = 0) (k : ℕ) : G.obstruction φ k ∈ LinearMap.range G.delta :=
  ⟨_, (obstruction_eq_delta hφ hΔ k).symm⟩

/-- The obstruction of a `Δ`-closed sequence of degree `2` is `Δ`-closed. -/
theorem delta_obstruction {φ : ℕ → A} (hφ : ∀ i, φ i ∈ 𝒜 2)
    (hΔ : ∀ i, G.delta (φ i) = 0) (k : ℕ) : G.delta (G.obstruction φ k) = 0 := by
  rw [obstruction_eq_delta hφ hΔ, G.delta_delta]

/-- **The obstruction is `d`-closed.** Let `φ` be a sequence of elements of degree `2` with
`φ₀ = 0`, solving the Maurer–Cartan equations `2 dφⱼ + ∑_{a + b = j} [φₐ, φ_b] = 0` of all orders
`j < k`. If multiplication by `3` is injective on `A`, then `d (∑_{i + j = k} [φᵢ, φⱼ]) = 0`. No
condition on `2` is needed; the setting where `2` and `3` are invertible is a special case. (In the
proof, odd antisymmetry and the lower order equations give `dOₖ = T`, for the triple sum `T` of the
`[φₐ, [φ_b, φ_c]]`; the Jacobi identity gives `3 • T = 0`, hence `T = 0`.) -/
theorem d_obstruction (h3r : IsSMulRegular A (3 : R)) {φ : ℕ → A}
    (hφ : ∀ i, φ i ∈ 𝒜 2) (h0 : φ 0 = 0) {k : ℕ}
    (hMC : ∀ j < k, (2 : R) • G.d (φ j) + G.obstruction φ j = 0) :
    G.d (G.obstruction φ k) = 0 := by
  set T := ∑ p ∈ antidiagonal k, G.bracket (φ p.1) (G.obstruction φ p.2) with hT
  -- `dOₖ = ∑ 2 • [dφᵢ, φⱼ]`, by odd antisymmetry and reindexing
  have step1 : G.d (G.obstruction φ k) =
      ∑ p ∈ antidiagonal k, (2 : R) • G.bracket (G.d (φ p.1)) (φ p.2) := by
    have hterm : ∀ p ∈ antidiagonal k, G.d (G.bracket (φ p.1) (φ p.2)) =
        G.bracket (G.d (φ p.1)) (φ p.2) + G.bracket (G.d (φ p.2)) (φ p.1) := by
      intro p _
      rw [G.d_bracket_of_even even_two (hφ _),
        G.bracket_eq_neg_of_odd (by decide) (G.d_mem (hφ p.2)), sub_eq_add_neg]
    rw [obstruction, map_sum, sum_congr rfl hterm, sum_add_distrib,
      ← Nat.sum_antidiagonal_swap (f := fun p => G.bracket (G.d (φ p.2)) (φ p.1)),
      ← sum_add_distrib]
    exact sum_congr rfl fun p _ => (two_smul R _).symm
  -- each `2 • [dφᵢ, φⱼ]` is `[φⱼ, Oᵢ]`, by the lower order equations
  have step2 : ∀ p ∈ antidiagonal k, (2 : R) • G.bracket (G.d (φ p.1)) (φ p.2) =
      G.bracket (φ p.2) (G.obstruction φ p.1) := by
    intro p hp
    rw [mem_antidiagonal] at hp
    by_cases h2 : p.2 = 0
    · simp [h2, h0]
    have e1 : (2 : R) • G.d (φ p.1) = -G.obstruction φ p.1 :=
      eq_neg_of_add_eq_zero_left (hMC _ (by omega))
    rw [← LinearMap.smul_apply, ← map_smul, e1, map_neg, LinearMap.neg_apply,
      G.bracket_eq_neg_of_odd (by decide) (obstruction_mem hφ _), neg_neg]
  have hdT : G.d (G.obstruction φ k) = T := by
    rw [step1, sum_congr rfl step2, hT,
      ← Nat.sum_antidiagonal_swap (f := fun p => G.bracket (φ p.1) (G.obstruction φ p.2))]
    rfl
  -- `T` is the sum of `[φₐ, [φ_b, φ_c]]` over `a + b + c = k`, which vanishes by Jacobi
  have hTS : T = tripleSum k fun a b c => G.bracket (φ a) (G.bracket (φ b) (φ c)) := by
    simp only [hT, obstruction, map_sum, tripleSum]
  have e : tripleSum k (fun a b c => G.bracket (φ a) (G.bracket (φ b) (φ c))) =
      -tripleSum k (fun a b c => G.bracket (φ c) (G.bracket (φ a) (φ b))) -
        tripleSum k (fun a b c => G.bracket (φ b) (G.bracket (φ a) (φ c))) := by
    simp only [tripleSum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
      G.bracket_bracket_of_even even_two even_two (hφ _) (hφ _)
  rw [tripleSum_cycle (F := fun a b c => G.bracket (φ a) (G.bracket (φ b) (φ c))),
    tripleSum_swap (F := fun a b c => G.bracket (φ a) (G.bracket (φ b) (φ c))), ← hTS,
    eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at e
  have hT0 : T = 0 := by
    have h3 : (3 : R) • T = 0 := by
      rw [show (3 : R) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul, e]
    exact h3r (h3.trans (smul_zero _).symm)
  rw [hdT, hT0]

/-! ### Order-by-order solutions -/

/-- The reverse of the `dΔ`-condition always holds:
`im (d ∘ Δ) ⊆ (ker d ∩ ker Δ) ∩ (im d + im Δ)`. -/
theorem range_d_comp_delta_le :
    LinearMap.range (G.d ∘ₗ G.delta) ≤
      (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
        (LinearMap.range G.d ⊔ LinearMap.range G.delta) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨⟨G.d_d _, G.delta_d_delta z⟩, Submodule.mem_sup_left ⟨G.delta z, rfl⟩⟩

/-- A grade-preserving linear map `f` sends the degree-`n` component of `z` to `f z`, when `f z`
has degree `n`. -/
private theorem map_decompose_eq (f : A →ₗ[R] A) (hf : ∀ {n : ℤ} {x : A}, x ∈ 𝒜 n → f x ∈ 𝒜 n)
    {n : ℤ} {z : A} (hz : f z ∈ 𝒜 n) : f (DirectSum.decompose 𝒜 z n) = f z := by
  classical
  conv_rhs => rw [← DirectSum.decompose_of_mem_same 𝒜 hz, ← DirectSum.sum_support_decompose 𝒜 z]
  rw [map_sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  rw [sum_eq_single n]
  · exact (DirectSum.decompose_of_mem_same 𝒜 (hf (SetLike.coe_mem _))).symm
  · intro i _ hin
    exact DirectSum.decompose_of_mem_ne 𝒜 (hf (SetLike.coe_mem _)) hin
  · intro hn
    simp [DFinsupp.notMem_support_iff.1 hn]

variable (G) in
/-- A sequence `φ` solves the Maurer–Cartan equations up to order `N`, with `φ₀ = 0`, `φ₁ = φ₁`,
and all terms `Δ`-closed of degree `2`. -/
private def IsPartialSolution (φ₁ : A) (N : ℕ) (φ : ℕ → A) : Prop :=
  φ 0 = 0 ∧ φ 1 = φ₁ ∧ (∀ i, φ i ∈ 𝒜 2) ∧ (∀ i, G.delta (φ i) = 0) ∧
    ∀ k ≤ N, (2 : R) • G.d (φ k) + G.obstruction φ k = 0

private theorem exists_extend [Invertible (2 : R)] [Invertible (3 : R)]
    (hdΔ : (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta) ≤ LinearMap.range (G.d ∘ₗ G.delta))
    {φ₁ : A} {N : ℕ} (hN : 1 ≤ N) {φ : ℕ → A}
    (hφ : IsPartialSolution G φ₁ N φ) :
    ∃ x, IsPartialSolution G φ₁ (N + 1) (Function.update φ (N + 1) x) := by
  obtain ⟨h0, h1, hgr, hΔ, hMC⟩ := hφ
  set O := G.obstruction φ (N + 1) with hO
  have hdO : G.d O = 0 :=
    d_obstruction ((isUnit_of_invertible (3 : R)).isSMulRegular A) hgr h0
      fun j hj => hMC j (by omega)
  -- `-O = Δ(∑ φᵢ φⱼ)` has degree `3` and lies in the left side of the `dΔ`-condition
  have hOP : -O = G.delta (∑ p ∈ antidiagonal (N + 1), φ p.1 * φ p.2) := by
    rw [hO, obstruction_eq_delta hgr hΔ, map_neg, neg_neg]
  have hO3 : -O ∈ 𝒜 3 := by
    have h4 : ∑ p ∈ antidiagonal (N + 1), φ p.1 * φ p.2 ∈ 𝒜 (2 + 2) :=
      Submodule.sum_mem _ fun _ _ => SetLike.mul_mem_graded (hgr _) (hgr _)
    have := G.delta_mem h4
    rwa [show (2 : ℤ) + 2 - 1 = 3 by norm_num, ← hOP] at this
  have hmem : -O ∈ (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta) :=
    ⟨⟨show G.d (-O) = 0 by rw [map_neg, hdO, neg_zero],
      show G.delta (-O) = 0 by rw [hOP, G.delta_delta]⟩,
      Submodule.mem_sup_right ⟨_, hOP.symm⟩⟩
  obtain ⟨z, hz⟩ := hdΔ hmem
  have hz'3 : (DirectSum.decompose 𝒜 z 3 : A) ∈ 𝒜 3 := SetLike.coe_mem _
  have hz' := map_decompose_eq (𝒜 := 𝒜) (G.d ∘ₗ G.delta) (fun {n x} hx => by
      have := G.d_mem (G.delta_mem hx); rwa [sub_add_cancel] at this)
    (n := 3) (z := z) (by rw [hz]; exact hO3)
  rw [hz] at hz'
  set z' : A := (DirectSum.decompose 𝒜 z 3 : A)
  refine ⟨⅟(2 : R) • G.delta z', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), h0]
  · rw [Function.update_of_ne (by omega), h1]
  · intro i
    rcases eq_or_ne i (N + 1) with rfl | hi
    · rw [Function.update_self]
      exact Submodule.smul_mem _ _ (G.delta_mem hz'3)
    · rw [Function.update_of_ne hi]
      exact hgr i
  · intro i
    rcases eq_or_ne i (N + 1) with rfl | hi
    · rw [Function.update_self, map_smul, G.delta_delta, smul_zero]
    · rw [Function.update_of_ne hi]
      exact hΔ i
  · intro k hk
    rcases eq_or_ne k (N + 1) with rfl | hk'
    · have hOeq : G.obstruction (Function.update φ (N + 1) (⅟(2 : R) • G.delta z')) (N + 1) =
          O := by
        refine sum_congr rfl fun p hp => ?_
        rw [mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, Function.update_of_ne (by omega), h0]
          simp
        by_cases hp2 : p.2 = 0
        · rw [hp2, Function.update_of_ne (by omega : (0 : ℕ) ≠ N + 1), h0]
          simp
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hdz : G.d (G.delta z') = -O := hz'
      rw [hOeq, Function.update_self, map_smul, smul_smul, mul_invOf_self, one_smul, hdz,
        neg_add_cancel]
    · have hagree : ∀ i ≤ k, Function.update φ (N + 1) (⅟(2 : R) • G.delta z') i = φ i :=
        fun i hi => Function.update_of_ne (by omega) _ _
      rw [obstruction_congr hagree, hagree k le_rfl]
      exact hMC k (by omega)

/-- **Order-by-order solutions of the Maurer–Cartan equation.** Let `G` be a dGBV algebra over a
commutative semiring in which `2` and `3` are invertible, which satisfies the `dΔ`-condition
`(ker d ∩ ker Δ) ∩ (im d + im Δ) ⊆ im (d ∘ Δ)`. Let
`φ₁` be of degree `2` with `dφ₁ = 0` and `Δφ₁ = 0`. Then there is a sequence `φ` with `φ₀ = 0`,
first term `φ₁`, all terms `Δ`-closed of degree `2`, solving the Maurer–Cartan equation
`2 dφₖ + ∑_{i + j = k} [φᵢ, φⱼ] = 0` of every order `k`. -/
theorem exists_maurerCartan_seq [Invertible (2 : R)] [Invertible (3 : R)]
    (hdΔ : (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta) ≤ LinearMap.range (G.d ∘ₗ G.delta))
    {φ₁ : A} (hφ₁ : φ₁ ∈ 𝒜 2) (hd : G.d φ₁ = 0)
    (hΔ : G.delta φ₁ = 0) :
    ∃ φ : ℕ → A, φ 0 = 0 ∧ φ 1 = φ₁ ∧ (∀ k, φ k ∈ 𝒜 2) ∧ (∀ k, G.delta (φ k) = 0) ∧
      ∀ k, (2 : R) • G.d (φ k) + G.obstruction φ k = 0 := by
  classical
  -- the partial solution `0, φ₁, 0, 0, …` of order `1`
  have hinit : IsPartialSolution G φ₁ 1 (Function.update 0 1 φ₁) := by
    have h0 : Function.update (0 : ℕ → A) 1 φ₁ 0 = 0 := by simp
    refine ⟨h0, by simp, fun i => ?_, fun i => ?_, fun k hk => ?_⟩
    · rcases eq_or_ne i 1 with rfl | hi
      · simpa using hφ₁
      · simp [Function.update_of_ne hi]
    · rcases eq_or_ne i 1 with rfl | hi
      · simpa using hΔ
      · simp [Function.update_of_ne hi]
    · rw [obstruction_eq_zero_of_le_one h0 hk, add_zero]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp
      · simp [hd]
  -- extend one order at a time
  let s : ∀ n : ℕ, {φ : ℕ → A // IsPartialSolution G φ₁ (n + 1) φ} := fun n =>
    Nat.rec ⟨_, hinit⟩ (fun n ψ => ⟨_, (exists_extend hdΔ (by omega) ψ.2).choose_spec⟩) n
  have hs : ∀ n m, m ≤ n → ∀ k ≤ m + 1, (s n).1 k = (s m).1 k := by
    intro n
    induction n with
    | zero => intro m hm k _; rw [Nat.le_zero.1 hm]
    | succ n ih =>
      intro m hm k hk
      rcases eq_or_ne m (n + 1) with rfl | hm'
      · rfl
      · change Function.update (s n).1 (n + 1 + 1) _ k = _
        rw [Function.update_of_ne (by omega)]
        exact ih m (by omega) k hk
  refine ⟨fun k => (s k).1 k, (s 0).2.1, (s 1).2.2.1, fun k => (s k).2.2.2.1 k,
    fun k => (s k).2.2.2.2.1 k, fun k => ?_⟩
  have hagree : ∀ i ≤ k, (fun k => (s k).1 k) i = (s k).1 i :=
    fun i hi => (hs k i hi i (by omega)).symm
  rw [obstruction_congr hagree]
  exact (s k).2.2.2.2.2 k (by omega)

end DGBVAlgebra

end MathlibExt
