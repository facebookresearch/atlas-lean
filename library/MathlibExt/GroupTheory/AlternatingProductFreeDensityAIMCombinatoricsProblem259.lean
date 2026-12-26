/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import MathlibExt.Algebra.Group.ProductFree
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Product-free subsets of alternating groups have density o(1) (AIM additive comb., Problem 4.3)

AIM workshop Recent trends in additive combinatorics, Problem 4.3 (V. Sós): let `P` be a
product-free subset of a group `G` with `|G| = n` (the list prints 'an abelian group', then turns to
`G = Aₙ`). How large can `P` be? Green conjectures that for `G = Aₙ` one has `|P| = o(|Aₙ|)`.

Green's conjecture is the formalized part; the open-ended 'how large can `P` be' for general groups
is not formalized.

## Main declarations

* `productFreeAlternatingDensityTendsToZero`: Green's conjecture, stated with MathlibExt's
  `Set.IsProductFree` inside `alternatingGroup (Fin n)`.
* `productFreeAlternatingDensityTendsToZero_holds`: the conjecture holds.

## Proof

The proof follows Gowers' quasirandomness argument, with real functions on a finite group `G`,
viewed in `EuclideanSpace ℝ G`, and right translations `f ↦ (x ↦ f (x * g))`.

* Spectral bound: if every nonzero subspace of functions with sum zero that is stable under right
  translations has dimension at least `m`, then every product-free `A ⊆ G` satisfies
  `|A| ^ 3 * m ≤ |G| ^ 3`. The centred convolution operator
  `T f (x) = ∑ a ∈ A, f (a⁻¹ * x) - (|A| / |G|) * ∑ y, f y` commutes with right translations and
  kills constants; each eigenspace of `Tᵀ T` for a positive eigenvalue `λ` is such a subspace, and
  Bessel's inequality bounds `λ` times its dimension by `|G| * |A|`. Hence
  `‖T f‖ ^ 2 * m ≤ |G| * |A| * ‖f‖ ^ 2`, and the Cauchy–Schwarz inequality applied to
  `⟪1_A, T 1_A⟫ = -|A| ^ 3 / |G|` (product-freeness) gives the bound.
* Dimension bound for `Aₙ` (`5 ≤ n`): `(ℤ/2)^k`, as `Fin k → Equiv.Perm (Fin 2)`, maps
  injectively into `Equiv.Perm (Fin n)` for `2 * k ≤ n`, and its even part, of order at least
  `2 ^ (k - 1)`, into `Aₙ`. On a subspace `W` as above, these commuting involutions act by
  symmetric operators, so `W` splits into at most `dim W` nonzero joint eigenspaces, each with a
  character into `{±1}`. If the group had more than `2 ^ dim W` elements, a nontrivial element
  would act trivially on `W`; the elements acting trivially form a normal subgroup, which is then
  all of `Aₙ` by simplicity, forcing `W` to consist of constants, so `W = 0`. Thus
  `dim W ≥ n / 2 - 1`, and product-free subsets of `Aₙ` have density at most `(n / 2 - 1)^{-1/3}`.

## References

AIM workshop Recent trends in additive combinatorics (2004), problem list collected by E. Croot and
V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 4.3 (V. Sós; conjecture of
B. Green); resolution: W. T. Gowers, Quasirandom groups, Combin. Probab. Comput. 17 (2008),
363-387, arXiv:0710.3877; S. Eberhard, Product mixing in the alternating group, Discrete Anal.
2016:2; P. Keevash, N. Lifshitz and D. Minzer, On the largest product-free subsets of the
alternating groups, Invent. Math. 237 (2024), 1329-1375, arXiv:2205.15191.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259Wanted

/-- Green's conjecture (AIM, Recent trends in additive combinatorics, Problem 4.3): a product-free
subset `P` of the alternating group `Aₙ` (no `a, b ∈ P` with `a b ∈ P`, `Set.IsProductFree` of
MathlibExt) has `|P| = o(|Aₙ|)`. -/
def productFreeAlternatingDensityTendsToZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Set (alternatingGroup (Fin n)),
    P.IsProductFree → (P.ncard : ℝ) ≤ ε * Nat.card (alternatingGroup (Fin n))

end MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259Wanted

end

namespace MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259Wanted

section Proof

open Module

variable {G : Type*} [Group G] [Fintype G]

/-- Right translation by `g`: `f ↦ (x ↦ f (x * g))`. -/
private noncomputable def rt (g : G) : EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G where
  toFun f := WithLp.toLp 2 (fun x => f (x * g))
  map_add' f h := by ext x; simp
  map_smul' c f := by ext x; simp

omit [Fintype G] in
@[simp] private lemma rt_apply (g : G) (f : EuclideanSpace ℝ G) (x : G) :
    rt g f x = f (x * g) := rfl

omit [Group G] in
private lemma inner_eq (f h : EuclideanSpace ℝ G) : inner ℝ f h = ∑ x, f x * h x := by
  simp [PiLp.inner_apply, mul_comm]

/-- The centred convolution operator
`f ↦ (x ↦ ∑ a ∈ A, f (a⁻¹ * x) - (|A| / |G|) * ∑ y, f y)`. -/
private noncomputable def opT (A : Finset G) : EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G where
  toFun f := WithLp.toLp 2 (fun x => ∑ a ∈ A, f (a⁻¹ * x) -
    (A.card / Fintype.card G : ℝ) * ∑ y, f y)
  map_add' f h := by ext x; simp [Finset.sum_add_distrib]; ring
  map_smul' c f := by ext x; simp [mul_sub, Finset.mul_sum, mul_left_comm]

/-- The transpose of `opT A`: `f ↦ (x ↦ ∑ a ∈ A, f (a * x) - (|A| / |G|) * ∑ y, f y)`. -/
private noncomputable def opT2 (A : Finset G) : EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G where
  toFun f := WithLp.toLp 2 (fun x => ∑ a ∈ A, f (a * x) -
    (A.card / Fintype.card G : ℝ) * ∑ y, f y)
  map_add' f h := by ext x; simp [Finset.sum_add_distrib]; ring
  map_smul' c f := by ext x; simp [mul_sub, Finset.mul_sum, mul_left_comm]

@[simp] private lemma opT_apply (A : Finset G) (f : EuclideanSpace ℝ G) (x : G) :
    opT A f x = ∑ a ∈ A, f (a⁻¹ * x) - (A.card / Fintype.card G : ℝ) * ∑ y, f y := rfl

@[simp] private lemma opT2_apply (A : Finset G) (f : EuclideanSpace ℝ G) (x : G) :
    opT2 A f x = ∑ a ∈ A, f (a * x) - (A.card / Fintype.card G : ℝ) * ∑ y, f y := rfl

private lemma inner_opT (A : Finset G) (f h : EuclideanSpace ℝ G) :
    inner ℝ (opT A f) h = inner ℝ f (opT2 A h) := by
  have key : ∑ x, (∑ a ∈ A, f (a⁻¹ * x)) * h x = ∑ y, f y * ∑ a ∈ A, h (a * y) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ (fun x => by simp)
  simp only [inner_eq, opT_apply, opT2_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, key]
  congr 1
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma rt_opT (A : Finset G) (g : G) (f : EuclideanSpace ℝ G) :
    rt g (opT A f) = opT A (rt g f) := by
  ext x
  simp only [rt_apply, opT_apply, mul_assoc]
  congr 2
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ (fun y => by simp)

private lemma rt_opT2 (A : Finset G) (g : G) (f : EuclideanSpace ℝ G) :
    rt g (opT2 A f) = opT2 A (rt g f) := by
  ext x
  simp only [rt_apply, opT2_apply, mul_assoc]
  congr 2
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ (fun y => by simp)

private lemma opT_one (A : Finset G) : opT A (WithLp.toLp 2 fun _ => (1 : ℝ)) = 0 := by
  ext x
  have : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp

private lemma norm_opT2_single_sq [DecidableEq G] (A : Finset G) (y : G) :
    inner ℝ (opT2 A (EuclideanSpace.single y (1 : ℝ)))
      (opT2 A (EuclideanSpace.single y (1 : ℝ))) ≤ A.card := by
  have hN : (0 : ℝ) < Fintype.card G := by positivity
  have key : ∀ x, ∑ a ∈ A, EuclideanSpace.single y (1 : ℝ) (a * x) =
      if y * x⁻¹ ∈ A then 1 else 0 := by
    intro x
    rw [← Finset.sum_ite_eq' A (y * x⁻¹) (fun _ => (1 : ℝ))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [EuclideanSpace.single, PiLp.single_apply]
    congr 1
    exact propext (by constructor <;> intro h <;> subst h <;> group)
  have hsum : ∑ y', EuclideanSpace.single y (1 : ℝ) y' = 1 := by
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hcard : ∑ x : G, (if y * x⁻¹ ∈ A then (1 : ℝ) else 0) = A.card := by
    rw [Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft y)) _
      (fun z => if z ∈ A then 1 else 0) (fun x => by simp)]
    simp
  set c : ℝ := A.card / Fintype.card G with hc
  have hc0 : 0 ≤ c := by positivity
  have hcN : (Fintype.card G : ℝ) * c ^ 2 = A.card * c := by
    rw [hc]; field_simp
  have hpt : ∀ x : G, ((if y * x⁻¹ ∈ A then (1 : ℝ) else 0) - c * 1) *
      ((if y * x⁻¹ ∈ A then (1 : ℝ) else 0) - c * 1) =
      (if y * x⁻¹ ∈ A then (1 : ℝ) else 0) * (1 - 2 * c) + c ^ 2 := by
    intro x; split_ifs <;> ring
  simp only [inner_eq, opT2_apply, key, hsum, hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hcard,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc]
  nlinarith

/-- Bessel's inequality: for an orthonormal family `u`, `∑ l, ‖opT A (u l)‖ ^ 2 ≤ |G| * |A|`. -/
private lemma sum_inner_opT_le (A : Finset G) {r : ℕ} (u : Fin r → EuclideanSpace ℝ G)
    (hu : Orthonormal ℝ u) :
    ∑ l, inner ℝ (opT A (u l)) (opT A (u l)) ≤ Fintype.card G * A.card := by
  classical
  calc ∑ l, inner ℝ (opT A (u l)) (opT A (u l))
      = ∑ l, ∑ y, inner ℝ (u l) (opT2 A (EuclideanSpace.single y (1 : ℝ))) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner_eq]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← inner_opT, EuclideanSpace.inner_single_right, sq]
        simp
    _ = ∑ y, ∑ l, ‖inner ℝ (u l) (opT2 A (EuclideanSpace.single y (1 : ℝ)))‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ y : G, ‖opT2 A (EuclideanSpace.single y (1 : ℝ))‖ ^ 2 :=
        Finset.sum_le_sum fun y _ => hu.sum_inner_products_le _
    _ ≤ ∑ y : G, (A.card : ℝ) := Finset.sum_le_sum fun y _ => by
        rw [← real_inner_self_eq_norm_sq]
        exact norm_opT2_single_sq A y
    _ = _ := by simp

/-- If every nonzero subspace of functions with sum zero that is stable under right translations
has dimension at least `m`, then `‖opT A f‖ ^ 2 * m ≤ |G| * |A| * ‖f‖ ^ 2`. -/
private lemma inner_opT_self_le (m : ℕ)
    (hm : ∀ W : Submodule ℝ (EuclideanSpace ℝ G), W ≠ ⊥ → (∀ g, ∀ f ∈ W, rt g f ∈ W) →
      (∀ f ∈ W, ∑ x, f x = 0) → m ≤ finrank ℝ W)
    (A : Finset G) (f : EuclideanSpace ℝ G) :
    inner ℝ (opT A f) (opT A f) * m ≤ Fintype.card G * A.card * inner ℝ f f := by
  set S := opT2 A ∘ₗ opT A with hSdef
  have hSi : ∀ u v, inner ℝ (S u) v = inner ℝ (opT A v) (opT A u) := fun u v => by
    simp only [hSdef, LinearMap.comp_apply]
    rw [real_inner_comm, ← inner_opT]
  have hS : S.IsSymmetric := fun u v => by
    rw [hSi, real_inner_comm, ← hSi, real_inner_comm]
  have hev : ∀ μ : ℝ, ∀ v, v ≠ 0 → S v = μ • v → μ * m ≤ Fintype.card G * A.card := by
    intro μ v hv hSv
    rcases le_or_gt μ 0 with hμ | hμ
    · have : (0 : ℝ) ≤ Fintype.card G * A.card := by positivity
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    set W := Module.End.eigenspace S μ with hWdef
    have hvW : v ∈ W := Module.End.mem_eigenspace_iff.mpr hSv
    have hWbot : W ≠ ⊥ := (Submodule.ne_bot_iff W).mpr ⟨v, hvW, hv⟩
    have hWinv : ∀ g, ∀ f ∈ W, rt g f ∈ W := by
      intro g f hf
      rw [Module.End.mem_eigenspace_iff] at hf ⊢
      simp only [hSdef, LinearMap.comp_apply] at hf ⊢
      rw [← rt_opT, ← rt_opT2, hf, map_smul]
    have hWmean : ∀ f ∈ W, ∑ x, f x = 0 := by
      intro f hf
      rw [Module.End.mem_eigenspace_iff] at hf
      have h1 := hSi f (WithLp.toLp 2 fun _ => (1 : ℝ))
      rw [opT_one, inner_zero_left, hf, real_inner_smul_left] at h1
      have h2 : inner ℝ f (WithLp.toLp 2 fun _ => (1 : ℝ)) = ∑ x, f x := by simp [inner_eq]
      rw [h2] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hμ.ne'
      · exact h
    have hmW := hm W hWbot hWinv hWmean
    set b := stdOrthonormalBasis ℝ W
    have horth : Orthonormal ℝ (fun l => (b l : EuclideanSpace ℝ G)) :=
      b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have hsum := sum_inner_opT_le A _ horth
    have hl : ∀ l, inner ℝ (opT A (b l)) (opT A (b l)) = μ := by
      intro l
      rw [← hSi, Module.End.mem_eigenspace_iff.mp (b l).2, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have : ‖(b l : EuclideanSpace ℝ G)‖ = 1 := horth.1 l
      rw [this]; ring
    simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc μ * m ≤ μ * finrank ℝ W := mul_le_mul_of_nonneg_left (by exact_mod_cast hmW) hμ.le
      _ ≤ _ := by linarith
  set e := hS.eigenvectorBasis (n := finrank ℝ (EuclideanSpace ℝ G)) rfl
  set ev := hS.eigenvalues (n := finrank ℝ (EuclideanSpace ℝ G)) rfl
  have hSe : ∀ i, S (e i) = ev i • e i := fun i => by
    convert hS.apply_eigenvectorBasis rfl i using 2
  have he : ∀ i, ev i * m ≤ Fintype.card G * A.card := fun i =>
    hev _ (e i) (e.orthonormal.ne_zero i) (hSe i)
  have h1 : inner ℝ (S f) f = ∑ i, ev i * inner ℝ f (e i) ^ 2 := by
    rw [← e.sum_inner_mul_inner (S f) f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS, hSe i,
      real_inner_smul_right, real_inner_comm (e i) f]
    ring
  have h2 : inner ℝ f f = ∑ i, inner ℝ f (e i) ^ 2 := by
    rw [← e.sum_inner_mul_inner f f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (e i) f]
    ring
  rw [← hSi f f, h1, h2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [he i, sq_nonneg (inner ℝ f (e i))]

/-- Gowers' bound: under the same hypothesis on `m`, a product-free `A` satisfies
`|A| ^ 3 * m ≤ |G| ^ 3`. -/
private lemma card_pow_three_mul_le (m : ℕ)
    (hm : ∀ W : Submodule ℝ (EuclideanSpace ℝ G), W ≠ ⊥ → (∀ g, ∀ f ∈ W, rt g f ∈ W) →
      (∀ f ∈ W, ∑ x, f x = 0) → m ≤ finrank ℝ W)
    (A : Finset G) (hA : (A : Set G).IsProductFree) :
    (A.card : ℝ) ^ 3 * m ≤ (Fintype.card G : ℝ) ^ 3 := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  have hN : 0 < N := by positivity
  set a : ℝ := (A.card : ℝ) with hadef
  set u : EuclideanSpace ℝ G := WithLp.toLp 2 fun x => if x ∈ A then 1 else 0 with hudef
  have hsumu : ∑ x, u x = a := by simp [hudef, hadef]
  have huu : inner ℝ u u = a := by
    rw [inner_eq, ← hsumu]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hudef, PiLp.toLp_apply]
    split_ifs <;> ring
  have hI : inner ℝ u (opT A u) = -(a / N * a * a) := by
    have hzero : ∀ x ∈ A, ∑ b ∈ A, u (b⁻¹ * x) = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun b hb => ?_
      have : b⁻¹ * x ∉ A := fun h => hA b hb (b⁻¹ * x) h (by simpa using hx)
      simp [hudef, this]
    rw [inner_eq]
    calc ∑ x, u x * opT A u x = ∑ x, u x * (-(a / N * a)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ A
          · rw [opT_apply, hzero x hx, hsumu]; ring
          · simp [hudef, hx]
      _ = _ := by rw [← Finset.sum_mul, hsumu]; ring
  have hCS := real_inner_mul_inner_self_le u (opT A u)
  have hb := inner_opT_self_le m hm A u
  rw [hI, huu] at hCS
  rw [huu] at hb
  have ha0 : 0 ≤ a := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have key : a ^ 6 * m ≤ N ^ 3 * a ^ 3 := by
    have h1 : (a / N * a * a) ^ 2 * m ≤ a * (N * a * a) := by
      calc (a / N * a * a) ^ 2 * m = (-(a / N * a * a) * -(a / N * a * a)) * m := by ring
        _ ≤ (a * inner ℝ (opT A u) (opT A u)) * m := mul_le_mul_of_nonneg_right hCS hm0
        _ = a * (inner ℝ (opT A u) (opT A u) * m) := by ring
        _ ≤ a * (N * a * a) := mul_le_mul_of_nonneg_left hb ha0
    have h2 : (a / N * a * a) ^ 2 * N ^ 2 = a ^ 6 := by field_simp
    nlinarith [sq_nonneg N]
  rcases ha0.eq_or_lt with h | h
  · rw [← h, zero_pow (by norm_num), zero_mul]
    positivity
  · have h3 : 0 < a ^ 3 := by positivity
    nlinarith

omit [Fintype G] in
private lemma rt_mul (a b : G) (f : EuclideanSpace ℝ G) : rt (a * b) f = rt a (rt b f) := by
  ext x; simp [mul_assoc]

omit [Fintype G] in
private lemma rt_one (f : EuclideanSpace ℝ G) : rt 1 f = f := by
  ext x; simp

private lemma inner_rt (g : G) (f h : EuclideanSpace ℝ G) :
    inner ℝ (rt g f) h = inner ℝ f (rt g⁻¹ h) := by
  simp only [inner_eq, rt_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun x => by simp)

private lemma eq_bot_of_forall_rt (W : Submodule ℝ (EuclideanSpace ℝ G))
    (hmean : ∀ f ∈ W, ∑ x, f x = 0) (h : ∀ g, ∀ f ∈ W, rt g f = f) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hc : ∀ x, f x = f 1 := fun x => by
    simpa using congrArg (fun F : EuclideanSpace ℝ G => F 1) (h x f hf)
  have hs : ∑ x, f x = Fintype.card G * f 1 := by simp [hc]
  rw [hmean f hf] at hs
  have h1 : f 1 = 0 := (mul_eq_zero.mp hs.symm).resolve_left (by positivity)
  ext x
  simp [hc x, h1]

/-- If every normal subgroup of `G` is `⊥` or `⊤`, a group `H` of exponent `2` embedded in `G`
has at most `2 ^ dim W` elements, for every nonzero subspace `W` of functions with sum zero that is
stable under right translations. -/
private lemma card_le_two_pow_finrank
    (hsimple : ∀ K : Subgroup G, K.Normal → K = ⊥ ∨ K = ⊤)
    {H : Type*} [Group H] [Finite H] (hH : ∀ h : H, h * h = 1) (ψ : H →* G)
    (hψ : Function.Injective ψ) (W : Submodule ℝ (EuclideanSpace ℝ G)) (hW : W ≠ ⊥)
    (hinv : ∀ g, ∀ f ∈ W, rt g f ∈ W) (hmean : ∀ f ∈ W, ∑ x, f x = 0) :
    Nat.card H ≤ 2 ^ finrank ℝ W := by
  classical
  have := Fintype.ofFinite H
  have hker : ∀ h : H, (∀ f ∈ W, rt (ψ h) f = f) → h = 1 := by
    intro h hh
    by_contra hne
    let K : Subgroup G :=
      { carrier := {g | ∀ f ∈ W, rt g f = f}
        mul_mem' := fun {a b} ha hb f hf => by rw [rt_mul, hb f hf, ha f hf]
        one_mem' := fun f _ => rt_one f
        inv_mem' := fun {a} ha f hf => by
          have h1 := ha _ (hinv a⁻¹ f hf)
          rw [← rt_mul, mul_inv_cancel, rt_one] at h1
          exact h1.symm }
    have hK : K.Normal := ⟨fun g hg x f hf => by
      rw [rt_mul, rt_mul, hg _ (hinv _ f hf), ← rt_mul, mul_inv_cancel, rt_one]⟩
    rcases hsimple K hK with hK' | hK'
    · have hmem : ψ h ∈ K := hh
      rw [hK', Subgroup.mem_bot] at hmem
      exact hne (hψ (hmem.trans ψ.map_one.symm))
    · refine hW (eq_bot_of_forall_rt W hmean fun g => ?_)
      have hg : g ∈ K := by rw [hK']; trivial
      exact hg
  have hinvH : ∀ x : H, x⁻¹ = x := fun x => (eq_inv_of_mul_eq_one_left (hH x)).symm
  have hcommH : ∀ a b : H, a * b = b * a := fun a b => by
    rw [← hinvH (a * b), mul_inv_rev, hinvH, hinvH]
  let T : H → Module.End ℝ W := fun h => (rt (ψ h)).restrict (p := W) (q := W) (hinv (ψ h))
  have hTv : ∀ h (v : W), (T h v : EuclideanSpace ℝ G) = rt (ψ h) v := fun h v => rfl
  have hTmul : ∀ a b (v : W), T (a * b) v = T a (T b v) := fun a b v =>
    Subtype.ext (by simp only [hTv, map_mul, rt_mul])
  have hTone : ∀ v : W, T 1 v = v := fun v => Subtype.ext (by simp only [hTv, map_one, rt_one])
  have hsym : ∀ h, (T h).IsSymmetric := fun h u v => by
    simp only [Submodule.coe_inner, hTv, inner_rt, ← map_inv, hinvH]
  have hcomm : Pairwise (Function.onFun Commute T) := fun a b _ => by
    refine LinearMap.ext fun v => ?_
    simp only [mul_apply_eq_comp, ← hTmul, hcommH a b]
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hsym hcomm
  set F : (H → ℝ) → Submodule ℝ W := fun γ => ⨅ j, Module.End.eigenspace (T j) (γ j) with hFdef
  have hind : iSupIndep F := hI.submodule_iSupIndep
  have htop : iSup F = ⊤ := hI.submodule_iSup_eq_top
  let := hind.fintypeNeBotOfFiniteDimensional
  have hX := hind.subtype_ne_bot_le_finrank
  have hmemF : ∀ γ (v : W), v ∈ F γ → ∀ j, T j v = γ j • v := fun γ v hv j =>
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv j)
  have hchar : ∀ γ : H → ℝ, F γ ≠ ⊥ → (∀ a b, γ (a * b) = γ a * γ b) ∧ γ 1 = 1 := by
    intro γ hγ
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hγ
    refine ⟨fun a b => smul_left_injective ℝ hv0 ?_, smul_left_injective ℝ hv0 ?_⟩
    · change γ (a * b) • v = (γ a * γ b) • v
      rw [← hmemF γ v hv, hTmul, hmemF γ v hv b, map_smul, hmemF γ v hv a, smul_smul, mul_comm]
    · change γ 1 • v = (1 : ℝ) • v
      rw [← hmemF γ v hv, hTone, one_smul]
  by_contra hlt'
  have hlt := not_le.mp hlt'
  let Φ : H → ({γ // F γ ≠ ⊥} → Bool) := fun h γ => decide (γ.1 h = 1)
  have hcard : Fintype.card ({γ // F γ ≠ ⊥} → Bool) < Fintype.card H := by
    rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card (α := H)]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hX) hlt
  obtain ⟨h1, h2, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
  have hsq : ∀ γ : H → ℝ, F γ ≠ ⊥ → ∀ a, γ a = 1 ∨ γ a = -1 := fun γ hγ a => by
    have := (hchar γ hγ).1 a a
    rw [hH, (hchar γ hγ).2] at this
    exact mul_self_eq_one_iff.mp this.symm
  have hfix : ∀ γ : H → ℝ, F γ ≠ ⊥ → γ (h1 * h2) = 1 := by
    intro γ hγ
    have he := congrFun hΦ ⟨γ, hγ⟩
    simp only [Φ] at he
    have hiff : γ h1 = 1 ↔ γ h2 = 1 := decide_eq_decide.mp he
    have h12 : γ h1 = γ h2 := by
      rcases hsq γ hγ h1 with ha | ha
      · rw [ha, hiff.mp ha]
      · rcases hsq γ hγ h2 with hb | hb
        · exact absurd (hiff.mpr hb) (by rw [ha]; norm_num)
        · rw [ha, hb]
    rw [(hchar γ hγ).1, ← h12, ← (hchar γ hγ).1, hH, (hchar γ hγ).2]
  have hTid : ∀ v : W, T (h1 * h2) v = v := by
    intro v
    have hv : v ∈ iSup F := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction F (motive := fun v => T (h1 * h2) v = v) hv
      (fun γ x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy])
    by_cases hγ : F γ = ⊥
    · rw [hγ, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    · rw [hmemF γ x hx, hfix γ hγ, one_smul]
  have h12 : h1 * h2 = 1 := hker _ fun f hf => congrArg Subtype.val (hTid ⟨f, hf⟩)
  exact hne (by rw [← hinvH h2]; exact eq_inv_of_mul_eq_one_left h12)

/-- For `2 * k ≤ n`, a subgroup of `(ℤ/2)^k` of order at least `2 ^ (k - 1)` embeds in `Aₙ`. -/
private lemma exists_hom_alternating (n k : ℕ) (hk : 2 * k ≤ n) :
    ∃ (H : Subgroup (Fin k → Equiv.Perm (Fin 2))) (ψ : H →* alternatingGroup (Fin n)),
      Function.Injective ψ ∧ 2 ^ k ≤ 2 * Nat.card H := by
  have hcard : Fintype.card (Σ _ : Fin k, Fin 2) ≤ Fintype.card (Fin n) := by
    simp; omega
  let ι : (Σ _ : Fin k, Fin 2) ↪ Fin n :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let ψ0 : (Fin k → Equiv.Perm (Fin 2)) →* Equiv.Perm (Fin n) :=
    (Equiv.Perm.viaEmbeddingHom ι).comp (Equiv.Perm.sigmaCongrRightHom fun _ : Fin k => Fin 2)
  have hψ0 : Function.Injective ψ0 :=
    (Equiv.Perm.viaEmbeddingHom_injective ι).comp Equiv.Perm.sigmaCongrRightHom_injective
  let H := (Equiv.Perm.sign.comp ψ0).ker
  refine ⟨H, (ψ0.comp H.subtype).codRestrict (alternatingGroup (Fin n)) fun h => ?_, ?_, ?_⟩
  · exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp h.2)
  · intro a b hab
    exact Subtype.ext (hψ0 (congrArg Subtype.val hab))
  · have h1 := H.card_mul_index
    have h2 : H.index ≤ 2 := by
      rw [Subgroup.index_ker]
      calc Nat.card (Equiv.Perm.sign.comp ψ0).range ≤ Nat.card ℤˣ := Subgroup.card_le_card_group _
        _ = 2 := by simp
    have h3 : Nat.card (Fin k → Equiv.Perm (Fin 2)) = 2 ^ k := by simp [Fintype.card_perm]
    rw [h3] at h1
    calc 2 ^ k = Nat.card H * H.index := h1.symm
      _ ≤ Nat.card H * 2 := Nat.mul_le_mul_left _ h2
      _ = 2 * Nat.card H := mul_comm _ _

private lemma perm_two_mul_self (σ : Equiv.Perm (Fin 2)) : σ * σ = 1 := by
  revert σ; decide

/-- For `5 ≤ n`, every nonzero subspace of functions on `Aₙ` with sum zero that is stable under
right translations has dimension at least `n / 2 - 1`. -/
private lemma le_finrank_alternating (n : ℕ) (hn : 5 ≤ n)
    (W : Submodule ℝ (EuclideanSpace ℝ (alternatingGroup (Fin n)))) (hW : W ≠ ⊥)
    (hinv : ∀ g, ∀ f ∈ W, rt g f ∈ W) (hmean : ∀ f ∈ W, ∑ x, f x = 0) :
    n / 2 - 1 ≤ finrank ℝ W := by
  obtain ⟨H, ψ, hψ, hH⟩ := exists_hom_alternating n (n / 2) (by omega)
  have hle := card_le_two_pow_finrank
    (fun K hK => alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simpa using hn) (N := K))
    (fun h => Subtype.ext (funext fun i => perm_two_mul_self _)) ψ hψ W hW hinv hmean
  have : 2 ^ (n / 2) ≤ 2 ^ (finrank ℝ W + 1) := by rw [pow_succ]; omega
  have := (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  omega

end Proof

/--
Resolved true: product-free subsets of `Aₙ` have density at most `(n - 1)^{-1/3}` (Gowers, via
quasirandomness, as recorded by Keevash, Lifshitz and Minzer), improved to `O(n^{-1/2} log^{7/2} n)`
by Eberhard; Keevash, Lifshitz and Minzer determined the maximum for large `n`. In particular `|P| =
o(|Aₙ|)`. Source: AIM workshop Recent trends in additive combinatorics (2004), problem list
collected by E. Croot and V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem
4.3 (V. Sós; conjecture of B. Green); resolution: W. T. Gowers, Quasirandom groups, Combin. Probab.
Comput. 17 (2008), 363-387, arXiv:0710.3877; S. Eberhard, Product mixing in the alternating group,
Discrete Anal. 2016:2; P. Keevash, N. Lifshitz and D. Minzer, On the largest product-free subsets of
the alternating groups, Invent. Math. 237 (2024), 1329-1375, arXiv:2205.15191,
Keevash-Lifshitz-Minzer, Section 1: Gowers established the upper bound (n - 1)^{-1/3} for the
density of product-free subsets of Aₙ, Eberhard showed μ(A) = O(n^{-1/2} log^{7/2} n), and their
Theorem 1.1 determines the maximum for large n (density Θ(n^{-1/2})),
https://doi.org/10.1007/s00222-024-01273-1.
-/
public theorem productFreeAlternatingDensityTendsToZero_holds :
    productFreeAlternatingDensityTendsToZero := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε ^ 3)
  refine ⟨2 * M + 6, fun n hn P hP => ?_⟩
  have hPf := P.toFinite
  have hbound := card_pow_three_mul_le (G := alternatingGroup (Fin n)) (n / 2 - 1)
    (le_finrank_alternating n (by omega)) hPf.toFinset (by simpa using hP)
  rw [Set.ncard_eq_toFinset_card P hPf, Nat.card_eq_fintype_card]
  set p : ℝ := (hPf.toFinset.card : ℝ)
  set N : ℝ := (Fintype.card (alternatingGroup (Fin n)) : ℝ)
  have hMm : (M : ℝ) ≤ ((n / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ n / 2 - 1)
  have hε3 : 0 < ε ^ 3 := by positivity
  have hm1 : 1 < ε ^ 3 * ((n / 2 - 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hε3] at hM
    nlinarith
  by_contra hcon'
  have hcon := not_le.mp hcon'
  have hN0 : 0 ≤ N := by positivity
  have h1 : (ε * N) ^ 3 < p ^ 3 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have h2 : N ^ 3 ≤ (ε * N) ^ 3 * ((n / 2 - 1 : ℕ) : ℝ) := by
    rw [mul_pow, mul_comm (ε ^ 3), mul_assoc]
    nlinarith [pow_nonneg hN0 3]
  have hm0 : (0 : ℝ) < ((n / 2 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n / 2 - 1)
  nlinarith [mul_lt_mul_of_pos_right h1 hm0]

end MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259Wanted
