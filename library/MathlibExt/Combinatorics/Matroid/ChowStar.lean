/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowGrading
public import MathlibExt.Combinatorics.Matroid.MinorFlats
public import MathlibExt.Combinatorics.Matroid.SubmodularClass
public import Mathlib.RingTheory.TensorProduct.Maps
public import MathlibExt.RingTheory.PoincareDuality.TensorProduct
import Mathlib.Tactic.LinearCombination

/-!
# Pullback and pushforward along the star of a flat

Let `M` be a finite matroid on `E` and `G` a nonempty proper flat of `M`. The star of the ray of
`G` in the Bergman fan of `M` is the product of the Bergman fans of the contraction `M ／ G` and
of the restriction `M ↾ G`, and the inclusion of the corresponding torus orbit closure gives a
pullback and a pushforward between Chow rings (T. Braden, J. Huh, J. P. Matherne, N. Proudfoot
and B. Wang, *A semi-small decomposition of the Chow ring of a matroid*, Adv. Math. 409 (2022),
arXiv:2002.03341, Section 2.6, Propositions 2.20 and 2.21). This file constructs both maps from
the presentations of the Chow rings and proves their basic properties.

## Main definitions

* `starPullback M G : A*(M)_ℝ →ₐ[ℝ] A*(M ／ G)_ℝ ⊗ A*(M ↾ G)_ℝ`, sending `x_K` to `0` for `K`
  incomparable with `G`, to `1 ⊗ x_K` for `K ⊊ G`, to `x_{K \ G} ⊗ 1` for `G ⊊ K`, and `x_G` to
  `-1 ⊗ α_{M ↾ G} - β_{M ／ G} ⊗ 1`.
* `starPushforward M G : A*(M ／ G)_ℝ ⊗ A*(M ↾ G)_ℝ →ₗ[ℝ] A*(M)_ℝ`, sending
  `∏ x_{K'} ⊗ ∏ x_K` to `x_G ∏ x_{K' ∪ G} ∏ x_K`.

## Main results

* `starPullback_surjective`, `starPullback_mem_tensorGrading`: the pullback is a surjective graded
  algebra map; `starPullback_x_self`, `starPullback_alphaClass`, `starPullback_betaClass` and
  `starPullback_ellClass` give its values on `x_G`, `α_M`, `β_M` and `ℓ(c)`.
* `starPushforward_starPullback_mul` (projection formula), `starPushforward_one`,
  `starPushforward_starPullback` (`ψ^G ∘ φ^G` is multiplication by `x_G`),
  `starPullback_starPushforward` (`φ^G ∘ ψ^G` is multiplication by `φ^G(x_G)`) and
  `starPushforward_mem_gradedPiece` (the pushforward raises degrees by one).
* `chowDegree_starPushforward`: `deg_M ∘ ψ^G = deg_{M ／ G} ⊗ deg_{M ↾ G}`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matroid.Chow

open MvPolynomial TensorProduct MathlibExt.RingTheory.PoincareDuality
open scoped _root_.Matroid

variable {α : Type*} (M : _root_.Matroid α)

/-! ### Minors attached to a nonempty proper flat -/

/-- A nonempty proper flat `G` of `M` misses some element of the ground set. -/
theorem ProperFlat.sdiff_nonempty (G : ProperFlat M) : (M.E \ G.1).Nonempty :=
  Set.nonempty_of_ssubset (G.2.1.subset_ground.ssubset_of_ne G.2.2.2)

/-- The restriction of a finite matroid to a nonempty proper flat is finite. -/
instance restrict_finite_properFlat [M.Finite] (G : ProperFlat M) : (M ↾ G.1).Finite :=
  _root_.Matroid.restrict_finite (M.ground_finite.subset G.2.1.subset_ground)

/-- The contraction of a matroid by a nonempty proper flat is loopless. -/
instance contract_loopless_properFlat (G : ProperFlat M) : (M ／ G.1).Loopless :=
  G.2.1.contract_loopless

/-- The restriction of a loopless matroid to a nonempty proper flat is loopless. -/
instance restrict_loopless_properFlat [M.Loopless] (G : ProperFlat M) : (M ↾ G.1).Loopless :=
  _root_.Matroid.restrict_loopless G.2.1.subset_ground

/-- Reindexing a sum along an equivalence with a subtype. -/
private theorem sum_equiv_subtype {A B β : Type*} [Fintype A] [Fintype B] [AddCommMonoid β]
    {Q : B → Prop} [DecidablePred Q] (e : A ≃ {b // Q b}) (g : B → β) :
    ∑ a, g (e a).1 = ∑ b, if Q b then g b else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Q) (Finset.univ.filter Q) (by simp) g]
  exact e.sum_comp (fun s => g s.1)

/-- A finite sum over the nonempty proper flats, written as a `finsum`. -/
private theorem finsum_eq_sum_ite {B β : Type*} [Fintype B] [AddCommMonoid β] (P : B → Prop)
    [DecidablePred P] (g : B → β) :
    ∑ᶠ (b : B) (_ : P b), g b = ∑ b, if P b then g b else 0 := by
  simp only [finsum_eq_if]
  rw [finsum_eq_sum_of_fintype]

/-- The four relative positions of a nonempty proper flat `K` and a fixed flat `G`. -/
private theorem properFlat_cases (G K : ProperFlat M) :
    K = G ∨ K.1 ⊂ G.1 ∨ G.1 ⊂ K.1 ∨ (¬ K.1 ⊆ G.1 ∧ ¬ G.1 ⊆ K.1) := by
  by_cases h : K = G
  · exact Or.inl h
  have hne : K.1 ≠ G.1 := fun h' => h (Subtype.ext h')
  by_cases h1 : K.1 ⊆ G.1
  · exact Or.inr (Or.inl (h1.ssubset_of_ne hne))
  by_cases h2 : G.1 ⊆ K.1
  · exact Or.inr (Or.inr (Or.inl (h2.ssubset_of_ne hne.symm)))
  exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

section Star

variable (G : ProperFlat M)

/-! ### The pullback -/

open Classical in
/-- **The pullback on generators.** For a matroid $M$ and a nonempty proper flat $G$ of $M$, the
value in
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ assigned to the variable `X K`
of a nonempty proper flat $K$ of $M$: $0$ if $K$ is incomparable with $G$, $1 \otimes x_K$ if
$K \subsetneq G$, $x_{K \setminus G} \otimes 1$ if $G \subsetneq K$, and
$-1 \otimes \alpha_{M \restriction G} - \beta_{M / G} \otimes 1$ if $K = G$, where
$\alpha_{M \restriction G}$ is `alphaClass (M ↾ G.1) i` and $\beta_{M / G}$ is
`betaClass (M ／ G.1) j` for the element $i$ of $G$ and the element $j$ of $E \setminus G$ chosen by
`G.2.2.1.some` and `(G.sdiff_nonempty M).some`, $E$ being the ground set of $M$. Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$, and $x_K$ and
$x_{K \setminus G}$ are the generators (`x`) of $A^*(M \restriction G)_{\mathbb{R}}$ and of
$A^*(M / G)_{\mathbb{R}}$ attached to $K$ and to $K \setminus G$.

Source: T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
the Chow ring of a matroid*, Adv. Math. 409 (2022), arXiv:2002.03341, Proposition 2.20. -/
noncomputable def starPullbackGen (K : ProperFlat M) :
    ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1) :=
  if K = G then
    -(1 ⊗ₜ alphaClass (M ↾ G.1) G.2.2.1.some) -
      betaClass (M ／ G.1) (G.sdiff_nonempty M).some ⊗ₜ 1
  else if h₁ : K.1 ⊂ G.1 then 1 ⊗ₜ x (M ↾ G.1) ((properFlatRestrictEquiv G.2.1).symm ⟨K, h₁⟩)
  else if h₂ : G.1 ⊂ K.1 then x (M ／ G.1) ((properFlatContractEquiv G.2.1).symm ⟨K, h₂⟩) ⊗ₜ 1
  else 0

variable {M G}

private theorem gen_self :
    starPullbackGen M G G = -(1 ⊗ₜ alphaClass (M ↾ G.1) G.2.2.1.some) -
      betaClass (M ／ G.1) (G.sdiff_nonempty M).some ⊗ₜ 1 := by
  simp [starPullbackGen]

private theorem gen_of_ssubset {K : ProperFlat M} (h : K.1 ⊂ G.1) :
    starPullbackGen M G K = 1 ⊗ₜ x (M ↾ G.1) ((properFlatRestrictEquiv G.2.1).symm ⟨K, h⟩) := by
  have hK : K ≠ G := fun e => h.ne (congrArg Subtype.val e)
  simp [starPullbackGen, hK, h]

private theorem gen_of_ssuperset {K : ProperFlat M} (h : G.1 ⊂ K.1) :
    starPullbackGen M G K = x (M ／ G.1) ((properFlatContractEquiv G.2.1).symm ⟨K, h⟩) ⊗ₜ 1 := by
  have hK : K ≠ G := fun e => h.ne (congrArg Subtype.val e).symm
  have h' : ¬ K.1 ⊂ G.1 := fun h' => h.not_subset h'.subset
  simp [starPullbackGen, hK, h, h']

private theorem gen_of_incomparable {K : ProperFlat M} (h₁ : ¬ K.1 ⊆ G.1) (h₂ : ¬ G.1 ⊆ K.1) :
    starPullbackGen M G K = 0 := by
  have hK : K ≠ G := fun e => h₁ (e ▸ subset_rfl)
  rw [starPullbackGen, ite_eq_right hK, dite_eq_right fun h => h₁ h.subset,
    dite_eq_right fun h => h₂ h.subset]

private theorem gen_restrict (K : ProperFlat (M ↾ G.1)) :
    starPullbackGen M G (properFlatRestrictEquiv G.2.1 K).1 = 1 ⊗ₜ x (M ↾ G.1) K := by
  rw [gen_of_ssubset (properFlatRestrictEquiv G.2.1 K).2]
  rfl

private theorem gen_contract (K : ProperFlat (M ／ G.1)) :
    starPullbackGen M G (properFlatContractEquiv G.2.1 K).1 = x (M ／ G.1) K ⊗ₜ 1 := by
  rw [gen_of_ssuperset (properFlatContractEquiv G.2.1 K).2]
  simp

private theorem contract_val (K : ProperFlat (M ／ G.1)) :
    (properFlatContractEquiv G.2.1 K).1.1 = K.1 ∪ G.1 :=
  rfl

private theorem contract_disjoint (K : ProperFlat (M ／ G.1)) : Disjoint K.1 G.1 :=
  Set.disjoint_left.2 fun _ hx => ((K.2.1.subset_ground : K.1 ⊆ M.E \ G.1) hx).2

private theorem gen_mul_gen_eq_zero {K L : ProperFlat M} (hKL : ¬ K.1 ⊆ L.1)
    (hLK : ¬ L.1 ⊆ K.1) : starPullbackGen M G K * starPullbackGen M G L = 0 := by
  rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
  · rw [hK] at hKL hLK
    rcases properFlat_cases M G L with hL | hL | hL | ⟨hL1, hL2⟩
    · exact absurd (by rw [hL]) hKL
    · exact absurd hL.subset hLK
    · exact absurd hL.subset hKL
    · rw [gen_of_incomparable hL1 hL2]
      exact mul_zero (starPullbackGen M G K)
  · rcases properFlat_cases M G L with hL | hL | hL | ⟨hL1, hL2⟩
    · exact absurd (by rw [hL]; exact hK.subset) hKL
    · rw [gen_of_ssubset hK, gen_of_ssubset hL, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        x_mul_x_eq_zero_of_incomparable (M ↾ G.1)
          (F := (properFlatRestrictEquiv G.2.1).symm ⟨K, hK⟩)
          (G := (properFlatRestrictEquiv G.2.1).symm ⟨L, hL⟩) hKL hLK, tmul_zero]
    · exact absurd (hK.subset.trans hL.subset) hKL
    · rw [gen_of_incomparable hL1 hL2]
      exact mul_zero (starPullbackGen M G K)
  · rcases properFlat_cases M G L with hL | hL | hL | ⟨hL1, hL2⟩
    · exact absurd (by rw [hL]; exact hK.subset) hLK
    · exact absurd (hL.subset.trans hK.subset) hLK
    · have key : ∀ {A B : ProperFlat M} (hA : G.1 ⊂ A.1) (hB : G.1 ⊂ B.1), ¬ A.1 ⊆ B.1 →
          ¬ ((properFlatContractEquiv G.2.1).symm ⟨A, hA⟩).1 ⊆
            ((properFlatContractEquiv G.2.1).symm ⟨B, hB⟩).1 := by
        intro A B hA hB hAB h
        apply hAB
        intro y hy
        by_cases hyG : y ∈ G.1
        · exact hB.subset hyG
        · exact (h ⟨hy, hyG⟩).1
      rw [gen_of_ssuperset hK, gen_of_ssuperset hL, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        x_mul_x_eq_zero_of_incomparable _ (key hK hL hKL) (key hL hK hLK), zero_tmul]
    · rw [gen_of_incomparable hL1 hL2]
      exact mul_zero (starPullbackGen M G K)
  · rw [gen_of_incomparable hK1 hK2]
    exact zero_mul (starPullbackGen M G L)

/-- The value of an algebra map out of a polynomial ring on a sum of variables. -/
private theorem aeval_finsum_X {σ A : Type*} [Fintype σ] [CommRing A] [Algebra ℝ A]
    (f : σ → A) (P : σ → Prop) [DecidablePred P] :
    aeval f (∑ᶠ (K : σ) (_ : P K), (X K : MvPolynomial σ ℝ)) = ∑ K, if P K then f K else 0 := by
  rw [finsum_eq_sum_ite, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  split_ifs <;> simp

/-- The class $\beta_{N,i}$ (`betaClass N i`) of a matroid $N$ with finitely many nonempty proper
flats (a `Fintype (ProperFlat N)` instance) and an element $i$, as a finite sum over the nonempty
proper flats of $N$. -/
private theorem betaClass_eq_sum' (N : _root_.Matroid α) [Fintype (ProperFlat N)] (i : α)
    [DecidablePred fun K : ProperFlat N => i ∉ K.1] :
    betaClass N i = ∑ K : ProperFlat N, if i ∉ K.1 then x N K else 0 := by
  unfold betaClass x
  rw [finsum_eq_sum_ite, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  split_ifs <;> simp

/-- The sum of all generators $x_K$ (`x N K`) of the Chow ring of a matroid $N$ with finitely many
nonempty proper flats (a `Fintype (ProperFlat N)` instance), as a finite sum over the nonempty
proper flats $K$ of $N$. -/
private theorem mk_finsum_X_eq_sum (N : _root_.Matroid α) [Fintype (ProperFlat N)] :
    Ideal.Quotient.mk (chowIdeal N) (∑ᶠ K : ProperFlat N, X K) = ∑ K : ProperFlat N, x N K := by
  rw [finsum_eq_sum_of_fintype, map_sum]
  rfl

private theorem ite_tmul_one {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (c : Prop) [Decidable c] (a : A) :
    (if c then a else 0) ⊗ₜ[ℝ] (1 : B) = if c then a ⊗ₜ 1 else 0 := by
  split_ifs <;> simp

private theorem one_tmul_ite {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (c : Prop) [Decidable c] (b : B) :
    (1 : A) ⊗ₜ[ℝ] (if c then b else 0) = if c then 1 ⊗ₜ b else 0 := by
  split_ifs <;> simp

variable [M.Finite]

/-- The pullback of $\alpha_{M,j}$ for $j \in E \setminus G$: for a nonempty proper flat $G$ of a
finite matroid $M$ with ground set $E$, `aeval (starPullbackGen M G)` sends the sum of the variables
`X K` over the nonempty proper flats $K$ of $M$ containing $j$, whose class is $\alpha_{M,j}$
(`alphaClass M j`), to $\alpha_{M / G,j} \otimes 1$, where $\alpha_{M / G,j}$ is
`alphaClass (M ／ G.1) j`. -/
private theorem aeval_gen_alpha_of_notMem {j : α} (hj : j ∈ M.E \ G.1) :
    aeval (starPullbackGen M G)
        (∑ᶠ (K : ProperFlat M) (_ : j ∈ K.1), (X K : MvPolynomial (ProperFlat M) ℝ)) =
      alphaClass (M ／ G.1) j ⊗ₜ 1 := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  let _ := Fintype.ofFinite (ProperFlat (M ／ G.1))
  rw [aeval_finsum_X (starPullbackGen M G) (fun K => j ∈ K.1), alphaClass_eq_sum, sum_tmul]
  have e1 : ∀ K : ProperFlat (M ／ G.1), (if j ∈ K.1 then x (M ／ G.1) K else 0) ⊗ₜ[ℝ]
      (1 : ChowRing (M ↾ G.1)) = (fun K : ProperFlat M =>
        if j ∈ K.1 then starPullbackGen M G K else 0) (properFlatContractEquiv G.2.1 K).1 := by
    intro K
    simp only [contract_val, Set.mem_union, hj.2, or_false, gen_contract, ite_tmul_one]
  simp only [e1]
  rw [sum_equiv_subtype (properFlatContractEquiv G.2.1)
    (fun K : ProperFlat M => if j ∈ K.1 then starPullbackGen M G K else 0)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
  · subst hK
    simp [hj.2]
  · have : j ∉ K.1 := fun h => hj.2 (hK.subset h)
    simp [this]
  · simp [hK]
  · simp [gen_of_incomparable hK1 hK2]

/-- The pullback of $\alpha_{M,j}$ for $j \in G$: for a nonempty proper flat $G$ of a finite matroid
$M$ with ground set $E$, `aeval (starPullbackGen M G)` sends the sum of the variables `X K` over the
nonempty proper flats $K$ of $M$ containing $j$, whose class is $\alpha_{M,j}$ (`alphaClass M j`),
to $\alpha_{M / G,k} \otimes 1$, where $\alpha_{M / G,k}$ is `alphaClass (M ／ G.1) k` for the
element $k$ of $E \setminus G$ chosen by `(G.sdiff_nonempty M).some`. -/
private theorem aeval_gen_alpha_of_mem {j : α} (hj : j ∈ G.1) :
    aeval (starPullbackGen M G)
        (∑ᶠ (K : ProperFlat M) (_ : j ∈ K.1), (X K : MvPolynomial (ProperFlat M) ℝ)) =
      alphaClass (M ／ G.1) (G.sdiff_nonempty M).some ⊗ₜ 1 := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  let _ := Fintype.ofFinite (ProperFlat (M ／ G.1))
  let _ := Fintype.ofFinite (ProperFlat (M ↾ G.1))
  rw [aeval_finsum_X (starPullbackGen M G) (fun K => j ∈ K.1)]
  have e1 : ∀ K : ProperFlat M, (if j ∈ K.1 then starPullbackGen M G K else 0) =
      ((if K = G then starPullbackGen M G G else 0) +
        if K.1 ⊂ G.1 then (if j ∈ K.1 then starPullbackGen M G K else 0) else 0) +
        if G.1 ⊂ K.1 then starPullbackGen M G K else 0 := by
    intro K
    rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
    · subst hK
      simp [hj]
    · have h1 : K ≠ G := fun e => hK.ne (congrArg Subtype.val e)
      have h2 : ¬ G.1 ⊂ K.1 := fun h => hK.not_subset h.subset
      rw [ite_eq_right h1, ite_eq_left hK, ite_eq_right h2, add_zero, zero_add]
    · have h1 : K ≠ G := fun e => hK.ne (congrArg Subtype.val e).symm
      have h2 : ¬ K.1 ⊂ G.1 := fun h => hK.not_subset h.subset
      rw [ite_eq_left (hK.subset hj), ite_eq_right h1, ite_eq_right h2, ite_eq_left hK, zero_add,
        zero_add]
    · have h1 : K ≠ G := fun e => hK1 (e ▸ subset_rfl)
      have h2 : ¬ K.1 ⊂ G.1 := fun h => hK1 h.subset
      have h3 : ¬ G.1 ⊂ K.1 := fun h => hK2 h.subset
      rw [gen_of_incomparable hK1 hK2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_self,
        zero_add, zero_add]
  rw [Finset.sum_congr rfl fun K _ => e1 K]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← sum_equiv_subtype (properFlatRestrictEquiv G.2.1)
      (fun K : ProperFlat M => if j ∈ K.1 then starPullbackGen M G K else 0),
    ← sum_equiv_subtype (properFlatContractEquiv G.2.1) (starPullbackGen M G)]
  simp only [properFlatRestrictEquiv_apply_val, gen_restrict, gen_contract, ← one_tmul_ite,
    ← tmul_sum, ← sum_tmul, ← alphaClass_eq_sum]
  rw [← mk_finsum_X_eq_sum, ← alphaClass_add_betaClass _ (G.sdiff_nonempty M).some, gen_self,
    alphaClass_eq (M ↾ G.1) (j := G.2.2.1.some) hj G.2.2.1.some_mem, add_tmul]
  abel

/-- **The pullback respects the linear relations**: for a nonempty proper flat $G$ of a finite
matroid $M$ with ground set $E$, every $\alpha_{M,j}$, $j \in E$, is sent to
$\alpha_{M / G} \otimes 1$ by `aeval (starPullbackGen M G)`, applied to the sum of the variables
`X K` over the nonempty proper flats $K$ of $M$ containing $j$, whose class is $\alpha_{M,j}$
(`alphaClass M j`); here $\alpha_{M / G}$ is `alphaClass (M ／ G.1) k` for the element $k$ of
$E \setminus G$ chosen by `(G.sdiff_nonempty M).some`. -/
private theorem aeval_gen_alpha {j : α} (hj : j ∈ M.E) :
    aeval (starPullbackGen M G)
        (∑ᶠ (K : ProperFlat M) (_ : j ∈ K.1), (X K : MvPolynomial (ProperFlat M) ℝ)) =
      alphaClass (M ／ G.1) (G.sdiff_nonempty M).some ⊗ₜ 1 := by
  by_cases hjG : j ∈ G.1
  · exact aeval_gen_alpha_of_mem hjG
  · rw [aeval_gen_alpha_of_notMem ⟨hj, hjG⟩,
      alphaClass_eq (M ／ G.1) (show j ∈ M.E \ G.1 from ⟨hj, hjG⟩) (G.sdiff_nonempty M).some_mem]

/-- The pullback of $\beta_{M,i}$ for $i \in G$: for a nonempty proper flat $G$ of a finite matroid
$M$, `aeval (starPullbackGen M G)` sends the sum of the variables `X K` over the nonempty proper
flats $K$ of $M$ not containing $i$, whose class is $\beta_{M,i}$ (`betaClass M i`), to
$1 \otimes \beta_{M \restriction G,i}$, where $\beta_{M \restriction G,i}$ is
`betaClass (M ↾ G.1) i`. -/
private theorem aeval_gen_beta {i : α} (hi : i ∈ G.1) :
    aeval (starPullbackGen M G)
        (∑ᶠ (K : ProperFlat M) (_ : i ∉ K.1), (X K : MvPolynomial (ProperFlat M) ℝ)) =
      1 ⊗ₜ betaClass (M ↾ G.1) i := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  let _ := Fintype.ofFinite (ProperFlat (M ↾ G.1))
  rw [aeval_finsum_X (starPullbackGen M G) (fun K => i ∉ K.1), betaClass_eq_sum', tmul_sum]
  have e1 : ∀ K : ProperFlat (M ↾ G.1), (1 : ChowRing (M ／ G.1)) ⊗ₜ[ℝ]
      (if i ∉ K.1 then x (M ↾ G.1) K else 0) = (fun K : ProperFlat M =>
        if i ∉ K.1 then starPullbackGen M G K else 0) (properFlatRestrictEquiv G.2.1 K).1 := by
    intro K
    simp only [properFlatRestrictEquiv_apply_val, gen_restrict, one_tmul_ite]
  simp only [e1]
  rw [sum_equiv_subtype (properFlatRestrictEquiv G.2.1)
    (fun K : ProperFlat M => if i ∉ K.1 then starPullbackGen M G K else 0)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
  · subst hK
    simp [hi]
  · simp [hK]
  · simp [hK.subset hi]
  · simp [gen_of_incomparable hK1 hK2]

/-- **Well-definedness of the pullback.** For a nonempty proper flat $G$ of a finite matroid $M$,
the algebra map `aeval (starPullbackGen M G)` from $\mathbb{R}[x_K]$
(`MvPolynomial (ProperFlat M) ℝ`, one variable $x_K$ for each nonempty proper flat $K$ of $M$) to
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ given by `starPullbackGen`
kills the Chow ideal `chowIdeal M` of $M$. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N`
of a matroid $N$. -/
theorem aeval_starPullbackGen_eq_zero_of_mem {p : MvPolynomial (ProperFlat M) ℝ}
    (hp : p ∈ chowIdeal M) : aeval (starPullbackGen M G) p = 0 := by
  have h : chowIdeal M ≤ RingHom.ker (aeval (starPullbackGen M G)).toRingHom := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨K, L, hKL, hLK, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change aeval (starPullbackGen M G) _ = 0
      rw [map_mul, aeval_X, aeval_X]
      exact gen_mul_gen_eq_zero hKL hLK
    · rintro _ ⟨i, hi, j, hj, -, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change aeval (starPullbackGen M G) _ = 0
      rw [map_sub, aeval_gen_alpha hi, aeval_gen_alpha hj,
        sub_self]
  exact h hp

variable (M G) in
/-- **The pullback $\varphi^G$.** For a nonempty proper flat $G$ of a finite matroid $M$, the
algebra map $\varphi^G$ from $A^*(M)_{\mathbb{R}}$ to
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ sending $x_K$ to $0$ if $K$ is
incomparable with $G$, to $1 \otimes x_K$ if $K \subsetneq G$, to $x_{K \setminus G} \otimes 1$ if
$G \subsetneq K$, and $x_G$ to $-1 \otimes \alpha_{M \restriction G} - \beta_{M / G} \otimes 1$.
Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$ and, for $N$ equal to $M$,
$M \restriction G$ or $M / G$, $x_F$ is the generator `x N F` of $A^*(N)_{\mathbb{R}}$ attached to a
nonempty proper flat $F$ of $N$; $\alpha_{M \restriction G}$ is `alphaClass (M ↾ G.1) i` and
$\beta_{M / G}$ is `betaClass (M ／ G.1) j` for any $i \in G$ and $j \in E \setminus G$, $E$ being
the ground set of $M$.

Source: T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
the Chow ring of a matroid*, Adv. Math. 409 (2022), arXiv:2002.03341, Proposition 2.20. -/
noncomputable def starPullback :
    ChowRing M →ₐ[ℝ] ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1) :=
  Ideal.Quotient.liftₐ (chowIdeal M) (aeval (starPullbackGen M G))
    fun _ hp => aeval_starPullbackGen_eq_zero_of_mem hp

/-- The pullback `starPullback M G` of the class of a polynomial `p` is `p` evaluated at the images
`starPullbackGen M G` of the generators, for a nonempty proper flat $G$ of a finite matroid $M$. -/
theorem starPullback_mk (p : MvPolynomial (ProperFlat M) ℝ) :
    starPullback M G (Ideal.Quotient.mk (chowIdeal M) p) = aeval (starPullbackGen M G) p := by
  rfl

/-- The pullback $\varphi^G$ (`starPullback M G`) of a generator $x_K$ (`x M K`) is
`starPullbackGen M G K`, for nonempty proper flats $G$ and $K$ of a finite matroid $M$. -/
theorem starPullback_x (K : ProperFlat M) : starPullback M G (x M K) = starPullbackGen M G K := by
  rw [x, starPullback_mk, aeval_X]

/-- The pullback $\varphi^G$ (`starPullback M G`) sends $x_K$ (`x M K`) to $0$ when $K$ is
incomparable with $G$, for nonempty proper flats $G$ and $K$ of a finite matroid $M$. -/
theorem starPullback_x_of_incomparable {K : ProperFlat M} (h₁ : ¬ K.1 ⊆ G.1)
    (h₂ : ¬ G.1 ⊆ K.1) : starPullback M G (x M K) = 0 := by
  rw [starPullback_x, gen_of_incomparable h₁ h₂]

/-- The pullback $\varphi^G$ (`starPullback M G`) sends $x_K$ (`x M K`) to $1 \otimes x_K$ when
$K \subsetneq G$, for nonempty proper flats $G$ and $K$ of a finite matroid $M$; on the right, $x_K$
is the generator `x (M ↾ G.1) ((properFlatRestrictEquiv G.2.1).symm ⟨K, h⟩)` of the Chow ring of
$M \restriction G$ attached to $K$. -/
theorem starPullback_x_of_ssubset {K : ProperFlat M} (h : K.1 ⊂ G.1) :
    starPullback M G (x M K) =
      1 ⊗ₜ x (M ↾ G.1) ((properFlatRestrictEquiv G.2.1).symm ⟨K, h⟩) := by
  rw [starPullback_x, gen_of_ssubset h]

/-- The pullback $\varphi^G$ (`starPullback M G`) sends $x_K$ (`x M K`) to
$x_{K \setminus G} \otimes 1$ when $G \subsetneq K$, for nonempty proper flats $G$ and $K$ of a
finite matroid $M$; here $x_{K \setminus G}$ is the generator
`x (M ／ G.1) ((properFlatContractEquiv G.2.1).symm ⟨K, h⟩)` of the Chow ring of $M / G$ attached to
$K \setminus G$. -/
theorem starPullback_x_of_ssuperset {K : ProperFlat M} (h : G.1 ⊂ K.1) :
    starPullback M G (x M K) =
      x (M ／ G.1) ((properFlatContractEquiv G.2.1).symm ⟨K, h⟩) ⊗ₜ 1 := by
  rw [starPullback_x, gen_of_ssuperset h]

/-- The pullback of a generator of $A^*(M \restriction G)_{\mathbb{R}}$ (the Chow ring
`ChowRing (M ↾ G.1)`), viewed as a flat of $M$ below $G$: for a nonempty proper flat $G$ of a finite
matroid $M$ and a nonempty proper flat $K$ of $M \restriction G$, $\varphi^G(x_K) = 1 \otimes x_K$,
where $\varphi^G$ is `starPullback M G` and $x_K$ is `x M (properFlatRestrictEquiv G.2.1 K).1` on
the left and `x (M ↾ G.1) K` on the right. -/
theorem starPullback_x_restrict (K : ProperFlat (M ↾ G.1)) :
    starPullback M G (x M (properFlatRestrictEquiv G.2.1 K).1) = 1 ⊗ₜ x (M ↾ G.1) K := by
  rw [starPullback_x, gen_restrict]

/-- The pullback of $x_{K \cup G}$ for a generator $x_K$ of $A^*(M / G)_{\mathbb{R}}$ (the Chow ring
`ChowRing (M ／ G.1)`): for a nonempty proper flat $G$ of a finite matroid $M$ and a nonempty proper
flat $K$ of $M / G$, $\varphi^G(x_{K \cup G}) = x_K \otimes 1$, where $\varphi^G$ is
`starPullback M G`, $x_{K \cup G}$ is `x M (properFlatContractEquiv G.2.1 K).1` and $x_K$ is
`x (M ／ G.1) K`. -/
theorem starPullback_x_contract (K : ProperFlat (M ／ G.1)) :
    starPullback M G (x M (properFlatContractEquiv G.2.1 K).1) = x (M ／ G.1) K ⊗ₜ 1 := by
  rw [starPullback_x, gen_contract]

/-- **The pullback of $x_G$**: for a nonempty proper flat $G$ of a finite matroid $M$ with ground
set $E$, and elements $i \in G$ and $j \in E \setminus G$,
$\varphi^G(x_G) = -(1 \otimes \alpha_{M \restriction G}) - \beta_{M / G} \otimes 1$, where
$\varphi^G$ is the pullback `starPullback M G`, $x_G$ is the generator `x M G`,
$\alpha_{M \restriction G}$ is `alphaClass (M ↾ G.1) i` and $\beta_{M / G}$ is
`betaClass (M ／ G.1) j`.

Source: BHMPW, arXiv:2002.03341, Proposition 2.20. -/
theorem starPullback_x_self {i j : α} (hi : i ∈ G.1) (hj : j ∈ M.E \ G.1) :
    starPullback M G (x M G) =
      -(1 ⊗ₜ alphaClass (M ↾ G.1) i) - betaClass (M ／ G.1) j ⊗ₜ 1 := by
  rw [starPullback_x, gen_self, alphaClass_eq (M ↾ G.1) (j := i) G.2.2.1.some_mem hi,
    betaClass_eq (M ／ G.1) (G.sdiff_nonempty M).some_mem (show j ∈ (M ／ G.1).E from hj)]

/-- **The pullback of $\alpha_M$**: for a nonempty proper flat $G$ of a finite matroid $M$ with
ground set $E$, and elements $j \in E$ and $k \in E \setminus G$,
$\varphi^G(\alpha_{M,j}) = \alpha_{M / G,k} \otimes 1$, where $\varphi^G$ is the pullback
`starPullback M G`, $\alpha_{M,j}$ is `alphaClass M j` and $\alpha_{M / G,k}$ is
`alphaClass (M ／ G.1) k`.

Source: BHMPW, arXiv:2002.03341, Proposition 2.20. -/
theorem starPullback_alphaClass {j k : α} (hj : j ∈ M.E) (hk : k ∈ M.E \ G.1) :
    starPullback M G (alphaClass M j) = alphaClass (M ／ G.1) k ⊗ₜ 1 := by
  rw [alphaClass, starPullback_mk, aeval_gen_alpha hj,
    alphaClass_eq (M ／ G.1) (G.sdiff_nonempty M).some_mem (show k ∈ (M ／ G.1).E from hk)]

/-- **The pullback of $\beta_M$**: for a nonempty proper flat $G$ of a finite matroid $M$ with
ground set $E$, and elements $j \in E$ and $i \in G$,
$\varphi^G(\beta_{M,j}) = 1 \otimes \beta_{M \restriction G,i}$, where $\varphi^G$ is the pullback
`starPullback M G`, $\beta_{M,j}$ is `betaClass M j` and $\beta_{M \restriction G,i}$ is
`betaClass (M ↾ G.1) i`.

Source: BHMPW, arXiv:2002.03341, Proposition 2.20. -/
theorem starPullback_betaClass {i j : α} (hj : j ∈ M.E) (hi : i ∈ G.1) :
    starPullback M G (betaClass M j) = 1 ⊗ₜ betaClass (M ↾ G.1) i := by
  rw [betaClass_eq M hj (G.2.1.subset_ground hi), betaClass, starPullback_mk, aeval_gen_beta hi]

/-- **The pullback is surjective.** For a nonempty proper flat $G$ of a finite matroid $M$, the
pullback `starPullback M G` from $A^*(M)_{\mathbb{R}}$ to
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ is surjective. Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, arXiv:2002.03341, Section 2.6. -/
theorem starPullback_surjective : Function.Surjective (starPullback M G) := by
  have hL : ∀ a : ChowRing (M ／ G.1), a ⊗ₜ[ℝ] (1 : ChowRing (M ↾ G.1)) ∈
      (starPullback M G).range := by
    have h : (Algebra.TensorProduct.includeLeft : ChowRing (M ／ G.1) →ₐ[ℝ]
        ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)).range ≤ (starPullback M G).range := by
      rw [← Algebra.map_top, ← adjoin_range_x, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨K, rfl⟩, rfl⟩
      exact (AlgHom.mem_range _).2 ⟨_, by
        rw [starPullback_x_contract, Algebra.TensorProduct.includeLeft_apply]⟩
    exact fun a => h ((AlgHom.mem_range _).2 ⟨a, rfl⟩)
  have hR : ∀ b : ChowRing (M ↾ G.1), (1 : ChowRing (M ／ G.1)) ⊗ₜ[ℝ] b ∈
      (starPullback M G).range := by
    have h : (Algebra.TensorProduct.includeRight : ChowRing (M ↾ G.1) →ₐ[ℝ]
        ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)).range ≤ (starPullback M G).range := by
      rw [← Algebra.map_top, ← adjoin_range_x, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨K, rfl⟩, rfl⟩
      exact (AlgHom.mem_range _).2 ⟨_, by
        rw [starPullback_x_restrict, Algebra.TensorProduct.includeRight_apply]⟩
    exact fun b => h ((AlgHom.mem_range _).2 ⟨b, rfl⟩)
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    have h := Subalgebra.mul_mem _ (hL a) (hR b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
    exact (AlgHom.mem_range _).1 h
  | add u v hu hv =>
    obtain ⟨c, rfl⟩ := hu
    obtain ⟨d, rfl⟩ := hv
    exact ⟨c + d, map_add _ _ _⟩

/-! ### The pushforward -/

/-! Ring identities in `A*(M ／ G)_ℝ ⊗ A*(M ↾ G)_ℝ`, stated once so that rewriting matches the
instances of the statements below. -/

omit [M.Finite] in
private theorem T_sub_mul (a b c : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    (a - b) * c = a * c - b * c :=
  sub_mul a b c

omit [M.Finite] in
private theorem T_neg_mul (a b : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    -a * b = -(a * b) := by
  ring

omit [M.Finite] in
private theorem T_mul_add (a b c : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    a * (b + c) = a * b + a * c := by
  ring

omit [M.Finite] in
private theorem T_add_mul (a b c : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    (a + b) * c = a * c + b * c := by
  ring

omit [M.Finite] in
private theorem T_mul_assoc (a b c : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    a * b * c = a * (b * c) :=
  mul_assoc a b c

omit [M.Finite] in
private theorem T_zero_mul (a : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) : 0 * a = 0 :=
  zero_mul a

variable (M G) in
/-- The algebra map $\mathbb{R}[x_{K'}] \to A^*(M)_{\mathbb{R}}$, $x_{K'} \mapsto x_{K' \cup G}$,
from the polynomial ring `MvPolynomial (ProperFlat (M ／ G.1)) ℝ` of the contraction $M / G$, for a
nonempty proper flat $G$ of a matroid $M$. Here $A^*(M)_{\mathbb{R}}$ is the Chow ring
`ChowRing M`, $x_{K'}$ is the variable `X K'` of a nonempty proper flat $K'$ of $M / G$, and
$x_{K' \cup G}$ is the generator (`x M`) of $A^*(M)_{\mathbb{R}}$ attached to $K' \cup G$. -/
noncomputable def starContractLift : MvPolynomial (ProperFlat (M ／ G.1)) ℝ →ₐ[ℝ] ChowRing M :=
  aeval fun K => x M (properFlatContractEquiv G.2.1 K).1

variable (M G) in
/-- The algebra map $\mathbb{R}[x_K] \to A^*(M)_{\mathbb{R}}$, $x_K \mapsto x_K$, from the
polynomial ring `MvPolynomial (ProperFlat (M ↾ G.1)) ℝ` of the restriction $M \restriction G$, for a
nonempty proper flat $G$ of a matroid $M$. Here $A^*(M)_{\mathbb{R}}$ is the Chow ring
`ChowRing M`; on the left $x_K$ is the variable `X K` of a nonempty proper flat $K$ of
$M \restriction G$, and on the right the generator (`x M`) of $A^*(M)_{\mathbb{R}}$ attached to $K$,
a flat of $M$ below $G$. -/
noncomputable def starRestrictLift : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ →ₐ[ℝ] ChowRing M :=
  aeval fun K => x M (properFlatRestrictEquiv G.2.1 K).1

variable (M G) in
/-- The annihilator $\{a \mid x_G a = 0\}$ of the generator $x_G$ (`x M G`), as an ideal of
$A^*(M)_{\mathbb{R}}$ (the Chow ring `ChowRing M`), for a nonempty proper flat $G$ of a matroid
$M$. -/
private noncomputable def annX : Ideal (ChowRing M) :=
  LinearMap.ker (LinearMap.mulLeft (ChowRing M) (x M G))

omit [M.Finite] in
private theorem mem_annX {a : ChowRing M} : a ∈ annX M G ↔ x M G * a = 0 := by
  rw [annX, LinearMap.mem_ker, LinearMap.mulLeft_apply]

private theorem starContractLift_finsum (P : Set α → Prop) :
    starContractLift M G (∑ᶠ (K : ProperFlat (M ／ G.1)) (_ : P K.1), X K) =
      ∑ᶠ (K : ProperFlat M) (_ : G.1 ⊂ K.1 ∧ P (K.1 \ G.1)), x M K := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  let _ := Fintype.ofFinite (ProperFlat (M ／ G.1))
  rw [starContractLift, aeval_finsum_X, finsum_eq_sum_ite]
  have e1 : ∀ K : ProperFlat (M ／ G.1), (if P K.1 then x M (properFlatContractEquiv G.2.1 K).1
      else 0) = (fun K : ProperFlat M => if P (K.1 \ G.1) then x M K else 0)
        (properFlatContractEquiv G.2.1 K).1 := by
    intro K
    simp only [contract_val, Set.union_sdiff_right, (contract_disjoint K).sdiff_eq_left]
  simp only [e1]
  rw [sum_equiv_subtype (properFlatContractEquiv G.2.1)
    (fun K : ProperFlat M => if P (K.1 \ G.1) then x M K else 0)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← ite_and]

private theorem starRestrictLift_finsum (P : Set α → Prop) :
    starRestrictLift M G (∑ᶠ (K : ProperFlat (M ↾ G.1)) (_ : P K.1), X K) =
      ∑ᶠ (K : ProperFlat M) (_ : K.1 ⊂ G.1 ∧ P K.1), x M K := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  let _ := Fintype.ofFinite (ProperFlat (M ↾ G.1))
  rw [starRestrictLift, aeval_finsum_X, finsum_eq_sum_ite]
  have e1 : ∀ K : ProperFlat (M ↾ G.1), (if P K.1 then x M (properFlatRestrictEquiv G.2.1 K).1
      else 0) = (fun K : ProperFlat M => if P K.1 then x M K else 0)
        (properFlatRestrictEquiv G.2.1 K).1 := fun K => rfl
  simp only [e1]
  rw [sum_equiv_subtype (properFlatRestrictEquiv G.2.1)
    (fun K : ProperFlat M => if P K.1 then x M K else 0)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← ite_and]

/-- $x_G \alpha_{M,j}$ only sees the flats comparable with $G$: for a nonempty proper flat $G$ of a
finite matroid $M$ and any `j`, $x_G \alpha_{M,j}$ is $x_G$ times the sum of the $x_K$ over the
nonempty proper flats $K$ of $M$ containing $j$ and comparable with $G$, where $x_F$ is the
generator `x M F` and $\alpha_{M,j}$ is `alphaClass M j`. -/
private theorem x_mul_alphaClass (j : α) :
    x M G * alphaClass M j =
      x M G * ∑ᶠ (K : ProperFlat M) (_ : j ∈ K.1 ∧ (K.1 ⊆ G.1 ∨ G.1 ⊆ K.1)), x M K := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  rw [alphaClass_eq_sum, finsum_eq_sum_ite, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h : K.1 ⊆ G.1 ∨ G.1 ⊆ K.1
  · simp only [h, and_true]
  · have hz := x_mul_x_eq_zero_of_incomparable M (F := G) (G := K) (fun h' => h (Or.inr h'))
      (fun h' => h (Or.inl h'))
    rw [ite_eq_right (c := j ∈ K.1 ∧ (K.1 ⊆ G.1 ∨ G.1 ⊆ K.1)) (fun hc => h hc.2)]
    split_ifs <;> simp [hz]

/-- The polynomial ideal `chowIdeal (M ／ G.1)` of $M / G$ is sent by `starContractLift M G` into the
annihilator `annX M G` of $x_G$ (`x M G`), for a nonempty proper flat $G$ of a finite matroid
$M$. -/
private theorem starContractLift_mem_annX {p : MvPolynomial (ProperFlat (M ／ G.1)) ℝ}
    (hp : p ∈ chowIdeal (M ／ G.1)) : starContractLift M G p ∈ annX M G := by
  have h : chowIdeal (M ／ G.1) ≤ (annX M G).comap (starContractLift M G).toRingHom := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨K, L, hKL, hLK, rfl⟩
      have key : ∀ {A B : ProperFlat (M ／ G.1)}, ¬ A.1 ⊆ B.1 →
          ¬ (properFlatContractEquiv G.2.1 A).1.1 ⊆ (properFlatContractEquiv G.2.1 B).1.1 := by
        intro A B hAB h
        apply hAB
        intro y hy
        exact (h (Or.inl hy)).resolve_right (Set.disjoint_left.1 (contract_disjoint A) hy)
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change starContractLift M G _ ∈ annX M G
      rw [map_mul, starContractLift, aeval_X, aeval_X,
        x_mul_x_eq_zero_of_incomparable M (key hKL) (key hLK)]
      exact Ideal.zero_mem _
    · rintro _ ⟨i, hi, j, hj, -, rfl⟩
      have hi' : i ∈ M.E \ G.1 := hi
      have hj' : j ∈ M.E \ G.1 := hj
      have e : ∀ k ∈ M.E \ G.1, x M G * starContractLift M G
          (∑ᶠ (K : ProperFlat (M ／ G.1)) (_ : k ∈ K.1), X K) = x M G * alphaClass M k := by
        intro k hk
        rw [starContractLift_finsum (fun S => k ∈ S), x_mul_alphaClass]
        congr 1
        refine finsum_congr fun K => ?_
        refine finsum_congr_Prop (propext ?_) fun _ => rfl
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2.1, Or.inr h1.subset⟩
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd (h2 h1) hk.2
          · have hne : G.1 ≠ K.1 := fun e => hk.2 (e ▸ h1)
            exact ⟨h2.ssubset_of_ne hne, h1, hk.2⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change starContractLift M G _ ∈ annX M G
      rw [mem_annX, map_sub, mul_sub, e i hi', e j hj',
        alphaClass_eq M hi'.1 hj'.1, sub_self]
  exact h hp

/-- The polynomial ideal `chowIdeal (M ↾ G.1)` of $M \restriction G$ is sent by
`starRestrictLift M G` into the annihilator `annX M G` of $x_G$ (`x M G`), for a nonempty proper
flat $G$ of a finite matroid $M$. -/
private theorem starRestrictLift_mem_annX {p : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ}
    (hp : p ∈ chowIdeal (M ↾ G.1)) : starRestrictLift M G p ∈ annX M G := by
  have h : chowIdeal (M ↾ G.1) ≤ (annX M G).comap (starRestrictLift M G).toRingHom := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨K, L, hKL, hLK, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change starRestrictLift M G _ ∈ annX M G
      rw [map_mul, starRestrictLift, aeval_X, aeval_X,
        x_mul_x_eq_zero_of_incomparable M (F := (properFlatRestrictEquiv G.2.1 K).1)
          (G := (properFlatRestrictEquiv G.2.1 L).1) hKL hLK]
      exact Ideal.zero_mem _
    · rintro _ ⟨i, hi, j, hj, -, rfl⟩
      have hi' : i ∈ G.1 := hi
      have hj' : j ∈ G.1 := hj
      have e : ∀ k ∈ G.1, x M G * starRestrictLift M G
          (∑ᶠ (K : ProperFlat (M ↾ G.1)) (_ : k ∈ K.1), X K) = x M G * alphaClass M k -
            x M G * ∑ᶠ (K : ProperFlat M) (_ : G.1 ⊆ K.1), x M K := by
        intro k hk
        classical
        let _ := Fintype.ofFinite (ProperFlat M)
        rw [starRestrictLift_finsum (fun S => k ∈ S), x_mul_alphaClass, eq_sub_iff_add_eq,
          ← mul_add]
        congr 1
        rw [finsum_eq_sum_ite, finsum_eq_sum_ite, finsum_eq_sum_ite, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases h1 : G.1 ⊆ K.1
        · have h2 : ¬ (K.1 ⊂ G.1 ∧ k ∈ K.1) := fun h => h.1.not_subset h1
          rw [ite_eq_right h2, ite_eq_left h1,
            ite_eq_left (show k ∈ K.1 ∧ (K.1 ⊆ G.1 ∨ G.1 ⊆ K.1) from ⟨h1 hk, Or.inr h1⟩), zero_add]
        by_cases h3 : K.1 ⊆ G.1
        · have h4 : K.1 ⊂ G.1 := h3.ssubset_of_ne fun e => h1 (e ▸ subset_rfl)
          by_cases hkK : k ∈ K.1
          · rw [ite_eq_left (show K.1 ⊂ G.1 ∧ k ∈ K.1 from ⟨h4, hkK⟩), ite_eq_right h1,
              ite_eq_left (show k ∈ K.1 ∧ (K.1 ⊆ G.1 ∨ G.1 ⊆ K.1) from ⟨hkK, Or.inl h3⟩),
              add_zero]
          · rw [ite_eq_right (show ¬ (K.1 ⊂ G.1 ∧ k ∈ K.1) from fun h => hkK h.2),
              ite_eq_right h1,
              ite_eq_right (show ¬ (k ∈ K.1 ∧ (K.1 ⊆ G.1 ∨ G.1 ⊆ K.1)) from fun h => hkK h.1),
              add_zero]
        · rw [ite_eq_right (show ¬ (K.1 ⊂ G.1 ∧ k ∈ K.1) from fun h => h3 h.1.subset),
            ite_eq_right h1,
            ite_eq_right (show ¬ (k ∈ K.1 ∧ (K.1 ⊆ G.1 ∨ G.1 ⊆ K.1)) from
              fun h => h.2.elim h3 h1), add_zero]
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change starRestrictLift M G _ ∈ annX M G
      rw [mem_annX, map_sub, mul_sub, e i hi', e j hj',
        alphaClass_eq M (G.2.1.subset_ground hi') (G.2.1.subset_ground hj'), sub_self]
  exact h hp

/-- **Well-definedness of the pushforward, first factor**: for a nonempty proper flat $G$ of a
finite matroid $M$ and `p` in the Chow ideal `chowIdeal (M ／ G.1)` of $M / G$,
$x_G\,\sigma_1(p) = 0$, where $x_G$ is the generator `x M G` and $\sigma_1$ is the algebra map
`starContractLift M G`, $x_{K'} \mapsto x_{K' \cup G}$, sending the variable $x_{K'}$ of each
nonempty proper flat $K'$ of $M / G$ to the generator $x_{K' \cup G}$ (`x M`) attached to
$K' \cup G$. -/
theorem x_mul_starContractLift_eq_zero {p : MvPolynomial (ProperFlat (M ／ G.1)) ℝ}
    (hp : p ∈ chowIdeal (M ／ G.1)) : x M G * starContractLift M G p = 0 :=
  mem_annX.1 (starContractLift_mem_annX hp)

/-- **Well-definedness of the pushforward, second factor**: for a nonempty proper flat $G$ of a
finite matroid $M$ and `q` in the Chow ideal `chowIdeal (M ↾ G.1)` of $M \restriction G$,
$x_G\,\sigma_2(q) = 0$, where $x_G$ is the generator `x M G` and $\sigma_2$ is the algebra map
`starRestrictLift M G`, $x_K \mapsto x_K$, sending the variable $x_K$ of each nonempty proper flat
$K$ of $M \restriction G$ to the generator $x_K$ (`x M`) of the Chow ring of $M$ attached to $K$. -/
theorem x_mul_starRestrictLift_eq_zero {q : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ}
    (hq : q ∈ chowIdeal (M ↾ G.1)) : x M G * starRestrictLift M G q = 0 :=
  mem_annX.1 (starRestrictLift_mem_annX hq)

private theorem x_mul_starContractLift_congr {p p' : MvPolynomial (ProperFlat (M ／ G.1)) ℝ}
    (h : Ideal.Quotient.mk (chowIdeal (M ／ G.1)) p = Ideal.Quotient.mk _ p') :
    x M G * starContractLift M G p = x M G * starContractLift M G p' := by
  rw [Ideal.Quotient.eq] at h
  have := x_mul_starContractLift_eq_zero h
  rw [map_sub, mul_sub] at this
  exact sub_eq_zero.1 this

private theorem x_mul_starRestrictLift_congr {q q' : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ}
    (h : Ideal.Quotient.mk (chowIdeal (M ↾ G.1)) q = Ideal.Quotient.mk _ q') :
    x M G * starRestrictLift M G q = x M G * starRestrictLift M G q' := by
  rw [Ideal.Quotient.eq] at h
  have := x_mul_starRestrictLift_eq_zero h
  rw [map_sub, mul_sub] at this
  exact sub_eq_zero.1 this

variable (M G) in
/-- The value $x_G\,\sigma_1(p)\,\sigma_2(q)$ of the pushforward on $a \otimes b$, for chosen
representatives $p$ of `a` and $q$ of `b` (polynomials whose classes in the Chow rings of $M / G$
and of $M \restriction G$ are `a` and `b`), where $G$ is a nonempty proper flat of a matroid
$M$, $x_G$ is the generator `x M G`, $\sigma_1$ is `starContractLift M G` and $\sigma_2$ is
`starRestrictLift M G`; it does not depend on the choice (`pushAux_mk`). -/
noncomputable def pushAux (a : ChowRing (M ／ G.1)) (b : ChowRing (M ↾ G.1)) :
    ChowRing M :=
  x M G * starContractLift M G (Ideal.Quotient.mk_surjective a).choose *
    starRestrictLift M G (Ideal.Quotient.mk_surjective b).choose

/-- `pushAux M G` computed with any representatives `p` and `q`, for a nonempty proper flat $G$ of a
finite matroid $M$. -/
theorem pushAux_mk (p : MvPolynomial (ProperFlat (M ／ G.1)) ℝ)
    (q : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ) :
    pushAux M G (Ideal.Quotient.mk _ p) (Ideal.Quotient.mk _ q) =
      x M G * starContractLift M G p * starRestrictLift M G q := by
  have hp := x_mul_starContractLift_congr (M := M) (G := G)
    (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (chowIdeal (M ／ G.1)) p)).choose_spec
  have hq := x_mul_starRestrictLift_congr (M := M) (G := G)
    (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (chowIdeal (M ↾ G.1)) q)).choose_spec
  unfold pushAux
  rw [hp]
  linear_combination starContractLift M G p * hq

variable (M G) in
/-- The bilinear map $(a, b) \mapsto x_G\,\sigma_1(a)\,\sigma_2(b)$ underlying the pushforward, for
a nonempty proper flat $G$ of a finite matroid $M$: it is `pushAux M G`, with $\sigma_1$ and
$\sigma_2$ applied to representatives of $a$ and $b$, where $x_G$ is the generator `x M G`,
$\sigma_1$ is `starContractLift M G` and $\sigma_2$ is `starRestrictLift M G`. -/
noncomputable def pushBilin :
    ChowRing (M ／ G.1) →ₗ[ℝ] ChowRing (M ↾ G.1) →ₗ[ℝ] ChowRing M :=
  LinearMap.mk₂ ℝ (pushAux M G)
    (fun a a' b => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_add, pushAux_mk, pushAux_mk, pushAux_mk, map_add]
      ring)
    (fun c a b => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hs : c • Ideal.Quotient.mk (chowIdeal (M ／ G.1)) p =
          Ideal.Quotient.mk (chowIdeal (M ／ G.1)) (c • p) := by
        rw [← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul]
      rw [hs, pushAux_mk, pushAux_mk, map_smul, mul_smul_comm, smul_mul_assoc])
    (fun a b b' => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨q', rfl⟩ := Ideal.Quotient.mk_surjective b'
      rw [← map_add, pushAux_mk, pushAux_mk, pushAux_mk, map_add]
      ring)
    (fun c a b => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hs : c • Ideal.Quotient.mk (chowIdeal (M ↾ G.1)) q =
          Ideal.Quotient.mk (chowIdeal (M ↾ G.1)) (c • q) := by
        rw [← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul]
      rw [hs, pushAux_mk, pushAux_mk, map_smul, mul_smul_comm])

variable (M G) in
/-- **The pushforward $\psi^G$.** For a nonempty proper flat $G$ of a finite matroid $M$, the linear
map $\psi^G$ from $A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ to
$A^*(M)_{\mathbb{R}}$ with
$\psi^G(\prod x_{K'} \otimes \prod x_K) = x_G \prod x_{K' \cup G} \prod x_K$ for finite products
over nonempty proper flats $K'$ of $M / G$ and $K$ of $M \restriction G$: on $[p] \otimes [q]$ it
is $x_G\,\sigma_1(p)\,\sigma_2(q)$ (`starPushforward_tmul_mk`). Here $A^*(N)_{\mathbb{R}}$ is the
Chow ring `ChowRing N` of a matroid $N$ and $x_K$ its generator attached to a nonempty proper flat
$K$ of $N$; $[p]$ and $[q]$ are the classes of real polynomials $p$ and $q$ in the generators of
$A^*(M / G)_{\mathbb{R}}$ and of $A^*(M \restriction G)_{\mathbb{R}}$; and $\sigma_1$, $\sigma_2$
are the algebra maps from these polynomial rings to $A^*(M)_{\mathbb{R}}$ with
$\sigma_1(x_{K'}) = x_{K' \cup G}$ and $\sigma_2(x_K) = x_K$ (`starContractLift M G` and
`starRestrictLift M G`).

Source: T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
the Chow ring of a matroid*, Adv. Math. 409 (2022), arXiv:2002.03341, Proposition 2.21. -/
noncomputable def starPushforward :
    ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1) →ₗ[ℝ] ChowRing M :=
  TensorProduct.lift (pushBilin M G)

/-- The pushforward $\psi^G$ (`starPushforward M G`) of $[p] \otimes [q]$ is
$x_G\,\sigma_1(p)\,\sigma_2(q)$, for a nonempty proper flat $G$ of a finite matroid $M$ and real
polynomials `p` and `q` in the variables of the nonempty proper flats of $M / G$ and of
$M \restriction G$, with classes $[p]$ and $[q]$ in their Chow rings; here $x_G$ is the generator
`x M G`, $\sigma_1$ (`starContractLift M G`) sends the variable $x_{K'}$ of a nonempty proper flat
$K'$ of $M / G$ to the generator $x_{K' \cup G}$ of the Chow ring of $M$, and $\sigma_2$
(`starRestrictLift M G`) sends the variable $x_K$ of a nonempty proper flat $K$ of
$M \restriction G$ to the generator $x_K$ of the Chow ring of $M$. -/
theorem starPushforward_tmul_mk (p : MvPolynomial (ProperFlat (M ／ G.1)) ℝ)
    (q : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ) :
    starPushforward M G (Ideal.Quotient.mk _ p ⊗ₜ Ideal.Quotient.mk _ q) =
      x M G * starContractLift M G p * starRestrictLift M G q := by
  rw [starPushforward, TensorProduct.lift.tmul, pushBilin, LinearMap.mk₂_apply, pushAux_mk]

/-- The pushforward of a product of generators: for a nonempty proper flat $G$ of a finite matroid
$M$, a list $K'_1, \dots, K'_m$ of nonempty proper flats of $M / G$ and a list $K_1, \dots, K_n$ of
nonempty proper flats of $M \restriction G$,
$\psi^G(\prod_j x_{K'_j} \otimes \prod_k x_{K_k}) = x_G \prod_j x_{K'_j \cup G} \prod_k x_{K_k}$,
where $\psi^G$ is the pushforward `starPushforward M G` and, for $N$ equal to $M / G$,
$M \restriction G$ or $M$, $x_K$ is the generator of the Chow ring of $N$ attached to a nonempty
proper flat $K$ of $N$.

Source: BHMPW, arXiv:2002.03341, Proposition 2.21. -/
theorem starPushforward_tmul_list_prod (l₁ : List (ProperFlat (M ／ G.1)))
    (l₂ : List (ProperFlat (M ↾ G.1))) :
    starPushforward M G ((l₁.map (x _)).prod ⊗ₜ (l₂.map (x _)).prod) =
      x M G * (l₁.map fun K => x M (properFlatContractEquiv G.2.1 K).1).prod *
        (l₂.map fun K => x M (properFlatRestrictEquiv G.2.1 K).1).prod := by
  have h₁ : (l₁.map (x (M ／ G.1))).prod = Ideal.Quotient.mk _ (l₁.map X).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  have h₂ : (l₂.map (x (M ↾ G.1))).prod = Ideal.Quotient.mk _ (l₂.map X).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [h₁, h₂, starPushforward_tmul_mk, map_list_prod, map_list_prod, List.map_map,
    List.map_map]
  simp only [Function.comp_def, starContractLift, starRestrictLift, aeval_X]

/-- The pushforward of $1$ is $x_G$: for a nonempty proper flat $G$ of a finite matroid $M$,
$\psi^G(1) = x_G$, where $\psi^G$ is the pushforward `starPushforward M G` and $x_G$ is the
generator `x M G` attached to $G$.

Source: BHMPW, arXiv:2002.03341, Proposition 2.21. -/
theorem starPushforward_one : starPushforward M G 1 = x M G := by
  rw [Algebra.TensorProduct.one_def, ← map_one (Ideal.Quotient.mk (chowIdeal (M ／ G.1))),
    ← map_one (Ideal.Quotient.mk (chowIdeal (M ↾ G.1))), starPushforward_tmul_mk, map_one,
    map_one, mul_one, mul_one]

/-- The key identity behind the projection formula: for a nonempty proper flat $G$ of a finite
matroid $M$ and every generator $x_K$ (`x M K`),
$\psi^G(\varphi^G(x_K)\,([p] \otimes [q])) = x_K\,\psi^G([p] \otimes [q])$, where $\varphi^G$ is the
pullback `starPullback M G`, $\psi^G$ is the pushforward `starPushforward M G`, and $[p]$ and $[q]$
are the classes of real polynomials `p` and `q` in the Chow rings of $M / G$ and of
$M \restriction G$. -/
private theorem starPushforward_starPullback_x_mul (K : ProperFlat M)
    (p : MvPolynomial (ProperFlat (M ／ G.1)) ℝ) (q : MvPolynomial (ProperFlat (M ↾ G.1)) ℝ) :
    starPushforward M G (starPullback M G (x M K) *
      (Ideal.Quotient.mk _ p ⊗ₜ Ideal.Quotient.mk _ q)) =
        x M K * starPushforward M G (Ideal.Quotient.mk _ p ⊗ₜ Ideal.Quotient.mk _ q) := by
  rw [starPushforward_tmul_mk, starPullback_x]
  rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
  · subst hK
    have hk := (K.sdiff_nonempty M).some_mem
    have hi := K.2.2.1.some_mem
    rw [gen_self, alphaClass, betaClass, T_sub_mul, T_neg_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, ← map_mul, ← map_mul, map_sub,
      map_neg, starPushforward_tmul_mk, starPushforward_tmul_mk, map_mul, map_mul,
      starRestrictLift_finsum (fun S => K.2.2.1.some ∈ S),
      starContractLift_finsum (fun S => (K.sdiff_nonempty M).some ∉ S)]
    have h := x_mul_x_self_add_eq_zero M K hk.1 hk.2 hi
    have e1 : (∑ᶠ (L : ProperFlat M) (_ : L.1 ⊂ K.1 ∧ K.2.2.1.some ∈ L.1), x M L) =
        ∑ᶠ (L : ProperFlat M) (_ : K.2.2.1.some ∈ L.1 ∧ L.1 ⊂ K.1), x M L :=
      finsum_congr fun L => finsum_congr_Prop (propext and_comm) fun _ => rfl
    have e2 : (∑ᶠ (L : ProperFlat M) (_ : K.1 ⊂ L.1 ∧ (K.sdiff_nonempty M).some ∉ L.1 \ K.1),
        x M L) = ∑ᶠ (L : ProperFlat M) (_ : K.1 ⊂ L.1 ∧ (K.sdiff_nonempty M).some ∉ L.1),
          x M L :=
      finsum_congr fun L => finsum_congr_Prop (propext (and_congr_right fun _ => by
        simp [hk.2])) fun _ => rfl
    rw [e1, e2]
    linear_combination (-(starContractLift M K p * starRestrictLift M K q)) * h
  · rw [gen_of_ssubset hK, Algebra.TensorProduct.tmul_mul_tmul, one_mul, x, ← map_mul,
      starPushforward_tmul_mk, map_mul, starRestrictLift, aeval_X]
    change _ = Ideal.Quotient.mk _ (X K) * _
    rw [← x]
    simp only [Equiv.apply_symm_apply]
    ring
  · rw [gen_of_ssuperset hK, Algebra.TensorProduct.tmul_mul_tmul, one_mul, x, ← map_mul,
      starPushforward_tmul_mk, map_mul, starContractLift, aeval_X]
    change _ = Ideal.Quotient.mk _ (X K) * _
    rw [← x]
    simp only [Equiv.apply_symm_apply]
    ring
  · rw [gen_of_incomparable hK1 hK2, T_zero_mul, map_zero]
    linear_combination (-(starContractLift M G p * starRestrictLift M G q)) *
      x_mul_x_eq_zero_of_incomparable M hK1 hK2

/-- **Projection formula**: for a nonempty proper flat $G$ of a finite matroid $M$, the pushforward
$\psi^G$ (`starPushforward M G`) is a homomorphism of $A^*(M)_{\mathbb{R}}$-modules for the module
structure given by the pullback $\varphi^G$ (`starPullback M G`):
$\psi^G(\varphi^G(c)\,u) = c\,\psi^G(u)$ for every $c$ in $A^*(M)_{\mathbb{R}}$ and $u$ in
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$. Here $A^*(N)_{\mathbb{R}}$ is
the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, arXiv:2002.03341, Proposition 2.21. -/
theorem starPushforward_starPullback_mul (c : ChowRing M)
    (u : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    starPushforward M G (starPullback M G c * u) = c * starPushforward M G u := by
  have hc : c ∈ Algebra.adjoin ℝ (Set.range (x M)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  revert u
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    obtain ⟨K, rfl⟩ := hc
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact starPushforward_starPullback_x_mul K p q
    | add u v hu hv =>
      rw [T_mul_add, map_add, map_add, hu, hv, mul_add]
  | algebraMap r =>
    intro u
    rw [AlgHom.commutes, ← Algebra.smul_def, map_smul]
    exact Algebra.smul_def r (starPushforward M G u)
  | add c d _ _ hc hd =>
    intro u
    rw [map_add, T_add_mul, map_add, hc, hd, add_mul]
  | mul c d _ _ hc hd =>
    intro u
    rw [map_mul (starPullback M G) c d, T_mul_assoc, hc, hd, mul_assoc]

/-- **$\psi^G \circ \varphi^G$ is multiplication by $x_G$**: for a nonempty proper flat $G$ of a
finite matroid $M$, $\psi^G(\varphi^G(c)) = x_G\,c$ for every $c$ in the Chow ring of $M$, where
$\varphi^G$ is the pullback `starPullback M G`, $\psi^G$ is the pushforward `starPushforward M G`,
and $x_G$ is the generator `x M G` attached to $G$.

Source: BHMPW, arXiv:2002.03341, Proposition 2.21. -/
theorem starPushforward_starPullback (c : ChowRing M) :
    starPushforward M G (starPullback M G c) = x M G * c := by
  rw [← mul_one (starPullback M G c), starPushforward_starPullback_mul, starPushforward_one,
    mul_comm]

/-- The pullback of $\sigma_1(p)$ is $[p] \otimes 1$: for a nonempty proper flat $G$ of a finite
matroid $M$ and every real polynomial $p$ in the variables of the nonempty proper flats of $M / G$,
`starPullback M G` sends $\sigma_1(p)$ to $[p] \otimes 1$, where $\sigma_1$ is
`starContractLift M G` and $[p]$ is the class of $p$ in the Chow ring `ChowRing (M ／ G.1)`. -/
private theorem starPullback_comp_starContractLift :
    (starPullback M G).comp (starContractLift M G) =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ ℝ (chowIdeal (M ／ G.1))) := by
  refine MvPolynomial.algHom_ext fun K => ?_
  rw [AlgHom.comp_apply, starContractLift, aeval_X, starPullback_x_contract, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply]
  rfl

/-- The pullback of $\sigma_2(q)$ is $1 \otimes [q]$: for a nonempty proper flat $G$ of a finite
matroid $M$ and every real polynomial $q$ in the variables of the nonempty proper flats of
$M \restriction G$, `starPullback M G` sends $\sigma_2(q)$ to $1 \otimes [q]$, where $\sigma_2$ is
`starRestrictLift M G` and $[q]$ is the class of $q$ in the Chow ring `ChowRing (M ↾ G.1)`. -/
private theorem starPullback_comp_starRestrictLift :
    (starPullback M G).comp (starRestrictLift M G) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ ℝ (chowIdeal (M ↾ G.1))) := by
  refine MvPolynomial.algHom_ext fun K => ?_
  rw [AlgHom.comp_apply, starRestrictLift, aeval_X, starPullback_x_restrict, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply]
  rfl

/-- **$\varphi^G \circ \psi^G$ is multiplication by $\varphi^G(x_G)$**, where, for a nonempty proper
flat $G$ of a finite matroid $M$, $\varphi^G$ is the pullback `starPullback M G` and $\psi^G$ the
pushforward `starPushforward M G` along $G$, and $x_G$ is the generator `x M G`.

Source: BHMPW, arXiv:2002.03341, Proposition 2.21. -/
theorem starPullback_starPushforward (u : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    starPullback M G (starPushforward M G u) = starPullback M G (x M G) * u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 := congrArg (fun f => f p) (starPullback_comp_starContractLift (M := M) (G := G))
    have h2 := congrArg (fun f => f q) (starPullback_comp_starRestrictLift (M := M) (G := G))
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply] at h1 h2
    rw [starPushforward_tmul_mk, map_mul, map_mul, h1, h2, T_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, T_mul_add]

/-! ### Gradings -/

omit [M.Finite] in
private theorem T_smul_mul (c : ℝ) (a b : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    (c • a) * b = c • (a * b) :=
  smul_mul_assoc c a b

omit [M.Finite] in
private theorem T_mul_smul (c : ℝ) (a b : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    a * (c • b) = c • (a * b) :=
  mul_smul_comm c a b

omit [M.Finite] in
private theorem T_mul_zero (a : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) : a * 0 = 0 :=
  mul_zero a

omit [M.Finite] in
/-- The tensor product grading `tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1))` of
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ is multiplicative, for a
nonempty proper flat $G$ of a matroid $M$. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N`
of a matroid $N$. -/
private theorem mul_mem_tensorGrading {a b : ℕ} {u v : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)}
    (hu : u ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) a)
    (hv : v ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) b) :
    u * v ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) (a + b) := by
  refine tensorGrading_induction
    (P := fun u => u * v ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) (a + b))
    ?_ ?_ ?_ ?_ hu
  · rw [T_zero_mul]
    exact Submodule.zero_mem _
  · intro u₁ u₂ h₁ h₂
    rw [T_add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro c u h
    rw [T_smul_mul]
    exact Submodule.smul_mem _ c h
  · intro p q a₁ b₁ hpq ha₁ hb₁
    refine tensorGrading_induction (P := fun v => a₁ ⊗ₜ b₁ * v ∈
      tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) (a + b)) ?_ ?_ ?_ ?_ hv
    · rw [T_mul_zero]
      exact Submodule.zero_mem _
    · intro v₁ v₂ h₁ h₂
      rw [T_mul_add]
      exact Submodule.add_mem _ h₁ h₂
    · intro c v h
      rw [T_mul_smul]
      exact Submodule.smul_mem _ c h
    · intro p' q' a₂ b₂ hpq' ha₂ hb₂
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      have h := tmul_mem_tensorGrading (A₁ := gradedPiece (M ／ G.1))
        (A₂ := gradedPiece (M ↾ G.1)) (mul_mem_gradedPiece _ ha₁ ha₂)
        (mul_mem_gradedPiece _ hb₁ hb₂)
      rwa [show p + p' + (q + q') = a + b by omega] at h

/-- The class $\alpha_{N,i}$ (`alphaClass N i`) of a matroid $N$ and an element $i$ lies in the
degree-one piece $A^1(N)_{\mathbb{R}}$ (`gradedPiece N 1`) of the Chow ring of $N$. -/
private theorem alphaClass_mem_gradedPiece_one (N : _root_.Matroid α) (i : α) :
    alphaClass N i ∈ gradedPiece N 1 :=
  ⟨_, isHomogeneous_finsum_X N _, rfl⟩

/-- The class $\beta_{N,i}$ (`betaClass N i`) of a matroid $N$ and an element $i$ lies in the
degree-one piece $A^1(N)_{\mathbb{R}}$ (`gradedPiece N 1`) of the Chow ring of $N$. -/
private theorem betaClass_mem_gradedPiece_one (N : _root_.Matroid α) (i : α) :
    betaClass N i ∈ gradedPiece N 1 :=
  ⟨_, isHomogeneous_finsum_X N _, rfl⟩

omit [M.Finite] in
private theorem gen_mem_tensorGrading (K : ProperFlat M) :
    starPullbackGen M G K ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) 1 := by
  rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
  · rw [hK, gen_self]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
    · exact tmul_mem_tensorGrading (p := 0) (q := 1) (one_mem_gradedPiece_zero _)
        (alphaClass_mem_gradedPiece_one _ _)
    · exact tmul_mem_tensorGrading (p := 1) (q := 0) (betaClass_mem_gradedPiece_one _ _)
        (one_mem_gradedPiece_zero _)
  · rw [gen_of_ssubset hK]
    exact tmul_mem_tensorGrading (p := 0) (q := 1) (one_mem_gradedPiece_zero _)
      (x_mem_gradedPiece_one _ _)
  · rw [gen_of_ssuperset hK]
    exact tmul_mem_tensorGrading (p := 1) (q := 0) (x_mem_gradedPiece_one _ _)
      (one_mem_gradedPiece_zero _)
  · rw [gen_of_incomparable hK1 hK2]
    exact Submodule.zero_mem _

/-- **The pullback is graded**: for a nonempty proper flat $G$ of a finite matroid $M$ and every
$q$, the pullback $\varphi^G$ (`starPullback M G`) maps $A^q(M)_{\mathbb{R}}$ into the degree-$q$
piece `tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) q` of the tensor product
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$, the span of the images of
$A^p(M / G)_{\mathbb{R}} \otimes A^{p'}(M \restriction G)_{\mathbb{R}}$ over $p + p' = q$. Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$ and $A^p(N)_{\mathbb{R}}$ its
degree-$p$ piece `gradedPiece N p`.

Source: BHMPW, arXiv:2002.03341, Section 2.6. -/
theorem starPullback_mem_tensorGrading {q : ℕ} {c : ChowRing M} (hc : c ∈ gradedPiece M q) :
    starPullback M G c ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) q := by
  have key : ∀ l : List (ProperFlat M), starPullback M G (l.map (x M)).prod ∈
      tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) l.length := by
    intro l
    induction l with
    | nil =>
      have h1 : starPullback M G 1 = 1 := (starPullback M G).toRingHom.map_one
      rw [List.map_nil, List.prod_nil, h1, Algebra.TensorProduct.one_def]
      exact tmul_mem_tensorGrading (p := 0) (q := 0) (one_mem_gradedPiece_zero _)
        (one_mem_gradedPiece_zero _)
    | cons K l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, starPullback_x, List.length_cons, add_comm]
      exact mul_mem_tensorGrading (gen_mem_tensorGrading K) ih
  rw [gradedPiece_eq_span_prod] at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨l, hl, rfl⟩ := hc
    exact hl ▸ key l
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add c d _ _ hc hd => rw [map_add]; exact Submodule.add_mem _ hc hd
  | smul r c _ hc => rw [map_smul]; exact Submodule.smul_mem _ r hc

/-- The pushforward $\psi^G$ (`starPushforward M G`) maps
$A^p(M / G)_{\mathbb{R}} \otimes A^{p'}(M \restriction G)_{\mathbb{R}}$ into
$A^{p + p' + 1}(M)_{\mathbb{R}}$ (on pure tensors $a \otimes b$), for a nonempty proper flat $G$ of
a finite matroid $M$ and all $p, p' \in \mathbb{N}$; here $A^q(N)_{\mathbb{R}}$ is the graded piece
`gradedPiece N q` of the Chow ring of a matroid $N$. -/
private theorem starPushforward_tmul_mem {p p' : ℕ} {a : ChowRing (M ／ G.1)}
    {b : ChowRing (M ↾ G.1)} (ha : a ∈ gradedPiece (M ／ G.1) p)
    (hb : b ∈ gradedPiece (M ↾ G.1) p') :
    starPushforward M G (a ⊗ₜ b) ∈ gradedPiece M (p + p' + 1) := by
  rw [gradedPiece_eq_span_prod] at ha hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l₁, hl₁, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨l₂, hl₂, rfl⟩ := hb
      rw [starPushforward_tmul_list_prod]
      have h₁ : (l₁.map fun K => x M (properFlatContractEquiv G.2.1 K).1).prod ∈
          gradedPiece M p := by
        rw [gradedPiece_eq_span_prod]
        exact Submodule.subset_span ⟨l₁.map fun K => (properFlatContractEquiv G.2.1 K).1,
          by rw [List.length_map, hl₁], by rw [List.map_map]; rfl⟩
      have h₂ : (l₂.map fun K => x M (properFlatRestrictEquiv G.2.1 K).1).prod ∈
          gradedPiece M p' := by
        rw [gradedPiece_eq_span_prod]
        exact Submodule.subset_span ⟨l₂.map fun K => (properFlatRestrictEquiv G.2.1 K).1,
          by rw [List.length_map, hl₂], by rw [List.map_map]; rfl⟩
      have h := mul_mem_gradedPiece M (mul_mem_gradedPiece M (x_mem_gradedPiece_one M G) h₁) h₂
      rwa [show 1 + p + p' = p + p' + 1 by omega] at h
    | zero => rw [tmul_zero, map_zero]; exact Submodule.zero_mem _
    | add b b' _ _ hb hb' => rw [tmul_add, map_add]; exact Submodule.add_mem _ hb hb'
    | smul r b _ hb => rw [tmul_smul, map_smul]; exact Submodule.smul_mem _ r hb
  | zero => rw [zero_tmul, map_zero]; exact Submodule.zero_mem _
  | add a a' _ _ ha ha' => rw [add_tmul, map_add]; exact Submodule.add_mem _ ha ha'
  | smul r a _ ha => rw [← smul_tmul', map_smul]; exact Submodule.smul_mem _ r ha

/-- **The pushforward has degree one**: for a nonempty proper flat $G$ of a finite matroid $M$ and
every $q$, the pushforward $\psi^G$ (`starPushforward M G`) maps the degree-$q$ piece
`tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) q` of
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ into $A^{q+1}(M)_{\mathbb{R}}$,
the degree-$(q+1)$ piece `gradedPiece M (q + 1)` of the Chow ring of $M$. Here $A^*(N)_{\mathbb{R}}$
is the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, arXiv:2002.03341, Section 2.6. -/
theorem starPushforward_mem_gradedPiece {q : ℕ} {u : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)}
    (hu : u ∈ tensorGrading (gradedPiece (M ／ G.1)) (gradedPiece (M ↾ G.1)) q) :
    starPushforward M G u ∈ gradedPiece M (q + 1) := by
  refine tensorGrading_induction (P := fun u => starPushforward M G u ∈ gradedPiece M (q + 1))
    ?_ ?_ ?_ ?_ hu
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  · intro p p' a b hpp' ha hb
    exact hpp' ▸ starPushforward_tmul_mem ha hb

/-! ### Degrees -/

/-- For a finite loopless matroid $N$ of rank $r + 1$, $r \in \mathbb{N}$ (`hr : N.eRank = r + 1`),
the degree `chowDegree N hr` of the monomial of a chain of `r` nonempty proper flats, given as a
list, is one. -/
private theorem chowDegree_list (N : _root_.Matroid α) [N.Finite] [N.Loopless] {r : ℕ}
    (hr : N.eRank = r + 1) (l : List (ProperFlat N)) (hl : l.length = r)
    (hp : l.Pairwise fun K L => K.1 ⊂ L.1) : chowDegree N hr (l.map (x N)).prod = 1 := by
  subst hl
  have h := chowDegree_flag N hr l.get fun i j hij => List.pairwise_iff_get.1 hp i j hij
  have e : (l.map (x N)).prod = ∏ k, x N (l.get k) := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [e]
  exact h

/-- **Scaled uniqueness of the degree map.** For a finite loopless matroid $N$ of rank $s + 1$,
$s \in \mathbb{N}$ (`hs : N.eRank = s + 1`), a linear functional `D` on the Chow ring `ChowRing N`
vanishing off the top degree $s$ and taking the constant value `c` on the monomials of complete
flags (strictly increasing sequences of $s$ nonempty proper flats) is `c` times the degree map
`chowDegree N hs`. -/
private theorem eq_smul_chowDegree (N : _root_.Matroid α) [N.Finite] [N.Loopless] {s : ℕ}
    (hs : N.eRank = s + 1) (D : ChowRing N →ₗ[ℝ] ℝ) (c : ℝ)
    (h0 : ∀ q, q ≠ s → ∀ a ∈ gradedPiece N q, D a = 0)
    (h1 : ∀ F : Fin s → ProperFlat N, StrictMono (fun k => (F k).1) → D (∏ k, x N (F k)) = c) :
    D = c • chowDegree N hs := by
  have hdeg : IsDegreeMap N s (D - c • chowDegree N hs + chowDegree N hs) := by
    refine ⟨fun q hq a ha => ?_, fun F hF => ?_⟩
    · simp [h0 q hq a ha, chowDegree_eq_zero_of_ne N hs hq ha]
    · simp [h1 F hF, chowDegree_flag N hs F hF]
  have h := eq_chowDegree_of_isDegreeMap N hs hdeg
  refine LinearMap.ext fun a => ?_
  have ha := LinearMap.congr_fun h a
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply] at ha ⊢
  linarith

omit [M.Finite] in
private theorem rank_eq {r r₁ r₂ : ℕ} (hr : M.eRank = r + 1)
    (hr₁ : (M ／ G.1).eRank = r₁ + 1) (hr₂ : (M ↾ G.1).eRank = r₂ + 1) : r = r₂ + (r₁ + 1) := by
  have h := _root_.Matroid.eRank_contract_add_eRk (M := M) G.2.1.subset_ground
  rw [hr₁, ← _root_.Matroid.eRank_restrict, hr₂, hr] at h
  have : r₁ + 1 + (r₂ + 1) = r + 1 := by exact_mod_cast h
  omega

/-- A product of generators as a list product. -/
private theorem prod_x_eq_list_prod (N : _root_.Matroid α) {n : ℕ} (F : Fin n → ProperFlat N) :
    ∏ k, x N (F k) = ((List.ofFn F).map (x N)).prod := by
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private theorem prod_x_mem_gradedPiece (N : _root_.Matroid α) {n : ℕ} (F : Fin n → ProperFlat N) :
    ∏ k, x N (F k) ∈ gradedPiece N n := by
  rw [prod_x_eq_list_prod, gradedPiece_eq_span_prod]
  exact Submodule.subset_span ⟨List.ofFn F, List.length_ofFn, rfl⟩

/-- For a nonempty proper flat $G$ of a finite loopless matroid $M$ of rank $r + 1$ whose minors
$M / G$ and $M \restriction G$ have ranks $r_1 + 1$ and $r_2 + 1$, $r, r_1, r_2 \in \mathbb{N}$
(`hr`, `hr₁`, `hr₂`): on $a \otimes b$ with $a$ the monomial of a complete flag `F` of $M / G$ and
$b$ in the Chow ring of $M \restriction G$, the degree `chowDegree M hr` of the pushforward
`starPushforward M G` is the degree `chowDegree (M ↾ G.1) hr₂ b` of `b`. -/
private theorem chowDegree_starPushforward_flag [M.Loopless] {r r₁ r₂ : ℕ}
    (hr : M.eRank = r + 1) (hr₁ : (M ／ G.1).eRank = r₁ + 1) (hr₂ : (M ↾ G.1).eRank = r₂ + 1)
    (F : Fin r₁ → ProperFlat (M ／ G.1)) (hF : StrictMono fun k => (F k).1)
    (b : ChowRing (M ↾ G.1)) :
    chowDegree M hr (starPushforward M G ((∏ k, x _ (F k)) ⊗ₜ b)) =
      chowDegree (M ↾ G.1) hr₂ b := by
  have hrr := rank_eq hr hr₁ hr₂
  let E : ChowRing (M ↾ G.1) →ₗ[ℝ] ℝ :=
    chowDegree M hr ∘ₗ starPushforward M G ∘ₗ TensorProduct.mk ℝ _ _ (∏ k, x _ (F k))
  have hE : IsDegreeMap (M ↾ G.1) r₂ E := by
    refine ⟨fun q hq b hb => ?_, fun H hH => ?_⟩
    · have h := starPushforward_tmul_mem (M := M) (G := G) (prod_x_mem_gradedPiece _ F) hb
      exact chowDegree_eq_zero_of_ne M hr (by omega) h
    · change chowDegree M hr (starPushforward M G ((∏ k, x _ (F k)) ⊗ₜ ∏ k, x _ (H k))) = 1
      rw [prod_x_eq_list_prod, prod_x_eq_list_prod, starPushforward_tmul_list_prod]
      set l₁ := (List.ofFn F).map fun K => (properFlatContractEquiv G.2.1 K).1 with hl₁
      set l₂ := (List.ofFn H).map fun K => (properFlatRestrictEquiv G.2.1 K).1 with hl₂
      have e : x M G * ((List.ofFn F).map fun K => x M (properFlatContractEquiv G.2.1 K).1).prod *
          ((List.ofFn H).map fun K => x M (properFlatRestrictEquiv G.2.1 K).1).prod =
            ((l₂ ++ G :: l₁).map (x M)).prod := by
        rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, hl₁, hl₂,
          List.map_map, List.map_map]
        simp only [Function.comp_def]
        ring
      rw [e]
      refine chowDegree_list M hr _ (by simp [l₁, l₂]; omega) ?_
      have p₁ : l₁.Pairwise fun K L => K.1 ⊂ L.1 := by
        rw [hl₁, List.pairwise_map]
        refine List.pairwise_ofFn.2 fun i j hij => ?_
        have h := hF hij
        refine (Set.union_subset_union_left G.1 h.subset).ssubset_of_not_subset fun h' => ?_
        refine h.not_subset fun y hy => ?_
        exact (h' (Or.inl hy)).resolve_right (Set.disjoint_left.1 (contract_disjoint (F j)) hy)
      have p₂ : l₂.Pairwise fun K L => K.1 ⊂ L.1 := by
        rw [hl₂, List.pairwise_map]
        exact List.pairwise_ofFn.2 fun i j hij => hH hij
      have hG₁ : ∀ L ∈ l₁, G.1 ⊂ L.1 := by
        intro L hL
        rw [hl₁, List.mem_map] at hL
        obtain ⟨K, -, rfl⟩ := hL
        exact (properFlatContractEquiv G.2.1 K).2
      have hG₂ : ∀ L ∈ l₂, L.1 ⊂ G.1 := by
        intro L hL
        rw [hl₂, List.mem_map] at hL
        obtain ⟨K, -, rfl⟩ := hL
        exact (properFlatRestrictEquiv G.2.1 K).2
      refine List.pairwise_append.2 ⟨p₂, List.pairwise_cons.2 ⟨hG₁, p₁⟩, fun A hA B hB => ?_⟩
      rcases List.mem_cons.1 hB with rfl | hB
      · exact hG₂ A hA
      · exact (hG₂ A hA).trans (hG₁ B hB)
  exact LinearMap.congr_fun (eq_chowDegree_of_isDegreeMap (M ↾ G.1) hr₂ hE) b

/-- **The pushforward commutes with the degree maps**: for a nonempty proper flat $G$ of a finite
loopless matroid $M$ of rank $r + 1$ whose minors $M / G$ and $M \restriction G$ have ranks
$r_1 + 1$ and $r_2 + 1$ ($r, r_1, r_2 \in \mathbb{N}$), $\deg_M(\psi^G(u)) = D(u)$ for every $u$ in
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$. Here $\psi^G$ is the
pushforward `starPushforward M G`; $\deg_M$, $\deg_{M / G}$ and $\deg_{M \restriction G}$ are the
degree maps `chowDegree M hr`, `chowDegree (M ／ G.1) hr₁` and `chowDegree (M ↾ G.1) hr₂`; $D$ is
`tensorDeg (chowDegree (M ／ G.1) hr₁) (chowDegree (M ↾ G.1) hr₂)`, the linear map sending
$a \otimes b$ to $\deg_{M / G}(a)\,\deg_{M \restriction G}(b)$; and $A^*(N)_{\mathbb{R}}$ is the
Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, arXiv:2002.03341, Section 2.6, after Proposition 2.21. -/
theorem chowDegree_starPushforward [M.Loopless] {r r₁ r₂ : ℕ} (hr : M.eRank = r + 1)
    (hr₁ : (M ／ G.1).eRank = r₁ + 1) (hr₂ : (M ↾ G.1).eRank = r₂ + 1)
    (u : ChowRing (M ／ G.1) ⊗[ℝ] ChowRing (M ↾ G.1)) :
    chowDegree M hr (starPushforward M G u) =
      tensorDeg (chowDegree (M ／ G.1) hr₁) (chowDegree (M ↾ G.1) hr₂) u := by
  have hrr := rank_eq hr hr₁ hr₂
  -- For homogeneous `b`, the functional `a ↦ deg_M ψ^G(a ⊗ b)` is `deg(b)` times the degree map.
  have hb : ∀ p' (b : ChowRing (M ↾ G.1)), b ∈ gradedPiece (M ↾ G.1) p' →
      ∀ a : ChowRing (M ／ G.1), chowDegree M hr (starPushforward M G (a ⊗ₜ b)) =
        chowDegree (M ／ G.1) hr₁ a * chowDegree (M ↾ G.1) hr₂ b := by
    intro p' b hb a
    let D : ChowRing (M ／ G.1) →ₗ[ℝ] ℝ :=
      chowDegree M hr ∘ₗ starPushforward M G ∘ₗ (TensorProduct.mk ℝ _ _).flip b
    have hD := eq_smul_chowDegree (M ／ G.1) hr₁ D (chowDegree (M ↾ G.1) hr₂ b)
      (fun q hq a ha => by
        change chowDegree M hr (starPushforward M G (a ⊗ₜ b)) = 0
        by_cases hq' : q + p' + 1 = r
        · rcases lt_or_gt_of_ne hq with hlt | hlt
          · rw [gradedPiece_eq_bot (M ↾ G.1) hr₂ (show r₂ < p' by omega),
              Submodule.mem_bot] at hb
            rw [hb, tmul_zero, map_zero, map_zero]
          · rw [gradedPiece_eq_bot (M ／ G.1) hr₁ hlt, Submodule.mem_bot] at ha
            rw [ha, zero_tmul, map_zero, map_zero]
        · exact chowDegree_eq_zero_of_ne M hr hq' (starPushforward_tmul_mem ha hb))
      (fun F hF => chowDegree_starPushforward_flag hr hr₁ hr₂ F hF b)
    have h := LinearMap.congr_fun hD a
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm] at h
    exact h
  have hall : ∀ (a : ChowRing (M ／ G.1)) (b : ChowRing (M ↾ G.1)),
      chowDegree M hr (starPushforward M G (a ⊗ₜ b)) =
        chowDegree (M ／ G.1) hr₁ a * chowDegree (M ↾ G.1) hr₂ b := by
    intro a b
    have hmem : b ∈ ⨆ q, gradedPiece (M ↾ G.1) q := by
      rw [(DirectSum.Decomposition.isInternal (gradedPiece (M ↾ G.1))).submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (gradedPiece (M ↾ G.1)) (motive := fun b =>
      chowDegree M hr (starPushforward M G (a ⊗ₜ b)) =
        chowDegree (M ／ G.1) hr₁ a * chowDegree (M ↾ G.1) hr₂ b) hmem
      (fun q b hb' => hb q b hb' a) ?_ ?_
    · rw [tmul_zero, map_zero, map_zero, map_zero, mul_zero]
    · intro b b' hb₁ hb₂
      rw [tmul_add, map_add, map_add, hb₁, hb₂, map_add, mul_add]
  induction u using TensorProduct.inductionOn with
  | tmul a b => rw [hall, tensorDeg_tmul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

/-! ### The classes `ℓ(c)` -/

/-- **The pullback of $\ell_M(c)$.** For a nonempty proper flat $G$ of a finite matroid $M$ with
ground set $E$, a function `c` on subsets of $E$, an element $i \in G$ and an element
$j \in E \setminus G$,
$\varphi^G(\ell_M(c)) = \ell_{M / G}(c_1) \otimes 1 + 1 \otimes \ell_{M \restriction G}(c_2)$ with
$c_1(K) = c(K \cup G) - c(G)\,[j \notin K]$ on the subsets of the ground set $E \setminus G$ of
$M / G$ and $c_2(K) = c(K) - c(G)\,[i \in K]$ on the subsets of $G$; these are the functions of
`IsStrictlySubmodular.contract` and `IsStrictlySubmodular.restrict`. Here $\varphi^G$ is the
pullback `starPullback M G`, $\ell_N(c)$ is the class `ellClass N c` of a matroid $N$, and $[P]$ is
$1$ if $P$ holds and $0$ otherwise. -/
theorem starPullback_ellClass (c : Set α → ℝ) {i j : α} (hi : i ∈ G.1) (hj : j ∈ M.E \ G.1)
    [∀ K : Set α, Decidable (j ∈ K)] [∀ K : Set α, Decidable (i ∈ K)] :
    starPullback M G (ellClass M c) =
      ellClass (M ／ G.1) (fun K => c (K ∪ G.1) - c G.1 * if j ∈ K then 0 else 1) ⊗ₜ 1 +
        1 ⊗ₜ ellClass (M ↾ G.1) (fun K => c K - c G.1 * if i ∈ K then 1 else 0) := by
  classical
  let _ := Fintype.ofFinite (ProperFlat M)
  let _ := Fintype.ofFinite (ProperFlat (M ／ G.1))
  let _ := Fintype.ofFinite (ProperFlat (M ↾ G.1))
  -- The right-hand side, term by term.
  have r₁ : ellClass (M ／ G.1) (fun K => c (K ∪ G.1) - c G.1 * if j ∈ K then 0 else 1) ⊗ₜ[ℝ]
      (1 : ChowRing (M ↾ G.1)) =
        (∑ K : ProperFlat (M ／ G.1), c (K.1 ∪ G.1) • (x _ K ⊗ₜ[ℝ] (1 : ChowRing (M ↾ G.1)))) -
          c G.1 • (betaClass (M ／ G.1) j ⊗ₜ 1) := by
    rw [ellClass_eq_sum, sum_tmul, betaClass_eq_sum', sum_tmul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hjK : j ∈ K.1
    · simp [hjK, smul_tmul']
    · simp [hjK, sub_smul, smul_tmul', sub_tmul]
  have r₂ : (1 : ChowRing (M ／ G.1)) ⊗ₜ[ℝ]
      ellClass (M ↾ G.1) (fun K => c K - c G.1 * if i ∈ K then 1 else 0) =
        (∑ K : ProperFlat (M ↾ G.1), c K.1 • ((1 : ChowRing (M ／ G.1)) ⊗ₜ[ℝ] x _ K)) -
          c G.1 • (1 ⊗ₜ alphaClass (M ↾ G.1) i) := by
    rw [ellClass_eq_sum, tmul_sum, alphaClass_eq_sum, tmul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hiK : i ∈ K.1
    · simp [hiK, sub_smul, tmul_sub]
    · simp [hiK]
  -- The left-hand side.
  rw [ellClass_eq_sum, map_sum]
  simp only [map_smul, starPullback_x]
  have e1 : ∀ K : ProperFlat M, c K.1 • starPullbackGen M G K =
      ((if G.1 ⊂ K.1 then c K.1 • starPullbackGen M G K else 0) +
        if K.1 ⊂ G.1 then c K.1 • starPullbackGen M G K else 0) +
        if K = G then c G.1 • starPullbackGen M G G else 0 := by
    intro K
    rcases properFlat_cases M G K with hK | hK | hK | ⟨hK1, hK2⟩
    · subst hK
      simp
    · have h1 : K ≠ G := fun e => hK.ne (congrArg Subtype.val e)
      have h2 : ¬ G.1 ⊂ K.1 := fun h => hK.not_subset h.subset
      rw [ite_eq_right h1, ite_eq_left hK, ite_eq_right h2, add_zero, zero_add]
    · have h1 : K ≠ G := fun e => hK.ne (congrArg Subtype.val e).symm
      have h2 : ¬ K.1 ⊂ G.1 := fun h => hK.not_subset h.subset
      rw [ite_eq_right h1, ite_eq_left hK, ite_eq_right h2, add_zero, add_zero]
    · have h1 : K ≠ G := fun e => hK1 (e ▸ subset_rfl)
      have h2 : ¬ K.1 ⊂ G.1 := fun h => hK1 h.subset
      have h3 : ¬ G.1 ⊂ K.1 := fun h => hK2 h.subset
      rw [gen_of_incomparable hK1 hK2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        smul_zero, add_zero, add_zero]
  rw [Finset.sum_congr rfl fun K _ => e1 K, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ G),
    ← sum_equiv_subtype (properFlatContractEquiv G.2.1)
      (fun K : ProperFlat M => c K.1 • starPullbackGen M G K),
    ← sum_equiv_subtype (properFlatRestrictEquiv G.2.1)
      (fun K : ProperFlat M => c K.1 • starPullbackGen M G K), r₁, r₂]
  simp only [contract_val, gen_contract, properFlatRestrictEquiv_apply_val, gen_restrict]
  rw [← starPullback_x, starPullback_x_self hi hj, smul_sub, smul_neg]
  abel

end Star

end MathlibExt.Combinatorics.Matroid.Chow
