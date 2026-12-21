/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Smooth codes have agreement-testable tensor codes

A *short check* of degree `D` of a binary code `C` is a vector `k` orthogonal to `C` with at most
`D` nonzero entries. The code is *smooth* with parameters `(D, α, β, δ)` if for every set `I` of
at most `α n` coordinates (`n` the length) there is a set `J ⊇ I` of at most `β |I|` coordinates
such that every word `x` orthogonal to all short checks of degree `D` vanishing on `I` either
vanishes outside `J` or has at least `δ n` nonzero entries outside `J`. This is a variant of the
`(α, 1/β, δ, D)`-uniform smoothness of Dinur, Evra, Livne, Lubotzky and Mozes (Definition 3.9),
stated without passing to the code `C(I, J)`; the docstring of `IsSmooth` lists the four
differences.

The main result, `agreementTestable_of_isSmooth`, is a variant of their Lemma 3.10, whose proof
(after Dinur, Sudan and Wigderson) it follows: a smooth code of relative distance `δ₁` is
agreement testable (`AgreementTestable`, Definition 3.6) with a constant depending only on
`D, δ₁, α, β, δ`.

* `exists_inTensor_extension`: if restriction to a set `K` of coordinates is injective on `C`,
  an array whose rows lie in `C` and an array whose columns lie in `C` that agree on `K × L` have
  a common tensor codeword equal to the second array on the columns in `L`.
* `dotProduct_sub_eq_zero_of_isShortCheck`: every row of `f - h` is orthogonal to every short
  check vanishing on the heavy columns of `f - h`.

The proof of the existence of the common tensor codeword replaces the dimension count of the
source by an explicit left inverse of the restriction map.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Definitions 3.6 and 3.9 and Lemma 3.10.
* I. Dinur, M. Sudan and A. Wigderson, *Robust local testability of tensor products of LDPC
  codes*, APPROX-RANDOM 2006 (not read; unverified).
-/

namespace MathlibExt.Combinatorics.GoodLTC.BaseCodes

open Finset

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Short check of a binary code.** For a finite set $E$, a linear code
$C \subseteq \mathbb{F}_2^E$ and $D \in \mathbb{N}$, a word $k \in \mathbb{F}_2^E$ is a short
check of degree $D$ of $C$ if $\sum_{e \in E} c_e k_e = 0$ for every $c \in C$ and $k$ has at
most $D$ nonzero entries.

Source: after the short constraints $C^{\perp}_{\le d}$ in the notation before Definition 3.9 of
I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
arXiv:2207.11929v1. -/
def IsShortCheck (C : Submodule (ZMod 2) (ι → ZMod 2)) (D : ℕ) (k : ι → ZMod 2) : Prop :=
  (∀ c ∈ C, c ⬝ᵥ k = 0) ∧ hammingNorm k ≤ D

/-- **Smooth binary code.** For a finite set $E$ with $n = \lvert E \rvert$ elements, a linear code
$C \subseteq \mathbb{F}_2^E$, $D \in \mathbb{N}$ and $\alpha, \beta, \delta \in \mathbb{R}$, the
code $C$ is smooth with parameters $(D, \alpha, \beta, \delta)$ if for every $I \subseteq E$ with
$\lvert I \rvert \le \alpha n$ there is $J \subseteq E$ with $I \subseteq J$ and
$\lvert J \rvert \le \beta \lvert I \rvert$ such that every $x \in \mathbb{F}_2^E$ with
$\sum_{e \in E} x_e k_e = 0$ for all short checks $k$ of degree $D$ of $C$ that vanish on $I$
either vanishes outside $J$ or has at least $\delta n$ nonzero entries outside $J$.

Source's version: Definition 3.9 of the source differs in four ways.
* Its parameter $\beta'$ is the inverse of $\beta$: it bounds
  $\lvert J \rvert \le \beta'^{-1} \lvert I \rvert$.
* It measures the distance of its code $C(I, J)$ relative to the length
  $\lvert [n] \setminus J \rvert$, while here at least $\delta n$ nonzero entries outside $J$ are
  required, which is stronger.
* It requires $C$ to be a $D$-LDPC code, which is not required here.
* It requires $0 < \alpha, \beta', \delta < 1$ and $D \le n$, while here the parameters are
  unrestricted.

Source: after the $(\alpha, 1/\beta, \delta, D)$-uniform smoothness of Definition 3.9 of I. Dinur,
S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
def IsSmooth (C : Submodule (ZMod 2) (ι → ZMod 2)) (D : ℕ) (α β δ : ℝ) : Prop :=
  ∀ I : Finset ι, (I.card : ℝ) ≤ α * Fintype.card ι →
    ∃ J : Finset ι, I ⊆ J ∧ (J.card : ℝ) ≤ β * I.card ∧
      ∀ x : ι → ZMod 2, (∀ k, IsShortCheck C D k → (∀ i ∈ I, k i = 0) → x ⬝ᵥ k = 0) →
        (∀ i ∉ J, x i = 0) ∨
          δ * Fintype.card ι ≤ (univ.filter fun i => i ∉ J ∧ x i ≠ 0).card

/-- **Smooth codes have large distance.** Let $E$ be a finite set with $n = \lvert E \rvert$
elements, $C \subseteq \mathbb{F}_2^E$ a linear code that is smooth with parameters
$(D, \alpha, \beta, \delta)$, where $\alpha \ge 0$. Then every nonzero codeword of $C$ has at
least $\delta n$ nonzero entries.

Source: after the remark following Definition 3.9 of I. Dinur, S. Evra, R. Livne, A. Lubotzky
and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
theorem IsSmooth.le_hammingNorm {C : Submodule (ZMod 2) (ι → ZMod 2)} {D : ℕ} {α β δ : ℝ}
    (h : IsSmooth C D α β δ) (hα : 0 ≤ α) {c : ι → ZMod 2} (hc : c ∈ C) (hne : c ≠ 0) :
    δ * Fintype.card ι ≤ hammingNorm c := by
  obtain ⟨J, -, hJ, hx⟩ := h ∅ (by simp only [card_empty, Nat.cast_zero]; positivity)
  have hJe : J = ∅ := by
    rw [card_empty, Nat.cast_zero, mul_zero] at hJ
    exact card_eq_zero.mp (by exact_mod_cast le_antisymm hJ (Nat.cast_nonneg _))
  subst hJe
  rcases hx c fun k hk _ => hk.1 c hc with h0 | h0
  · exact absurd (funext fun i => h0 i (notMem_empty i)) hne
  · simpa [hammingNorm] using h0

end Generic

variable {r : ℕ}

/-- The linear map keeping the coordinates in `K` and replacing the others by `0`. -/
private def keepOn (K : Finset (Fin r)) : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) where
  toFun x i := if i ∈ K then x i else 0
  map_add' x y := by funext i; by_cases hi : i ∈ K <;> simp [hi]
  map_smul' c x := by funext i; by_cases hi : i ∈ K <;> simp [hi]

private theorem keepOn_apply (K : Finset (Fin r)) (x : Fin r → ZMod 2) (i : Fin r) :
    keepOn K x i = if i ∈ K then x i else 0 := rfl

/-- **Common tensor codeword extending given columns.** Let $C \subseteq \mathbb{F}_2^r$ be a linear
code and $K, L \subseteq \{0, \dots, r - 1\}$ such that the only codeword of $C$ vanishing on $K$
is $0$. Let $f = (f_{ij})$ and $h = (h_{ij})$ be $r \times r$ arrays over $\mathbb{F}_2$ such that
every row of $f$ and every column of $h$ lies in $C$, with $f_{ij} = h_{ij}$ for all $i \in K$
and $j \in L$. Then there is an $r \times r$ array $w$ in the tensor code $C \otimes C$, whose
rows and columns all lie in $C$, such that the column $j$ of $w$ equals the column $j$ of $h$ for
every $j \in L$. -/
theorem exists_inTensor_extension (C : Submodule (ZMod 2) (Fin r → ZMod 2))
    (K L : Finset (Fin r)) (hK : ∀ c ∈ C, (∀ i ∈ K, c i = 0) → c = 0)
    (f h : Fin r → Fin r → ZMod 2) (hf : ∀ i, f i ∈ C) (hh : ∀ j, (fun i => h i j) ∈ C)
    (hfh : ∀ i ∈ K, ∀ j ∈ L, f i j = h i j) :
    ∃ w, InTensor C w ∧ ∀ j ∈ L, (fun i => w i j) = fun i => h i j := by
  classical
  set φ : C →ₗ[ZMod 2] (Fin r → ZMod 2) := keepOn K ∘ₗ C.subtype with hφ
  have hker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h0 := hK c c.2 (fun i hi => by
      have := congrFun hc i
      simpa [hφ, keepOn_apply, hi] using this)
    exact Subtype.ext h0
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective φ hker
  have hgφ : ∀ c : C, g (keepOn K c) = c := fun c => by
    simpa [hφ] using LinearMap.congr_fun hg c
  set w : Fin r → Fin r → ZMod 2 :=
    fun i j => (g (keepOn K fun i' => f i' j) : Fin r → ZMod 2) i with hw
  refine ⟨w, ⟨fun i => ?_, fun j => (g (keepOn K fun i' => f i' j)).2⟩, fun j hj => ?_⟩
  · -- each row of `w` is a linear combination of the rows of `f`
    set ℓ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      LinearMap.proj i ∘ₗ C.subtype ∘ₗ g ∘ₗ keepOn K with hℓ
    have hrow : w i = ∑ k, ℓ (fun j => if k = j then 1 else 0) • f k := by
      funext j
      have := LinearMap.pi_apply_eq_sum_univ ℓ (fun i' => f i' j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show w i j = ℓ (fun i' => f i' j) from rfl, this]
      simp only [smul_eq_mul, mul_comm]
    rw [hrow]
    exact C.sum_mem fun k _ => C.smul_mem _ (hf k)
  · have hkeep : keepOn K (fun i' => f i' j) = keepOn K (fun i' => h i' j) := by
      funext i
      by_cases hi : i ∈ K
      · simp [keepOn_apply, hi, hfh i hi j hj]
      · simp [keepOn_apply, hi]
    funext i
    simp only [hw, hkeep]
    rw [hgφ ⟨fun i' => h i' j, hh j⟩]

/-- A codeword of a code of relative distance at least `δ` that vanishes outside a set `S` with
`|S| < δ r` is `0`. -/
private theorem eq_zero_of_card_lt {C : Submodule (ZMod 2) (Fin r → ZMod 2)} {δ : ℝ}
    (hC : RelDistAtLeast C δ) {c : Fin r → ZMod 2} (hc : c ∈ C) {S : Finset (Fin r)}
    (hS : ∀ i ∉ S, c i = 0) (hcard : (S.card : ℝ) < δ * r) : c = 0 := by
  by_contra hne
  have h1 := hC c hc hne
  have h2 : hammingNorm c ≤ S.card := by
    unfold hammingNorm
    exact card_le_card fun i hi => by
      by_contra hiS
      exact (mem_filter.mp hi).2 (hS i hiS)
  have : (hammingNorm c : ℝ) ≤ S.card := by exact_mod_cast h2
  linarith

/-- Counting the entries of an `r × r` array satisfying `P` column by column. -/
private theorem card_filter_prod_eq_sum_right (P : Fin r → Fin r → Prop) [DecidableRel P] :
    (univ.filter fun p : Fin r × Fin r => P p.1 p.2).card =
      ∑ j, (univ.filter fun i => P i j).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin r × Fin r => p.2) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq hpq => ?_) (fun i hi => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← hp.2]; exact hp.1
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Prod.ext hpq (hp.2.trans hq.2.symm)
  · simp only [mem_filter, mem_univ, true_and] at hi
    exact ⟨(i, j), by simp [hi], rfl⟩

/-- Counting the entries of an `r × r` array satisfying `P` row by row. -/
private theorem card_filter_prod_eq_sum_left (P : Fin r → Fin r → Prop) [DecidableRel P] :
    (univ.filter fun p : Fin r × Fin r => P p.1 p.2).card =
      ∑ i, (univ.filter fun j => P i j).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin r × Fin r => p.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq hpq => ?_) (fun j hj => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← hp.2]; exact hp.1
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  · simp only [mem_filter, mem_univ, true_and] at hj
    exact ⟨(i, j), by simp [hj], rfl⟩

/-- **Rows of the difference pass the short checks away from heavy columns.** Let
$C \subseteq \mathbb{F}_2^r$ be a linear code whose nonzero codewords all have Hamming weight at
least $\delta r$, with $\delta \in \mathbb{R}$, let $D \in \mathbb{N}$, and let $f = (f_{ij})$
and $h = (h_{ij})$ be $r \times r$ arrays over $\mathbb{F}_2$ such that every row of $f$ and
every column of $h$ lies in $C$. Let $k$ be a short check of degree $D$ of $C$ with $k_j = 0$
for every column $j$ such that $\delta r \le D \cdot \lvert \{i : f_{ij} \ne h_{ij}\} \rvert$.
Then $\sum_{j < r} (f_{ij} - h_{ij}) k_j = 0$ for every row $i < r$. -/
theorem dotProduct_sub_eq_zero_of_isShortCheck {C : Submodule (ZMod 2) (Fin r → ZMod 2)}
    {δ : ℝ} (hC : RelDistAtLeast C δ) {D : ℕ}
    {f h : Fin r → Fin r → ZMod 2} (hf : ∀ i, f i ∈ C) (hh : ∀ j, (fun i => h i j) ∈ C)
    {k : Fin r → ZMod 2} (hk : IsShortCheck C D k)
    (hkI : ∀ j, δ * r ≤ D * (univ.filter fun i => f i j ≠ h i j).card → k j = 0) (i : Fin r) :
    (fun j => f i j - h i j) ⬝ᵥ k = 0 := by
  classical
  by_cases hk0 : k = 0
  · simp [hk0]
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · exact absurd (hammingNorm_eq_zero.1 (Nat.le_zero.1 (h0 ▸ hk.2))) hk0
    · exact h0
  have hδ : 0 < δ * r := by
    by_contra hneg
    push Not at hneg
    exact hk0 (funext fun j => hkI j (le_trans hneg (by positivity)))
  -- the vector `v = (f - h) k` is a combination of columns of `h`, hence a codeword
  set v : Fin r → ZMod 2 := fun i => (fun j => f i j - h i j) ⬝ᵥ k with hv
  have hv' : v = -∑ j, k j • fun i => h i j := by
    funext i
    have h0 : f i ⬝ᵥ k = 0 := hk.1 _ (hf i)
    simp only [hv, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.neg_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [show ∑ j, f i j * k j = 0 from h0]
    simp [mul_comm]
  have hvC : v ∈ C := by
    rw [hv']; exact C.neg_mem (C.sum_mem fun j _ => C.smul_mem _ (hh j))
  -- and it is light, since it is supported on the union of the light columns met by `k`
  set S := univ.filter fun j => k j ≠ 0 with hS
  have hsub : (univ.filter fun i => v i ≠ 0) ⊆
      S.biUnion fun j => univ.filter fun i => f i j ≠ h i j := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, hS]
    by_contra hcon
    push Not at hcon
    apply hi
    simp only [hv, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hkj : k j = 0
    · simp [hkj]
    · simp [hcon j hkj]
  have hw : (hammingNorm v : ℝ) < δ * r := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · have : hammingNorm v = 0 := by
        unfold hammingNorm
        rw [card_eq_zero, ← subset_empty]
        refine hsub.trans ?_
        rw [hSe, biUnion_empty]
      rw [this]; simpa using hδ
    · have h1 : hammingNorm v ≤ ∑ j ∈ S, (univ.filter fun i => f i j ≠ h i j).card :=
        (card_le_card hsub).trans card_biUnion_le
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      have h2 : (D : ℝ) * ∑ j ∈ S, ((univ.filter fun i => f i j ≠ h i j).card : ℝ) <
          ∑ j ∈ S, δ * r := by
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum_of_nonempty hSne fun j hj => ?_
        by_contra hle
        push Not at hle
        exact (mem_filter.mp hj).2 (hkI j hle)
      have h3 : (∑ j ∈ S, δ * r : ℝ) ≤ D * (δ * r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (S.card : ℝ) ≤ D := by exact_mod_cast hk.2
        exact mul_le_mul_of_nonneg_right this hδ.le
      have h1' : (hammingNorm v : ℝ) ≤
          ∑ j ∈ S, ((univ.filter fun i => f i j ≠ h i j).card : ℝ) := by
        exact_mod_cast h1
      by_contra hcon
      push Not at hcon
      nlinarith
  by_contra hne
  have hv0 : v ≠ 0 := fun h0 => hne (congrFun h0 i)
  exact absurd (hC v hvC hv0) (not_le.mpr hw)

/-- **Agreement constant of a smooth code.** For $D \in \mathbb{N}$ and
$\delta_1, \alpha, \beta, \delta \in \mathbb{R}$, the real number

$$\min\Bigl\{\frac{\tau}{2}, \frac{1}{1/\delta + \beta D / \delta_1}\Bigr\}, \qquad
\tau = \min\Bigl\{\frac{\alpha \delta_1}{D}, \delta_1 \delta, \frac{\delta_1^2}{\beta D}\Bigr\},$$

with the convention $x / 0 = 0$.

Source: defined here. -/
noncomputable def agreementConst (D : ℕ) (δ₁ α β δ : ℝ) : ℝ :=
  min (min (min (α * δ₁ / D) (δ₁ * δ)) (δ₁ ^ 2 / (β * D)) / 2) (1 / (1 / δ + β * D / δ₁))

theorem agreementConst_pos {D : ℕ} {δ₁ α β δ : ℝ} (hD : 0 < D) (hδ₁ : 0 < δ₁) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 < δ) : 0 < agreementConst D δ₁ α β δ := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold agreementConst
  exact lt_min (by positivity) (by positivity)

/-- **Smooth codes are agreement testable.** Let $D \ge 1$ be an integer,
$\delta_1, \alpha, \beta, \delta > 0$, and $C \subseteq \mathbb{F}_2^r$ a linear code whose
nonzero codewords all have Hamming weight at least $\delta_1 r$ and which is smooth with
parameters $(D, \alpha, \beta, \delta)$. Then $C$ is agreement testable with constant

$$\sigma = \min\Bigl\{\frac{\tau}{2}, \frac{1}{1/\delta + \beta D / \delta_1}\Bigr\}, \qquad
\tau = \min\Bigl\{\frac{\alpha \delta_1}{D}, \delta_1 \delta, \frac{\delta_1^2}{\beta D}\Bigr\}.$$

Source's version: Lemma 3.10 of the source takes a code that is
$(\alpha, \beta', \delta, D)$-uniformly smooth in the sense of its Definition 3.9 with
$\alpha / \beta' < \min\{1/2, \delta\}$, and gives the constant $\alpha \delta / D$; here
smoothness is the variant above, no condition links $\alpha$, $\beta$ and $\delta$, and the
constant is $\sigma$.

Source: after Lemma 3.10 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally
testable codes*, arXiv:2207.11929v1. -/
theorem agreementTestable_of_isSmooth {C : Submodule (ZMod 2) (Fin r → ZMod 2)} {D : ℕ}
    {δ₁ α β δ : ℝ} (hD : 0 < D) (hδ₁ : 0 < δ₁) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hC : RelDistAtLeast C δ₁) (hsm : IsSmooth C D α β δ) :
    AgreementTestable C (agreementConst D δ₁ α β δ) := by
  intro f h hf hh
  set σ := agreementConst D δ₁ α β δ with hσ
  set τ := min (min (α * δ₁ / D) (δ₁ * δ)) (δ₁ ^ 2 / (β * D)) with hτ
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hσpos : 0 < σ := agreementConst_pos hD hδ₁ hα hβ hδ
  have hστ : σ ≤ τ / 2 := min_le_left _ _
  have hσ2 : σ ≤ 1 / (1 / δ + β * D / δ₁) := min_le_right _ _
  have hτ1 : τ ≤ α * δ₁ / D := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ δ₁ * δ := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ δ₁ ^ 2 / (β * D) := min_le_right _ _
  set T : ℕ := (univ.filter fun p : Fin r × Fin r => f p.1 p.2 ≠ h p.1 p.2).card with hT
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  by_cases hbig : τ * (r : ℝ) ^ 2 ≤ T
  · -- many disagreements: the zero codeword works
    refine ⟨0, ⟨fun _ => C.zero_mem, fun _ => C.zero_mem⟩, ?_⟩
    have h1 : ((univ.filter fun i => f i ≠ (0 : Fin r → Fin r → ZMod 2) i).card : ℝ) ≤ r := by
      have := card_filter_le (univ : Finset (Fin r))
        (fun i => f i ≠ (0 : Fin r → Fin r → ZMod 2) i)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : ((univ.filter fun j => (fun i => h i j) ≠
        (fun i => (0 : Fin r → Fin r → ZMod 2) i j)).card : ℝ) ≤ r := by
      have := card_filter_le (univ : Finset (Fin r))
        (fun j => (fun i => h i j) ≠ (fun i => (0 : Fin r → Fin r → ZMod 2) i j))
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc σ * r * (_ + _) ≤ σ * r * (r + r) := by gcongr
      _ = 2 * σ * (r : ℝ) ^ 2 := by ring
      _ ≤ τ * (r : ℝ) ^ 2 := by gcongr; linarith
      _ ≤ T := hbig
  push Not at hbig
  have hrpos : (0 : ℝ) < r := by
    rcases hr0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hbig
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hbig
      exact absurd hbig (not_lt.mpr (Nat.cast_nonneg _))
  have hτpos : 0 < τ := by linarith
  -- the heavy columns `I₂` and the set `J₂` that smoothness attaches to them
  set colw : Fin r → ℕ := fun j => (univ.filter fun i => f i j ≠ h i j).card with hcolw
  set roww : Fin r → ℕ := fun i => (univ.filter fun j => f i j ≠ h i j).card with hroww
  have hTcol : (T : ℝ) = ∑ j, (colw j : ℝ) := by
    rw [hT, card_filter_prod_eq_sum_right (fun i j => f i j ≠ h i j)]; push_cast; rfl
  have hTrow : (T : ℝ) = ∑ i, (roww i : ℝ) := by
    rw [hT, card_filter_prod_eq_sum_left (fun i j => f i j ≠ h i j)]; push_cast; rfl
  set I₂ := univ.filter fun j => δ₁ * r ≤ D * (colw j : ℝ) with hI₂
  have hI₂T : (I₂.card : ℝ) * (δ₁ * r) ≤ D * T := by
    calc (I₂.card : ℝ) * (δ₁ * r) = ∑ j ∈ I₂, δ₁ * r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ I₂, (D : ℝ) * colw j := sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j, (D : ℝ) * colw j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = D * T := by rw [← mul_sum, hTcol]
  have hI₂le : (I₂.card : ℝ) ≤ D * T / (δ₁ * r) := by
    rw [le_div_iff₀ (by positivity)]; exact hI₂T
  have hI₂α : (I₂.card : ℝ) ≤ α * Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    calc (I₂.card : ℝ) ≤ D * T / (δ₁ * r) := hI₂le
      _ ≤ D * (τ * r ^ 2) / (δ₁ * r) := by gcongr
      _ = (τ * D / δ₁) * r := by field_simp
      _ ≤ (α * δ₁ / D * D / δ₁) * r := by gcongr
      _ = α * r := by field_simp
  obtain ⟨J₂, -, hJ₂card, hJ₂⟩ := hsm I₂ hI₂α
  have hJ₂le : (J₂.card : ℝ) ≤ β * D * T / (δ₁ * r) := by
    calc (J₂.card : ℝ) ≤ β * I₂.card := hJ₂card
      _ ≤ β * (D * T / (δ₁ * r)) := by gcongr
      _ = β * D * T / (δ₁ * r) := by ring
  -- every row of `f - h` vanishes outside `J₂` or is heavy outside `J₂`
  have hrow : ∀ i, (∀ j ∉ J₂, f i j - h i j = 0) ∨
      δ * Fintype.card (Fin r) ≤
        (univ.filter fun j => j ∉ J₂ ∧ f i j - h i j ≠ 0).card := by
    intro i
    refine hJ₂ (fun j => f i j - h i j) fun k hk hkI => ?_
    refine dotProduct_sub_eq_zero_of_isShortCheck hC hf hh hk
      (fun j hj => hkI j ?_) i
    simp only [hI₂, mem_filter, mem_univ, true_and]
    exact hj
  set J₁ := univ.filter fun i => ¬ ∀ j ∉ J₂, f i j - h i j = 0 with hJ₁
  have hJ₁T : (J₁.card : ℝ) * (δ * r) ≤ T := by
    calc (J₁.card : ℝ) * (δ * r) = ∑ i ∈ J₁, δ * r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J₁, (roww i : ℝ) := by
          refine sum_le_sum fun i hi => ?_
          have hi' := (mem_filter.mp hi).2
          rcases hrow i with h0 | h0
          · exact absurd h0 hi'
          · rw [Fintype.card_fin] at h0
            refine h0.trans ?_
            exact_mod_cast card_le_card fun j hj => by
              simp only [mem_filter, mem_univ, true_and] at hj ⊢
              exact fun he => hj.2 (by rw [he, sub_self])
      _ ≤ ∑ i, (roww i : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = T := hTrow.symm
  have hJ₁le : (J₁.card : ℝ) ≤ T / (δ * r) := by
    rw [le_div_iff₀ (by positivity)]; exact hJ₁T
  have hJ₁lt : (J₁.card : ℝ) < δ₁ * r := by
    calc (J₁.card : ℝ) ≤ T / (δ * r) := hJ₁le
      _ < τ * r ^ 2 / (δ * r) := by gcongr
      _ = τ / δ * r := by field_simp
      _ ≤ δ₁ * δ / δ * r := by gcongr
      _ = δ₁ * r := by field_simp
  have hJ₂lt : (J₂.card : ℝ) < δ₁ * r := by
    calc (J₂.card : ℝ) ≤ β * D * T / (δ₁ * r) := hJ₂le
      _ < β * D * (τ * r ^ 2) / (δ₁ * r) := by gcongr
      _ = τ * (β * D) / δ₁ * r := by field_simp
      _ ≤ δ₁ ^ 2 / (β * D) * (β * D) / δ₁ * r := by gcongr
      _ = δ₁ * r := by field_simp
  -- the common tensor codeword, equal to `h` on the columns outside `J₂`
  obtain ⟨w, hw, hwcol⟩ := exists_inTensor_extension C J₁ᶜ J₂ᶜ
    (fun c hc hcK => eq_zero_of_card_lt hC hc (fun i hi => hcK i (mem_compl.mpr hi)) hJ₁lt)
    f h hf hh (fun i hi j hj => by
      have hi' : i ∉ J₁ := mem_compl.mp hi
      simp only [hJ₁, mem_filter, mem_univ, true_and, not_not] at hi'
      exact sub_eq_zero.mp (hi' j (mem_compl.mp hj)))
  refine ⟨w, hw, ?_⟩
  have hrows : (univ.filter fun i => f i ≠ w i) ⊆ J₁ := by
    intro i hi
    by_contra hiJ
    have hi' := (mem_filter.mp hi).2
    apply hi'
    have hfw : f i - w i = 0 := by
      refine eq_zero_of_card_lt hC (C.sub_mem (hf i) (hw.1 i)) (S := J₂) (fun j hj => ?_) hJ₂lt
      have h1 := congrFun (hwcol j (mem_compl.mpr hj)) i
      simp only [hJ₁, mem_filter, mem_univ, true_and, not_not] at hiJ
      have h2 := sub_eq_zero.mp (hiJ j hj)
      simp only [Pi.sub_apply]
      rw [h2, ← h1, sub_self]
    exact sub_eq_zero.mp hfw
  have hcols : (univ.filter fun j => (fun i => h i j) ≠ (fun i => w i j)) ⊆ J₂ := by
    intro j hj
    by_contra hjJ
    exact (mem_filter.mp hj).2 (hwcol j (mem_compl.mpr hjJ)).symm
  have hc1 : ((univ.filter fun i => f i ≠ w i).card : ℝ) ≤ J₁.card := by
    exact_mod_cast card_le_card hrows
  have hc2 : ((univ.filter fun j => (fun i => h i j) ≠ (fun i => w i j)).card : ℝ) ≤
      J₂.card := by
    exact_mod_cast card_le_card hcols
  have hK : 0 < 1 / δ + β * D / δ₁ := by positivity
  calc σ * r * (_ + _) ≤ σ * r * (T / (δ * r) + β * D * T / (δ₁ * r)) := by
        gcongr
        · exact hc1.trans hJ₁le
        · exact hc2.trans hJ₂le
    _ = σ * (1 / δ + β * D / δ₁) * T := by field_simp
    _ ≤ 1 / (1 / δ + β * D / δ₁) * (1 / δ + β * D / δ₁) * T := by gcongr
    _ = T := by field_simp

end MathlibExt.Combinatorics.GoodLTC.BaseCodes

end
