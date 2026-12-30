/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Product-form stationary distributions on dilated simplices

For a family of functions $\pi_l$ on the integer points of the dilated simplices
$\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$, this file defines product form and
the compatibility relations (a) and (b) between consecutive simplices. It shows that product form
on the simplices $\Gamma_l$, $l \ge m$, implies both relations, for every $m$, and that a family
positive on every $\Gamma_l$, $l \ge 1$, has product form if and only if it satisfies both
relations. It also shows that product form is unchanged when each $\pi_l$ is multiplied by a
positive constant.
-/

public section

namespace Domains.Biology.Dynamics.ProductFormCompatibility

open Finset
open Finset.Nat (antidiagonalTuple mem_antidiagonalTuple)

-- `WantedExt.Biology.ProductFormStationaryWanted.productWeight` is the Anderson–Cotter weight of a
-- fixed form, while product form here allows arbitrary positive factors and one constant per
-- simplex; `WantedExt.Biology.ProductFormStationaryWanted.IsStationaryMeasure` is not used, since
-- the criterion concerns the family `π l` alone.

variable {n : ℕ}

-- The dilated simplex `Γ_l` is Mathlib's `Finset.Nat.antidiagonalTuple n l`, the `n`-tuples of
-- natural numbers with sum `l`.

/-- **Product form on dilated simplices.** A family of functions $\pi_l$ on the dilated simplices
$\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$,
$l \in \mathcal I = \mathbb{Z}_{\ge m}$, has product form if there are functions
$f_i : \mathbb{N} \to \mathbb{R}_{>0}$, $i = 1, \dots, n$, and constants $Z_l > 0$ with

$$
\pi_l(x) = Z_l^{-1} \prod_i f_i(x_i)
$$

for every $l \ge m$ and $x \in \Gamma_l$. Allowing arbitrary positive constants $Z_l$ is
introduced here; when each $\pi_l$ sums to $1$ on $\Gamma_l$ they are the normalizing constants
$Z_l = \sum_{x \in \Gamma_l} \prod_i f_i(x_i)$.

Source: as defined on the repository page [Algebraic criterion for product-form stationary
distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md),
which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to Product-form
Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
def IsProductForm (m : ℕ) (π : ℕ → (Fin n → ℕ) → ℝ) : Prop :=
  ∃ f : Fin n → ℕ → ℝ, (∀ i a, 0 < f i a) ∧ ∃ Z : ℕ → ℝ, (∀ l, m ≤ l → 0 < Z l) ∧
    ∀ l, m ≤ l → ∀ x ∈ antidiagonalTuple n l, π l x = (Z l)⁻¹ * ∏ i, f i (x i)

/-- **Compatibility relation (a).** A family of functions $\pi_l$ on the integer points
$\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$ of the $l$-th dilated simplex,
$l \in \mathcal I = \mathbb{Z}_{\ge m}$, satisfies relation (a) if for every $i \ge m$, all species
$j, k$ and all $x, x + e_j - e_k \in \Gamma_i$ and $y, y + e_j - e_k \in \Gamma_{i+1}$ with
$x_j = y_j$ and $x_k = y_k$,

$$
\pi_i(x + e_j - e_k)\,\pi_{i+1}(y) = \pi_{i+1}(y + e_j - e_k)\,\pi_i(x),
$$

where $e_j$ is the $j$-th unit vector. The difference is taken coordinatewise in $\mathbb{N}$, so
for $j \ne k$ the condition $x + e_j - e_k \in \Gamma_i$ forces $x_k \ge 1$.

Source: as defined on the repository page [Algebraic criterion for product-form stationary
distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md),
which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to Product-form
Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
def CompatibilityA (m : ℕ) (π : ℕ → (Fin n → ℕ) → ℝ) : Prop :=
  ∀ i, m ≤ i → ∀ (j k : Fin n) (x y : Fin n → ℕ), x ∈ antidiagonalTuple n i →
    x + Pi.single j 1 - Pi.single k 1 ∈ antidiagonalTuple n i → y ∈ antidiagonalTuple n (i + 1) →
    y + Pi.single j 1 - Pi.single k 1 ∈ antidiagonalTuple n (i + 1) → x j = y j → x k = y k →
    π i (x + Pi.single j 1 - Pi.single k 1) * π (i + 1) y =
      π (i + 1) (y + Pi.single j 1 - Pi.single k 1) * π i x

/-- **Compatibility relation (b).** A family of functions $\pi_l$ on the integer points
$\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$ of the $l$-th dilated simplex,
$l \in \mathcal I = \mathbb{Z}_{\ge m}$, satisfies relation (b) if for every $i \ge m$, all species
$j, k$ and all $x, z \in \Gamma_i$ and $y, w \in \Gamma_{i+1}$ with $x_j = y_j$ and $z_k = w_k$ (so
that $x + e_j, z + e_k \in \Gamma_{i+1}$ and $y + e_j, w + e_k \in \Gamma_{i+2}$),

$$
\pi_{i+1}(x + e_j)\,\pi_{i+1}(y)\,\pi_{i+2}(w + e_k)\,\pi_i(z) =
  \pi_{i+1}(z + e_k)\,\pi_{i+1}(w)\,\pi_{i+2}(y + e_j)\,\pi_i(x),
$$

where $e_j$ is the $j$-th unit vector.

Source: as defined on the repository page [Algebraic criterion for product-form stationary
distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md),
which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to Product-form
Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
def CompatibilityB (m : ℕ) (π : ℕ → (Fin n → ℕ) → ℝ) : Prop :=
  ∀ i, m ≤ i → ∀ (j k : Fin n) (x y z w : Fin n → ℕ), x ∈ antidiagonalTuple n i →
    z ∈ antidiagonalTuple n i → y ∈ antidiagonalTuple n (i + 1) → w ∈ antidiagonalTuple n (i + 1) →
    x j = y j → z k = w k →
    π (i + 1) (x + Pi.single j 1) * π (i + 1) y * π (i + 2) (w + Pi.single k 1) * π i z =
      π (i + 1) (z + Pi.single k 1) * π (i + 1) w * π (i + 2) (y + Pi.single j 1) * π i x

-- The three properties, for use outside this module.
theorem isProductForm_iff (m : ℕ) (π : ℕ → (Fin n → ℕ) → ℝ) :
    IsProductForm m π ↔
      ∃ f : Fin n → ℕ → ℝ, (∀ i a, 0 < f i a) ∧ ∃ Z : ℕ → ℝ, (∀ l, m ≤ l → 0 < Z l) ∧
        ∀ l, m ≤ l → ∀ x ∈ antidiagonalTuple n l, π l x = (Z l)⁻¹ * ∏ i, f i (x i) := by
  rw [IsProductForm]

theorem compatibilityA_iff (m : ℕ) (π : ℕ → (Fin n → ℕ) → ℝ) :
    CompatibilityA m π ↔
      ∀ i, m ≤ i → ∀ (j k : Fin n) (x y : Fin n → ℕ), x ∈ antidiagonalTuple n i →
        x + Pi.single j 1 - Pi.single k 1 ∈ antidiagonalTuple n i →
        y ∈ antidiagonalTuple n (i + 1) →
        y + Pi.single j 1 - Pi.single k 1 ∈ antidiagonalTuple n (i + 1) → x j = y j → x k = y k →
        π i (x + Pi.single j 1 - Pi.single k 1) * π (i + 1) y =
          π (i + 1) (y + Pi.single j 1 - Pi.single k 1) * π i x := by
  rw [CompatibilityA]

theorem compatibilityB_iff (m : ℕ) (π : ℕ → (Fin n → ℕ) → ℝ) :
    CompatibilityB m π ↔
      ∀ i, m ≤ i → ∀ (j k : Fin n) (x y z w : Fin n → ℕ), x ∈ antidiagonalTuple n i →
        z ∈ antidiagonalTuple n i → y ∈ antidiagonalTuple n (i + 1) →
        w ∈ antidiagonalTuple n (i + 1) → x j = y j → z k = w k →
        π (i + 1) (x + Pi.single j 1) * π (i + 1) y * π (i + 2) (w + Pi.single k 1) * π i z =
          π (i + 1) (z + Pi.single k 1) * π (i + 1) w * π (i + 2) (y + Pi.single j 1) *
            π i x := by
  rw [CompatibilityB]

/-- **Product form implies the compatibility relations.** For every $m \in \mathbb{N}$, a family of
functions $\pi_l$ on the integer points $\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$
of the $l$-th dilated simplex, $l \ge m$, that has product form satisfies the compatibility
relations (a) and (b) on $\mathcal I = \mathbb{Z}_{\ge m}$. The theorem does not require that
$\pi_l$ is a stationary distribution of a reaction network.

Source: as stated on the repository page [Algebraic criterion for product-form stationary
distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md),
which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to Product-form
Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
theorem compatibility_of_isProductForm {m : ℕ} {π : ℕ → (Fin n → ℕ) → ℝ}
    (h : IsProductForm m π) : CompatibilityA m π ∧ CompatibilityB m π := by
  obtain ⟨f, -, Z, -, hπ⟩ := h
  refine ⟨fun i hi j k x y hx hx' hy hy' hxj hxk => ?_,
    fun i hi j k x y z w hx hz hy hw hxj hzk => ?_⟩
  · have key : (∏ t, f t ((x + Pi.single j 1 - Pi.single k 1 : Fin n → ℕ) t)) * ∏ t, f t (y t) =
        (∏ t, f t ((y + Pi.single j 1 - Pi.single k 1 : Fin n → ℕ) t)) * ∏ t, f t (x t) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun t _ => ?_
      by_cases ht : t = j ∨ t = k
      · have hxy : x t = y t := by rcases ht with rfl | rfl <;> assumption
        simp only [Pi.sub_apply, Pi.add_apply, hxy]
      · push Not at ht
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne ht.1, Pi.single_eq_of_ne ht.2,
          add_zero, Nat.sub_zero]
        ring
    rw [hπ i hi _ hx', hπ (i + 1) (by omega) _ hy, hπ (i + 1) (by omega) _ hy', hπ i hi _ hx]
    linear_combination (Z i)⁻¹ * (Z (i + 1))⁻¹ * key
  · have hx1 : x + Pi.single j 1 ∈ antidiagonalTuple n (i + 1) := by
      rw [mem_antidiagonalTuple] at hx ⊢
      simp [sum_add_distrib, hx]
    have hz1 : z + Pi.single k 1 ∈ antidiagonalTuple n (i + 1) := by
      rw [mem_antidiagonalTuple] at hz ⊢
      simp [sum_add_distrib, hz]
    have hy1 : y + Pi.single j 1 ∈ antidiagonalTuple n (i + 2) := by
      rw [mem_antidiagonalTuple] at hy ⊢
      simp [sum_add_distrib, hy]
    have hw1 : w + Pi.single k 1 ∈ antidiagonalTuple n (i + 2) := by
      rw [mem_antidiagonalTuple] at hw ⊢
      simp [sum_add_distrib, hw]
    have key : (∏ t, f t ((x + Pi.single j 1 : Fin n → ℕ) t)) * (∏ t, f t (y t)) *
        (∏ t, f t ((w + Pi.single k 1 : Fin n → ℕ) t)) * ∏ t, f t (z t) =
        (∏ t, f t ((z + Pi.single k 1 : Fin n → ℕ) t)) * (∏ t, f t (w t)) *
        (∏ t, f t ((y + Pi.single j 1 : Fin n → ℕ) t)) * ∏ t, f t (x t) := by
      simp only [← prod_mul_distrib]
      refine prod_congr rfl fun t _ => ?_
      have hj : x t = y t ∨ (Pi.single j 1 : Fin n → ℕ) t = 0 := by
        by_cases htj : t = j
        · exact Or.inl (htj ▸ hxj)
        · exact Or.inr (Pi.single_eq_of_ne htj _)
      have hk : z t = w t ∨ (Pi.single k 1 : Fin n → ℕ) t = 0 := by
        by_cases htk : t = k
        · exact Or.inl (htk ▸ hzk)
        · exact Or.inr (Pi.single_eq_of_ne htk _)
      rcases hj with hj | hj <;> rcases hk with hk | hk <;>
        simp only [Pi.add_apply, hj, hk, add_zero] <;> ring
    rw [hπ (i + 1) (by omega) _ hx1, hπ (i + 1) (by omega) _ hy, hπ (i + 2) (by omega) _ hw1,
      hπ i hi _ hz, hπ (i + 1) (by omega) _ hz1, hπ (i + 1) (by omega) _ hw,
      hπ (i + 2) (by omega) _ hy1, hπ i hi _ hx]
    linear_combination (Z (i + 1))⁻¹ * (Z (i + 1))⁻¹ * (Z (i + 2))⁻¹ * (Z i)⁻¹ * key

-- From one-unit steps to a coordinatewise larger state: if `g` does not change when a unit is
-- added to a coordinate in `S` (at positive levels), it takes the same value at `x ≤ y` when `y`
-- agrees with `x` outside `S`.
private theorem eq_of_le_of_step {g : (Fin n → ℕ) → ℝ} {S : Fin n → Prop}
    (hg : ∀ x : Fin n → ℕ, 1 ≤ ∑ i, x i → ∀ m, S m → g (x + Pi.single m 1) = g x)
    {x y : Fin n → ℕ} (hx : 1 ≤ ∑ i, x i) (hxy : x ≤ y) (hS : ∀ m, ¬ S m → x m = y m) :
    g y = g x := by
  obtain ⟨d, hd⟩ : ∃ d, ∑ i, y i = ∑ i, x i + d :=
    ⟨_, (Nat.add_sub_cancel' (sum_le_sum fun i _ => hxy i)).symm⟩
  induction d generalizing x with
  | zero =>
    have hle : ∀ i ∈ (univ : Finset (Fin n)), x i ≤ y i := fun i _ => hxy i
    have heq := (sum_eq_sum_iff_of_le hle).1 (by simpa using hd.symm)
    have : x = y := funext fun i => heq i (mem_univ i)
    rw [this]
  | succ d ih =>
    obtain ⟨m, hm⟩ : ∃ m, x m < y m := by
      by_contra hne
      push Not at hne
      have : x = y := le_antisymm hxy hne
      subst this
      omega
    have hSm : S m := by
      by_contra hSm
      have := hS m hSm
      omega
    have hsum : ∑ i, (x + Pi.single m 1 : Fin n → ℕ) i = ∑ i, x i + 1 := by
      simp [sum_add_distrib]
    rw [ih (x := x + Pi.single m 1) (by omega) (fun i => ?_) (fun i hi => ?_) (by omega),
      hg x hx m hSm]
    · by_cases him : i = m
      · subst him
        simpa using hm
      · simpa [Pi.single_eq_of_ne him] using hxy i
    · have him : i ≠ m := fun h => hi (h ▸ hSm)
      simpa [Pi.single_eq_of_ne him] using hS i hi

/-- **Relation (b) implies product form.** A family of functions $\pi_l$ that is positive on the
integer points $\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$ of every dilated
simplex, $l \ge 1$, and satisfies the compatibility relation (b) on
$\mathcal I = \mathbb{Z}_{\ge 1}$ has product form. The theorem does not require relation (a), nor
that $\pi_l$ is a stationary distribution of a reaction network.

Source: derived here, for the converse direction of the criterion that the repository page
[Algebraic criterion for product-form stationary distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md)
states, which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to
Product-form Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
theorem isProductForm_of_compatibilityB {π : ℕ → (Fin n → ℕ) → ℝ}
    (hπ : ∀ l, 1 ≤ l → ∀ x ∈ antidiagonalTuple n l, 0 < π l x) (hB : CompatibilityB 1 π) :
    IsProductForm 1 π := by
  rcases n with _ | _ | N
  · refine ⟨fun _ _ => 1, fun _ _ => one_pos, fun _ => 1, fun _ _ => one_pos, fun l hl x hx => ?_⟩
    rw [mem_antidiagonalTuple] at hx
    simp at hx
    omega
  · refine ⟨fun _ _ => 1, fun _ _ => one_pos, fun l => (π l fun _ => l)⁻¹,
      fun l hl => inv_pos.2 (hπ l hl _ (mem_antidiagonalTuple.2 (by simp))),
      fun l hl x hx => ?_⟩
    rw [mem_antidiagonalTuple] at hx
    have hxl : x = fun _ => l := by
      funext i
      fin_cases i
      simpa using hx
    subst hxl
    simp
  · -- the logarithm of `π` at the level of the state
    set φ : (Fin (N + 2) → ℕ) → ℝ := fun x => Real.log (π (∑ i, x i) x) with hφdef
    have hE : ∀ (l : ℕ) (y : Fin (N + 2) → ℕ), ∑ t, y t = l → 1 ≤ l → π l y = Real.exp (φ y) := by
      intro l y hy hl
      subst hy
      exact (Real.exp_log (hπ _ hl y (mem_antidiagonalTuple.2 rfl))).symm
    have hsum1 : ∀ (y : Fin (N + 2) → ℕ) (m : Fin (N + 2)),
        ∑ t, (y + Pi.single m 1 : Fin (N + 2) → ℕ) t = ∑ t, y t + 1 := fun y m => by
      simp [sum_add_distrib]
    have hoff : ∀ (y : Fin (N + 2) → ℕ) (m j : Fin (N + 2)), m ≠ j →
        (y + Pi.single m 1 : Fin (N + 2) → ℕ) j = y j := fun y m j hmj => by
      simp [Pi.single_eq_of_ne hmj.symm]
    -- relation (b) in logarithmic form
    have key : ∀ (j k m m' : Fin (N + 2)) (x z : Fin (N + 2) → ℕ), 1 ≤ ∑ t, x t →
        ∑ t, z t = ∑ t, x t → m ≠ j → m' ≠ k →
        φ (x + Pi.single j 1) - φ x -
            (φ (x + Pi.single m 1 + Pi.single j 1) - φ (x + Pi.single m 1)) =
          φ (z + Pi.single k 1) - φ z -
            (φ (z + Pi.single m' 1 + Pi.single k 1) - φ (z + Pi.single m' 1)) := by
      intro j k m m' x z hx hz hmj hmk
      have h := hB (∑ t, x t) hx j k x (x + Pi.single m 1) z (z + Pi.single m' 1)
        (mem_antidiagonalTuple.2 rfl) (mem_antidiagonalTuple.2 hz)
        (mem_antidiagonalTuple.2 (hsum1 x m)) (mem_antidiagonalTuple.2 (by rw [hsum1, hz]))
        (hoff x m j hmj).symm (hoff z m' k hmk).symm
      rw [hE _ (x + Pi.single j 1) (hsum1 x j) (by omega),
        hE _ (x + Pi.single m 1) (hsum1 x m) (by omega),
        hE _ (z + Pi.single m' 1 + Pi.single k 1) (by rw [hsum1, hsum1, hz]) (by omega),
        hE _ z hz hx, hE _ (z + Pi.single k 1) (by rw [hsum1, hz]) (by omega),
        hE _ (z + Pi.single m' 1) (by rw [hsum1, hz]) (by omega),
        hE _ (x + Pi.single m 1 + Pi.single j 1) (by rw [hsum1, hsum1]) (by omega),
        hE _ x rfl hx] at h
      simp only [← Real.exp_add] at h
      have := Real.exp_injective h
      linarith
    have h10 : (1 : Fin (N + 2)) ≠ 0 := by simp
    -- the common value of `D j x - D j (x + e m)` at level `i`
    set κ : ℕ → ℝ := fun i => φ (Pi.single 0 i + Pi.single 0 1) - φ (Pi.single 0 i) -
      (φ (Pi.single 0 i + Pi.single 1 1 + Pi.single 0 1) - φ (Pi.single 0 i + Pi.single 1 1))
      with hκdef
    have hsingle : ∀ (j : Fin (N + 2)) (a : ℕ), ∑ t, (Pi.single j a : Fin (N + 2) → ℕ) t = a :=
      fun j a => by simp
    have hstep : ∀ (j m : Fin (N + 2)) (x : Fin (N + 2) → ℕ), 1 ≤ ∑ t, x t → m ≠ j →
        φ (x + Pi.single m 1 + Pi.single j 1) - φ (x + Pi.single m 1) =
          φ (x + Pi.single j 1) - φ x - κ (∑ t, x t) := by
      intro j m x hx hmj
      have := key j 0 m 1 x (Pi.single 0 (∑ t, x t)) hx (hsingle 0 _) hmj h10
      simp only [hκdef]
      linarith
    set Q : ℕ → ℝ := fun i => ∑ s ∈ Ico 1 i, κ s with hQdef
    have hQ : ∀ i, 1 ≤ i → Q (i + 1) = Q i + κ i := fun i hi => by
      simp only [hQdef]
      rw [sum_Ico_succ_top hi]
    set G : Fin (N + 2) → (Fin (N + 2) → ℕ) → ℝ :=
      fun j x => φ (x + Pi.single j 1) - φ x + Q (∑ t, x t) with hGdef
    have hGstep : ∀ j, ∀ x : Fin (N + 2) → ℕ, 1 ≤ ∑ t, x t → ∀ m, m ≠ j →
        G j (x + Pi.single m 1) = G j x := by
      intro j x hx m hmj
      simp only [hGdef]
      rw [hsum1, hQ _ hx, hstep j m x hx hmj]
      ring
    set other : Fin (N + 2) → Fin (N + 2) := fun j => if j = 0 then 1 else 0 with hother
    have hother_ne : ∀ j, other j ≠ j := fun j => by
      simp only [hother]
      split_ifs with h
      · rw [h]; exact h10
      · exact Ne.symm h
    set δ : Fin (N + 2) → ℕ → ℝ := fun j a => G j (Pi.single j a + Pi.single (other j) 1)
      with hδdef
    have hGδ : ∀ j, ∀ x : Fin (N + 2) → ℕ, 1 ≤ ∑ t, x t → G j x = δ j (x j) := by
      intro j x hx
      set r : Fin (N + 2) → ℕ := Pi.single j (x j) + Pi.single (other j) 1 with hr
      have hrj : r j = x j := by simp [hr, Pi.single_eq_of_ne (hother_ne j).symm]
      have hr1 : 1 ≤ ∑ t, r t := by rw [hr, hsum1, hsingle]; omega
      have h1 := eq_of_le_of_step (S := fun m => m ≠ j) (hGstep j) hx (le_sup_left (b := r))
        (fun m hm => by
          push Not at hm
          subst hm
          simp [hrj])
      have h2 := eq_of_le_of_step (S := fun m => m ≠ j) (hGstep j) hr1 (le_sup_right (a := x))
        (fun m hm => by
          push Not at hm
          subst hm
          simp [hrj])
      simp only [hδdef]
      rw [← h1, h2]
    set F : Fin (N + 2) → ℕ → ℝ := fun j a => ∑ t ∈ range a, δ j t with hFdef
    set C : ℕ → ℝ := fun l => -∑ s ∈ Ico 1 l, Q s with hCdef
    set ψ : (Fin (N + 2) → ℕ) → ℝ := fun x => φ x - C (∑ t, x t) - ∑ t, F t (x t) with hψdef
    have hψstep : ∀ x : Fin (N + 2) → ℕ, 1 ≤ ∑ t, x t → ∀ m, True →
        ψ (x + Pi.single m 1) = ψ x := by
      intro x hx m _
      have hG := hGδ m x hx
      have hFsum : ∑ t, F t ((x + Pi.single m 1 : Fin (N + 2) → ℕ) t) =
          ∑ t, F t (x t) + δ m (x m) := by
        rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single m]
        · simp [hFdef, sum_range_succ]
        · intro t _ htm
          simp [Pi.single_eq_of_ne htm]
        · simp
      have hC : C (∑ t, x t + 1) = C (∑ t, x t) - Q (∑ t, x t) := by
        simp only [hCdef]
        rw [sum_Ico_succ_top hx]
        ring
      simp only [hGdef] at hG
      simp only [hψdef]
      rw [hsum1, hFsum, hC]
      linarith
    have hψconst : ∀ x : Fin (N + 2) → ℕ, 1 ≤ ∑ t, x t → ψ x = ψ (Pi.single 0 1) := by
      intro x hx
      have h1 := eq_of_le_of_step (S := fun _ => True) hψstep hx
        (fun i => Nat.le_add_right _ _ : x ≤ x + Pi.single 0 1)
        (fun m hm => absurd trivial hm)
      have h2 := eq_of_le_of_step (S := fun _ => True) hψstep
        (by rw [hsingle] : 1 ≤ ∑ t, (Pi.single 0 1 : Fin (N + 2) → ℕ) t)
        (fun i => Nat.le_add_left _ _ : Pi.single 0 1 ≤ x + Pi.single 0 1)
        (fun m hm => absurd trivial hm)
      rw [← h1, h2]
    refine ⟨fun t a => Real.exp (F t a), fun t a => Real.exp_pos _,
      fun l => Real.exp (-(ψ (Pi.single 0 1) + C l)), fun l _ => Real.exp_pos _,
      fun l hl x hx => ?_⟩
    rw [mem_antidiagonalTuple] at hx
    have hφx : φ x = ψ (Pi.single 0 1) + C l + ∑ t, F t (x t) := by
      have := hψconst x (hx ▸ hl)
      simp only [hψdef] at this
      rw [hx] at this
      linarith
    rw [hE l x hx hl, hφx, Real.exp_add, Real.exp_sum]
    simp only [Real.exp_neg, inv_inv]

/-- **The compatibility criterion for product form.** A family of functions $\pi_l$ that is
positive on the integer points $\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$ of every
dilated simplex, $l \ge 1$, has product form on
$\mathcal I = \mathbb{Z}_{\ge 1}$ if and only if it satisfies the compatibility relations (a) and
(b). The theorem does not require that $\pi_l$ is a stationary distribution of a reaction network.

Source: as stated on the repository page [Algebraic criterion for product-form stationary
distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md),
which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to Product-form
Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
theorem isProductForm_iff_compatibility {π : ℕ → (Fin n → ℕ) → ℝ}
    (hπ : ∀ l, 1 ≤ l → ∀ x ∈ antidiagonalTuple n l, 0 < π l x) :
    IsProductForm 1 π ↔ CompatibilityA 1 π ∧ CompatibilityB 1 π :=
  ⟨compatibility_of_isProductForm, fun h => isProductForm_of_compatibilityB hπ h.2⟩

/-- **Product form under rescaling.** Let $c_l > 0$ for $l \ge m$, and let $\pi'_l = c_l \pi_l$ on
the integer points $\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$ of every dilated
simplex, $l \ge m$. Then $\pi'$ has product form on $\mathcal I = \mathbb{Z}_{\ge m}$ if and only if
$\pi$ has.

Source: derived here, for the product form that the repository page [Algebraic criterion for
product-form stationary distributions of conservative reaction networks](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/product-form-stationary-distributions/algebraic-criterion-for-product-form-stationary-distributions-of-conservative-networks.md)
defines, which credits [Beatriz Pascual-Escudero and Linard Hoessly, *An Algebraic Approach to
Product-form Stationary Distributions for Some Reaction Networks* (Theorems 3.5 and 3.10, Lemma
4.2)][pascualescudero2020algebraic] (not read; unverified). -/
theorem isProductForm_congr {m : ℕ} {π π' : ℕ → (Fin n → ℕ) → ℝ} {c : ℕ → ℝ}
    (hc : ∀ l, m ≤ l → 0 < c l)
    (h : ∀ l, m ≤ l → ∀ x ∈ antidiagonalTuple n l, π' l x = c l * π l x) :
    IsProductForm m π' ↔ IsProductForm m π := by
  constructor
  · rintro ⟨f, hf, Z, hZ, hπ'⟩
    refine ⟨f, hf, fun l => c l * Z l, fun l hl => mul_pos (hc l hl) (hZ l hl),
      fun l hl x hx => ?_⟩
    have h1 := h l hl x hx
    rw [hπ' l hl x hx] at h1
    have := hc l hl
    have := hZ l hl
    rw [mul_inv]
    field_simp at h1 ⊢
    linarith
  · rintro ⟨f, hf, Z, hZ, hπ⟩
    refine ⟨f, hf, fun l => Z l / c l, fun l hl => div_pos (hZ l hl) (hc l hl),
      fun l hl x hx => ?_⟩
    rw [h l hl x hx, hπ l hl x hx, inv_div]
    have := hc l hl
    have := hZ l hl
    field_simp

end Domains.Biology.Dynamics.ProductFormCompatibility
