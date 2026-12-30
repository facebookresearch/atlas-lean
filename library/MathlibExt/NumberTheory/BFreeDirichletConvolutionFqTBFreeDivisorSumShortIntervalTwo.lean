/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Divisor sums over B-free polynomials in short intervals

Let `F` be a finite field with `q` elements and let `κ(P) ≥ 2` for every monic irreducible `P`
of `F[T]`, with `κ` symmetric under `P ↦ P*`. This file proves that for `c > (2 + 2/κ_min)/4`
and `ε > 0`, the sum of `d₂(f)` over the `B_κ`-free `f` with `deg (f - A) ≤ Δ`, for monic `A` of
large degree `N` and `cN ≤ Δ ≤ N - 2`, is
`q ^ (Δ + 1) ∏_P (1 - (κ + 1) / |P| ^ κ + κ / |P| ^ (κ + 1)) (N + 1 + ∑_P …)`
up to `O(q ^ (N - Δ + (1 / κ_min + ε) N))`.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 5, case `h = 2`.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

section ShortIntervalTwo

variable {F : Type*} [Field F]

private abbrev MonicIrr (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

private abbrev MonicP (F : Type*) [Field F] := {f : F[X] // f.Monic}

/-! ### Counting multiples in an interval -/

-- A polynomial close to a monic polynomial of larger degree is monic of the same degree.
private theorem monic_of_degree_sub_le {A f : F[X]} (hA : A.Monic) {D : ℕ}
    (hD : D < A.natDegree) (hf : (f - A).degree ≤ D) :
    f.Monic ∧ f.natDegree = A.natDegree := by
  have hlt : (f - A).degree < A.degree :=
    hf.trans_lt (by rw [degree_eq_natDegree hA.ne_zero]; exact_mod_cast hD)
  have hdeg := degree_add_eq_left_of_degree_lt hlt
  have hlc := leadingCoeff_add_of_degree_lt' hlt
  rw [add_sub_cancel] at hdeg hlc
  exact ⟨hlc.trans hA.leadingCoeff, natDegree_eq_of_degree_eq hdeg⟩

private theorem finite_natDegree_le [Finite F] (N : ℕ) : {f : F[X] | f.natDegree ≤ N}.Finite := by
  refine (Set.finite_range fun c : Fin (N + 1) → F =>
    ∑ i : Fin (N + 1), monomial (i : ℕ) (c i)).subset ?_
  intro f hf
  refine ⟨fun i => f.coeff i, ?_⟩
  change ∑ i : Fin (N + 1), monomial (i : ℕ) (f.coeff i) = f
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (f.coeff i))]
  exact (as_sum_range' f (N + 1) (Nat.lt_succ_of_le hf)).symm

-- The solutions `b` of `deg (g * b - A) ≤ D` are a translate of the polynomials of degree less
-- than `D + 1 - deg g`.
private theorem card_solutions [Fintype F] (A : F[X]) {g : F[X]} (hg : g.Monic) {D : ℕ}
    (hgD : g.natDegree ≤ D) :
    Nat.card {b : F[X] // (g * b - A).degree ≤ D} = Fintype.card F ^ (D + 1 - g.natDegree) := by
  set n := D + 1 - g.natDegree with hn
  have hR : (A %ₘ g).degree ≤ D :=
    (degree_modByMonic_lt A hg).le.trans
      ((degree_eq_natDegree hg.ne_zero).trans_le (by exact_mod_cast hgD))
  have hkey (r : F[X]) : (g * r - A %ₘ g).degree ≤ D ↔ r ∈ degreeLT F n := by
    rw [mem_degreeLT]
    by_cases hr : r = 0
    · simp only [hr, mul_zero, zero_sub, degree_neg, hR, degree_zero, true_iff]
      exact WithBot.bot_lt_coe n
    have hgr : (g * r).degree ≤ D ↔ r.degree < n := by
      rw [degree_eq_natDegree (mul_ne_zero hg.ne_zero hr), natDegree_mul hg.ne_zero hr,
        degree_eq_natDegree hr]
      norm_cast
      omega
    rw [← hgr]
    constructor
    · intro h
      rw [show g * r = (g * r - A %ₘ g) + A %ₘ g by ring]
      exact (degree_add_le _ _).trans (max_le h hR)
    · intro h
      exact (degree_sub_le _ _).trans (max_le h hR)
  have hsplit (b : F[X]) : g * b - A = g * (b - A /ₘ g) - A %ₘ g := by
    linear_combination modByMonic_add_div A g
  let e : {b : F[X] // (g * b - A).degree ≤ D} ≃ degreeLT F n :=
    { toFun := fun b => ⟨b.val - A /ₘ g, (hkey _).mp (by rw [← hsplit]; exact b.property)⟩
      invFun := fun r => ⟨r.val + A /ₘ g, by
        rw [hsplit, add_sub_cancel_right]
        exact (hkey _).mpr r.property⟩
      left_inv := fun b => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun r => Subtype.ext (add_sub_cancel_right _ _) }
  rw [Nat.card_congr (e.trans (degreeLTEquiv F n).toEquiv), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

private theorem card_solutions_le_one (A : F[X]) {g : F[X]} (hg : g ≠ 0) {D : ℕ}
    (hgD : D < g.natDegree) :
    Nat.card {b : F[X] // (g * b - A).degree ≤ D} ≤ 1 := by
  have : Subsingleton {b : F[X] // (g * b - A).degree ≤ D} := by
    constructor
    rintro ⟨b, hb⟩ ⟨c, hc⟩
    by_contra hne
    have hbc : b - c ≠ 0 := sub_ne_zero.mpr fun h => hne (Subtype.ext h)
    have hdeg : (g * (b - c)).degree ≤ D := by
      rw [show g * (b - c) = (g * b - A) - (g * c - A) by ring]
      exact (degree_sub_le _ _).trans (max_le hb hc)
    rw [degree_eq_natDegree (mul_ne_zero hg hbc), natDegree_mul hg hbc] at hdeg
    have h2 : g.natDegree + (b - c).natDegree ≤ D := by exact_mod_cast hdeg
    omega
  exact (Nat.card_le_card_of_injective (fun _ => ()) fun a b _ => Subsingleton.elim a b).trans
    (by simp)

/-! ### Counting pairs in an interval -/

private theorem finite_pairs_set [Finite F] (N : ℕ) :
    {v : MonicP F × MonicP F | v.1.val.natDegree ≤ N ∧ v.2.val.natDegree ≤ N}.Finite := by
  have h1 : {a : MonicP F | a.val.natDegree ≤ N}.Finite :=
    (finite_natDegree_le N).preimage Subtype.val_injective.injOn
  exact h1.prod h1

private theorem finite_pairs [Finite F] (N : ℕ) (C : MonicP F × MonicP F → Prop)
    (hC : ∀ v, C v → v.1.val.natDegree ≤ N ∧ v.2.val.natDegree ≤ N) : Finite {v // C v} :=
  Set.Finite.to_subtype ((finite_pairs_set N).subset fun v hv => hC v hv)

-- Pairs whose product, times `e`, is close to `A` have total degree `deg A - deg e`.
private theorem pair_degree {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D : ℕ}
    (hD : D < A.natDegree) {v : MonicP F × MonicP F}
    (hv : (e * (v.1.val * v.2.val) - A).degree ≤ D) :
    e.natDegree + v.1.val.natDegree + v.2.val.natDegree = A.natDegree := by
  have h := (monic_of_degree_sub_le hA hD hv).2
  rw [natDegree_mul he.ne_zero (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero),
    natDegree_mul v.1.property.ne_zero v.2.property.ne_zero] at h
  omega

private theorem finite_close_pairs [Finite F] {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D : ℕ}
    (hD : D < A.natDegree) :
    Finite {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} :=
  finite_pairs A.natDegree _ fun _ hv => by
    have := pair_degree hA he hD hv
    omega

private theorem finite_monic_natDegree_eq [Finite F] (i : ℕ) :
    Finite {a : F[X] // a.Monic ∧ a.natDegree = i} :=
  Finite.of_equiv _ ((monicEquivDegreeLT i).trans (degreeLTEquiv F i).toEquiv).symm

private theorem card_monic_natDegree_eq [Fintype F] (i : ℕ) :
    Nat.card {a : F[X] // a.Monic ∧ a.natDegree = i} = Fintype.card F ^ i := by
  rw [Nat.card_congr ((monicEquivDegreeLT i).trans (degreeLTEquiv F i).toEquiv),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

-- For a fixed monic first factor, the second factor is automatically monic.
private theorem card_fiber {A e a : F[X]} (hA : A.Monic) (he : e.Monic) (ha : a.Monic) {D : ℕ}
    (hD : D < A.natDegree) :
    Nat.card {b : MonicP F // (e * (a * b.val) - A).degree ≤ D} =
      Nat.card {b : F[X] // (e * a * b - A).degree ≤ D} :=
  Nat.card_congr
    { toFun := fun b => ⟨b.val.val, by rw [mul_assoc]; exact b.property⟩
      invFun := fun b => ⟨⟨b.val, (he.mul ha).of_mul_monic_left
          (monic_of_degree_sub_le hA hD b.property).1⟩, by rw [← mul_assoc]; exact b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def layerEquiv (A e : F[X]) (D i : ℕ) :
    {v : MonicP F × MonicP F //
        v.1.val.natDegree = i ∧ (e * (v.1.val * v.2.val) - A).degree ≤ D} ≃
      Σ a : {a : F[X] // a.Monic ∧ a.natDegree = i},
        {b : MonicP F // (e * (a.val * b.val) - A).degree ≤ D} where
  toFun v := ⟨⟨v.val.1.val, v.val.1.property, v.property.1⟩, ⟨v.val.2, v.property.2⟩⟩
  invFun w := ⟨(⟨w.1.val, w.1.property.1⟩, w.2.val), w.1.property.2, w.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_sigma_eq_mul {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)]
    {c : ℕ} (h : ∀ a, Nat.card (β a) = c) : Nat.card (Σ a, β a) = Nat.card α * c := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma, Finset.sum_congr rfl fun a _ => h a]
  simp [Nat.card_eq_fintype_card]

private theorem card_sigma_le_mul {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)]
    {c : ℕ} (h : ∀ a, Nat.card (β a) ≤ c) : Nat.card (Σ a, β a) ≤ Nat.card α * c := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma]
  calc _ ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem finite_fiber [Finite F] {A e a : F[X]} (hA : A.Monic) (he : e.Monic)
    (ha : a.Monic) {D : ℕ} (hD : D < A.natDegree) :
    Finite {b : MonicP F // (e * (a * b.val) - A).degree ≤ D} := by
  have := finite_close_pairs hA he hD
  exact Finite.of_injective
    (fun b => (⟨(⟨a, ha⟩, b.val), b.property⟩ :
      {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D}))
    fun b c h => Subtype.ext (congrArg (fun v => v.val.2) h)

-- A layer whose first factor has small degree contributes exactly `q ^ (D + 1 - deg e)`.
private theorem card_layer_eq [Fintype F] {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D i : ℕ}
    (hD : D < A.natDegree) (hi : e.natDegree + i ≤ D) :
    Nat.card {v : MonicP F × MonicP F //
        v.1.val.natDegree = i ∧ (e * (v.1.val * v.2.val) - A).degree ≤ D} =
      Fintype.card F ^ (D + 1 - e.natDegree) := by
  have := finite_monic_natDegree_eq (F := F) i
  have (a : {a : F[X] // a.Monic ∧ a.natDegree = i}) := finite_fiber hA he a.property.1 hD
  rw [Nat.card_congr (layerEquiv A e D i), card_sigma_eq_mul (c := Fintype.card F ^
    (D + 1 - (e.natDegree + i))), card_monic_natDegree_eq, ← pow_add]
  · congr 1
    omega
  · intro a
    have hdeg : (e * a.val).natDegree = e.natDegree + i := by
      rw [natDegree_mul he.ne_zero a.property.1.ne_zero, a.property.2]
    rw [card_fiber hA he a.property.1 hD,
      card_solutions A (he.mul a.property.1) (hdeg ▸ hi), hdeg]

-- A layer whose first factor has large degree has at most one pair per first factor.
private theorem card_layer_le [Fintype F] {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D i : ℕ}
    (hD : D < A.natDegree) (hi : D < e.natDegree + i) :
    Nat.card {v : MonicP F × MonicP F //
        v.1.val.natDegree = i ∧ (e * (v.1.val * v.2.val) - A).degree ≤ D} ≤
      Fintype.card F ^ i := by
  have := finite_monic_natDegree_eq (F := F) i
  have (a : {a : F[X] // a.Monic ∧ a.natDegree = i}) := finite_fiber hA he a.property.1 hD
  rw [Nat.card_congr (layerEquiv A e D i), ← card_monic_natDegree_eq i]
  refine (card_sigma_le_mul (α := {a : F[X] // a.Monic ∧ a.natDegree = i})
    (β := fun a => {b : MonicP F // (e * (a.val * b.val) - A).degree ≤ D}) (c := 1)
    fun a => ?_).trans (mul_one _).le
  rw [card_fiber hA he a.property.1 hD]
  refine card_solutions_le_one A (mul_ne_zero he.ne_zero a.property.1.ne_zero) ?_
  rw [natDegree_mul he.ne_zero a.property.1.ne_zero, a.property.2]
  exact hi

-- Swapping the factors exchanges the layers `i` and `deg A - deg e - i`.
private theorem card_layer_swap {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D i : ℕ}
    (hD : D < A.natDegree) (hi : i ≤ A.natDegree - e.natDegree) :
    Nat.card {v : MonicP F × MonicP F //
        v.1.val.natDegree = i ∧ (e * (v.1.val * v.2.val) - A).degree ≤ D} =
      Nat.card {v : MonicP F × MonicP F // v.1.val.natDegree = A.natDegree - e.natDegree - i ∧
        (e * (v.1.val * v.2.val) - A).degree ≤ D} := by
  have hc (v : MonicP F × MonicP F) : (e * (v.1.val * v.2.val) - A).degree ≤ D ↔
      (e * (v.2.val * v.1.val) - A).degree ≤ D := by rw [mul_comm v.1.val]
  apply Nat.card_congr
  exact
    { toFun := fun v => ⟨(v.val.2, v.val.1), by
        have := pair_degree hA he hD v.property.2
        have := v.property.1
        dsimp only
        omega, (hc _).mp v.property.2⟩
      invFun := fun v => ⟨(v.val.2, v.val.1), by
        have := pair_degree hA he hD v.property.2
        have := v.property.1
        dsimp only
        omega, (hc _).mp v.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_eq_sum_layers {α : Type*} (C : α → Prop) (d : α → ℕ) (M : ℕ)
    (hC : ∀ x, C x → d x ≤ M) [Finite {x // C x}] :
    Nat.card {x // C x} = ∑ i ∈ Finset.range (M + 1), Nat.card {x // d x = i ∧ C x} := by
  have (i : Fin (M + 1)) : Finite {x // d x = i ∧ C x} :=
    Finite.of_injective (fun y => (⟨y.val, y.property.2⟩ : {x // C x}))
      fun y z h => Subtype.ext (congrArg (Subtype.val : {x // C x} → α) h)
  let e : {x // C x} ≃ Σ i : Fin (M + 1), {x // d x = i ∧ C x} :=
    { toFun := fun x => ⟨⟨d x.val, Nat.lt_succ_of_le (hC _ x.property)⟩, ⟨x.val, rfl, x.property⟩⟩
      invFun := fun y => ⟨y.2.val, y.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i, hi⟩, x, hx, hc⟩
        have h' : d x = i := hx
        subst h'
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => Nat.card {x // d x = i ∧ C x})]

-- The pair count splits into the layers `deg (first factor) = i`, `i ≤ deg A - deg e`.
private theorem card_close_eq_sum [Finite F] {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D : ℕ}
    (hD : D < A.natDegree) :
    Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} =
      ∑ i ∈ Finset.range (A.natDegree - e.natDegree + 1),
        Nat.card {v : MonicP F × MonicP F //
          v.1.val.natDegree = i ∧ (e * (v.1.val * v.2.val) - A).degree ≤ D} := by
  have := finite_close_pairs hA he hD
  exact card_eq_sum_layers
    (fun v : MonicP F × MonicP F => (e * (v.1.val * v.2.val) - A).degree ≤ D)
    (fun v => v.1.val.natDegree) (A.natDegree - e.natDegree) fun v hv => by
    have := pair_degree hA he hD hv
    omega

-- When every layer is exact, the pair count is `(deg A - deg e + 1) q ^ (D + 1 - deg e)`.
private theorem card_close_exact [Fintype F] {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D : ℕ}
    (hD : D < A.natDegree) (hk : e.natDegree + A.natDegree ≤ 2 * D + 1) :
    Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} =
      (A.natDegree - e.natDegree + 1) * Fintype.card F ^ (D + 1 - e.natDegree) := by
  rw [card_close_eq_sum hA he hD, Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  have hi' : i ≤ A.natDegree - e.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hsmall : e.natDegree + i ≤ D
  · exact card_layer_eq hA he hD hsmall
  · rw [card_layer_swap hA he hD hi']
    exact card_layer_eq hA he hD (by omega)

private theorem card_close_eq_zero {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D : ℕ}
    (hD : D < A.natDegree) (hk : A.natDegree < e.natDegree) :
    Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} = 0 := by
  have : IsEmpty {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} :=
    ⟨fun v => by
      have := pair_degree hA he hD v.property
      omega⟩
  exact Nat.card_of_isEmpty

-- Each layer has at most `q ^ (D + 1 - deg e) + q ^ ((deg A - deg e) / 2)` pairs.
private theorem card_close_le [Fintype F] {A e : F[X]} (hA : A.Monic) (he : e.Monic) {D : ℕ}
    (hD : D < A.natDegree) (hk : e.natDegree ≤ A.natDegree) :
    (Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} : ℝ) ≤
      (A.natDegree + 1 : ℝ) * ((Fintype.card F : ℝ) ^ ((D : ℝ) + 1 - e.natDegree) +
        (Fintype.card F : ℝ) ^ (((A.natDegree : ℝ) - e.natDegree) / 2)) := by
  set N := A.natDegree
  set k := e.natDegree
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F)).le
  set q : ℝ := (Fintype.card F : ℝ)
  set B := q ^ ((D : ℝ) + 1 - k) + q ^ (((N : ℝ) - k) / 2)
  have hB : 0 ≤ B := by positivity
  have hexact (h : k ≤ D) : (Fintype.card F ^ (D + 1 - k) : ℕ) ≤ B := by
    have : ((Fintype.card F ^ (D + 1 - k) : ℕ) : ℝ) = q ^ ((D : ℝ) + 1 - k) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have hlayer (i : ℕ) (hi : i ≤ N - k) :
      (Nat.card {v : MonicP F × MonicP F //
        v.1.val.natDegree = i ∧ (e * (v.1.val * v.2.val) - A).degree ≤ D} : ℝ) ≤ B := by
    by_cases h1 : k + i ≤ D
    · rw [card_layer_eq hA he hD h1]
      exact hexact (by omega)
    by_cases h2 : k + (N - k - i) ≤ D
    · rw [card_layer_swap hA he hD hi, card_layer_eq hA he hD h2]
      exact hexact (by omega)
    have hsqrt : ∀ j : ℕ, 2 * j ≤ N - k → (q ^ j : ℝ) ≤ B := fun j hj => by
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hq
      have : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub hk
      have hj' : (2 * j : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast hj
      linarith
    by_cases hij : 2 * i ≤ N - k
    · exact (Nat.cast_le.mpr (card_layer_le hA he hD (by omega))).trans
        (by rw [Nat.cast_pow]; exact hsqrt i hij)
    · rw [card_layer_swap hA he hD hi]
      exact (Nat.cast_le.mpr (card_layer_le hA he hD (by omega))).trans
        (by rw [Nat.cast_pow]; exact hsqrt _ (by omega))
  rw [card_close_eq_sum hA he hD, Nat.cast_sum]
  calc _ ≤ ∑ _i ∈ Finset.range (N - k + 1), B := Finset.sum_le_sum fun i hi =>
        hlayer i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (N - k + 1 : ℕ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N + 1 : ℝ) * B := by
      refine mul_le_mul_of_nonneg_right ?_ hB
      exact_mod_cast Nat.succ_le_succ (Nat.sub_le N k)

/-! ### The sieve over the monic irreducibles -/

private def Avoids (κ : F[X] → ℕ) (S : Finset (MonicIrr F)) (v : MonicP F × MonicP F) : Prop :=
  ∀ P ∈ S, ¬ P.val ^ κ P ∣ v.1.val * v.2.val

-- Pairs `(a, b)` with `e a b` within distance `D` of `A` and `a b` free of `P ^ κ(P)`, `P ∈ S`.
private noncomputable def sieveCount (κ : F[X] → ℕ) (S : Finset (MonicIrr F)) (A : F[X]) (D : ℕ)
    (e : F[X]) : ℝ :=
  Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D ∧ Avoids κ S v}

private theorem sieveCount_empty (κ : F[X] → ℕ) (A : F[X]) (D : ℕ) (e : F[X]) :
    sieveCount κ ∅ A D e =
      Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ D} := by
  unfold sieveCount
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by simp [Avoids])

open Classical in
private theorem pow_dvd_iff_le_count (P : MonicIrr F) {f : F[X]} (hf : f ≠ 0) (i : ℕ) :
    P.val ^ i ∣ f ↔ i ≤ (normalizedFactors f).count P.val := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ P.property.1.ne_zero) hf,
    normalizedFactors_pow, normalizedFactors_irreducible P.property.2,
    P.property.1.normalize_eq_self, Multiset.nsmul_singleton, Multiset.le_count_iff_replicate_le]

-- Peel off `i = 0`; consecutive terms then differ only when `k - i - 1 = β`.
private theorem ite_le_add (k α β : ℕ) :
    (if k ≤ α + β then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range (k + 1), (if i ≤ α ∧ k - i ≤ β then (1 : ℝ) else 0) -
        ∑ i ∈ Finset.range k, (if i + 1 ≤ α ∧ k - i ≤ β then (1 : ℝ) else 0) := by
  rw [Finset.sum_range_succ', add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
      ((if i + 1 ≤ α ∧ k - (i + 1) ≤ β then (1 : ℝ) else 0) -
        if i + 1 ≤ α ∧ k - i ≤ β then (1 : ℝ) else 0) =
        if i = k - 1 - β then (if β < k ∧ k ≤ α + β then (1 : ℝ) else 0) else 0 := by
    have hik := Finset.mem_range.mp hi
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs <;> first | omega | norm_num

open Classical in
private theorem ite_pow_dvd_mul (P : MonicIrr F) {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    (if P.val ^ k ∣ a * b then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range (k + 1), (if P.val ^ i ∣ a ∧ P.val ^ (k - i) ∣ b then (1 : ℝ) else 0) -
        ∑ i ∈ Finset.range k,
          (if P.val ^ (i + 1) ∣ a ∧ P.val ^ (k - i) ∣ b then (1 : ℝ) else 0) := by
  simp only [pow_dvd_iff_le_count P (mul_ne_zero ha hb), pow_dvd_iff_le_count P ha,
    pow_dvd_iff_le_count P hb, normalizedFactors_mul ha hb, Multiset.count_add]
  exact ite_le_add _ _ _

private theorem card_eq_sum_ite {α : Type*} (X : Finset α) (C : α → Prop) [DecidablePred C]
    (hC : ∀ x, C x → x ∈ X) :
    (Nat.card {x // C x} : ℝ) = ∑ x ∈ X, if C x then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      (show C x ↔ x ∈ X.filter C by
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨hC x h, h⟩, And.right⟩)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

-- Powers of distinct monic irreducibles are coprime.
private theorem avoids_mul_pow_iff (κ : F[X] → ℕ) {S : Finset (MonicIrr F)} {P : MonicIrr F}
    (hP : P ∉ S) (n : ℕ) (a b : F[X]) :
    (∀ Q ∈ S, ¬ Q.val ^ κ Q ∣ P.val ^ n * (a * b)) ↔ ∀ Q ∈ S, ¬ Q.val ^ κ Q ∣ a * b := by
  refine forall₂_congr fun Q hQ => not_congr ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h _⟩
  have hne : ¬ Q.val ∣ P.val := fun hd => hP (by
    have : Q = P := Subtype.ext (eq_of_monic_of_associated Q.property.1 P.property.1
      (Q.property.2.associated_of_dvd P.property.2 hd))
    exact this ▸ hQ)
  exact (((Q.property.2.coprime_iff_not_dvd).mpr hne).pow).dvd_of_dvd_mul_left h

open monicDirichletConv_bFreeIndicator_moebius in
-- Dividing out `P ^ i` and `P ^ j` turns the pairs with those factors into the pairs for
-- `e * P ^ (i + j)`.
private theorem card_shift (κ : F[X] → ℕ) {S : Finset (MonicIrr F)} {P : MonicIrr F}
    (hP : P ∉ S) (A e : F[X]) (D i j : ℕ) :
    Nat.card {v : MonicP F × MonicP F // ((e * (v.1.val * v.2.val) - A).degree ≤ D ∧
        Avoids κ S v) ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val} =
      Nat.card {v : MonicP F × MonicP F //
        (e * P.val ^ (i + j) * (v.1.val * v.2.val) - A).degree ≤ D ∧ Avoids κ S v} := by
  have hPi : (P.val ^ i).Monic := P.property.1.pow i
  have hPj : (P.val ^ j).Monic := P.property.1.pow j
  have hprod (a b : F[X]) : P.val ^ i * a * (P.val ^ j * b) = P.val ^ (i + j) * (a * b) := by
    ring
  symm
  apply Nat.card_congr
  exact
    { toFun := fun w => ⟨(⟨P.val ^ i * w.val.1.val, hPi.mul w.val.1.property⟩,
          ⟨P.val ^ j * w.val.2.val, hPj.mul w.val.2.property⟩), ⟨by
            change (e * (P.val ^ i * w.val.1.val * (P.val ^ j * w.val.2.val)) - A).degree ≤ D
            rw [hprod, ← mul_assoc]
            exact w.property.1, by
            change ∀ Q ∈ S, ¬ Q.val ^ κ Q ∣ P.val ^ i * w.val.1.val * (P.val ^ j * w.val.2.val)
            rw [hprod]
            exact (avoids_mul_pow_iff κ hP (i + j) _ _).mpr w.property.2⟩,
          dvd_mul_right _ _, dvd_mul_right _ _⟩
      invFun := fun v => ⟨(⟨v.val.1.val /ₘ P.val ^ i,
          monic_quotient hPi v.val.1.property v.property.2.1⟩,
          ⟨v.val.2.val /ₘ P.val ^ j, monic_quotient hPj v.val.2.property v.property.2.2⟩), by
            have h := v.property.1.1
            rw [← mul_quotient hPi v.property.2.1, ← mul_quotient hPj v.property.2.2,
              hprod, ← mul_assoc] at h
            exact h, by
            have h := v.property.1.2
            change ∀ Q ∈ S, ¬ Q.val ^ κ Q ∣ v.val.1.val /ₘ P.val ^ i * (v.val.2.val /ₘ P.val ^ j)
            refine (avoids_mul_pow_iff κ hP (i + j) _ _).mp ?_
            rw [← hprod, mul_quotient hPi v.property.2.1, mul_quotient hPj v.property.2.2]
            exact h⟩
      left_inv := fun w => Subtype.ext (Prod.ext
        (Subtype.ext (mul_divByMonic_cancel_left _ hPi))
        (Subtype.ext (mul_divByMonic_cancel_left _ hPj)))
      right_inv := fun v => Subtype.ext (Prod.ext
        (Subtype.ext (mul_quotient hPi v.property.2.1))
        (Subtype.ext (mul_quotient hPj v.property.2.2))) }

open Classical in
-- Adding a prime to the sieve: inclusion-exclusion on the exponent of `P` in `a b`.
private theorem sieveCount_insert [Finite F] (κ : F[X] → ℕ) {S : Finset (MonicIrr F)}
    {P : MonicIrr F} (hP : P ∉ S) {A : F[X]} (hA : A.Monic) {D : ℕ} (hD : D < A.natDegree)
    {e : F[X]} (he : e.Monic) :
    sieveCount κ (insert P S) A D e = sieveCount κ S A D e -
      (κ P + 1 : ℝ) * sieveCount κ S A D (e * P.val ^ κ P) +
      (κ P : ℝ) * sieveCount κ S A D (e * P.val ^ (κ P + 1)) := by
  classical
  set k := κ P
  let X := (finite_pairs_set (F := F) A.natDegree).toFinset
  have hX (v : MonicP F × MonicP F) (hv : (e * (v.1.val * v.2.val) - A).degree ≤ D) :
      v ∈ X := by
    have := pair_degree hA he hD hv
    rw [Set.Finite.mem_toFinset]
    exact ⟨by omega, by omega⟩
  let c (v : MonicP F × MonicP F) : Prop :=
    (e * (v.1.val * v.2.val) - A).degree ≤ D ∧ Avoids κ S v
  have hshift (i j : ℕ) :
      (∑ v ∈ X, if c v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val then (1 : ℝ) else 0) =
        sieveCount κ S A D (e * P.val ^ (i + j)) := by
    rw [← card_eq_sum_ite X _ fun v hv => hX v hv.1.1, card_shift κ hP A e D i j]
    rfl
  have hpoint (v : MonicP F × MonicP F) :
      (if (e * (v.1.val * v.2.val) - A).degree ≤ D ∧ Avoids κ (insert P S) v then (1 : ℝ)
        else 0) = (if c v then (1 : ℝ) else 0) -
          ∑ i ∈ Finset.range (k + 1),
            (if c v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ (k - i) ∣ v.2.val then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.range k,
            (if c v ∧ P.val ^ (i + 1) ∣ v.1.val ∧ P.val ^ (k - i) ∣ v.2.val then (1 : ℝ)
              else 0) := by
    by_cases hc : c v
    · have hav : ((e * (v.1.val * v.2.val) - A).degree ≤ D ∧ Avoids κ (insert P S) v) ↔
          ¬ P.val ^ k ∣ v.1.val * v.2.val := by
        simp only [Avoids, Finset.forall_mem_insert]
        exact ⟨fun h => h.2.1, fun h => ⟨hc.1, h, hc.2⟩⟩
      simp only [hav, hc, true_and, ite_true]
      have h01 : (if ¬ P.val ^ k ∣ v.1.val * v.2.val then (1 : ℝ) else 0) =
          1 - if P.val ^ k ∣ v.1.val * v.2.val then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      rw [h01, ite_pow_dvd_mul P v.1.property.ne_zero v.2.property.ne_zero k]
      ring
    · have hn : ¬ ((e * (v.1.val * v.2.val) - A).degree ≤ D ∧ Avoids κ (insert P S) v) :=
        fun h => hc ⟨h.1, fun Q hQ => h.2 Q (Finset.mem_insert_of_mem hQ)⟩
      simp [hc, hn]
  unfold sieveCount
  rw [card_eq_sum_ite X _ fun v hv => hX v hv.1]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := X),
    Finset.sum_comm (s := X), ← card_eq_sum_ite X c fun v hv => hX v hv.1]
  simp_rw [hshift]
  have h₁ : ∑ i ∈ Finset.range (k + 1), sieveCount κ S A D (e * P.val ^ (i + (k - i))) =
      (k + 1 : ℝ) * sieveCount κ S A D (e * P.val ^ k) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show i + (k - i) = k by have := Finset.mem_range.mp hi; omega]]
    simp
  have h₂ : ∑ i ∈ Finset.range k, sieveCount κ S A D (e * P.val ^ (i + 1 + (k - i))) =
      (k : ℝ) * sieveCount κ S A D (e * P.val ^ (k + 1)) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show i + 1 + (k - i) = k + 1 by have := Finset.mem_range.mp hi; omega]]
    simp
  rw [h₁, h₂]
  rfl

/-! ### Comparison with all monic polynomials of degree `deg A` -/

-- The interval count minus its share of the count over all monic polynomials of degree `deg A`.
private noncomputable def gapCount [Fintype F] (κ : F[X] → ℕ) (S : Finset (MonicIrr F))
    (A : F[X]) (Δ : ℕ) (e : F[X]) : ℝ :=
  sieveCount κ S A Δ e - (Fintype.card F : ℝ) ^ (Δ + 1) / (Fintype.card F : ℝ) ^ A.natDegree *
    sieveCount κ S A (A.natDegree - 1) e

open Classical in
private theorem gapCount_insert [Fintype F] (κ : F[X] → ℕ) {S : Finset (MonicIrr F)}
    {P : MonicIrr F} (hP : P ∉ S) {A : F[X]} (hA : A.Monic) {Δ : ℕ} (hΔ : Δ < A.natDegree)
    {e : F[X]} (he : e.Monic) :
    gapCount κ (insert P S) A Δ e = gapCount κ S A Δ e -
      (κ P + 1 : ℝ) * gapCount κ S A Δ (e * P.val ^ κ P) +
      (κ P : ℝ) * gapCount κ S A Δ (e * P.val ^ (κ P + 1)) := by
  unfold gapCount
  rw [sieveCount_insert κ hP hA hΔ he,
    sieveCount_insert κ hP hA (show A.natDegree - 1 < A.natDegree by omega) he]
  ring

-- The local factor bounding the effect of adding `P` to the sieve.
private noncomputable def weight [Fintype F] (κ : F[X] → ℕ) (s : ℝ) (P : MonicIrr F) : ℝ :=
  (κ P + 1 : ℝ) * (Fintype.card F : ℝ) ^ (-s * ((κ P * P.val.natDegree : ℕ) : ℝ)) +
    (κ P : ℝ) * (Fintype.card F : ℝ) ^ (-s * (((κ P + 1) * P.val.natDegree : ℕ) : ℝ))

private theorem weight_nonneg [Fintype F] (κ : F[X] → ℕ) (s : ℝ) (P : MonicIrr F) :
    0 ≤ weight κ s P := by
  unfold weight
  positivity

open Classical in
-- A function obeying the sieve recurrence inherits a bound of the shape `E q ^ (-s deg e)`.
private theorem bound_of_recurrence [Fintype F] (κ : F[X] → ℕ) (s : ℝ)
    (W : Finset (MonicIrr F) → F[X] → ℝ)
    (hrec : ∀ (S : Finset (MonicIrr F)) (P : MonicIrr F), P ∉ S → ∀ e : F[X], e.Monic →
      W (insert P S) e = W S e - (κ P + 1 : ℝ) * W S (e * P.val ^ κ P) +
        (κ P : ℝ) * W S (e * P.val ^ (κ P + 1)))
    (E : ℝ) (hbase : ∀ e : F[X], e.Monic →
      |W ∅ e| ≤ E * (Fintype.card F : ℝ) ^ (-s * (e.natDegree : ℝ)))
    (S : Finset (MonicIrr F)) :
    ∀ e : F[X], e.Monic → |W S e| ≤ E * (Fintype.card F : ℝ) ^ (-s * (e.natDegree : ℝ)) *
        ∏ P ∈ S, (1 + weight κ s P) := by
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  induction S using Finset.induction_on with
  | empty =>
    intro e he
    simpa using hbase e he
  | @insert P S hP ih =>
    intro e he
    set k := κ P
    set q : ℝ := (Fintype.card F : ℝ)
    have hpow (j : ℕ) : q ^ (-s * ((e * P.val ^ j).natDegree : ℝ)) =
        q ^ (-s * (e.natDegree : ℝ)) * q ^ (-s * ((j * P.val.natDegree : ℕ) : ℝ)) := by
      rw [natDegree_mul he.ne_zero (pow_ne_zero _ P.property.1.ne_zero), natDegree_pow,
        ← Real.rpow_add hq0]
      push_cast
      ring_nf
    have h1 := ih e he
    have h2 := ih (e * P.val ^ k) (he.mul (P.property.1.pow k))
    have h3 := ih (e * P.val ^ (k + 1)) (he.mul (P.property.1.pow (k + 1)))
    rw [hrec S P hP e he, Finset.prod_insert hP]
    set T := ∏ Q ∈ S, (1 + weight κ s Q)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc |W S e - (k + 1 : ℝ) * W S (e * P.val ^ k) + k * W S (e * P.val ^ (k + 1))|
        ≤ |W S e| + (k + 1 : ℝ) * |W S (e * P.val ^ k)| + k * |W S (e * P.val ^ (k + 1))| := by
          calc _ ≤ |W S e - (k + 1 : ℝ) * W S (e * P.val ^ k)| +
                |k * W S (e * P.val ^ (k + 1))| := abs_add_le _ _
            _ ≤ |W S e| + |(k + 1 : ℝ) * W S (e * P.val ^ k)| +
                |k * W S (e * P.val ^ (k + 1))| := by
                gcongr
                exact abs_sub _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_nonneg hk,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
      _ ≤ E * q ^ (-s * (e.natDegree : ℝ)) * T +
          (k + 1 : ℝ) * (E * q ^ (-s * ((e * P.val ^ k).natDegree : ℝ)) * T) +
          k * (E * q ^ (-s * ((e * P.val ^ (k + 1)).natDegree : ℝ)) * T) := by gcongr
      _ = E * q ^ (-s * (e.natDegree : ℝ)) * ((1 + weight κ s P) * T) := by
          rw [hpow, hpow, weight]
          ring

-- Below the length `2 Δ + 1 - N` both counts are exact; above it both are small.
private theorem gapCount_base [Fintype F] (κ : F[X] → ℕ) {A : F[X]} (hA : A.Monic) {Δ : ℕ}
    (hΔ : Δ < A.natDegree) {s : ℝ} (hs : 0 ≤ s) {e : F[X]} (he : e.Monic) :
    |gapCount κ ∅ A Δ e| ≤ 4 * (A.natDegree + 1 : ℝ) *
      (Fintype.card F : ℝ) ^ ((A.natDegree : ℝ) - Δ + s * A.natDegree) *
      (Fintype.card F : ℝ) ^ (-s * (e.natDegree : ℝ)) := by
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hD' : A.natDegree - 1 < A.natDegree := by omega
  unfold gapCount
  rw [sieveCount_empty, sieveCount_empty]
  set N := A.natDegree with hN
  set k := e.natDegree with hk
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := by linarith
  have hRHS : 0 ≤ 4 * (N + 1 : ℝ) * q ^ ((N : ℝ) - Δ + s * N) * q ^ (-s * (k : ℝ)) := by
    positivity
  by_cases hexact : k + N ≤ 2 * Δ + 1
  · rw [card_close_exact hA he hΔ hexact, card_close_exact hA he hD' (by omega)]
    have hzero : (((N - k + 1) * Fintype.card F ^ (Δ + 1 - k) : ℕ) : ℝ) - q ^ (Δ + 1) / q ^ N *
        (((N - k + 1) * Fintype.card F ^ (N - 1 + 1 - k) : ℕ) : ℝ) = 0 := by
      rw [show N - 1 + 1 - k = N - k by omega]
      push_cast
      have e1 : q ^ (Δ + 1) = q ^ (Δ + 1 - k) * q ^ k := by
        rw [← pow_add]
        congr 1
        omega
      have e2 : q ^ N = q ^ (N - k) * q ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [e1, e2]
      field_simp
      ring
    rw [hzero, abs_zero]
    exact hRHS
  by_cases hbig : N < k
  · rw [card_close_eq_zero hA he hΔ hbig, card_close_eq_zero hA he hD' hbig]
    simpa using hRHS
  rw [not_le] at hexact
  rw [not_lt] at hbig
  have h1 := card_close_le hA he hΔ hbig
  have h2 := card_close_le hA he hD' hbig
  rw [← hN, ← hk] at h1 h2
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hN1] at h2
  set G := q ^ ((N : ℝ) - Δ + s * N) * q ^ (-s * (k : ℝ)) with hG
  have hG' : G = q ^ ((N : ℝ) - Δ + s * (N - k)) := by
    rw [hG, ← Real.rpow_add hq0]
    ring_nf
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hbig
  have hΔN : (Δ : ℝ) + 1 ≤ N := by exact_mod_cast hΔ
  have hlong : 2 * (Δ : ℝ) + 2 ≤ k + N := by exact_mod_cast hexact
  have hsk : 0 ≤ s * ((N : ℝ) - k) := mul_nonneg hs (by linarith)
  have hρ : q ^ (Δ + 1) / q ^ N = q ^ ((Δ : ℝ) + 1 - N) := by
    rw [Real.rpow_sub hq0, ← Real.rpow_natCast q N, ← Real.rpow_natCast q (Δ + 1)]
    push_cast
    ring_nf
  have hle (x : ℝ) (hx : x ≤ (N : ℝ) - Δ + s * (N - k)) : q ^ x ≤ G := by
    rw [hG']
    exact Real.rpow_le_rpow_of_exponent_le hq1.le hx
  have t1 : q ^ ((Δ : ℝ) + 1 - k) ≤ G := hle _ (by linarith)
  have t2 : q ^ (((N : ℝ) - k) / 2) ≤ G := hle _ (by linarith)
  have t3 : q ^ ((Δ : ℝ) + 1 - N) * q ^ ((N : ℝ) - 1 + 1 - k) ≤ G := by
    rw [← Real.rpow_add hq0]
    exact hle _ (by linarith)
  have t4 : q ^ ((Δ : ℝ) + 1 - N) * q ^ (((N : ℝ) - k) / 2) ≤ G := by
    rw [← Real.rpow_add hq0]
    exact hle _ (by linarith)
  have hρ0 : 0 ≤ q ^ ((Δ : ℝ) + 1 - N) := by positivity
  have hc1 : (0 : ℝ) ≤ Nat.card {v : MonicP F × MonicP F //
      (e * (v.1.val * v.2.val) - A).degree ≤ Δ} := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ Nat.card {v : MonicP F × MonicP F //
      (e * (v.1.val * v.2.val) - A).degree ≤ ↑(N - 1)} := Nat.cast_nonneg _
  rw [hρ]
  calc _ ≤ (Nat.card {v : MonicP F × MonicP F // (e * (v.1.val * v.2.val) - A).degree ≤ Δ} : ℝ) +
        q ^ ((Δ : ℝ) + 1 - N) * Nat.card {v : MonicP F × MonicP F //
          (e * (v.1.val * v.2.val) - A).degree ≤ ↑(N - 1)} := by
        rw [abs_le]
        constructor <;> nlinarith
    _ ≤ (N + 1 : ℝ) * (q ^ ((Δ : ℝ) + 1 - k) + q ^ (((N : ℝ) - k) / 2)) +
        q ^ ((Δ : ℝ) + 1 - N) * ((N + 1 : ℝ) * (q ^ ((N : ℝ) - 1 + 1 - k) +
          q ^ (((N : ℝ) - k) / 2))) := by gcongr
    _ = (N + 1 : ℝ) * (q ^ ((Δ : ℝ) + 1 - k) + q ^ (((N : ℝ) - k) / 2) +
        (q ^ ((Δ : ℝ) + 1 - N) * q ^ ((N : ℝ) - 1 + 1 - k) +
          q ^ ((Δ : ℝ) + 1 - N) * q ^ (((N : ℝ) - k) / 2))) := by ring
    _ ≤ (N + 1 : ℝ) * (G + G + (G + G)) := by gcongr
    _ = _ := by rw [hG]; ring

private theorem exists_linear_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, (2 * (m : ℝ) + 1) * r ^ m ≤ B := by
  have hsum : Summable fun m : ℕ => (2 * (m : ℝ) + 1) * r ^ m := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have h0 := summable_geometric_of_lt_one hr0 hr1
    convert (h1.mul_left 2).add h0 using 1
    funext m
    simp only [pow_one]
    ring
  exact ⟨_, tsum_nonneg fun m => by positivity, fun m => hsum.le_tsum m fun j _ => by positivity⟩

private theorem summable_weight [Fintype F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {s : ℝ}
    (hsk : 1 < s * (kappaMin κ : ℝ)) : Summable (weight κ s) := by
  have hkm : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := by linarith
  have hk0 : (0 : ℝ) < kappaMin κ := by linarith
  have hs0 : 0 < s := by nlinarith
  have hinv : 1 / (kappaMin κ : ℝ) < s := by
    rw [div_lt_iff₀ hk0]
    linarith
  set t := (s + 1 / (kappaMin κ : ℝ)) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have hts : t < s := by rw [ht]; linarith
  have htk : 1 < t * (kappaMin κ : ℝ) := by
    have : 1 / (kappaMin κ : ℝ) < t := by rw [ht]; linarith
    rwa [div_lt_iff₀ hk0] at this
  set r : ℝ := q ^ (-(s - t))
  obtain ⟨B, -, hB⟩ := exists_linear_mul_pow_le (r := r) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))
  refine ((summable_primeWeight κ ht0 htk).mul_left B).of_nonneg_of_le (weight_nonneg κ s)
    fun P => ?_
  have hd : 1 ≤ P.val.natDegree := P.property.2.natDegree_pos
  have hkm' : κ P ≤ κ P * P.val.natDegree := Nat.le_mul_of_pos_right _ hd
  have hm1 : κ P * P.val.natDegree ≤ (κ P + 1) * P.val.natDegree :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  unfold weight primeWeight
  set m := κ P * P.val.natDegree
  have hm1' : (m : ℝ) ≤ (((κ P + 1) * P.val.natDegree : ℕ) : ℝ) := by exact_mod_cast hm1
  have hqm : q ^ (-s * (((κ P + 1) * P.val.natDegree : ℕ) : ℝ)) ≤ q ^ (-s * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le
      (by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hm1')])
  have hsplit : q ^ (-s * (m : ℝ)) = r ^ m * q ^ (-t * (m : ℝ)) := by
    rw [← Real.rpow_natCast r m, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    ring_nf
  have hkm'' : (κ P : ℝ) ≤ m := by exact_mod_cast hkm'
  have hpos : 0 ≤ q ^ (-s * (m : ℝ)) := by positivity
  calc (κ P + 1 : ℝ) * q ^ (-s * (m : ℝ)) +
        κ P * q ^ (-s * (((κ P + 1) * P.val.natDegree : ℕ) : ℝ))
      ≤ (κ P + 1 : ℝ) * q ^ (-s * (m : ℝ)) + κ P * q ^ (-s * (m : ℝ)) := by gcongr
    _ ≤ (2 * (m : ℝ) + 1) * q ^ (-s * (m : ℝ)) := by nlinarith
    _ = ((2 * (m : ℝ) + 1) * r ^ m) * q ^ (-t * (m : ℝ)) := by rw [hsplit]; ring
    _ ≤ B * q ^ (-t * (m : ℝ)) := by gcongr; exact hB m

/-! ### Identifying the counts -/

private theorem monicDivisorCount_two_eq (f : F[X]) :
    monicDivisorCount 2 f = Nat.card {v : MonicP F × MonicP F // v.1.val * v.2.val = f} := by
  unfold monicDivisorCount
  apply Nat.card_congr
  exact
    { toFun := fun w => ⟨(⟨w.val 0, w.property.1 0⟩, ⟨w.val 1, w.property.1 1⟩), by
        simpa [Fin.prod_univ_two] using w.property.2⟩
      invFun := fun v => ⟨![v.val.1.val, v.val.2.val], fun i => by
          fin_cases i
          · exact v.val.1.property
          · exact v.val.2.property, by simpa [Fin.prod_univ_two] using v.property⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }

private theorem sum_eq_card_pairs [Finite F] (U : Set F[X]) (hU : U.Finite) :
    ∑ᶠ f ∈ U, (monicDivisorCount 2 f : ℝ) =
      Nat.card {v : MonicP F × MonicP F // v.1.val * v.2.val ∈ U} := by
  classical
  have (f : hU.toFinset) : Finite {v : MonicP F × MonicP F // v.1.val * v.2.val = f.val} :=
    finite_pairs f.val.natDegree _ fun v hv => by
      have h := congrArg natDegree hv
      rw [natDegree_mul v.1.property.ne_zero v.2.property.ne_zero] at h
      omega
  let e : {v : MonicP F × MonicP F // v.1.val * v.2.val ∈ U} ≃
      Σ f : hU.toFinset, {v : MonicP F × MonicP F // v.1.val * v.2.val = f.val} :=
    { toFun := fun v =>
        ⟨⟨v.val.1.val * v.val.2.val, hU.mem_toFinset.mpr v.property⟩, ⟨v.val, rfl⟩⟩
      invFun := fun w => ⟨w.2.val, by rw [w.2.property]; exact hU.mem_toFinset.mp w.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨f, hf⟩, v, hv⟩
        have h' : v.1.val * v.2.val = f := hv
        subst h'
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, finsum_mem_eq_finite_toFinset_sum _ hU,
    ← Finset.sum_coe_sort hU.toFinset]
  exact Finset.sum_congr rfl fun f _ => by rw [monicDivisorCount_two_eq]

-- Once the sieve contains every monic irreducible of degree at most `deg A`, it counts the
-- `B_κ`-free products.
private theorem sieveCount_eventually [Finite F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {A : F[X]} (hA : A.Monic) {D : ℕ}
    (hD : D < A.natDegree) :
    ∀ᶠ S : Finset (MonicIrr F) in atTop, sieveCount κ S A D 1 =
      ∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ D ∧ IsBFree κ f}, (monicDivisorCount 2 f : ℝ) := by
  classical
  have hS₀ : {P : MonicIrr F | P.val.natDegree ≤ A.natDegree}.Finite :=
    (finite_natDegree_le A.natDegree).preimage Subtype.val_injective.injOn
  refine Filter.eventually_atTop.mpr ⟨hS₀.toFinset, fun S hS => ?_⟩
  have hU : {f : F[X] | (f - A).degree ≤ D ∧ IsBFree κ f}.Finite :=
    (finite_natDegree_le A.natDegree).subset fun f hf =>
      (monic_of_degree_sub_le hA hD hf.1).2.le
  rw [sum_eq_card_pairs _ hU, sieveCount]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  rw [one_mul, Set.mem_ofPred_eq]
  refine and_congr_right fun hv => ⟨fun h P hm hP hdvd => ?_, fun h Q _ =>
    h Q.val Q.property.1 Q.property.2⟩
  have hmono := monic_of_degree_sub_le hA hD hv
  refine h ⟨P, hm, hP⟩ (hS ?_) hdvd
  rw [Set.Finite.mem_toFinset]
  exact (natDegree_le_of_dvd ((dvd_pow_self P (by have := hκ P hm hP; omega)).trans hdvd)
    hmono.1.ne_zero).trans hmono.2.le

-- The monic polynomials of degree `deg A` are those within distance `deg A - 1` of `A`.
private theorem bFreeDivisorSum_sub_eq [Finite F] (κ : F[X] → ℕ) {A : F[X]} (hA : A.Monic)
    (hN : 1 ≤ A.natDegree) :
    (bFreeDivisorSum κ 2 A.natDegree : ℝ) - bFreeDivisorSum κ 2 (A.natDegree - 1) =
      ∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ ↑(A.natDegree - 1) ∧ IsBFree κ f},
        (monicDivisorCount 2 f : ℝ) := by
  set N := A.natDegree with hNdef
  set U' := {f : F[X] | f.Monic ∧ f.natDegree ≤ N - 1 ∧ IsBFree κ f}
  set V := {f : F[X] | (f - A).degree ≤ ↑(N - 1) ∧ IsBFree κ f}
  have hV : ∀ f ∈ V, f.Monic ∧ f.natDegree = N := fun f hf =>
    monic_of_degree_sub_le hA (by omega) hf.1
  have hUV : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f} = U' ∪ V := by
    ext f
    simp only [U', V, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hd, hb⟩
      by_cases h : f.natDegree ≤ N - 1
      · exact Or.inl ⟨hm, h, hb⟩
      refine Or.inr ⟨?_, hb⟩
      have hfd : f.natDegree = N := by omega
      rw [degree_le_iff_coeff_zero]
      intro m hm'
      have hNm : N ≤ m := by
        have : N - 1 < m := by exact_mod_cast hm'
        omega
      rw [coeff_sub]
      rcases hNm.eq_or_lt with rfl | hlt
      · have h1 : f.coeff N = 1 := by rw [← hfd]; exact hm.coeff_natDegree
        have h2 : A.coeff N = 1 := hA.coeff_natDegree
        rw [h1, h2, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
          sub_zero]
    · rintro (⟨hm, hd, hb⟩ | hf)
      · exact ⟨hm, hd.trans (Nat.sub_le _ _), hb⟩
      · exact ⟨(hV f hf).1, (hV f hf).2.le, hf.2⟩
  have hdisj : Disjoint U' V := by
    rw [Set.disjoint_left]
    intro f hf hf'
    have := (hV f hf').2
    have := hf.2.1
    omega
  have hU' : U'.Finite := (finite_natDegree_le (N - 1)).subset fun f hf => hf.2.1
  have hVf : V.Finite := (finite_natDegree_le N).subset fun f hf => (hV f hf).2.le
  unfold bFreeDivisorSum
  rw [Nat.cast_finsum_mem (hUV ▸ hU'.union hVf), Nat.cast_finsum_mem hU', hUV,
    finsum_mem_union hdisj hU' hVf]
  ring

private theorem linear_mul_rpow_le {q : ℝ} (hq : 1 < q) {s t : ℝ} (hst : s < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ((N : ℝ) + 1) * q ^ (s * N) ≤ C * q ^ (t * N) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨B, hB0, hB⟩ := exists_linear_mul_pow_le (r := q ^ (-(t - s))) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  refine ⟨B, hB0, fun N => ?_⟩
  have hsplit : q ^ (s * (N : ℝ)) = (q ^ (-(t - s))) ^ N * q ^ (t * (N : ℝ)) := by
    rw [← Real.rpow_natCast (q ^ (-(t - s))) N, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    ring_nf
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ((N : ℝ) + 1) * q ^ (s * N)
      ≤ ((2 * (N : ℝ) + 1) * (q ^ (-(t - s))) ^ N) * q ^ (t * N) := by
        rw [hsplit, ← mul_assoc]
        gcongr
        linarith
    _ ≤ B * q ^ (t * N) := by
        gcongr
        exact hB N

-- The interval sum against `q ^ (Δ + 1 - N)` times the sum over all monic polynomials of
-- degree `N`.
private theorem short_sum_sub_bound [Fintype F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {s : ℝ} (hs : 0 ≤ s)
    (hsk : 1 < s * (kappaMin κ : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : F[X], A.Monic → ∀ Δ : ℕ, Δ < A.natDegree →
      |(∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f}, (monicDivisorCount 2 f : ℝ)) -
        (Fintype.card F : ℝ) ^ (Δ + 1) / (Fintype.card F : ℝ) ^ A.natDegree *
          ((bFreeDivisorSum κ 2 A.natDegree : ℝ) - bFreeDivisorSum κ 2 (A.natDegree - 1))| ≤
        C * (A.natDegree + 1 : ℝ) *
          (Fintype.card F : ℝ) ^ ((A.natDegree : ℝ) - Δ + s * A.natDegree) := by
  classical
  have hmult : Multipliable fun P : MonicIrr F => 1 + weight κ s P := by
    apply multipliable_one_add_of_summable
    simpa only [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg κ s _)] using
      summable_weight κ hκ hsk
  have hone (P : MonicIrr F) : 1 ≤ 1 + weight κ s P := le_add_of_nonneg_right (weight_nonneg κ s P)
  refine ⟨4 * ∏' P : MonicIrr F, (1 + weight κ s P),
    mul_nonneg (by norm_num) (tprod_nonneg fun P => zero_le_one.trans (hone P)), ?_⟩
  intro A hA Δ hΔ
  have hN : 1 ≤ A.natDegree := by omega
  rw [bFreeDivisorSum_sub_eq κ hA hN]
  obtain ⟨S, hS1, hS2⟩ := ((sieveCount_eventually κ hκ hA hΔ).and
    (sieveCount_eventually κ hκ hA (show A.natDegree - 1 < A.natDegree by omega))).exists
  have hb := bound_of_recurrence κ s (fun S e => gapCount κ S A Δ e)
    (fun S P hP e he => gapCount_insert κ hP hA hΔ he) _
    (fun e he => gapCount_base κ hA hΔ hs he) S 1 monic_one
  simp only [gapCount, hS1, hS2, natDegree_one, Nat.cast_zero, mul_zero, Real.rpow_zero,
    mul_one] at hb
  refine hb.trans ?_
  have hprod : ∏ P ∈ S, (1 + weight κ s P) ≤ ∏' P : MonicIrr F, (1 + weight κ s P) :=
    hmult.prod_le_tprod_of_nonneg (fun P _ => zero_le_one.trans (hone P)) fun P _ => hone P
  have hX : 0 ≤ 4 * (A.natDegree + 1 : ℝ) *
      (Fintype.card F : ℝ) ^ ((A.natDegree : ℝ) - Δ + s * A.natDegree) := by positivity
  calc _ ≤ 4 * (A.natDegree + 1 : ℝ) *
        (Fintype.card F : ℝ) ^ ((A.natDegree : ℝ) - Δ + s * A.natDegree) *
          ∏' P : MonicIrr F, (1 + weight κ s P) := mul_le_mul_of_nonneg_left hprod hX
    _ = _ := by ring

-- The main term of the interval is its share of the difference of the cumulative main terms.
private theorem main_term_eq {q p t : ℝ} (hq : 1 < q) {N : ℕ} (hN : 1 ≤ N) (Δ : ℕ) :
    q ^ (Δ + 1) * p * ((N : ℝ) + 1 + t) = q ^ (Δ + 1) / q ^ N *
      (q ^ N / (1 - 1 / q) * p * ((N : ℝ) + 1 - 1 / (q - 1) + t) -
        q ^ (N - 1) / (1 - 1 / q) * p * (((N - 1 : ℕ) : ℝ) + 1 - 1 / (q - 1) + t)) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

end ShortIntervalTwo

/-- **The B-free divisor function in short intervals.** Let $F$ be a finite field with $q$
elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let $\kappa$ assign a natural
number to each polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every monic irreducible $P$; let
$\kappa_{\min}$ be the minimum of $\kappa(P)$ over the monic irreducible $P$. Assume $\kappa$ is
symmetric: $\kappa(P^*) = \kappa(P)$ for every monic irreducible $P$ with $P(0) \ne 0$, where $P^*$
is the monic scalar multiple of the reversed polynomial $T^{\deg P} P(1/T)$. Let
$c > (2 + 2/\kappa_{\min})/4$ and $\varepsilon > 0$. Then there is a constant $C$ such that for
all sufficiently large $N$, every monic $A \in F[T]$ of degree $N$ and every natural number
$\Delta$ with $cN \le \Delta \le N - 2$,
$$
\Bigl|\sum_f d_2(f) - q^{\Delta + 1}
\prod_P \Bigl(1 - \frac{\kappa + 1}{|P|^{\kappa}} + \frac{\kappa}{|P|^{\kappa + 1}}\Bigr)
\Bigl(N + 1 + \sum_P
\frac{\kappa \deg P \, (\kappa + 1) (|P| - 1)}{|P|^{\kappa + 1} - |P| (\kappa + 1) + \kappa}\Bigr)
\Bigr| \le C q^{N - \Delta + (1/\kappa_{\min} + \varepsilon) N},
$$
where $f$ runs over the $B_\kappa$-free $f \in F[T]$ with $f = A$ or $\deg(f - A) \le \Delta$,
$d_2(f)$ is the number of pairs of monic polynomials with product $f$, $f$ is $B_\kappa$-free when
no $P^{\kappa(P)}$ with $P$ monic irreducible divides it, $P$ runs over the monic irreducible
polynomials, and $\kappa$ stands for $\kappa(P)$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 5, case `h = 2`
(`integers-2026-A80-thm-5`). -/
public theorem bFreeDivisorSum_shortInterval_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    (hsymm : ∀ P : F[X], P.Monic → Irreducible P → P.coeff 0 ≠ 0 →
      κ (normalize P.reverse) = κ P)
    {c : ℝ} (hc : (2 + 2 / (kappaMin κ : ℝ)) / 4 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ A : F[X], A.Monic → A.natDegree = N → ∀ Δ : ℕ,
      c * N ≤ Δ → Δ + 2 ≤ N →
        |(∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f}, (monicDivisorCount 2 f : ℝ)) -
            (Fintype.card F : ℝ) ^ (Δ + 1) *
              (∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
                (1 - (κ P + 1 : ℝ) / fqNorm (P : F[X]) ^ κ P +
                  (κ P : ℝ) / fqNorm (P : F[X]) ^ (κ P + 1))) *
              ((N : ℝ) + 1 + ∑' P : {P : F[X] // P.Monic ∧ Irreducible P},
                (κ P : ℝ) * (P : F[X]).natDegree * (κ P + 1) * (fqNorm (P : F[X]) - 1) /
                  (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P))| ≤
          C * (Fintype.card F : ℝ) ^ ((N : ℝ) - Δ + (1 / (kappaMin κ : ℝ) + ε) * N) := by
  -- Retain the named hypotheses of the statement; the bound needs neither.
  have _ := hsymm
  have _ := hc
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  have hkm : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have ha0 : (0 : ℝ) ≤ 1 / (kappaMin κ : ℝ) := by positivity
  have hka : 1 / (kappaMin κ : ℝ) * kappaMin κ = 1 := by field_simp
  have hs0 : (0 : ℝ) ≤ 1 / (kappaMin κ : ℝ) + ε / 2 := by positivity
  have hsk : 1 < (1 / (kappaMin κ : ℝ) + ε / 2) * kappaMin κ := by nlinarith
  obtain ⟨C₂, hC₂, hsieve⟩ := short_sum_sub_bound κ hκ hs0 hsk
  obtain ⟨C₃, hC₃, hlin⟩ := linear_mul_rpow_le hq1
    (show 1 / (kappaMin κ : ℝ) + ε / 2 < 1 / (kappaMin κ : ℝ) + ε by linarith)
  obtain ⟨C₁, hC₁0, hC₁⟩ := (bFreeDivisorSum_two_isBigO κ hκ hε).exists_nonneg
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hC₁.bound
  refine ⟨C₂ * C₃ + 2 * C₁,
    Filter.eventually_atTop.mpr ⟨N₁ + 1, fun N hN A hA hAN Δ _ hΔ => ?_⟩⟩
  have hΔN : Δ < A.natDegree := by omega
  have hN1 : 1 ≤ N := by omega
  have hsv := hsieve A hA Δ hΔN
  rw [hAN] at hsv
  have hY := hN₁ N (by omega)
  have hY' := hN₁ (N - 1) (by omega)
  simp only [Real.norm_eq_abs] at hY hY'
  rw [abs_of_pos (Real.rpow_pos_of_pos hq0 _)] at hY hY'
  have hsumeq : (∑' P : {P : F[X] // P.Monic ∧ Irreducible P},
      (κ P : ℝ) * (P : F[X]).natDegree * (κ P + 1) * (fqNorm (P : F[X]) - 1) /
        (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P)) =
      ∑' P : {P : F[X] // P.Monic ∧ Irreducible P},
        (κ P : ℝ) * (κ P + 1) * (P : F[X]).natDegree * (fqNorm (P : F[X]) - 1) /
          (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P) :=
    tsum_congr fun P => by ring
  rw [hsumeq, main_term_eq hq1 hN1 Δ]
  set q : ℝ := (Fintype.card F : ℝ)
  set a : ℝ := 1 / (kappaMin κ : ℝ)
  set X := ∑ᶠ f ∈ {f : F[X] | (f - A).degree ≤ Δ ∧ IsBFree κ f}, (monicDivisorCount 2 f : ℝ)
  set Y := (bFreeDivisorSum κ 2 N : ℝ)
  set Y' := (bFreeDivisorSum κ 2 (N - 1) : ℝ)
  set M := q ^ N / (1 - 1 / q) *
    (∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
      (1 - (κ P + 1 : ℝ) / fqNorm (P : F[X]) ^ κ P +
        (κ P : ℝ) / fqNorm (P : F[X]) ^ (κ P + 1))) *
    ((N : ℝ) + 1 - 1 / (q - 1) +
      ∑' P : {P : F[X] // P.Monic ∧ Irreducible P},
        (κ P : ℝ) * (κ P + 1) * (P : F[X]).natDegree * (fqNorm (P : F[X]) - 1) /
          (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P))
  set M' := q ^ (N - 1) / (1 - 1 / q) *
    (∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
      (1 - (κ P + 1 : ℝ) / fqNorm (P : F[X]) ^ κ P +
        (κ P : ℝ) / fqNorm (P : F[X]) ^ (κ P + 1))) *
    (((N - 1 : ℕ) : ℝ) + 1 - 1 / (q - 1) +
      ∑' P : {P : F[X] // P.Monic ∧ Irreducible P},
        (κ P : ℝ) * (κ P + 1) * (P : F[X]).natDegree * (fqNorm (P : F[X]) - 1) /
          (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P))
  set ρ := q ^ (Δ + 1) / q ^ N with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hNΔ : (Δ : ℝ) + 2 ≤ N := by exact_mod_cast hΔ
  have hρ : ρ ≤ q ^ ((N : ℝ) - Δ) := by
    rw [hρdef, ← Real.rpow_natCast q N, ← Real.rpow_natCast q (Δ + 1), ← Real.rpow_sub hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by push_cast; linarith)
  have hgrow : q ^ ((a + ε) * ((N - 1 : ℕ) : ℝ)) ≤ q ^ ((a + ε) * N) := by
    apply Real.rpow_le_rpow_of_exponent_le hq1.le
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    nlinarith
  have hYb : |Y - M| ≤ C₁ * q ^ ((a + ε) * N) := hY
  have hY'b : |Y' - M'| ≤ C₁ * q ^ ((a + ε) * N) :=
    hY'.trans (mul_le_mul_of_nonneg_left hgrow hC₁0)
  have hsplit : q ^ ((N : ℝ) - Δ + (a + ε / 2) * N) =
      q ^ ((N : ℝ) - Δ) * q ^ ((a + ε / 2) * N) := Real.rpow_add hq0 _ _
  have hsplit' : q ^ ((N : ℝ) - Δ + (a + ε) * N) = q ^ ((N : ℝ) - Δ) * q ^ ((a + ε) * N) :=
    Real.rpow_add hq0 _ _
  have hpos : 0 ≤ q ^ ((N : ℝ) - Δ) := by positivity
  have hpos' : 0 ≤ q ^ ((a + ε) * N) := by positivity
  have hlinN := hlin N
  calc |X - ρ * (M - M')|
      = |(X - ρ * (Y - Y')) + ρ * (Y - M) - ρ * (Y' - M')| := by ring_nf
    _ ≤ |X - ρ * (Y - Y')| + ρ * |Y - M| + ρ * |Y' - M'| := by
        calc _ ≤ |(X - ρ * (Y - Y')) + ρ * (Y - M)| + |ρ * (Y' - M')| := abs_sub _ _
          _ ≤ |X - ρ * (Y - Y')| + |ρ * (Y - M)| + |ρ * (Y' - M')| := by
              gcongr
              exact abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
    _ ≤ C₂ * (N + 1 : ℝ) * q ^ ((N : ℝ) - Δ + (a + ε / 2) * N) +
        ρ * (C₁ * q ^ ((a + ε) * N)) + ρ * (C₁ * q ^ ((a + ε) * N)) := by gcongr
    _ = C₂ * (q ^ ((N : ℝ) - Δ) * (((N : ℝ) + 1) * q ^ ((a + ε / 2) * N))) +
        2 * C₁ * (ρ * q ^ ((a + ε) * N)) := by rw [hsplit]; ring
    _ ≤ C₂ * (q ^ ((N : ℝ) - Δ) * (C₃ * q ^ ((a + ε) * N))) +
        2 * C₁ * (q ^ ((N : ℝ) - Δ) * q ^ ((a + ε) * N)) := by gcongr
    _ = (C₂ * C₃ + 2 * C₁) * q ^ ((N : ℝ) - Δ + (a + ε) * N) := by rw [hsplit']; ring

end MetaMathlibExt
