/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.GridCoordinates
public import Mathlib.Order.Filter.Curry
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-!
# Linear dependence on an integer grid

Project four polynomial vectors onto four coordinates. If their dependence
holds on infinitely many integer rows at infinitely many columns per row,
each projected determinant vanishes as a polynomial. For a field containing
the imaginary unit, the two parameters of a conjugate pair can therefore
be varied independently.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ
local notation "C" => Polynomial.C
local notation "X" => Polynomial.X

variable {F : Subfield ℂ}

/-- The iterated cofinite filter on pairs of integers. A property holds
eventually if for all but finitely many first coordinates it holds for
all but finitely many second coordinates. -/
@[expose] public def gridFilter : Filter (ℤ × ℤ) := Filter.cofinite.curry Filter.cofinite

private theorem coordinates {v : Fin 4 → ℂ} (h : LinearIndependent F v) :
    ∃ L : ℂ →ₗ[F] Fin 4 → F, ∀ i, L (v i) = Pi.single i 1 := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _
    (Fintype.linearIndependent_iff'.mp h)
  refine ⟨L, fun i => ?_⟩
  have he := LinearMap.congr_fun hL (Pi.single i 1)
  rw [LinearMap.comp_apply, LinearMap.lsum_piSingle, LinearMap.smulRight_apply,
    LinearMap.id_apply, one_smul, LinearMap.id_apply] at he
  exact he

private theorem quadratic_dependence (a b c : Fin 4 → ℂ)
    (h : Filter.Frequently (fun n : ℤ =>
      ¬LinearIndependent F (fun i => a i + (n : ℂ) * b i + (n : ℂ) ^ 2 * c i)) Filter.cofinite)
    (t : F) : ¬LinearIndependent F (fun i => a i + (t : ℂ) * b i + (t : ℂ) ^ 2 * c i) := by
  intro hi
  obtain ⟨L, hL⟩ := coordinates hi
  let P : Matrix (Fin 4) (Fin 4) (Polynomial F) := Matrix.of fun i j =>
    C (L (a i) j) + X * C (L (b i) j) + X ^ 2 * C (L (c i) j)
  let v (r : F) (i : Fin 4) := a i + (r : ℂ) * b i + (r : ℂ) ^ 2 * c i
  have he (r : F) : Polynomial.eval r P.det = (Matrix.of (L ∘ v r)).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    change Polynomial.eval r (P i j) = L (v r i) j
    have hv : v r i = a i + r • b i + r ^ 2 • c i := by
      change _ = a i + (r : ℂ) * b i + ((r ^ 2 : F) : ℂ) * c i
      rw [sq, Subfield.coe_mul]
      simp [v, sq]
    simp [P, hv]
    ring
  have hz : P.det = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hs := Filter.frequently_cofinite_iff_infinite.mp h
    refine (hs.image (Int.cast_injective (α := F)).injOn).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [Set.mem_ofPred_eq, he, Polynomial.eval_zero]
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro h'
    have hl : LinearIndependent F (v (n : F)) := LinearIndependent.of_comp L h'
    apply hn
    simpa [v] using hl
  have ho : Matrix.of (L ∘ v t) = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, Function.comp_apply, Matrix.one_eq_pi_single]
    exact congrFun (hL i) j
  have := he t
  rw [hz, Polynomial.eval_zero, ho, Matrix.det_one] at this
  exact zero_ne_one this

private def DependentPair (F : Subfield ℂ) (x y : ℂ) : Prop :=
  ¬LinearIndependent F ![1, x, y, x * y]

private theorem line_dependence (x u y v : ℂ)
    (h : Filter.Frequently (fun n : ℤ => DependentPair F (x + n * u) (y + n * v))
      Filter.cofinite) (t : ℂ) (ht : t ∈ F) : DependentPair F (x + t * u) (y + t * v) := by
  let a := ![1, x, y, x * y]
  let b := ![0, u, v, x * v + u * y]
  let c := ![0, 0, 0, u * v]
  have he (r : ℂ) : (fun i => a i + r * b i + r ^ 2 * c i) =
      ![1, x + r * u, y + r * v, (x + r * u) * (y + r * v)] := by
    funext i
    fin_cases i <;> simp [a, b, c]
    ring
  unfold DependentPair
  rw [← he]
  exact quadratic_dependence a b c (h.mono fun n hn => by rw [he]; exact hn) (⟨t, ht⟩ : F)

/-- Suppose the subfield `F` contains the imaginary unit. If the four terms
`1, x, conj x, x * conj x` are dependent over `F` for `x = v + u * grid z`
frequently in the iterated cofinite filter, then the dependence persists
when `x` is replaced by `v + u * s` and `conj x` by `conj v + conj u * t`
for any independent choices `s, t` in `F`. -/
public theorem independent_parameters (hI : Complex.I ∈ F) (v u : ℂ)
    (h : Filter.Frequently (fun z =>
      let x := v + u * grid z
      ¬LinearIndependent F ![1, x, cj x, x * cj x]) gridFilter)
    {s t : ℂ} (hs : s ∈ F) (ht : t ∈ F) :
    ¬LinearIndependent F ![1, v + u * s, cj v + cj u * t, (v + u * s) * (cj v + cj u * t)] := by
  let a := (s + t) / 2
  let b := (s - t) / (2 * Complex.I)
  have h2 : (2 : ℂ) ∈ F := by
    rw [show (2 : ℂ) = 1 + 1 by ring]; exact add_mem (one_mem _) (one_mem _)
  have ha : a ∈ F := div_mem (add_mem hs ht) h2
  have hb : b ∈ F := div_mem (sub_mem hs ht) (mul_mem h2 hI)
  let p := Complex.I * u
  let q := -Complex.I * cj u
  have hf : Filter.Frequently (fun n : ℤ =>
      DependentPair F (v + b * p + n * u) (cj v + b * q + n * cj u)) Filter.cofinite := by
    rw [gridFilter, Filter.frequently_curry_iff] at h
    refine h.mono fun n hn => ?_
    rw [add_right_comm v, add_right_comm (cj v)]
    apply line_dependence _ _ _ _ _ b hb
    refine hn.mono fun k hk => ?_
    have he : v + n * u + k * p = v + u * grid (n, k) := by simp [grid, p]; ring
    have hg : cj v + n * cj u + k * q = cj (v + u * grid (n, k)) := by simp [grid, q]; ring
    rw [he, hg]
    exact hk
  have he : v + b * p + a * u = v + u * s := by
    dsimp [a, b, p]
    field_simp
    ring
  have hg : cj v + b * q + a * cj u = cj v + cj u * t := by
    dsimp [a, b, q]
    field_simp
    ring
  rw [← he, ← hg]
  exact line_dependence _ _ _ _ hf a ha

end MathlibExt.Geometry.Steinhaus
