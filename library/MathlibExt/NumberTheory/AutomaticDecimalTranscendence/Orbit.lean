/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Monomial coordinates on the orbit

Use a bound on each exponent, rather than the total degree. A product by one coordinate moves
from one box to the next, and the dimensions grow at most polynomially.
-/

open Filter Finset Submodule MvPolynomial

namespace AutomaticDecimalTranscendence

variable {k S σ : Type} [Field k] [Field S] [Algebra k S] [Fintype σ]

/-- A basis over `k` selected from the monomials in `Y` with each exponent at most `d`.
The basis is for their span in the extension field `S`, so it accounts for relations on `Y`. -/
public structure BoxBasis (k : Type) [Field k] [Algebra k S] (Y : σ → S) (d : ℕ) where
  /-- Number of basis elements. -/
  size : ℕ
  /-- Exponent vectors of the chosen monomials. -/
  exp : Fin size → σ → ℕ
  /-- Each exponent is at most `d`. -/
  le : ∀ i s, exp i s ≤ d
  /-- The values at `Y` are linearly independent over `k`. -/
  indep : LinearIndependent k (fun i => ∏ s, Y s ^ exp i s)
  /-- Every monomial in the box is a linear combination of the chosen ones. -/
  repr : ∀ a : σ → ℕ, (∀ s, a s ≤ d) → ∃ c : Fin size → k,
    ∑ i, c i • (∏ s, Y s ^ exp i s) = ∏ s, Y s ^ a s

namespace BoxBasis

variable {Y : σ → S} {d : ℕ}

/-- The formal monomial corresponding to the `i`th element of the basis. -/
@[expose] public noncomputable def poly (B : BoxBasis k Y d) (i : Fin B.size) : MvPolynomial σ k :=
  ∏ s, X s ^ B.exp i s

/-- Independence of the chosen monomials modulo the kernel of evaluation at `Y`. -/
public theorem independent_mod (B : BoxBasis k Y d) (v : Fin B.size → k)
    (hv : (∑ i, v i • B.poly i) ∈ RingHom.ker (aeval Y : MvPolynomial σ k →ₐ[k] S)) :
    v = 0 := by
  apply funext
  rw [RingHom.mem_ker] at hv
  simp only [map_sum, map_smul, poly, map_prod, map_pow, aeval_X] at hv
  exact Fintype.linearIndependent_iff.mp B.indep v hv

/-- A product of a basis monomial by a coordinate has a representation in any larger box
whose exponent bound exceeds `d`. -/
public theorem repr_mul (B : BoxBasis k Y d) {m : ℕ} (C : BoxBasis k Y m) (h : d < m)
    (i : Fin B.size) (s : σ) : ∃ c : Fin C.size → k,
    ∑ j, c j • aeval Y (C.poly j) = Y s * aeval Y (B.poly i) := by
  classical
  let a := fun t => B.exp i t + if t = s then 1 else 0
  have ha (t) : a t ≤ m := by
    have := B.le i t
    unfold a
    split <;> omega
  obtain ⟨c, hc⟩ := C.repr a ha
  refine ⟨c, ?_⟩
  simp only [poly, map_prod, map_pow, aeval_X]
  rw [hc]
  simp only [a, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simp

/-- Enlarging the box of monomials in a fixed tuple cannot reduce the size of a basis. -/
public theorem size_mono (B : BoxBasis k Y d) {m : ℕ} (C : BoxBasis k Y m) (h : d ≤ m) :
    B.size ≤ C.size := by
  let f (i : Fin B.size) := ∏ s, Y s ^ B.exp i s
  let g (j : Fin C.size) := ∏ s, Y s ^ C.exp j s
  have he : span k (Set.range f) ≤ span k (Set.range g) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (mem_span_range_iff_exists_fun k).mpr
      (C.repr (B.exp i) fun s => (B.le i s).trans h)
  have := Module.Finite.span_of_finite k (Set.finite_range g)
  have hb : LinearIndependent k f := B.indep
  have hc : LinearIndependent k g := C.indep
  simpa only [finrank_span_eq_card hb, finrank_span_eq_card hc, Fintype.card_fin] using
    finrank_mono he

private theorem exists_basis (k : Type) [Field k] [Algebra k S] (Y : σ → S) (d : ℕ) :
    ∃ B : BoxBasis k Y d, 0 < B.size ∧ B.size ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let v (a : σ → Fin (d + 1)) := ∏ s, Y s ^ (a s).val
  obtain ⟨β, u, hu, hs, hi⟩ := exists_linearIndependent' k v
  let _ := Fintype.ofInjective u hu
  let e := (Fintype.equivFin β).symm
  let b := fun i s => (u (e i) s).val
  have hr (a : σ → ℕ) (ha : ∀ s, a s ≤ d) : ∃ c : Fin (Fintype.card β) → k,
      ∑ i, c i • (∏ s, Y s ^ b i s) = ∏ s, Y s ^ a s := by
    apply (mem_span_range_iff_exists_fun k).mp
    change (∏ s, Y s ^ a s) ∈ span k (Set.range ((v ∘ u) ∘ e))
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hs]
    exact subset_span ⟨fun s => ⟨a s, Nat.lt_succ_of_le (ha s)⟩, rfl⟩
  refine ⟨⟨Fintype.card β, b, fun i s => Nat.le_of_lt_succ (u (e i) s).isLt,
    hi.comp e e.injective, hr⟩, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hr (fun _ => 0) fun _ => Nat.zero_le _
    change 0 < Fintype.card β
    by_contra! hn
    have : IsEmpty (Fin (Fintype.card β)) := Fin.isEmpty_iff.mpr (by omega)
    simp at hc
  · simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective u hu

private theorem slow_growth (u : ℕ → ℕ) (s t : ℕ) (h₀ : 0 < u 0)
    (h : ∀ d, u d ≤ (d + 1) ^ s) : ∃ d, u (d + t) ≤ 2 * u d := by
  by_contra! hbad
  have hpow (n : ℕ) : 2 ^ n ≤ u (n * t) := by
    induction n with
    | zero => rw [pow_zero, Nat.zero_mul]; exact h₀
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul n t]
      exact (Nat.mul_le_mul_left _ ih).trans (hbad _).le
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt s (show (1 : ℝ) < 2 by norm_num)).mul_const
    (((t : ℝ) + 1) ^ s)
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually_lt_const (show 0 * ((t : ℝ) + 1) ^ s < 1 by simp))).exists
  change (n : ℝ) ^ s / 2 ^ n * ((t : ℝ) + 1) ^ s < 1 at hlt
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul, ← mul_pow] at hlt
  have hn' : (n * (t + 1)) ^ s < 2 ^ n := by exact_mod_cast hlt
  apply hn'.not_ge
  refine ((hpow n).trans (h _)).trans (Nat.pow_le_pow_left ?_ s)
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left hn _

/-- For a finite tuple `Y` in a field extension of `k` and any natural number `t`, one can
choose bases of all the monomial boxes, each of positive size, and an index `d` such that
increasing the exponent bound from `d` to `d + t` at most doubles the size. -/
public theorem exists_slow (k : Type) [Field k] [Algebra k S] (Y : σ → S) (t : ℕ) :
    ∃ (B : ∀ d, BoxBasis k Y d) (d : ℕ), (∀ j, 0 < (B j).size) ∧
      (B (d + t)).size ≤ 2 * (B d).size := by
  choose B hB using exists_basis k Y
  obtain ⟨d, hd⟩ := slow_growth (fun n => (B n).size) (Fintype.card σ) t (hB 0).1
    (fun n => (hB n).2)
  exact ⟨B, d, fun n => (hB n).1, hd⟩

end BoxBasis

end AutomaticDecimalTranscendence
