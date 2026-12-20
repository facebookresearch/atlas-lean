/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.Function

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Zeros
import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnits

/-!
# Abel's theorem on a complex torus

Let `L` be a period pair with lattice `Λ = ℤω₁ + ℤω₂`. A divisor `D : ℂ ⧸ Λ →₀ ℤ` on the torus
`ℂ ⧸ Λ` is the divisor of an elliptic function for `L` (an elliptic `f` with
`meromorphicOrderAt f z = D [z]` for every `z ∈ ℂ`) if and only if `D` has degree `0`
(`∑ₚ D p = 0`) and its points sum to `0` in `ℂ ⧸ Λ` (`∑ₚ D p • p = 0`)
(`PeriodPair.exists_isEllipticFunction_meromorphicOrderAt_eq_divisor_iff`).

* Existence: `PeriodPair.exists_isEllipticFunction_meromorphicOrderAt_eq_divisor`, and in terms of
  points `PeriodPair.exists_isEllipticFunction_meromorphicOrderAt_eq`: for families `a b : ι → ℂ`
  over a finite type with `∑ a - ∑ b ∈ Λ` there is an elliptic function whose order at `z` is the
  number of `i` with `z ≡ a i` minus the number of `i` with `z ≡ b i` modulo `Λ`.
* Necessity: `PeriodPair.IsEllipticFunction.sum_eq_zero_of_meromorphicOrderAt_eq` (degree `0`) and
  `PeriodPair.IsEllipticFunction.sum_smul_eq_zero_of_meromorphicOrderAt_eq` (sum `0`), and in terms
  of points `PeriodPair.IsEllipticFunction.card_eq_card_of_meromorphicOrderAt_eq` and
  `PeriodPair.IsEllipticFunction.sum_sub_sum_mem_lattice_of_meromorphicOrderAt_eq`: if the orders
  of an elliptic function are given by finite families `a : ι → ℂ` (zeros) and `b : κ → ℂ`
  (poles) in this way, then `ι` and `κ` have the same cardinality and `∑ a - ∑ b ∈ Λ`.

Both directions use translates of the Jacobi theta function. Write `Λ = ω₁ (ℤ + ℤτ)` with
`0 < Im τ`. The function `θ_c : z ↦ jacobiTheta₂ ((z - c) / ω₁ + (1 + τ) / 2) τ` vanishes exactly on
`c + Λ`, with simple zeros (`jacobiTheta₂_eq_zero_iff`,
`jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero`); it is invariant under `z ↦ z + ω₁` and is
multiplied by an exponential of an affine function of `z` under `z ↦ z + τω₁`.

For existence, a ratio of products of such functions with balanced shifts is invariant under `Λ`
(`jacobiTheta₂_prod_div_prod_add_left`, `jacobiTheta₂_prod_div_prod_add_left'`); after moving one
`a i` by a lattice vector, `∑ a - ∑ b` lies in `ℤω₁`, which is the balance condition. A divisor is
written as two such families, its zeros and its poles repeated with multiplicity.

For necessity, let `P = ∏ θ_{a i}` and `Q = ∏ θ_{b j}`. The function `f Q / P` has meromorphic order
zero at every point (as a raw function it may still vanish where `P` and `Q` do), so its normal form
`H` (`toMeromorphicNFOn`) is entire and nowhere zero, invariant under `z ↦ z + ω₁` and multiplied by
`exp (C z + E)` under `z ↦ z + τω₁`, with `C` proportional to the difference of the cardinalities
and `E` determined by `∑ a - ∑ b`. The derivative of the logarithmic derivative `G = H' / H` is
entire and doubly periodic, hence constant by Liouville's theorem; so `G` is affine, then constant
by its periodicity, which forces `C = 0`, and `H z = H 0 · exp (G 0 · z)`. Comparing the two factors
of automorphy of this exponential gives `∑ a - ∑ b ∈ Λ`. The degree part also follows from ATLAS's
`PeriodPair.IsEllipticFunction.finsum_meromorphicOrderAt_eq_zero`.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS
  (1995), Chapter II, §2 (ratios of translated theta functions, Proposition 2.7), and Chapter VIII,
  Theorem 2.2 (Abel's theorem; here for a complex torus).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

open PeriodPair (ω₁_ne_zero)

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace PeriodPair

namespace AbelTheorem

variable (L : PeriodPair)

private theorem im_ω₂_div_ω₁_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have h1 := ω₁_ne_zero L
  have hre : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := (LinearIndependent.pair_iff.mp L.indep) (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, Complex.real_smul, hre]
    field_simp
    push_cast
    ring)
  norm_num at this

/-- The normalized second period: `±ω₂ / ω₁`, with the sign making its imaginary part positive. -/
private noncomputable def tauL : ℂ :=
  if 0 < (L.ω₂ / L.ω₁).im then L.ω₂ / L.ω₁ else -(L.ω₂ / L.ω₁)

private theorem im_tau_pos : 0 < (tauL L).im := by
  unfold tauL
  split_ifs with h
  · exact h
  · rw [neg_im]
    exact neg_pos.mpr ((not_lt.mp h).lt_of_ne (im_ω₂_div_ω₁_ne_zero L))

private theorem tau_mul_ω₁ : tauL L * L.ω₁ = L.ω₂ ∨ tauL L * L.ω₁ = -L.ω₂ := by
  have h1 := ω₁_ne_zero L
  unfold tauL
  split_ifs
  · left; field_simp
  · right; field_simp

/-- `z ∈ Λ` if and only if `z / ω₁ = m + nτ` for some integers `m, n`. -/
private theorem mem_lattice_iff {z : ℂ} :
    z ∈ L.lattice ↔ ∃ m n : ℤ, z / L.ω₁ = m + n * tauL L := by
  have h1 := ω₁_ne_zero L
  rw [mem_lattice]
  rcases tau_mul_ω₁ L with h | h
  · constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, n, by rw [← h]; field_simp⟩
    · rintro ⟨m, n, hmn⟩
      refine ⟨m, n, ?_⟩
      rw [div_eq_iff h1] at hmn
      rw [hmn, ← h]
      ring
  · constructor
    · rintro ⟨m, n, rfl⟩
      refine ⟨m, -n, ?_⟩
      rw [show L.ω₂ = -(tauL L * L.ω₁) by rw [h, neg_neg]]
      push_cast
      field_simp
    · rintro ⟨m, n, hmn⟩
      refine ⟨m, -n, ?_⟩
      rw [div_eq_iff h1] at hmn
      rw [hmn, show L.ω₂ = -(tauL L * L.ω₁) by rw [h, neg_neg]]
      push_cast
      ring

/-- The translate of the theta function vanishing exactly on `c + Λ`. -/
private noncomputable def thetaL (c : ℂ) (y : ℂ) : ℂ :=
  jacobiTheta₂ ((y - c) / L.ω₁ + (1 + tauL L) / 2) (tauL L)

private theorem thetaL_eq_zero_iff {c y : ℂ} : thetaL L c y = 0 ↔ y - c ∈ L.lattice := by
  rw [thetaL, jacobiTheta₂_eq_zero_iff (im_tau_pos L), mem_lattice_iff]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by linear_combination h⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by linear_combination h⟩

private theorem hasDerivAt_thetaL (c y : ℂ) :
    HasDerivAt (thetaL L c)
      (jacobiTheta₂' ((y - c) / L.ω₁ + (1 + tauL L) / 2) (tauL L) * (1 / L.ω₁)) y := by
  have hin : HasDerivAt (fun y : ℂ => (y - c) / L.ω₁ + (1 + tauL L) / 2) (1 / L.ω₁) y := by
    simpa using (((hasDerivAt_id y).sub_const c).div_const L.ω₁).add_const ((1 + tauL L) / 2)
  exact (hasDerivAt_jacobiTheta₂_fst _ (im_tau_pos L)).comp y hin

private theorem differentiable_thetaL (c : ℂ) : Differentiable ℂ (thetaL L c) :=
  fun y => (hasDerivAt_thetaL L c y).differentiableAt

private theorem analyticAt_thetaL (c y : ℂ) : AnalyticAt ℂ (thetaL L c) y :=
  (differentiable_thetaL L c).analyticAt y

open Classical in
private theorem meromorphicOrderAt_thetaL (c y : ℂ) :
    meromorphicOrderAt (thetaL L c) y = if y - c ∈ L.lattice then 1 else 0 := by
  rw [(analyticAt_thetaL L c y).meromorphicOrderAt_eq]
  split_ifs with h
  · have h0 : thetaL L c y = 0 := (thetaL_eq_zero_iff L).mpr h
    have hd : deriv (thetaL L c) y ≠ 0 := by
      rw [(hasDerivAt_thetaL L c y).deriv]
      exact mul_ne_zero (jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero (im_tau_pos L) h0)
        (one_div_ne_zero (ω₁_ne_zero L))
    rw [(analyticAt_thetaL L c y).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd]
    rfl
  · have h0 : thetaL L c y ≠ 0 := fun h0 => h ((thetaL_eq_zero_iff L).mp h0)
    rw [(analyticAt_thetaL L c y).analyticOrderAt_eq_zero.mpr h0]
    rfl

private theorem thetaL_add_ω₁ (c y : ℂ) : thetaL L c (y + L.ω₁) = thetaL L c y := by
  have h1 := ω₁_ne_zero L
  rw [thetaL, thetaL, show (y + L.ω₁ - c) / L.ω₁ + (1 + tauL L) / 2 =
    ((y - c) / L.ω₁ + (1 + tauL L) / 2) + 1 by field_simp; ring, jacobiTheta₂_add_left]

private theorem isLatticePeriodic_of_periodic {g : ℂ → ℂ} (h₁ : Function.Periodic g L.ω₁)
    (h₂ : Function.Periodic g (tauL L * L.ω₁)) : L.IsLatticePeriodic g := by
  have h₂' : Function.Periodic g L.ω₂ := by
    rcases tau_mul_ω₁ L with h | h
    · rwa [h] at h₂
    · simpa [h] using h₂.neg
  intro ω
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp ω.2
  rw [← hmn]
  exact (h₁.int_mul m).add_period (h₂'.int_mul n)

/-- The ratio of products of theta translates. -/
private noncomputable def ratioL {d : ℕ} (a b : Fin d → ℂ) : ℂ → ℂ :=
  (∏ i, thetaL L (a i)) / ∏ i, thetaL L (b i)

private theorem ratioL_apply {d : ℕ} (a b : Fin d → ℂ) (y : ℂ) :
    ratioL L a b y = (∏ i, thetaL L (a i) y) / ∏ i, thetaL L (b i) y := by
  simp [ratioL, Finset.prod_apply]

private theorem ratioL_periodic_ω₁ {d : ℕ} (a b : Fin d → ℂ) :
    Function.Periodic (ratioL L a b) L.ω₁ := by
  intro y
  simp only [ratioL_apply, thetaL_add_ω₁]

private theorem ratioL_periodic_tau {d : ℕ} (a b : Fin d → ℂ)
    (h : ∃ k : ℤ, ∑ i, a i - ∑ i, b i = k * L.ω₁) :
    Function.Periodic (ratioL L a b) (tauL L * L.ω₁) := by
  intro y
  have h1 := ω₁_ne_zero L
  obtain ⟨k, hk⟩ := h
  set a' : Fin d → ℂ := fun i => a i / L.ω₁ - (1 + tauL L) / 2
  set b' : Fin d → ℂ := fun i => b i / L.ω₁ - (1 + tauL L) / 2
  have hth : ∀ (c : ℂ) (w : ℂ),
      thetaL L c w = jacobiTheta₂ (w / L.ω₁ - (c / L.ω₁ - (1 + tauL L) / 2)) (tauL L) :=
    fun c w => by
    rw [thetaL]
    congr 1
    field_simp
    ring
  have hshift : ∀ c : ℂ, (y + tauL L * L.ω₁) / L.ω₁ - (c / L.ω₁ - (1 + tauL L) / 2) =
      y / L.ω₁ + tauL L - (c / L.ω₁ - (1 + tauL L) / 2) := fun c => by field_simp
  have hbal : ∃ n : ℤ, ∑ i, a' i - ∑ i, b' i = n := by
    refine ⟨k, ?_⟩
    simp only [a', b', Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [sub_sub_sub_cancel_right, ← sub_div, hk]
    field_simp
  have := jacobiTheta₂_prod_div_prod_add_left' a' b' (y / L.ω₁) (tauL L) hbal
  simp only [ratioL_apply, hth, hshift]
  exact this

/-- The ratio is lattice-periodic, hence elliptic. -/
private theorem isEllipticFunction_ratioL {d : ℕ} (a b : Fin d → ℂ)
    (h : ∃ k : ℤ, ∑ i, a i - ∑ i, b i = k * L.ω₁) : L.IsEllipticFunction (ratioL L a b) := by
  refine ⟨fun y => ?_, isLatticePeriodic_of_periodic L (ratioL_periodic_ω₁ L a b)
    (ratioL_periodic_tau L a b h)⟩
  exact (((Finset.univ.analyticAt_prod fun i _ => analyticAt_thetaL L (a i) y)).meromorphicAt).div
      ((Finset.univ.analyticAt_prod fun i _ => analyticAt_thetaL L (b i) y)).meromorphicAt

open Classical in
private theorem meromorphicOrderAt_ratioL {d : ℕ} (a b : Fin d → ℂ) (y : ℂ) :
    meromorphicOrderAt (ratioL L a b) y =
      (((Finset.univ.filter fun i => y - a i ∈ L.lattice).card : ℤ) -
        (Finset.univ.filter fun i => y - b i ∈ L.lattice).card : ℤ) := by
  have hm : ∀ c, MeromorphicAt (thetaL L c) y := fun c => (analyticAt_thetaL L c y).meromorphicAt
  rw [ratioL, meromorphicOrderAt_div (by simpa using MeromorphicAt.prod fun i _ => hm (a i))
      (by simpa using MeromorphicAt.prod fun i _ => hm (b i)),
    meromorphicOrderAt_prod fun i _ => hm (a i), meromorphicOrderAt_prod fun i _ => hm (b i)]
  simp only [meromorphicOrderAt_thetaL]
  have hsum : ∀ c : Fin d → ℂ, (∑ i, (if y - c i ∈ L.lattice then (1 : WithTop ℤ) else 0)) =
      (((Finset.univ.filter fun i => y - c i ∈ L.lattice).card : ℤ) : WithTop ℤ) := by
    intro c
    rw [Finset.card_filter, Nat.cast_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  rw [hsum, hsum]
  rfl

/-- The existence statement for families indexed by `Fin d`. -/
private theorem exists_fin (L : PeriodPair) {d : ℕ}
    (a b : Fin d → ℂ) (h : ∑ i, a i - ∑ i, b i ∈ L.lattice) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {i // z - b i ∈ L.lattice} : ℤ) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases d with _ | d
  · refine ⟨ratioL L a b, isEllipticFunction_ratioL L a b ⟨0, by simp⟩,
      fun z => by convert meromorphicOrderAt_ratioL L a b z⟩
  -- Move `a 0` by a multiple of `ω₂` so that `∑ a - ∑ b ∈ ℤω₁`.
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  set a' : Fin (d + 1) → ℂ := Function.update a 0 (a 0 - n * L.ω₂)
  have e1 : ∑ i, a' i = ∑ i, a i - n * L.ω₂ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := a)]
    simp only [a', Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
    ring
  have hsum : ∑ i, a' i - ∑ i, b i = m * L.ω₁ := by
    rw [e1]
    linear_combination -hmn
  have hcount : ∀ z : ℂ, (Finset.univ.filter fun i => z - a' i ∈ L.lattice) =
      Finset.univ.filter fun i => z - a i ∈ L.lattice := by
    intro z
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [a', Function.update_self]
      have hω : (n : ℂ) * L.ω₂ ∈ L.lattice := by
        simpa using zsmul_mem L.ω₂_mem_lattice n
      rw [show z - (a 0 - n * L.ω₂) = (z - a 0) + n * L.ω₂ by ring]
      exact ⟨fun h' => by simpa using sub_mem h' hω, fun h' => add_mem h' hω⟩
    · simp [a', Function.update_of_ne hi]
  refine ⟨ratioL L a' b, isEllipticFunction_ratioL L a' b ⟨m, hsum⟩, fun z => ?_⟩
  rw [← hcount z]
  convert meromorphicOrderAt_ratioL L a' b z

/-- Counting the points of a sigma type whose first component satisfies a predicate. -/
private theorem card_subtype_sigma {α : Type*} [Fintype α] (n : α → ℕ) (P : α → Prop)
    [DecidablePred P] :
    Nat.card {x : Σ p, Fin (n p) // P x.1} = ∑ p, if P p then n p else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

end AbelTheorem

open AbelTheorem

/-- **Abel's theorem on a complex torus, existence part.** Let `L` be a period pair with lattice
`Λ`, let `ι` be a finite type, and let `a b : ι → ℂ` satisfy `∑ i, a i - ∑ i, b i ∈ Λ`. Then there
is an elliptic function `f` for `L` such that for every `z ∈ ℂ` the meromorphic order of `f` at `z`
is the number of `i` with `z - a i ∈ Λ` minus the number of `i` with `z - b i ∈ Λ`. -/
theorem exists_isEllipticFunction_meromorphicOrderAt_eq (L : PeriodPair) {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (h : ∑ i, a i - ∑ i, b i ∈ L.lattice) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {i // z - b i ∈ L.lattice} : ℤ) := by
  set e := Fintype.equivFin ι
  have hsum : ∑ i, (a ∘ e.symm) i - ∑ i, (b ∘ e.symm) i ∈ L.lattice := by
    simpa only [Function.comp_apply, e.symm.sum_comp] using h
  obtain ⟨f, hf, hord⟩ := exists_fin L (a ∘ e.symm) (b ∘ e.symm) hsum
  refine ⟨f, hf, fun z => ?_⟩
  rw [hord z]
  have hc : ∀ c : ι → ℂ, Nat.card {i // z - (c ∘ e.symm) i ∈ L.lattice} =
      Nat.card {i // z - c i ∈ L.lattice} := fun c =>
    Nat.card_congr (e.symm.subtypeEquiv fun _ => Iff.rfl)
  rw [hc a, hc b]

namespace AbelTheorem

open Classical in
/-- The representatives `Quotient.out p` of the points `p` of the support of `D`, each repeated
`n p` times, that are congruent to `z` modulo `Λ`: there are `n [z]` of them if `[z]` is in the
support, and none otherwise. -/
private theorem card_out_sub_mem {L : PeriodPair} {D : ℂ ⧸ L.lattice →₀ ℤ} (n : D.support → ℕ)
    (z : ℂ) :
    Nat.card {x : Σ p : D.support, Fin (n p) //
        z - Quotient.out (x.1 : ℂ ⧸ L.lattice) ∈ L.lattice} =
      if h : Submodule.Quotient.mk (p := L.lattice) z ∈ D.support then n ⟨_, h⟩ else 0 := by
  have hmk : ∀ q : ℂ ⧸ L.lattice, Submodule.Quotient.mk (Quotient.out q) = q := Quotient.out_eq
  have hiff : ∀ p : D.support,
      z - Quotient.out (p : ℂ ⧸ L.lattice) ∈ L.lattice ↔
        Submodule.Quotient.mk (p := L.lattice) z = (p : ℂ ⧸ L.lattice) := by
    intro p
    rw [← Submodule.Quotient.eq, hmk]
  rw [card_subtype_sigma n (fun p => z - Quotient.out (p : ℂ ⧸ L.lattice) ∈ L.lattice)]
  simp only [hiff]
  split_ifs with hz
  · rw [Finset.sum_eq_single ⟨_, hz⟩
      (fun p _ hp => ite_eq_right fun h => hp (Subtype.ext h.symm)) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun p _ => ite_eq_right
      fun (h : Submodule.Quotient.mk (p := L.lattice) z = (p : ℂ ⧸ L.lattice)) => hz (h ▸ p.2)

/-- The sum of the representatives `Quotient.out p`, each repeated `n p` times, is
`∑ p, n p • p` in `ℂ ⧸ Λ`. -/
private theorem mk_sum_out {L : PeriodPair} {D : ℂ ⧸ L.lattice →₀ ℤ} (n : D.support → ℕ) :
    (Submodule.Quotient.mk (∑ x : Σ p : D.support, Fin (n p),
        Quotient.out (x.1 : ℂ ⧸ L.lattice)) : ℂ ⧸ L.lattice) =
      ∑ p : D.support, (n p : ℤ) • (p : ℂ ⧸ L.lattice) := by
  have := map_sum L.lattice.mkQ
    (fun x : Σ p : D.support, Fin (n p) => Quotient.out (x.1 : ℂ ⧸ L.lattice)) Finset.univ
  simp only [Submodule.mkQ_apply] at this
  rw [this, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmk : ∀ q : ℂ ⧸ L.lattice, Submodule.Quotient.mk (Quotient.out q) = q := Quotient.out_eq
  simp [hmk]

/-- Splitting a divisor into its positive and negative parts. Let `Λ` be the lattice of a period
pair, `D : ℂ ⧸ Λ →₀ ℤ` a divisor, `M` an additive commutative group and `g : ℂ ⧸ Λ → M`. Then
`∑ₚ (D p).toNat • g p - ∑ₚ (-D p).toNat • g p = ∑ₚ D p • g p`, the sums running over the support
of `D`. -/
private theorem sum_toNat_smul_sub_sum_toNat_neg_smul {L : PeriodPair} {M : Type*}
    [AddCommGroup M] (D : ℂ ⧸ L.lattice →₀ ℤ) (g : ℂ ⧸ L.lattice → M) :
    ∑ p : D.support, ((D p).toNat : ℤ) • g p - ∑ p : D.support, ((-D p).toNat : ℤ) • g p =
      D.sum fun p n => n • g p := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_smul, Int.toNat_sub_toNat_neg]
  exact Finset.sum_coe_sort D.support fun p => D p • g p

/-- Let `Λ` be the lattice of a period pair, `D : ℂ ⧸ Λ →₀ ℤ` a divisor and `z : ℂ`. Among the
representatives `Quotient.out p` of the points `p` of the support of `D`, count those congruent to
`z` modulo `Λ`, first with each `p` repeated `(D p).toNat` times, then with each `p` repeated
`(-D p).toNat` times. The first count minus the second, taken in `ℤ`, is `D [z]`. -/
private theorem card_out_sub_mem_sub_card_out_sub_mem {L : PeriodPair} (D : ℂ ⧸ L.lattice →₀ ℤ)
    (z : ℂ) :
    (Nat.card {x : Σ p : D.support, Fin (D p).toNat //
        z - Quotient.out (x.1 : ℂ ⧸ L.lattice) ∈ L.lattice} : ℤ) -
      Nat.card {x : Σ p : D.support, Fin (-D p).toNat //
        z - Quotient.out (x.1 : ℂ ⧸ L.lattice) ∈ L.lattice} =
      D (Submodule.Quotient.mk z) := by
  rw [card_out_sub_mem (D := D) (fun p => (D p).toNat) z,
    card_out_sub_mem (D := D) (fun p => (-D p).toNat) z]
  split_ifs with hz
  · exact Int.toNat_sub_toNat_neg _
  · rw [Finsupp.notMem_support_iff.mp hz]
    simp

end AbelTheorem

/-- **Abel's theorem on a complex torus, existence part, for divisors.** Let `L` be a period pair
with lattice `Λ`, and let `D : ℂ ⧸ Λ →₀ ℤ` be a divisor on the torus `ℂ ⧸ Λ` of degree `0`
(`∑ₚ D p = 0`) whose points sum to `0` in `ℂ ⧸ Λ` (`∑ₚ D p • p = 0`). Then `D` is the divisor of
an elliptic function: there is an elliptic function `f` for `L` with
`meromorphicOrderAt f z = D [z]` for every `z ∈ ℂ`, where `[z]` is the class of `z` in `ℂ ⧸ Λ`. -/
theorem exists_isEllipticFunction_meromorphicOrderAt_eq_divisor (L : PeriodPair)
    (D : ℂ ⧸ L.lattice →₀ ℤ) (hdeg : D.sum (fun _ n => n) = 0)
    (hsum : D.sum (fun p n => n • p) = 0) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧
      ∀ z, meromorphicOrderAt f z = D (Submodule.Quotient.mk z) := by
  classical
  -- Zeros and poles, with multiplicity, as families of representatives.
  set nA : D.support → ℕ := fun p => (D p).toNat
  set nB : D.support → ℕ := fun p => (-D p).toNat
  set a : (Σ p, Fin (nA p)) → ℂ := fun x => Quotient.out (x.1 : ℂ ⧸ L.lattice)
  set b₀ : (Σ p, Fin (nB p)) → ℂ := fun x => Quotient.out (x.1 : ℂ ⧸ L.lattice)
  have hcard : Fintype.card (Σ p, Fin (nB p)) = Fintype.card (Σ p, Fin (nA p)) := by
    have h := sum_toNat_smul_sub_sum_toNat_neg_smul D fun _ => (1 : ℤ)
    simp only [smul_eq_mul, mul_one, hdeg, sub_eq_zero] at h
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact_mod_cast h.symm
  set eB := Fintype.equivOfCardEq hcard
  set b : (Σ p, Fin (nA p)) → ℂ := b₀ ∘ eB.symm
  -- The balance condition.
  have hbal : ∑ x, a x - ∑ x, b x ∈ L.lattice := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
      show ∑ x, b x = ∑ x, b₀ x from eB.symm.sum_comp b₀, mk_sum_out nA, mk_sum_out nB]
    exact (sum_toNat_smul_sub_sum_toNat_neg_smul D id).trans hsum
  obtain ⟨f, hf, hord⟩ := exists_isEllipticFunction_meromorphicOrderAt_eq L a b hbal
  refine ⟨f, hf, fun z => ?_⟩
  have hbcount : Nat.card {x // z - b x ∈ L.lattice} =
      Nat.card {x : Σ p, Fin (nB p) // z - Quotient.out (x.1 : ℂ ⧸ L.lattice) ∈ L.lattice} :=
    Nat.card_congr (eB.symm.subtypeEquiv fun _ => Iff.rfl)
  rw [hord z, hbcount, ← card_out_sub_mem_sub_card_out_sub_mem D z]

/-! ### Necessity -/

namespace AbelTheorem

variable (L : PeriodPair)

private theorem thetaL_add_tauL_mul (c y : ℂ) :
    thetaL L c (y + tauL L * L.ω₁) =
      cexp ((-π * I * (1 + 2 * tauL L) - 2 * π * I * y / L.ω₁) + 2 * π * I / L.ω₁ * c) *
        thetaL L c y := by
  have h1 := ω₁_ne_zero L
  rw [thetaL, thetaL, show (y + tauL L * L.ω₁ - c) / L.ω₁ + (1 + tauL L) / 2 =
    ((y - c) / L.ω₁ + (1 + tauL L) / 2) + tauL L by field_simp; ring, jacobiTheta₂_add_left']
  congr 2
  field_simp
  ring

private theorem tauL_mul_ω₁_mem : tauL L * L.ω₁ ∈ L.lattice := by
  rcases tau_mul_ω₁ L with h | h
  · rw [h]; exact L.ω₂_mem_lattice
  · rw [h]; exact neg_mem L.ω₂_mem_lattice

private theorem prod_thetaL_add_ω₁ {ι : Type*} [Fintype ι] (a : ι → ℂ) (y : ℂ) :
    ∏ i, thetaL L (a i) (y + L.ω₁) = ∏ i, thetaL L (a i) y := by
  simp only [thetaL_add_ω₁]

private theorem prod_thetaL_add_tauL_mul {ι : Type*} [Fintype ι] (a : ι → ℂ) (y : ℂ) :
    ∏ i, thetaL L (a i) (y + tauL L * L.ω₁) =
      cexp (Fintype.card ι * (-π * I * (1 + 2 * tauL L) - 2 * π * I * y / L.ω₁) +
        2 * π * I / L.ω₁ * ∑ i, a i) * ∏ i, thetaL L (a i) y := by
  simp only [thetaL_add_tauL_mul, Finset.prod_mul_distrib, ← Complex.exp_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

open Classical in
private theorem meromorphicOrderAt_prod_thetaL {ι : Type*} [Fintype ι] (a : ι → ℂ) (y : ℂ) :
    meromorphicOrderAt (fun z => ∏ i, thetaL L (a i) z) y =
      ((Nat.card {i // y - a i ∈ L.lattice} : ℤ) : WithTop ℤ) := by
  have hm : ∀ c, MeromorphicAt (thetaL L c) y := fun c => (analyticAt_thetaL L c y).meromorphicAt
  have hfun : (fun z => ∏ i, thetaL L (a i) z) = ∏ i, thetaL L (a i) := by
    ext z
    simp [Finset.prod_apply]
  rw [hfun, meromorphicOrderAt_prod fun i _ => hm (a i)]
  simp only [meromorphicOrderAt_thetaL]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

/-- Two functions continuous at `x` that agree on a punctured neighbourhood of `x` agree at `x`. -/
private theorem eq_of_eventuallyEq_nhdsNE {u v : ℂ → ℂ} {x : ℂ} (hu : ContinuousAt u x)
    (hv : ContinuousAt v x) (h : u =ᶠ[𝓝[≠] x] v) : u x = v x :=
  tendsto_nhds_unique ((hu.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hv.tendsto.mono_left nhdsWithin_le_nhds)

private theorem eventually_nhdsNE_add {p : ℂ → Prop} {x c : ℂ}
    (h : ∀ᶠ y in 𝓝[≠] (x + c), p y) : ∀ᶠ z in 𝓝[≠] x, p (z + c) := by
  have hmap := (Homeomorph.addRight c).map_punctured_nhds_eq x
  have hx : (Homeomorph.addRight c) x = x + c := rfl
  rw [hx] at hmap
  rw [← hmap] at h
  exact h

/-- An entire function that is periodic for the lattice is constant (Liouville). -/
private theorem eq_of_differentiable_of_isLatticePeriodic {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : L.IsLatticePeriodic g) (z : ℂ) : g z = g 0 :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice g hg.continuous
    fun z w hw => hp ⟨w, hw⟩ z).isBounded z 0

/-- The necessity half of Abel's theorem, for families of zeros and poles. -/
private theorem card_eq_and_sum_sub_sum_mem {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ)
    (hord : ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {j // z - b j ∈ L.lattice} : ℤ)) :
    Fintype.card ι = Fintype.card κ ∧ ∑ i, a i - ∑ j, b j ∈ L.lattice := by
  have h1 := ω₁_ne_zero L
  have h2πI : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  set P : ℂ → ℂ := fun z => ∏ i, thetaL L (a i) z
  set Q : ℂ → ℂ := fun z => ∏ j, thetaL L (b j) z
  have hPan : ∀ y, AnalyticAt ℂ P y := fun y =>
    Finset.univ.analyticAt_fun_prod fun i _ => analyticAt_thetaL L (a i) y
  have hQan : ∀ y, AnalyticAt ℂ Q y := fun y =>
    Finset.univ.analyticAt_fun_prod fun j _ => analyticAt_thetaL L (b j) y
  -- The quotient `h = f Q / P` has meromorphic order zero at every point.
  set h : ℂ → ℂ := f * Q / P
  have hhz : ∀ z, h z = f z * Q z / P z := fun z => rfl
  have hmer : MeromorphicOn h Set.univ := fun y _ =>
    ((hf.meromorphic y).mul (hQan y).meromorphicAt).div (hPan y).meromorphicAt
  have hordh : ∀ y, meromorphicOrderAt h y = 0 := by
    intro y
    rw [meromorphicOrderAt_div ((hf.meromorphic y).mul (hQan y).meromorphicAt)
        (hPan y).meromorphicAt,
      meromorphicOrderAt_mul (hf.meromorphic y) (hQan y).meromorphicAt, hord y,
      meromorphicOrderAt_prod_thetaL, meromorphicOrderAt_prod_thetaL]
    norm_cast
    rw [Int.subNatNat_eq_coe]
    ring
  -- The factor of automorphy of `h` for `tauL L ω₁`.
  set k : ℂ := (Fintype.card κ : ℂ) - Fintype.card ι
  set C : ℂ := -(k * (2 * π * I / L.ω₁))
  set S : ℂ → ℂ := fun w => C * w +
    (k * (-π * I * (1 + 2 * tauL L)) + 2 * π * I / L.ω₁ * (∑ j, b j - ∑ i, a i))
  have hfτ : ∀ z, f (z + tauL L * L.ω₁) = f z := fun z =>
    hf.periodic ⟨_, tauL_mul_ω₁_mem L⟩ z
  have hf₁ : ∀ z, f (z + L.ω₁) = f z := fun z => hf.periodic ⟨_, L.ω₁_mem_lattice⟩ z
  have hh₁ : ∀ z, h (z + L.ω₁) = h z := fun z => by
    simp only [hhz, P, Q, hf₁, prod_thetaL_add_ω₁]
  have hh₂ : ∀ z, h (z + tauL L * L.ω₁) = cexp (S z) * h z := fun z => by
    simp only [hhz, P, Q, hfτ, prod_thetaL_add_tauL_mul]
    rw [mul_left_comm, mul_div_mul_comm, ← Complex.exp_sub]
    congr 2
    simp only [S, C, k]
    ring
  -- Its normal form `H` is entire and has no zeros.
  set H := toMeromorphicNFOn h Set.univ
  have hNF : MeromorphicNFOn H Set.univ := meromorphicNFOn_toMeromorphicNFOn h Set.univ
  have hHeq : ∀ y, H =ᶠ[𝓝[≠] y] h := fun y =>
    hmer.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ y)
  have hHan : ∀ y, AnalyticAt ℂ H y ∧ H y ≠ 0 := by
    intro y
    have hy : meromorphicOrderAt H y = 0 := by rw [meromorphicOrderAt_congr (hHeq y), hordh y]
    exact ⟨(hNF (Set.mem_univ y)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hy.ge,
      (hNF (Set.mem_univ y)).meromorphicOrderAt_eq_zero_iff.mp hy⟩
  have hHd : Differentiable ℂ H := fun y => (hHan y).1.differentiableAt
  have hSd : ∀ z, HasDerivAt S C z := fun z => by
    have := ((hasDerivAt_id z).const_mul C).add_const
      (k * (-π * I * (1 + 2 * tauL L)) + 2 * π * I / L.ω₁ * (∑ j, b j - ∑ i, a i))
    simp only [id, mul_one] at this
    exact this
  have hScont : Continuous S := continuous_iff_continuousAt.mpr fun z =>
    (hSd z).continuousAt
  -- `H` inherits the periodicity of `h`.
  have hH₁ : ∀ z, H (z + L.ω₁) = H z := by
    intro x
    refine eq_of_eventuallyEq_nhdsNE
      ((hHd.continuous.comp (continuous_id.add continuous_const)).continuousAt)
      hHd.continuous.continuousAt ?_
    filter_upwards [eventually_nhdsNE_add (p := fun y => H y = h y) (hHeq (x + L.ω₁)), hHeq x]
      with z hz1 hz2
    change H (z + L.ω₁) = H z
    rw [hz1, hz2, hh₁]
  have hH₂ : ∀ z, H (z + tauL L * L.ω₁) = cexp (S z) * H z := by
    intro x
    refine eq_of_eventuallyEq_nhdsNE
      ((hHd.continuous.comp (continuous_id.add continuous_const)).continuousAt)
      ((hScont.cexp.mul hHd.continuous).continuousAt) ?_
    filter_upwards [eventually_nhdsNE_add (p := fun y => H y = h y) (hHeq (x + tauL L * L.ω₁)),
      hHeq x] with z hz1 hz2
    change H (z + tauL L * L.ω₁) = cexp (S z) * H z
    rw [hz1, hz2, hh₂]
  -- The logarithmic derivative `G = H' / H`.
  have hH'd : Differentiable ℂ (deriv H) := fun y => (hHan y).1.deriv.differentiableAt
  set G : ℂ → ℂ := fun z => deriv H z / H z
  have hGd : Differentiable ℂ G := fun y => (hH'd y).div (hHd y) (hHan y).2
  have hderiv₁ : ∀ z, deriv H (z + L.ω₁) = deriv H z := fun z => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun F => deriv F z) (funext hH₁)
  have hG₁ : ∀ z, G (z + L.ω₁) = G z := fun z => by simp only [G, hderiv₁, hH₁]
  have hderiv₂ : ∀ z,
      deriv H (z + tauL L * L.ω₁) = cexp (S z) * C * H z + cexp (S z) * deriv H z :=
    fun z => by
      rw [← deriv_comp_add_const, show (fun w => H (w + tauL L * L.ω₁)) =
        fun w => cexp (S w) * H w from funext hH₂]
      exact (((hSd z).cexp).mul (hHd z).hasDerivAt).deriv
  have hG₂ : ∀ z, G (z + tauL L * L.ω₁) = G z + C := fun z => by
    simp only [G, hderiv₂, hH₂]
    have := (hHan z).2
    field_simp
    ring
  -- `G'` is doubly periodic and entire, hence constant.
  have hG'd : Differentiable ℂ (deriv G) := fun y => ((hGd.analyticAt y).deriv).differentiableAt
  have hG'₁ : Function.Periodic (deriv G) L.ω₁ := fun z => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun F => deriv F z) (funext hG₁)
  have hG'₂ : Function.Periodic (deriv G) (tauL L * L.ω₁) := fun z => by
    rw [← deriv_comp_add_const, show (fun w => G (w + tauL L * L.ω₁)) = fun w => G w + C from
      funext hG₂, deriv_add_const]
  have hG'c := eq_of_differentiable_of_isLatticePeriodic L hG'd
    (isLatticePeriodic_of_periodic L hG'₁ hG'₂)
  -- Hence `G` is affine, then constant, and `k = 0`.
  set c₀ := deriv G 0
  have hGaff : ∀ z, G z = c₀ * z + G 0 := by
    have hK := is_const_of_deriv_eq_zero (hGd.sub (differentiable_id.const_mul c₀))
      (fun x => by
        rw [deriv_sub (hGd x) ((differentiable_id.const_mul c₀) x), hG'c x, deriv_const_mul _
          differentiableAt_id, deriv_id, mul_one, sub_self])
    intro z
    have := hK z 0
    simp only [Pi.sub_apply, id, mul_zero, sub_zero] at this
    linear_combination this
  have hc₀ : c₀ = 0 := by
    have := hG₁ 0
    rw [zero_add, hGaff L.ω₁] at this
    exact (mul_eq_zero.mp (by linear_combination this)).resolve_right h1
  have hC : C = 0 := by
    have := hG₂ 0
    rw [zero_add, hGaff, hGaff 0, hc₀] at this
    linear_combination -this
  have hk : k = 0 := by
    have hω : (2 * π * I / L.ω₁ : ℂ) ≠ 0 := div_ne_zero h2πI h1
    simpa [C, hω] using hC
  have hcard : Fintype.card ι = Fintype.card κ := by
    have : (Fintype.card κ : ℂ) = Fintype.card ι := sub_eq_zero.mp hk
    exact_mod_cast this.symm
  refine ⟨hcard, ?_⟩
  -- So `H' = g₀ H`, `H z = H 0 exp (g₀ z)`, and the periods give the sum condition.
  set g₀ := G 0
  have hGc : ∀ z, G z = g₀ := fun z => by rw [hGaff, hc₀, zero_mul, zero_add]
  have hHexp : ∀ z, H z * cexp (-g₀ * z) = H 0 := by
    have hd : Differentiable ℂ fun z => H z * cexp (-g₀ * z) :=
      hHd.mul (differentiable_id.const_mul (-g₀)).cexp
    have hK := is_const_of_deriv_eq_zero hd (fun x => by
      have hx : deriv H x = g₀ * H x := by
        have := hGc x
        simp only [G] at this
        rw [div_eq_iff (hHan x).2] at this
        rw [this, mul_comm]
      have hE : HasDerivAt (fun z => cexp (-g₀ * z)) (cexp (-g₀ * x) * (-g₀)) x := by
        have := ((hasDerivAt_id x).const_mul (-g₀)).cexp
        simp only [id, mul_one] at this
        exact this
      have hD : deriv (fun z => H z * cexp (-g₀ * z)) x =
          deriv H x * cexp (-g₀ * x) + H x * (cexp (-g₀ * x) * (-g₀)) :=
        ((hHd x).hasDerivAt.mul hE).deriv
      rw [hD, hx]
      ring)
    intro z
    simpa using hK z 0
  have hH0 := (hHan 0).2
  obtain ⟨m, hm⟩ : ∃ m : ℤ, -g₀ * L.ω₁ = m * (2 * π * I) := by
    rw [← Complex.exp_eq_one_iff]
    have := hHexp L.ω₁
    have h1' := hH₁ 0
    rw [zero_add] at h1'
    rw [h1'] at this
    exact (mul_eq_left₀ hH0).mp this
  obtain ⟨n, hn⟩ : ∃ n : ℤ, S 0 + -g₀ * (tauL L * L.ω₁) = n * (2 * π * I) := by
    rw [← Complex.exp_eq_one_iff, Complex.exp_add]
    have := hHexp (tauL L * L.ω₁)
    have h2' := hH₂ 0
    rw [zero_add] at h2'
    rw [h2'] at this
    refine (mul_eq_left₀ hH0).mp ?_
    linear_combination this
  have hS0 : S 0 * L.ω₁ = 2 * π * I * (∑ j, b j - ∑ i, a i) := by
    simp only [S, hk, C]
    field_simp
    ring
  have key : (2 * π * I) * ((∑ i, a i - ∑ j, b j) - (m * (tauL L * L.ω₁) - n * L.ω₁)) = 0 := by
    linear_combination -L.ω₁ * hn + hS0 + tauL L * L.ω₁ * hm
  have hsum := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h2πI)
  rw [hsum]
  exact sub_mem (by simpa using zsmul_mem (tauL_mul_ω₁_mem L) m)
    (by simpa using zsmul_mem L.ω₁_mem_lattice n)

end AbelTheorem

open AbelTheorem

/-- **Abel's theorem on a complex torus, necessity part: degree.** Let `L` be a period pair with
lattice `Λ` and `f` an elliptic function for `L`. If `a : ι → ℂ` and `b : κ → ℂ` are finite
families such that for every `z ∈ ℂ` the meromorphic order of `f` at `z` is the number of `i` with
`z - a i ∈ Λ` minus the number of `j` with `z - b j ∈ Λ`, then the two families have the same
number of elements. -/
theorem IsEllipticFunction.card_eq_card_of_meromorphicOrderAt_eq {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ)
    (hord : ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {j // z - b j ∈ L.lattice} : ℤ)) :
    Fintype.card ι = Fintype.card κ :=
  (card_eq_and_sum_sub_sum_mem L hf a b hord).1

/-- **Abel's theorem on a complex torus, necessity part: sum of zeros and poles.** Let `L` be a
period pair with lattice `Λ` and `f` an elliptic function for `L`. If `a : ι → ℂ` and
`b : κ → ℂ` are finite families such that for every `z ∈ ℂ` the meromorphic order of `f` at `z` is
the number of `i` with `z - a i ∈ Λ` minus the number of `j` with `z - b j ∈ Λ`, then
`∑ i, a i - ∑ j, b j ∈ Λ`. -/
theorem IsEllipticFunction.sum_sub_sum_mem_lattice_of_meromorphicOrderAt_eq {L : PeriodPair}
    {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (b : κ → ℂ)
    (hord : ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {j // z - b j ∈ L.lattice} : ℤ)) :
    ∑ i, a i - ∑ j, b j ∈ L.lattice :=
  (card_eq_and_sum_sub_sum_mem L hf a b hord).2

/-- The necessity half of Abel's theorem, for divisors. -/
private theorem AbelTheorem.divisor_conditions {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (D : ℂ ⧸ L.lattice →₀ ℤ)
    (hD : ∀ z, meromorphicOrderAt f z = D (Submodule.Quotient.mk z)) :
    D.sum (fun _ n => n) = 0 ∧ D.sum (fun p n => n • p) = 0 := by
  classical
  set nA : D.support → ℕ := fun p => (D p).toNat
  set nB : D.support → ℕ := fun p => (-D p).toNat
  set a : (Σ p, Fin (nA p)) → ℂ := fun x => Quotient.out (x.1 : ℂ ⧸ L.lattice)
  set b : (Σ p, Fin (nB p)) → ℂ := fun x => Quotient.out (x.1 : ℂ ⧸ L.lattice)
  have hord : ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {j // z - b j ∈ L.lattice} : ℤ) :=
    fun z => by rw [hD z, ← card_out_sub_mem_sub_card_out_sub_mem D z]
  obtain ⟨hcard, hsum⟩ := card_eq_and_sum_sub_sum_mem L hf a b hord
  constructor
  · have h := sum_toNat_smul_sub_sum_toNat_neg_smul D fun _ => (1 : ℤ)
    simp only [smul_eq_mul, mul_one] at h
    simp only [Fintype.card_sigma, Fintype.card_fin] at hcard
    rw [← h, sub_eq_zero]
    exact_mod_cast hcard
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, mk_sum_out nA,
      mk_sum_out nB] at hsum
    exact (sum_toNat_smul_sub_sum_toNat_neg_smul D id).symm.trans hsum

/-- **The divisor of an elliptic function has degree zero.** Let `L` be a period pair with lattice
`Λ`, `f` an elliptic function for `L`, and `D : ℂ ⧸ Λ →₀ ℤ` with `meromorphicOrderAt f z = D [z]`
for every `z ∈ ℂ`. Then `∑ₚ D p = 0`. -/
theorem IsEllipticFunction.sum_eq_zero_of_meromorphicOrderAt_eq {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) {D : ℂ ⧸ L.lattice →₀ ℤ}
    (hD : ∀ z, meromorphicOrderAt f z = D (Submodule.Quotient.mk z)) :
    D.sum (fun _ n => n) = 0 :=
  (AbelTheorem.divisor_conditions hf D hD).1

/-- **Abel's theorem on a complex torus, necessity part: the points of the divisor sum to
zero.** Let `L` be a period pair with lattice
`Λ`, `f` an elliptic function for `L`, and `D : ℂ ⧸ Λ →₀ ℤ` with `meromorphicOrderAt f z = D [z]`
for every `z ∈ ℂ`. Then the points of `D` sum to `0` in `ℂ ⧸ Λ`: `∑ₚ D p • p = 0`. -/
theorem IsEllipticFunction.sum_smul_eq_zero_of_meromorphicOrderAt_eq {L : PeriodPair}
    {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) {D : ℂ ⧸ L.lattice →₀ ℤ}
    (hD : ∀ z, meromorphicOrderAt f z = D (Submodule.Quotient.mk z)) :
    D.sum (fun p n => n • p) = 0 :=
  (AbelTheorem.divisor_conditions hf D hD).2

/-- **Abel's theorem on a complex torus.** Let `L` be a period pair with lattice `Λ`. A divisor
`D : ℂ ⧸ Λ →₀ ℤ` on the torus `ℂ ⧸ Λ` is the divisor of an elliptic function for `L` (there is an
elliptic `f` with `meromorphicOrderAt f z = D [z]` for every `z ∈ ℂ`) if and only if `D` has
degree `0` (`∑ₚ D p = 0`) and its points sum to `0` in `ℂ ⧸ Λ` (`∑ₚ D p • p = 0`). -/
theorem exists_isEllipticFunction_meromorphicOrderAt_eq_divisor_iff (L : PeriodPair)
    (D : ℂ ⧸ L.lattice →₀ ℤ) :
    (∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧
        ∀ z, meromorphicOrderAt f z = D (Submodule.Quotient.mk z)) ↔
      D.sum (fun _ n => n) = 0 ∧ D.sum (fun p n => n • p) = 0 :=
  ⟨fun ⟨_, hf, hD⟩ => AbelTheorem.divisor_conditions hf D hD,
    fun ⟨h₁, h₂⟩ => exists_isEllipticFunction_meromorphicOrderAt_eq_divisor L D h₁ h₂⟩

end PeriodPair
