/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Traces of integral summands on even cycles

Color an even cycle with alternating signs. The sign operator anticommutes with its
permutation and is the identity after reduction in characteristic two. Compressing the
operator to the image and kernel of an integral idempotent still gives the identity
modulo the maximal ideal, hence an invertible intertwiner between opposite actions.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Matrix IsLocalRing

variable {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]

/-- **Vanishing by an integral sign operator.** Let $R$ be a local domain of characteristic
zero and let $T,E,D$ be square matrices of the same finite size over $R$. Suppose $E^2=E$,
$TE=ET$, $DT=-TD$, and $D$ reduces to the identity over the residue field. Then
$\operatorname{tr}(TE)=0$.

Source: Alternative algebraic criterion for the trace vanishing in [E. C. Dade, *Character
Theory Pertaining to Finite Simple Groups* (§12, Prop. 12.11, Thm. 12.13)][dade1971blocknotes]. -/
public theorem trace_mul_idempotent_eq_zero_of_sign [IsDomain R] [CharZero R]
    (T E D : Matrix ι ι R) (he : E * E = E) (hte : Commute T E) (hd : D * T = -(T * D))
    (hred : (residue R).mapMatrix D = 1) : (T * E).trace = 0 := by
  let F := 1 - E
  have hf : F * F = F := by simp [F, mul_sub, sub_mul, he]
  have hef : E * F = 0 := by simp [F, mul_sub, he]
  have hfe : F * E = 0 := by simp [F, sub_mul, he]
  have htf : Commute T F := (Commute.one_right T).sub_right hte
  let U := E * D * E + F * D * F
  have hu : IsUnit U := by
    apply (isUnit_iff_isUnit_det _).mpr
    apply (residue_ne_zero_iff_isUnit _).mp
    have hU : (residue R).mapMatrix U = 1 := by
      simp only [U, map_add, map_mul, hred, mul_one]
      rw [← map_mul, ← map_mul, he, hf, ← map_add, show E + F = 1 by simp [F], map_one]
    rw [RingHom.map_det, hU, det_one]
    exact one_ne_zero
  have hUE : U * E = E * U := by
    simp only [U, add_mul, mul_add, mul_assoc, he, hfe, mul_zero]
    simp only [← mul_assoc, he, hef, zero_mul, add_zero]
  have hflip (A : Matrix ι ι R) (hA : Commute T A) : (A * D * A) * T = -(T * (A * D * A)) := by
    calc
      _ = A * (D * T) * A := by rw [mul_assoc (A * D), hA.symm.eq, ← mul_assoc, mul_assoc A D]
      _ = _ := by rw [hd, mul_neg, neg_mul, ← mul_assoc, hA.symm.eq]; simp only [mul_assoc]
  have hUT : U * T = -(T * U) := by
    rw [show U = _ from rfl, add_mul, hflip E hte, hflip F htf, ← neg_add, ← mul_add]
  obtain ⟨u, hu'⟩ := hu
  have hneg : (u : Matrix ι ι R) * (T * E) * (↑u⁻¹ : Matrix ι ι R) = -(T * E) := by
    rw [hu', ← mul_assoc U T E, hUT, neg_mul, mul_assoc, hUE, ← mul_assoc, ← hu']
    simp
  have htrace := trace_units_conj u (T * E)
  rw [hneg, trace_neg] at htrace
  have htwo : (2 : R) * (T * E).trace = 0 := by
    rw [two_mul]
    calc
      _ = -(T * E).trace + (T * E).trace := congrArg (· + (T * E).trace) htrace.symm
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private theorem parity_of_same_power {α : Type*} (τ : Equiv.Perm α)
    (hp : ∀ (x : α) (n : ℕ), (τ ^ n) x = x → Even n) (x : α) {m n : ℕ}
    (h : (τ ^ m) x = (τ ^ n) x) : m % 2 = n % 2 := by
  have aux (a b : ℕ) (hle : b ≤ a) (hab : (τ ^ a) x = (τ ^ b) x) : a % 2 = b % 2 := by
    have hfix : (τ ^ (a - b)) ((τ ^ b) x) = (τ ^ b) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hab]
    obtain ⟨k, hk⟩ := hp _ _ hfix
    omega
  rcases le_total n m with hl | hl
  · exact aux m n hl h
  · exact (aux n m hl h.symm).symm

private theorem exists_cycle_coloring {α : Type*} [Finite α] (τ : Equiv.Perm α)
    (hp : ∀ (x : α) (n : ℕ), (τ ^ n) x = x → Even n) :
    ∃ b : α → Bool, ∀ x, b (τ x) = !(b x) := by
  classical
  let S := Equiv.Perm.SameCycle.setoid τ
  let r (x : α) := (Quotient.mk S x).out
  have hs (x : α) : τ.SameCycle (r x) x := Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  have hx (x : α) : ∃ n : ℕ, (τ ^ n) (r x) = x := by
    obtain ⟨n, _, he⟩ := (hs x).exists_pow_eq'
    exact ⟨n, he⟩
  choose n hn using hx
  refine ⟨fun x ↦ decide (n x % 2 = 0), fun x ↦ ?_⟩
  have hr : r (τ x) = r x := congrArg Quotient.out (Quotient.sound
    (s := S) (Equiv.Perm.SameCycle.rfl.apply_left : τ.SameCycle (τ x) x))
  have h := hn (τ x)
  rw [hr] at h
  have hp' := parity_of_same_power τ hp (r x) (m := n (τ x)) (n := n x + 1)
    (h.trans (by rw [pow_succ', Equiv.Perm.mul_apply, hn]))
  by_cases hx' : n x % 2 = 0
  · simp [hx', show n (τ x) % 2 ≠ 0 by omega]
  · simp [hx', show n (τ x) % 2 = 0 by omega]

/-- **Vanishing on a summand of an even-cycle permutation.** Let $R$ be a local domain of
characteristic zero with residue field of characteristic two. If every cycle of a permutation
$\tau$ of a finite set has even length and $E$ is an idempotent matrix over $R$ commuting
with the permutation matrix $T$, then $\operatorname{tr}(TE)=0$.

Source: Sign-intertwiner proof of the even-cycle case of [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§12, Theorem 12.13)][dade1971blocknotes]. -/
public theorem trace_even_permutation_summand [IsDomain R] [CharZero R] [CharP (ResidueField R) 2]
    (τ : Equiv.Perm ι) (hp : ∀ (x : ι) (n : ℕ), (τ ^ n) x = x → Even n)
    (E : Matrix ι ι R) (he : E * E = E) (hc : Commute (τ.permMatrix R) E) :
    (τ.permMatrix R * E).trace = 0 := by
  obtain ⟨b, hb⟩ := exists_cycle_coloring τ hp
  let d (x : ι) : R := if b x then 1 else -1
  have hd (x : ι) : d (τ x) = -d x := by simp [d, hb]; cases b x <;> simp
  apply trace_mul_idempotent_eq_zero_of_sign _ _ (diagonal d) he hc
  · ext i j
    change _ = -((τ.permMatrix R * diagonal d) i j)
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : τ i = j
    · subst j
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hd]
    · simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hij]
  · ext i j
    by_cases hij : i = j
    · subst j
      cases h : b i <;> simp [d, h, CharTwo.neg_eq]
    · simp [hij]

end MathlibExt.GroupTheory.GlaubermanZStar
