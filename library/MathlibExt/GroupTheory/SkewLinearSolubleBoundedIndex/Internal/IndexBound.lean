/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Central.Matrix
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.Hyperelementary
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveBound
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveConfiguration
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.SpanComponents
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.TwistedExponent

/-!
# The index of a division algebra spanned by a finite matrix group

Let `k ≠ 0` and `J` be numbers. There is a number `c` such that `p ^ j ≤ c` in the following
situation (`index_bound`). Let `D` be a finite-dimensional central division algebra over a field `K`
of characteristic zero with `[D : K] = m ^ 2`, and let the image of a homomorphism from a finite
group to the invertible `k × k` matrices over `D` span `M_k(D)` over `K`. Let `p` be a prime with
`p ^ j ∣ m`, and let the orders `p ^ b` of elements of `K` with `b ≤ j` be at most `J`.

Take the subgroup `H` of `exists_p_hyper_centralizer`.

* If `p = 2` or `K` has an element of order `p`, pass to the component of `component_transfer`, over
  an extension `Z` of `K` of degree prime to `p`, and then to `exists_primitive_configuration`.
  Orders of roots of unity that are powers of `p` are the same in `Z` as in `K` (`roots_descent`),
  so `primitive_index_bound` gives the bound.
* Otherwise `exists_twisted_corner` gives `p ^ j ≤ |U ⧸ A|`, and `twisted_quotient_bound` bounds
  this order.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Module

open Polynomial IntermediateField in
-- Orders of roots of unity that are powers of `p` do not grow in extensions of degree prime to `p`,
-- if `p = 2` or `K` has an element of order `p`.
private theorem roots_descent {K Z : Type} [Field K] [CharZero K] [Field Z] [Algebra K Z]
    [Module.Finite K Z] {p s : ℕ} (hp : p.Prime) (hZ : ¬ p ∣ finrank K Z) (ε : Z)
    (hε : orderOf ε = p ^ s) (hK : p = 2 ∨ ∃ ζ : K, orderOf ζ = p) :
    ∃ ζ : K, orderOf ζ = p ^ s := by
  classical
  have h1 : ∃ ζ : K, orderOf ζ = p ^ 1 := by
    rcases hK with rfl | ⟨ζ, hζ⟩
    · refine ⟨-1, ?_⟩
      rw [orderOf_neg_one, ringChar.eq_zero, pow_one]
      simp
    · exact ⟨ζ, by rw [pow_one, hζ]⟩
  by_contra hno
  have hs : 2 ≤ s := by
    by_contra h
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact hno ⟨1, by simp⟩
    · exact hno h1
  let P : ℕ → Prop := fun t => ∃ ζ : K, orderOf ζ = p ^ t
  have hPt : P (Nat.findGreatest P s) := Nat.findGreatest_spec (P := P) (m := 1) (by omega) h1
  have ht1 : 1 ≤ Nat.findGreatest P s := Nat.le_findGreatest (by omega) h1
  have hts : Nat.findGreatest P s < s :=
    lt_of_le_of_ne (Nat.findGreatest_le s) (fun h => hno (h ▸ hPt))
  set t := Nat.findGreatest P s with htdef
  have hnext : ¬ P (t + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self t) (by omega)
  obtain ⟨ζ, hζ⟩ := hPt
  set η := ε ^ p ^ (s - (t + 1)) with hηdef
  have hη : orderOf η = p ^ (t + 1) := by
    rw [hηdef, orderOf_pow' _ (pow_ne_zero _ hp.ne_zero), hε,
      Nat.gcd_eq_right (pow_dvd_pow p (by omega)), Nat.pow_div (by omega) hp.pos]
    congr 1
    omega
  have hc : orderOf (η ^ p) = p ^ t := by
    rw [orderOf_pow' _ hp.ne_zero, hη, Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero t)),
      pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hinj (x : K) : orderOf (algebraMap K Z x) = orderOf x :=
    orderOf_injective (algebraMap K Z).toMonoidHom (algebraMap K Z).injective x
  have hprim : IsPrimitiveRoot (algebraMap K Z ζ) (p ^ t) := by
    rw [← hζ, ← hinj]
    exact IsPrimitiveRoot.orderOf _
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := η ^ p) (by rw [← hc, pow_orderOf_eq_one])
  have hc' : algebraMap K Z (ζ ^ i) = η ^ p := by rw [map_pow, hi]
  have hnot : ∀ b : K, b ^ p ≠ ζ ^ i := by
    intro b hb
    apply hnext
    have : Fact p.Prime := ⟨hp⟩
    have ho : orderOf (b ^ p) = p ^ t := by rw [hb, ← hinj, hc', hc]
    refine ⟨b, orderOf_eq_prime_pow (fun h => ?_) (by rw [pow_succ', pow_mul, ← ho,
      pow_orderOf_eq_one])⟩
    rw [← Nat.sub_add_cancel ht1, pow_succ', pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho] at h
    exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h) (by omega)
  have hirr := irreducible_X_pow_sub_C_of_prime hp hnot
  have hmin : X ^ p - C (ζ ^ i) = minpoly K η := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp.ne_zero)
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hi, sub_self]
  have hint : IsIntegral K η := .of_finite K η
  have hdeg : finrank K K⟮η⟯ = p := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
  apply hZ
  rw [← Module.finrank_mul_finrank K K⟮η⟯ Z, hdeg]
  exact dvd_mul_right _ _

-- Prime powers `p ^ j` that divide the index of `D` are bounded in terms of `k` and `J`, if a
-- finite group spans `M_k(D)` and the orders `p ^ b`, `b ≤ j`, of elements of `K` are at most `J`.
public theorem index_bound (k J : ℕ) [NeZero k] :
    ∃ c : ℕ, ∀ {K D G : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
      [Module.Finite K D] [Algebra.IsCentral K D] [Group G] [Finite G]
      (ρ : G →* (Matrix (Fin k) (Fin k) D)ˣ),
      (∀ W : Submodule K (Matrix (Fin k) (Fin k) D), (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W) →
      ∀ m : ℕ, finrank K D = m ^ 2 → ∀ p j : ℕ, p.Prime → p ^ j ∣ m →
        (∀ b ≤ j, (∃ ζ : K, orderOf ζ = p ^ b) → p ^ b ≤ J) → p ^ j ≤ c := by
  classical
  obtain ⟨a, ha⟩ := primitive_index_bound k J
  choose f hf using fun (r : ℕ) (hr : NeZero r) => @twisted_quotient_bound r hr
  let b (r : ℕ) := if hr : NeZero r then f r hr else 0
  refine ⟨max a ((Finset.range (k + 1)).sup b), ?_⟩
  intro K D G _ _ _ _ _ _ _ _ ρ hs m hm p j hp hj hJ
  obtain ⟨H, ⟨C, hc, hcyc, _, hconj, hpow⟩, hdim⟩ := exists_p_hyper_centralizer ρ hs hp
  let U := C.subgroupOf H
  have : U.Normal := ⟨fun c h g => hconj g g.property c h⟩
  have hUc : IsCyclic U := isCyclic_of_injective (Subgroup.subgroupOfEquivOfLe hc).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hc).injective
  have hUp (g : H) : ∃ t : ℕ, g ^ p ^ t ∈ U := hpow g g.property
  by_cases hK : p = 2 ∨ ∃ ζ : K, orderOf ζ = p
  · obtain ⟨Z, _, _, _, E, _, _, _, _, n, i, _, π, hπ, hn, hZ, hi, hji⟩ :=
      component_transfer (ρ.comp H.subtype) hm hp hj hdim
    have : CharZero Z := charZero_of_injective_algebraMap (algebraMap K Z).injective
    obtain ⟨l, _, Y', _, _, θ, A, _, L, _, _, ι, hl, hθ, hθs, hA, hP, hAL, hgen⟩ :=
      exists_primitive_configuration hp π hπ U inferInstance hUp
    refine le_max_of_le_left (ha hp θ hθ hθs A hA hP ι hAL hgen hi (hl.trans hn) j hji ?_)
    rintro t ht ⟨ε, hε⟩
    exact hJ t ht (roots_descent hp hZ ε hε hK)
  · have hnot : ¬∃ ζ : K, orderOf ζ = p := fun h => hK (Or.inr h)
    obtain ⟨r, hr, L, _, _, _, _, V, _, _, θ, A, _, ι, hrk, hc', hθ, hA, hP, hAL, hnorm,
      hd, hle⟩ :=
        exists_twisted_corner (ρ.comp H.subtype) hm hp hj hdim U inferInstance hUp
    have hbound : Nat.card (V ⧸ A) ≤ b r := by
      rw [show b r = f r hr from dite_eq_left hr]
      exact hf r hr hp hnot hc' θ hθ A hA hP ι hAL hnorm hd
    exact le_max_of_le_right (hle.trans (hbound.trans (Finset.le_sup (f := b)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hrk)))))

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
