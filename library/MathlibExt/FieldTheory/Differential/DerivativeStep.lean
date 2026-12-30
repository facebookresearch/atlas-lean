/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Differential.ElementaryExtension
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Degrees in a tower of derivatives

In prime characteristic $p$, the new generator has constant $p$th power. Injectivity of
Frobenius makes the corresponding binomial irreducible at every strict step.
-/

public section

open IntermediateField Polynomial

namespace Differential

/-- Let $K$ be a field of prime characteristic $p$ with derivation $\delta$, and let
$E = \{b \in K : \delta(b) = 0\}$. For $a \in K$ and $i \ge 0$, write $F_i(a)$ for the
subfield generated over $E$ by the iterates $\delta^j(a)$ with $0 \le j < i$, counting
$\delta^0(a) = a$. Thus $F_0(a) = E$. If $F_i(a) \subsetneq F_{i+1}(a)$, then
$[F_{i+1}(a) : F_i(a)] = p$.

Source: [J. P. Bell and D. Rogalski, *Free subalgebras of quotient rings of Ore extensions*
(arXiv:1101.5829v2, §4, proof of Thm. 4.1(2), p. 10) (not read; unverified)][bellRogalski2012free].
-/
theorem finrank_adjoin_deriv_iterate_succ {K : Type*} [Field K] [Differential K]
    {p : ℕ} [CharP K p] (hp : p.Prime) (a : K) (i : ℕ) :
    let F (n : ℕ) := adjoin (constants K) ((fun j : ℕ ↦ deriv^[j] a) '' Set.Iio n)
    ∀ h : F i < F (i + 1), Module.finrank (F i) (extendScalars h.le) = p := by
  intro F h
  let x := deriv^[i] a
  have hstep : extendScalars h.le = (F i)⟮x⟯ := by
    apply restrictScalars_injective (constants K)
    rw [extendScalars_restrictScalars]
    have hi : Set.Iio (i + 1) = insert i (Set.Iio i) := by
      rw [Set.insert_Iio]; exact Set.Iio_succ_eq_Iic i
    dsimp only [F, x]
    rw [hi, Set.image_insert_eq, adjoin_adjoin_left, Set.union_singleton]
  have hx : x ∉ F i := by
    intro hx
    apply h.not_ge
    rw [← extendScalars_le_extendScalars_iff h.le (le_refl (F i)), hstep, adjoin_simple_le_iff]
    exact hx
  have hconst : x ^ p ∈ constants K := by
    rw [mem_constants, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  let c : F i := ⟨x ^ p, (F i).algebraMap_mem ⟨x ^ p, hconst⟩⟩
  have hirr : Irreducible (X ^ p - C c) := by
    apply irreducible_X_pow_sub_C_of_prime hp
    intro b hb
    have : Fact p.Prime := ⟨hp⟩
    have he : (b : K) = x := frobenius_inj K p (congrArg Subtype.val hb)
    exact hx (he ▸ b.property)
  have hroot : aeval x (X ^ p - C c) = 0 := by simp [c]
  have hm := monic_X_pow_sub_C c hp.ne_zero
  have hint : IsIntegral (F i) x := ⟨_, hm, hroot⟩
  rw [hstep, adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hroot hm,
    natDegree_X_pow_sub_C]

end Differential
