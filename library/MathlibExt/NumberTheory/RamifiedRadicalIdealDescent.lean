/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.Linarith

/-!
# A Galois-invariant principal ideal which does not descend

## References

* K. Buzzard, [*Why is an ideal class group a Tate-Schaferevich group?*](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/why_is_an_ideal_class_group_a_tate_schaferevich_group.pdf),
  §5, proof of Proposition 6, p. 5.
-/

namespace MetaMathlibExt
open FractionalIdeal
open scoped NumberField nonZeroDivisors

/-- **The ramified radical ideal is invariant but not extended from the rationals.**
Let $p$ be a rational prime, $K$ a number field containing a square root $t$ of $p$, and
$R$ the full ring of integers of $K$. The principal fractional ideal $I=tR$ satisfies
$I^2=pR$ and is fixed setwise by every rational automorphism of $K$. Nevertheless $I$ is
not the extension to $R$ of any fractional ideal of $\mathbb Z$, even when $K=\mathbb Q(t)$.

Source: K. Buzzard, [*Why is an ideal class group a Tate-Schaferevich group?*](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/why_is_an_ideal_class_group_a_tate_schaferevich_group.pdf),
§5, proof of Proposition 6, p. 5. The extension to any containing number field is derived here. -/
public theorem ramified_radical_ideal_fixed_not_extended {K : Type*} [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (t : K) (ht : t ^ 2 = p) :
    let I := spanSingleton (𝓞 K)⁰ t
    I^2=spanSingleton (𝓞 K)⁰ (p:K) ∧ (∀ σ : K ≃ₐ[ℚ] K, σ '' (I:Set K)=(I:Set K)) ∧
      ∀ J : FractionalIdeal ℤ⁰ ℚ, extendedHom K (𝓞 K) J ≠ I := by
  let I := spanSingleton (𝓞 K)⁰ t
  have hsq : I^2=spanSingleton (𝓞 K)⁰ (p:K) := by dsimp only [I]; rw [← map_pow,ht]
  have stable (σ : K ≃ₐ[ℚ] K) {x : K} (hx : x ∈ I) : σ x ∈ I := by
    obtain ⟨b,hb⟩ := (mem_spanSingleton _).mp hx
    change (b:K)*t=x at hb; rw [← hb,map_mul]
    have he : σ t=t ∨ σ t= -t := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,ht,map_natCast])
    let c : 𝓞 K := ⟨σ (b:K),b.property.map (A := ℚ) σ⟩
    apply (mem_spanSingleton _).mpr; rcases he with he|he <;> rw [he]
    · exact ⟨c,rfl⟩
    · refine ⟨-c,?_⟩; change -(c:K)*t=(c:K)*(-t); ring
  refine ⟨hsq,?_,?_⟩
  · intro σ; ext x; constructor
    · rintro ⟨a,ha,rfl⟩; exact stable σ ha
    · intro hx; exact ⟨σ.symm x,stable σ.symm hx,σ.apply_symm_apply _⟩
  · intro J he
    have hJ : J^2=spanSingleton ℤ⁰ (p:ℚ) := by
      apply extendedHom_injective ℤ ℚ K (𝓞 K)
      dsimp only; rw [map_pow,he,extendedHom_spanSingleton,map_natCast]; exact hsq
    have hn := congrArg FractionalIdeal.absNorm hJ
    rw [map_pow,absNorm_span_singleton,Algebra.norm_self,MonoidHom.id_apply,abs_of_nonneg
      (Nat.cast_nonneg p)] at hn
    obtain ⟨n,hn'⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare (p:ℚ) from
      ⟨_,by simpa [sq] using hn.symm⟩)
    have hh := hp.eq_one_or_self_of_dvd n ⟨n,hn'⟩
    rcases hh with hh|hh
    · rw [hh,one_mul] at hn' ; exact hp.ne_one hn'
    · rw [hh] at hn'
      exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [mul_one] using hn'.symm))

end MetaMathlibExt
