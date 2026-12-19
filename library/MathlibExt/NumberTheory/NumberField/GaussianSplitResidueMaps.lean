/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Construct both Gaussian prime ideals from a square root of minus one

## References

* P. Garrett, [*Number theory exercises 02*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-09-23-2011.pdf), exercise 02.4, p. 1.
-/

namespace GaussianInt

private abbrev iG : GaussianInt := Zsqrtd.sqrtd

private lemma root_kernel {p : ℕ} [Fact p.Prime] {r : ℤ} (h : (r : ZMod p) ^ 2 = -1) :
    let e : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨(r : ZMod p),by simpa [pow_two] using h⟩
    RingHom.ker e = Ideal.span ({(p : GaussianInt), (r : GaussianInt)-iG} : Set GaussianInt) := by
  intro e; apply le_antisymm
  · rintro ⟨a,b⟩ he
    change (a : ZMod p) + b*r = 0 at he
    have hd : (p : ℤ) ∣ a+b*r := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa using he)
    obtain ⟨k,hk⟩ := hd
    exact Ideal.mem_span_pair.mpr ⟨(k : GaussianInt),(-b : ℤ),by
      ext <;> simp [iG,Zsqrtd.sqrtd]; linarith⟩
  · apply Ideal.span_le.mpr; intro z hz
    rcases hz with rfl | hz
    · change e (p : GaussianInt) = 0; simp
    · obtain rfl := Set.mem_singleton_iff.mp hz
      change e _ = 0; simp [e,iG,Zsqrtd.sqrtd,Zsqrtd.lift_apply_apply]

/-- **The split Gaussian fiber from a residue root.** Given $\rho^2=-1\pmod p$ for an odd
prime $p$, the two maximal ideals $(p,\rho-i)$ and $(p,\rho+i)$ are distinct and comaximal.
Their product is $(p)$ and the quotient by $(p)$ is the product of two copies of $\mathbb F_p$.

Source: P. Garrett, [*Number theory exercises 02*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-09-23-2011.pdf)
(exercise 02.4, p. 1), for the primality of both ideals and the factorization of $(p)$.
Comaximality and the ring isomorphism $\mathbb Z[i]/(p) \cong \mathbb F_p \times \mathbb F_p$
are derived here. -/
public theorem split_ideals_of_root_neg_one {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2)
    (r : ℤ) (hr : (r : ZMod p) ^ 2 = -1) :
    let I := Ideal.span ({(p : GaussianInt), (r : GaussianInt)-Zsqrtd.sqrtd} : Set GaussianInt)
    let J := Ideal.span ({(p : GaussianInt), (r : GaussianInt)+Zsqrtd.sqrtd} : Set GaussianInt)
    I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J ∧ IsCoprime I J ∧ I*J = Ideal.span {(p : GaussianInt)} ∧
      Nonempty ((GaussianInt ⧸ Ideal.span {(p : GaussianInt)}) ≃+* ZMod p × ZMod p) := by
  intro I J
  let f : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨(r : ZMod p),by simpa [pow_two] using hr⟩
  let g : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨((-r : ℤ) : ZMod p),by simpa [pow_two] using hr⟩
  have hf : RingHom.ker f = I := root_kernel hr
  have hg : RingHom.ker g = J := by
    rw [root_kernel (r := -r) (by simpa only [Int.cast_neg,neg_sq] using hr)]
    change Ideal.span {_, ((-r : ℤ) : GaussianInt)-iG} = Ideal.span {_,(r : GaussianInt)+iG}
    rw [Int.cast_neg, show -(r : GaussianInt)-iG = -((r : GaussianInt)+iG) by ring,
      Ideal.span_pair_neg]
  have sf : Function.Surjective f := fun z ↦ ⟨(z.val : GaussianInt), by simp⟩
  have sg : Function.Surjective g := fun z ↦ ⟨(z.val : GaussianInt), by simp⟩
  have hI : I.IsMaximal := hf ▸ RingHom.ker_isMaximal_of_surjective f sf
  have hJ : J.IsMaximal := hg ▸ RingHom.ker_isMaximal_of_surjective g sg
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp₂)
  have h₀ : (r : ZMod p) ≠ 0 := by intro H; rw [H,zero_pow (by decide)] at hr; simp at hr
  have hdiff : I ≠ J := by
    intro e
    have hi : (r : GaussianInt)-iG ∈ I := Ideal.subset_span (by simp)
    rw [e,← hg] at hi
    change g _ = 0 at hi
    have hz : (r : ZMod p) - (-r) = 0 := by
      simpa [g,iG,Zsqrtd.sqrtd,Zsqrtd.lift_apply_apply] using hi
    exact (mul_ne_zero h₂ h₀) (by linear_combination hz)
  have hcop : IsCoprime I J := Ideal.isCoprime_of_isMaximal hdiff
  have prod : I*J = Ideal.span {(p : GaussianInt)} := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop,← hf,← hg]; ext z
    obtain ⟨a,b⟩ := z; rw [Ideal.mem_inf, Ideal.mem_span_singleton]
    change ((a : ZMod p)+b*r=0 ∧ (a : ZMod p)+b*((-r : ℤ) : ZMod p)=0) ↔ _
    constructor
    · rintro ⟨h₁,h₃⟩; rw [Int.cast_neg] at h₃
      have ha := (mul_eq_zero.mp (by linear_combination h₁+h₃ : (2 : ZMod p)*a=0)).resolve_left h₂
      have hb := (mul_eq_zero.mp (by linear_combination h₁-h₃ : ((2 : ZMod p)*r)*b=0)).resolve_left
        (mul_ne_zero h₂ h₀)
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb
      exact ⟨⟨u,v⟩,by ext <;> simp [hu,hv]⟩
    · rintro ⟨⟨u,v⟩,h⟩; have ha := congrArg Zsqrtd.re h; have hb := congrArg Zsqrtd.im h
      simp at ha hb; simp [ha,hb]
  refine ⟨hI,hJ,hdiff,hcop,prod,?_⟩
  let crt := (Ideal.quotEquivOfEq prod.symm).trans (Ideal.quotientMulEquivQuotientProd I J hcop)
  refine ⟨crt.trans ?_⟩
  exact RingEquiv.prodCongr
    ((Ideal.quotEquivOfEq hf.symm).trans (f.quotientKerEquivOfSurjective sf))
    ((Ideal.quotEquivOfEq hg.symm).trans (g.quotientKerEquivOfSurjective sg))

end GaussianInt
