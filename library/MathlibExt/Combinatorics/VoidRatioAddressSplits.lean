/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-level void ratios for a shared key

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers collisions in a static directory. The
paired void experiment and its two-level inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.VoidRatioAddressSplits

/-- **Void cross ratio for two buckets with a shared optional key.** The key can
choose the left or right address with chances $p,q$, mutually exclusively. Independent
thinning multiplies both by $t$. The nuisance factors $u,v$ are the probabilities of
mutually independent private avoidance events at the two addresses, independent of
the shared key and thinning. They multiply in the joint void probability. The
readout is the product of marginal void probabilities divided by the joint one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes bucket collisions. The optional-key void
experiment is defined here. -/
noncomputable def voidRatio (p q t u v : ℝ) :=
  ((1-t*p)*u)*((1-t*q)*v)/((1-t*(p+q))*u*v)

/-- **Two dilution settings identify the unordered address split with unobserved private traffic.**
Take distinct settings $0<a<b<1$ and two candidate positive address
pairs with sums at most one. At each setting the private avoidance factors can be
different across settings and candidates but must be nonzero. Equality of the measured
cross ratios is equivalent to equality of the two address chances up to one exchange.
This determines the absence probability even when the orientation is not identifiable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan studies static bucket addresses. This two-setting
inverse with unknown private avoidance is proved here. -/
theorem identify (p q P Q a b : ℝ) (u v U V : ℝ → ℝ) (hp : 0 < p) (hq : 0 < q)
    (hP : 0 < P) (hQ : 0 < Q) (s : p + q ≤ 1) (S : P + Q ≤ 1)
    (a0 : 0 < a) (ab : a < b) (b1 : b < 1)
    (nz : ∀ t ∈ [a, b], u t ≠ 0 ∧ v t ≠ 0 ∧ U t ≠ 0 ∧ V t ≠ 0) :
    (∀ t∈[a,b],voidRatio p q t (u t) (v t)=voidRatio P Q t (U t) (V t)) ↔
      (p=P ∧ q=Q) ∨ (p=Q ∧ q=P) := by
  have normal (x y t u v : ℝ) (xy : x+y≤1) (ht : 0<t ∧ t<1) (nu : u≠0) (nv : v≠0) :
      voidRatio x y t u v=1+t^2*(x*y)/(1-t*(x+y)) := by
    have den : 0<1-t*(x+y) := by nlinarith only [ht.2,mul_nonneg ht.1.le (sub_nonneg.mpr xy)]
    dsimp [voidRatio]; field_simp [nu,nv,den.ne']; ring
  have ht t (h : t∈[a,b]) : 0<t ∧ t<1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> constructor <;> linarith
  constructor
  · intro obs; let x := p*q; let y := P*Q; let c := p+q; let d := P+Q
    have line t (h : t∈[a,b]) : x-t*(x*d)=y-t*(y*c) := by
      have e := obs t h; obtain ⟨l,r,L,R⟩ := nz t h; have h' := ht t h
      rw [normal _ _ _ _ _ s h' l r,normal _ _ _ _ _ S h' L R] at e
      have den (c : ℝ) (hc : c≤1) : 1-t*c≠0 := by
        nlinarith only [mul_nonneg h'.1.le (sub_nonneg.mpr hc),h'.2]
      have z := (div_eq_div_iff (den _ s) (den _ S)).mp (add_left_cancel e)
      dsimp only [x,y,c,d]; apply mul_left_cancel₀ (pow_ne_zero 2 h'.1.ne'); linear_combination z
    have l := line a (by simp); have r := line b (by simp)
    have cross : x*d=y*c := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ab.ne); linear_combination r-l
    have prod : x=y := by rw [cross] at l; linarith only [l]
    have sum : d=c := by
      apply mul_left_cancel₀ (mul_ne_zero hp.ne' hq.ne'); rw [← prod] at cross; exact cross
    dsimp only [x,y,c,d] at sum prod
    have factor : (p-P)*(p-Q)=0 := by linear_combination -p*sum-prod
    rcases mul_eq_zero.mp factor with h|h
    · have e := sub_eq_zero.mp h; exact Or.inl ⟨e,by linarith⟩
    · have e := sub_eq_zero.mp h; exact Or.inr ⟨e,by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) t h <;> obtain ⟨l,r,L,R⟩ := nz t h <;>
      rw [normal _ _ _ _ _ s (ht t h) l r,normal _ _ _ _ _ S (ht t h) L R]; ring_nf

end MathlibExt.Combinatorics.VoidRatioAddressSplits
