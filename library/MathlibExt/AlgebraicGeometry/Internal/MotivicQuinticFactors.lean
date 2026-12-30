/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuintic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.UFD

/-!
# Coprimality of the equations of the quintic centres

The combination `v D - F` is independent of the third variable. A common prime factor is
therefore unchanged on setting that variable to zero.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open MvPolynomial

variable {k σ : Type} [Field k]

private theorem degree_zero_of_dvd {r p : CoordRing k σ} {t : Vars σ} (hp : p ≠ 0)
    (h : r ∣ p) (ht : degreeOf t p = 0) : degreeOf t r = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)] at ht
  omega

private theorem specialize_zero {r : CoordRing k σ} (ht : degreeOf (.inl 2) r = 0) :
    ∃ π : CoordRing k σ →ₐ[k] CoordRing k σ,
      π r = r ∧ π (X (.inl 0)) = X (.inl 0) ∧ π (X (.inl 1)) = X (.inl 1) ∧
      π (X (.inl 2)) = 0 := by
  classical
  let t : Vars σ := .inl 2
  let S := {b : Vars σ | b ≠ t}
  let z (b : Vars σ) : CoordRing k σ := if b ∈ S then X b else 0
  let π := aeval (R := k) z
  have hr : π r = r := aeval_ite_mem_eq_self r (s := S) (by
    intro i hi h
    subst i
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) ht)
  have hx : π (X (.inl 0)) = X (.inl 0) := by
    change aeval (R := k) z (X _) = _
    rw [aeval_X]
    simp [z, S, t]
  have hv : π (X (.inl 1)) = X (.inl 1) := by
    change aeval (R := k) z (X _) = _
    rw [aeval_X]
    simp [z, S, t]
  have hu : π (X (.inl 2)) = 0 := by
    change aeval (R := k) z (X _) = _
    rw [aeval_X]
    simp [z, S, t]
  exact ⟨π, hr, hx, hv, hu⟩

private theorem specialize {r : CoordRing k σ} (ht : degreeOf (.inl 2) r = 0)
    (a : k) (s : MvPolynomial σ k) (hd : r ∣ form D a s) (hf : r ∣ form F a s) :
    let x : CoordRing k σ := X (.inl 0)
    let v : CoordRing k σ := X (.inl 1)
    r ∣ v * x ^ 2 - C a * (x - 1) ∧ r ∣ v * x - C a * (x - 1) := by
  obtain ⟨π, hr, hx, hv, hu⟩ := specialize_zero ht
  have hC : π (C a) = C a := π.commutes a
  simpa only [form, D, F, map_add, map_sub, map_pow, map_mul, map_one, hx, hv, hu, hC,
    hr, zero_pow (by decide : 5 ≠ 0), mul_zero, add_zero, zero_add] using
      And.intro (map_dvd π hd) (map_dvd π hf)

/-- The denominator and numerator of `ℓ` have no common prime factor when `a` is nonzero. -/
theorem isRelPrime_D_F (a : k) (s : MvPolynomial σ k) (ha : a ≠ 0) :
    IsRelPrime (form D a s) (form F a s) := by
  classical
  let x : CoordRing k σ := X (.inl 0)
  let v : CoordRing k σ := X (.inl 1)
  let t : Vars σ := .inl 2
  let P := v * (v * x ^ 2 - C a * (x - 1)) - (v * x - C a * (x - 1))
  have hP : P ≠ 0 := by
    intro he
    have hc := congrArg constantCoeff he
    simp [P, v, x, ha] at hc
  have hdeg : degreeOf t P = 0 := by
    have hx : degreeOf t x = 0 := degreeOf_X_of_ne (by simp [t])
    have hv : degreeOf t v = 0 := degreeOf_X_of_ne (by simp [t])
    have h₁ : degreeOf t (C a * (x - 1)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (degreeOf_mul_le ..).trans
      rw [degreeOf_C, zero_add]
      apply (degreeOf_sub_le ..).trans
      simp [hx]
    have h₂ : degreeOf t (v * x ^ 2) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (degreeOf_mul_le ..).trans
      rw [hv, zero_add]
      exact (degreeOf_pow_le ..).trans (by simp [hx])
    have h₃ : degreeOf t (v * x) = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by simp [hv, hx]))
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_sub_le ..).trans
    refine max_le ?_ ((degreeOf_sub_le ..).trans (by simp [h₃, h₁]))
    apply (degreeOf_mul_le ..).trans
    rw [hv, zero_add]
    exact (degreeOf_sub_le ..).trans (by simp [h₁, h₂])
  intro b hbD hbF
  have hbP : b ∣ P := by
    have h : P = v * form D a s - form F a s := by
      dsimp only [P, form, D, F, x, v]
      ring
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_right hbD v) hbF
  by_contra hbu
  obtain ⟨r, hr, hrb⟩ := WfDvdMonoid.exists_irreducible_factor hbu (ne_zero_of_dvd_ne_zero hP hbP)
  have hrt : degreeOf t r = 0 := degree_zero_of_dvd hP (hrb.trans hbP) hdeg
  obtain ⟨hd, hf⟩ := specialize hrt a s (hrb.trans hbD) (hrb.trans hbF)
  have hs : r ∣ C a * (x - 1) ^ 2 := by
    rw [show C a * (x - 1) ^ 2 = (v * x ^ 2 - C a * (x - 1)) -
      x * (v * x - C a * (x - 1)) by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_right hf _)
  have hua : IsUnit (C a : CoordRing k σ) := (isUnit_iff_ne_zero.mpr ha).map C
  have hxm : r ∣ x - 1 := hr.prime.dvd_of_dvd_pow
    ((hr.prime.dvd_or_dvd hs).resolve_left fun h => hr.not_isUnit (isUnit_of_dvd_unit h hua))
  have hvx : r ∣ v * x := by
    simpa only [x, v, sub_add_cancel] using dvd_add hf (dvd_mul_of_dvd_right hxm (C a))
  have hrv : r ∣ v := (hr.prime.dvd_or_dvd hvx).resolve_right fun h =>
    hr.prime.not_dvd_one (by simpa using dvd_sub h hxm)
  have hv : Prime v := prime_X
  have he : v ∣ x - 1 := (hr.dvd_symm hv.irreducible hrv).trans hxm
  have hc := map_dvd constantCoeff he
  simp [x, v] at hc

/-- For `a ≠ 0`, the first chart denominator `form D a s` is nonzero. -/
theorem form_D_ne_zero (a : k) (s : MvPolynomial σ k) (ha : a ≠ 0) : form D a s ≠ 0 := by
  intro hz
  have h := congrArg constantCoeff hz
  simp [form, D, ha] at h

private theorem eval_base (σ : Type) (k : Type) [Field k] :
    ∃ π : CoordRing k σ →+* k, (∀ a : k, π (C a) = a) ∧
      π (X (.inl 0)) = 0 ∧ π (X (.inl 1)) = 1 ∧ π (X (.inl 2)) = 0 := by
  let z : Vars σ → k := Sum.elim ![0, 1, 0] (fun _ => 0)
  refine ⟨eval z, fun a => eval_C a, ?_, ?_, ?_⟩ <;> rw [eval_X] <;> rfl

/-- Nonvanishing of the inverse chart denominator. -/
theorem form_E_ne_zero (a : k) (s : MvPolynomial σ k) : form E a s ≠ 0 := by
  obtain ⟨π, _, hd, hc, hu⟩ := eval_base σ k
  intro hz
  have h := congrArg π hz
  simp [form, E, hd, hc, hu] at h

/-- The two equations of the inverse centre are relatively prime for a nonzero parameter. -/
theorem isRelPrime_E_N (a : k) (s : MvPolynomial σ k) (ha : a ≠ 0) :
    IsRelPrime (form E a s) (form N a s) := by
  let d : CoordRing k σ := X (.inl 0)
  let c : CoordRing k σ := X (.inl 1)
  let t : Vars σ := .inl 2
  let A := C (σ := Vars σ) a
  let G := c * (A * d ^ 2 - c) - (1 - d) * (A * d ^ 2 - c * (1 + A * d))
  have hne : G ≠ 0 := by
    let z : Vars σ → Polynomial k := Sum.elim ![0, Polynomial.X, 0] (fun _ => 0)
    let π := aeval (R := k) z
    have hd : π d = 0 := aeval_X z (.inl 0)
    have hc : π c = Polynomial.X := aeval_X z (.inl 1)
    intro hz
    have h := congrArg π hz
    have he : π G = Polynomial.X - (Polynomial.X : Polynomial k) ^ 2 := by
      simp only [G, map_sub, map_mul, map_pow, map_one, map_add, hd, hc]
      ring
    rw [he, map_zero] at h
    have hh := congrArg (fun p : Polynomial k => p.coeff 1) h
    simp [Polynomial.coeff_X_pow] at hh
  have hdeg : degreeOf t G = 0 := by
    let B : Subring (CoordRing k σ) := {
      carrier := {r | degreeOf t r = 0}
      add_mem' := fun {x y} hx hy => Nat.eq_zero_of_le_zero <|
        (degreeOf_add_le t x y).trans (by rw [show degreeOf t x = 0 from hx,
          show degreeOf t y = 0 from hy]; exact le_rfl)
      mul_mem' := fun {x y} hx hy => Nat.eq_zero_of_le_zero <|
        (degreeOf_mul_le t x y).trans (by rw [show degreeOf t x = 0 from hx,
          show degreeOf t y = 0 from hy])
      zero_mem' := degreeOf_zero _
      one_mem' := degreeOf_one _
      neg_mem' := fun {x} hx => by
        change degreeOf t (-x) = 0
        rw [degreeOf_neg]; exact hx }
    have hd : d ∈ B := degreeOf_X_of_ne (i := t) (j := .inl 0) (by simp [t])
    have hc : c ∈ B := degreeOf_X_of_ne (i := t) (j := .inl 1) (by simp [t])
    have hA : A ∈ B := degreeOf_C _ _
    have hm := B.mul_mem hA (B.pow_mem hd 2)
    exact B.sub_mem (B.mul_mem hc (B.sub_mem hm hc)) (B.mul_mem (B.sub_mem B.one_mem hd)
      (B.sub_mem hm (B.mul_mem hc (B.add_mem B.one_mem (B.mul_mem hA hd)))))
  intro b hbe hbn
  by_contra hbu
  have hbg : b ∣ G := by
    rw [show G = form E a s - (1 - d) * form N a s by
      dsimp only [G, form, E, N, c, d, A]; ring]
    exact dvd_sub hbe (dvd_mul_of_dvd_right hbn _)
  obtain ⟨r, hr, hrb⟩ := WfDvdMonoid.exists_irreducible_factor hbu (ne_zero_of_dvd_ne_zero hne hbg)
  obtain ⟨π, hrπ, hdπ, hcπ, huπ⟩ := specialize_zero
    (degree_zero_of_dvd hne (hrb.trans hbg) hdeg)
  have hC : π (C a) = C a := π.commutes a
  have he : r ∣ c * (A * d ^ 2 - c) := by
    simpa only [form, E, map_add, map_sub, map_pow, map_mul, map_one, hdπ, hcπ, huπ, hC,
      hrπ, zero_pow (by decide : 5 ≠ 0), mul_zero, zero_add] using map_dvd π (hrb.trans hbe)
  have hn : r ∣ A * d ^ 2 - c * (1 + A * d) := by
    simpa only [form, N, map_add, map_sub, map_pow, map_mul, map_one, hdπ, hcπ, huπ, hC,
      hrπ, zero_pow (by decide : 5 ≠ 0), mul_zero, zero_add] using map_dvd π (hrb.trans hbn)
  have hu : IsUnit A := (isUnit_iff_ne_zero.mpr ha).map C
  have hna : ¬ r ∣ A := fun h => hr.not_isUnit (isUnit_of_dvd_unit h hu)
  have hc : r ∣ c := by
    rcases hr.prime.dvd_or_dvd he with h | h
    · exact h
    have h' : r ∣ A * d * c := by
      rw [show A * d * c = (A * d ^ 2 - c) - (A * d ^ 2 - c * (1 + A * d)) by ring]
      exact dvd_sub h hn
    rcases hr.prime.dvd_or_dvd h' with h'' | h''
    · have hd := (hr.prime.dvd_or_dvd h'').resolve_left hna
      have hpow : r ∣ d ^ 2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hd _
      simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_right hpow A) h
    · exact h''
  have hd : r ∣ d := by
    have h : r ∣ A * d ^ 2 := by
      simpa only [sub_add_cancel] using dvd_add hn (dvd_mul_of_dvd_left hc (1 + A * d))
    exact hr.prime.dvd_of_dvd_pow ((hr.prime.dvd_or_dvd h).resolve_left hna)
  have hp : Prime d := prime_X
  have hdc := (hr.dvd_symm hp.irreducible hd).trans hc
  obtain ⟨ρ, _, hdρ, hcρ, _⟩ := eval_base σ k
  have h := map_dvd ρ hdc
  simp [d, c, hdρ, hcρ] at h

private theorem specialize_mem {Q : Ideal (CoordRing k σ)} [Q.IsPrime] (ht : Q.height = 1)
    {b : CoordRing k σ} (hb : b ∈ Q) (h0 : b ≠ 0) (hdeg : degreeOf (.inl 2) b = 0) :
    ∃ π : CoordRing k σ →ₐ[k] CoordRing k σ,
      (∀ t ∈ Q, π t ∈ Q) ∧ π (X (.inl 0)) = X (.inl 0) ∧ π (X (.inl 1)) = X (.inl 1) ∧
      π (X (.inl 2)) = 0 := by
  obtain ⟨r, hr, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : Q.IsPrime)
    (Ideal.ne_bot_of_height_eq_one ht)
  have hQ := Q.eq_span_singleton_of_height_eq_one ht hr hp
  have hdiv : r ∣ b := Ideal.mem_span_singleton.mp (hQ ▸ hb)
  obtain ⟨π, he, hd, hc, hu⟩ := specialize_zero (degree_zero_of_dvd h0 hdiv hdeg)
  refine ⟨π, ?_, hd, hc, hu⟩
  intro t h
  rw [hQ, Ideal.mem_span_singleton] at h ⊢
  simpa only [he] using map_dvd π h

/-- For `a ≠ 0`, no height-one prime containing `form F a s` contains `v-a`. -/
theorem notMem_of_F {a : k} (ha : a ≠ 0) (s : MvPolynomial σ k)
    {Q : Ideal (CoordRing k σ)} [Q.IsPrime] (ht : Q.height = 1) (hF : form F a s ∈ Q) :
    X (.inl 1) - C a ∉ Q := by
  intro hb
  obtain ⟨π, hπ, hx, hv, hu⟩ := specialize_mem ht hb (by
    intro he
    have h := congrArg constantCoeff he
    simp [ha] at h) (by
      apply Nat.eq_zero_of_le_zero
      apply (degreeOf_sub_le ..).trans
      rw [degreeOf_C, degreeOf_X_of_ne (by simp)]
      exact le_rfl)
  have hm := hπ _ hF
  have hC : π (C a) = C a := π.commutes a
  simp only [form, F, map_add, map_mul, map_sub, map_pow, map_one, hx, hv, hu, hC,
    zero_pow (by decide : 5 ≠ 0), mul_zero, zero_add] at hm
  have hca : C a ∈ Q := by
    convert Q.sub_mem hm (Q.mul_mem_right (X (.inl 0)) hb) using 1
    ring
  exact (inferInstance : Q.IsPrime).ne_top (Q.eq_top_of_isUnit_mem hca
    ((isUnit_iff_ne_zero.mpr ha).map C))

/-- For `a ≠ 0`, no height-one prime containing `form D a s` contains `v*x²+a` or `u`. -/
theorem notMem_of_D {a : k} (ha : a ≠ 0) (s : MvPolynomial σ k)
    {Q : Ideal (CoordRing k σ)} [Q.IsPrime] (ht : Q.height = 1) (hD : form D a s ∈ Q) :
    X (.inl 1) * X (.inl 0) ^ 2 + C a ∉ Q ∧ X (.inl 2) ∉ Q := by
  have hca : C a ∉ Q := fun h => (inferInstance : Q.IsPrime).ne_top
    (Q.eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.mpr ha).map C))
  constructor
  · intro hb
    obtain ⟨π, hπ, hx, hv, hu⟩ := specialize_mem ht hb (by
      intro he
      have h := congrArg constantCoeff he
      simp [ha] at h) (by
        apply Nat.eq_zero_of_le_zero
        apply (degreeOf_add_le ..).trans
        rw [degreeOf_C]
        refine max_le ((degreeOf_mul_le ..).trans ?_) le_rfl
        rw [degreeOf_X_of_ne (by simp), zero_add]
        exact (degreeOf_pow_le ..).trans (by rw [degreeOf_X_of_ne (by simp), mul_zero]))
    have hm := hπ _ hD
    have hC : π (C a) = C a := π.commutes a
    simp only [form, D, map_add, map_mul, map_sub, map_pow, map_one, hx, hv, hu, hC,
      zero_pow (by decide : 5 ≠ 0), mul_zero, add_zero] at hm
    have hax : C a * X (.inl 0) ∈ Q := by
      convert Q.sub_mem hb hm using 1
      ring
    have hx' := ((inferInstance : Q.IsPrime).mem_or_mem hax).resolve_left hca
    have hx₂ : X (.inl 0) ^ 2 ∈ Q := by rw [pow_two]; exact Q.mul_mem_left _ hx'
    have hm' := Q.mul_mem_left (X (.inl 1)) hx₂
    exact hca (by simpa using Q.sub_mem hb hm')
  · intro hu
    have hQ := Q.eq_span_singleton_of_height_eq_one ht hu prime_X
    rw [hQ, Ideal.mem_span_singleton] at hD
    have h := map_dvd constantCoeff hD
    simp [form, D, ha] at h

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
