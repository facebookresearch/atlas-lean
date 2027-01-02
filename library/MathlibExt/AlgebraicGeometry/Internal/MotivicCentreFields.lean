/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCentrePoints

/-!
# Presentations of two ruled function fields

For `a ≠ 0` and `SimpleTwist s`, use `v u²` on a prime generic forward component where `v` is
nonzero and `x` is not a base scalar. On the inverse centre, assumed integral, use `U`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Centre

open MvPolynomial IntermediateField

variable {k τ K : Type} [Field k] [Field K] [Algebra k K] {a : k} {s : Polynomial k}

private theorem scaled {a x y : K} (hc : cubic a x y = 0) : OnModel a (-a * x) (a * y) := by
  have h := model_eq a x y
  rw [hc, mul_zero] at h
  simpa only [model, zero_mul, add_zero, OnModel] using h

private theorem value {a x y H : K} (h : N a (1 - x) (y + a * (1 - x)) H = 0) :
    weight a (-a * x) (a * y) = a * H := by
  rw [N, sub_eq_zero, ← eq_sub_iff_add_eq] at h
  exact (weight_eq a x y).trans (congrArg (a * ·) h.symm)

private theorem unscale (L : IntermediateField k K) {b x : K} (hb : b ∈ L) (h : b ≠ 0)
    (hx : b * x ∈ L) : x ∈ L := by
  simpa only [mul_div_cancel_left₀ _ h] using L.div_mem hx hb

private theorem left_generate (L : IntermediateField k K) (ha : a ≠ 0)
    {x v t u : K} (hs : SimpleTwist s) (htr : Transcendental k t) (hn : x ≠ 0) (hv : v ≠ 0)
    (hd : D (algebraMap k K a) x v (Polynomial.aeval t s * u ^ 5) = 0)
    (hx : -algebraMap k K a * x ∈ L) (hy : algebraMap k K a * (x ^ 2 * v) ∈ L)
    (ht : t ∈ L) (hu : v * u ^ 2 ∈ L) : x ∈ L ∧ v ∈ L ∧ u ∈ L := by
  let b := algebraMap k K a
  have hb : b ∈ L := L.algebraMap_mem a
  have hb₀ : b ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have hx' := unscale L (L.neg_mem hb) (neg_ne_zero.mpr hb₀) hx
  have hy' := unscale L hb hb₀ hy
  have hv' := unscale L (pow_mem hx' 2) (pow_ne_zero _ hn) hy'
  refine ⟨hx', hv', ?_⟩
  by_cases hu₀ : u = 0
  · rw [hu₀]; exact L.zero_mem
  have hS (p : Polynomial k) : Polynomial.aeval t p ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      exact L.mul_mem (L.algebraMap_mem c) (pow_mem ht n)
  have hs₀ := (map_ne_zero_iff _ (transcendental_iff_injective.mp htr)).mpr hs.1.ne_zero
  apply unscale L (L.mul_mem (hS s) (pow_mem hu 2))
    (mul_ne_zero hs₀ (pow_ne_zero _ (mul_ne_zero hv (pow_ne_zero _ hu₀))))
  have he : Polynomial.aeval t s * (v * u ^ 2) ^ 2 * u = b * (x - 1) - x ^ 2 * v := by
    change D b x v _ = 0 at hd
    unfold D at hd
    linear_combination hd
  rw [he]
  exact L.sub_mem (L.mul_mem hb (L.sub_mem hx' L.one_mem)) hy'

/-- For `a ≠ 0` and `SimpleTwist s`, a prime generic forward component with `v` nonzero and `x` not
a base scalar gives `HasRaw` with exponent two. -/
theorem left_field (ha : a ≠ 0) (hs : SimpleTwist s) {P : Ideal (RingOf k τ)} [hP : P.IsPrime]
    (hgen : GenericComponent (form D a (s.toMvPolynomial (@none τ)))
      (form F a (s.toMvPolynomial (@none τ))) P)
    (hv : X (.inl 1) ∉ P) (hx : ∀ c : k, X (.inl 0) - C c ∉ P) :
    HasRaw (RuledField P) a s 2 := by
  let K := RuledField P
  let j := coordMap P
  let b := algebraMap k K a
  let x := j (X (.inl 0))
  let v := j (X (.inl 1))
  let u := j (X (.inl 2))
  let t := param P
  let h := Polynomial.aeval t s * u ^ 5
  have hx' : X (.inl 0) ∉ P := by simpa using hx 0
  have htest := left_test ha hs (left_specializes ha hs hgen
    (fun e => (hP.mem_or_mem e).elim hx' hv))
  have hind : AlgebraicIndependent k (parameters (-b * x) t (extra P)) := by
    have hi := independent P htest
    rw [leftX, map_mul, map_neg, show coordMap P (C a) = b from j.commutes a] at hi
    exact hi
  have hd : D b x v h = 0 := by
    have e := (coord_zero P _).mpr (hgen.1 (Ideal.subset_span
      (by simp : form D a (s.toMvPolynomial (@none τ)) ∈ _)))
    rw [(left_eqs a s (coordMap P)).1] at e
    exact e
  have hf : F b x v h = 0 := by
    have e := (coord_zero P _).mpr (hgen.1 (Ideal.subset_span
      (by simp : form F a (s.toMvPolynomial (@none τ)) ∈ _)))
    rw [(left_eqs a s (coordMap P)).2] at e
    exact e
  have hc : cubic b x (x ^ 2 * v) = 0 := by rw [cubic_left b x v h, hd, hf]; ring
  refine ⟨Option τ, -b * x, b * (x ^ 2 * v), t, v * u ^ 2, extra P, scaled hc, ?_, hind, ?_⟩
  · have hw := value (square_parameter b x v h hf hd).1
    rw [hw]
    unfold h
    ring
  · intro L h₀ h₁ ht hu hz
    have htr : Transcendental k t := hind.transcendental (some none)
    obtain ⟨hxL, hvL, huL⟩ := left_generate L ha hs htr ((coord_zero P _).not.mpr hx')
      ((coord_zero P _).not.mpr hv) hd h₀ h₁ ht hu
    exact generate P L hxL hvL huL ht hz

/-- For `a ≠ 0` and `SimpleTwist s`, if the inverse centre ideal is prime, its ruled field gives
`HasRaw` with exponent one. -/
theorem right_field (τ : Type) (ha : a ≠ 0) (hs : SimpleTwist s)
    [hp : (Ideal.span {form E a (s.toMvPolynomial (@none τ)),
      form N a (s.toMvPolynomial (@none τ))}).IsPrime] :
    HasRaw (RuledField (Ideal.span {form E a (s.toMvPolynomial (@none τ)),
      form N a (s.toMvPolynomial (@none τ))})) a s 1 := by
  let P := Ideal.span {form E a (s.toMvPolynomial (@none τ)), form N a (s.toMvPolynomial (@none τ))}
  let K := RuledField P
  let j := coordMap P
  let b := algebraMap k K a
  let d := j (X (.inl 0))
  let c := j (X (.inl 1))
  let u := j (X (.inl 2))
  let t := param P
  let H := Polynomial.aeval t s * u ^ 5
  let x := 1 - d
  let y := c - b * d
  have hind : AlgebraicIndependent k (parameters (-b * x) t (extra P)) := by
    have hi := independent P (right_test τ ha hs)
    rw [rightX, map_mul, map_neg, map_sub, map_one, show coordMap P (C a) = b from j.commutes a]
      at hi
    exact hi
  have hE : E b d c H = 0 := by
    have e := (coord_zero P (form E a (s.toMvPolynomial (@none τ)))).mpr
      (Ideal.subset_span (by simp))
    rw [(right_eqs a s (coordMap P)).1] at e
    exact e
  have hN : N b d c H = 0 := by
    have e := (coord_zero P (form N a (s.toMvPolynomial (@none τ)))).mpr
      (Ideal.subset_span (by simp))
    rw [(right_eqs a s (coordMap P)).2] at e
    exact e
  have hc : cubic b x y = 0 := by
    unfold x y
    rw [cubic_right b d c H, hE, hN]; ring
  refine ⟨Option τ, -b * x, b * y, t, u, extra P, scaled hc, ?_, hind, ?_⟩
  · rw [pow_one]
    apply value
    rw [show 1 - x = d from sub_sub_cancel _ _, show y + b * d = c from sub_add_cancel _ _]
    exact hN
  · intro L h₀ h₁ ht hu hz
    have hb : b ∈ L := L.algebraMap_mem a
    have hb₀ : b ≠ 0 := (_root_.map_ne_zero _).mpr ha
    have hx := unscale L (L.neg_mem hb) (neg_ne_zero.mpr hb₀) h₀
    have hy := unscale L hb hb₀ h₁
    have hd : d ∈ L := by simpa only [x, sub_sub_cancel] using L.sub_mem L.one_mem hx
    have hc' : c ∈ L := by simpa only [y, sub_add_cancel] using L.add_mem hy (L.mul_mem hb hd)
    exact generate P L hd hc' hu ht hz

end Centre

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
