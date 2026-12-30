/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCubic
public import MathlibExt.AlgebraicGeometry.Internal.MotivicComponentTest
public import MathlibExt.AlgebraicGeometry.Internal.MotivicTwist
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The two centres over a one-variable twist

For `a ≠ 0` and a simple twist `s`, construct the inverse centre from the cubic by adjoining a
fifth root, and do the same on the forward chart after inverting `xv`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open MvPolynomial

variable {k τ A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

private abbrev R (k τ : Type) [Field k] := CoordRing k (Option τ)

/-- A simple twist stays nonzero and cannot become the constant `-1` under substitution. -/
theorem toMvPolynomial_ne (τ : Type) {s : Polynomial k} (hs : SimpleTwist s) :
    s.toMvPolynomial (@none τ) ≠ 0 ∧ s.toMvPolynomial (@none τ) + 1 ≠ 0 := by
  have hi := Polynomial.toMvPolynomial_injective (R := k) (@none τ)
  refine ⟨(map_ne_zero_iff _ hi).mpr hs.1.ne_zero, ?_⟩
  intro h
  have he : s + 1 = 0 := hi (by rw [map_add, map_one, map_zero, h])
  have hc := congrArg (fun f : Polynomial k => f.coeff 0) he
  simp [hs.2.1] at hc

private def point (x v u t : A) (z : τ → A) : R k τ →ₐ[k] A :=
  aeval (Sum.elim ![x, v, u] (fun b => b.elim t z))

private theorem point_ext {x v u t : A} {z : τ → A} {f : A →ₐ[k] B} {j : R k τ →ₐ[k] B}
    (hx : f x = j (X (.inl 0))) (hv : f v = j (X (.inl 1))) (hu : f u = j (X (.inl 2)))
    (ht : f t = j (X (.inr none))) (hz : ∀ b, f (z b) = j (X (.inr (some b)))) :
    f.comp (point x v u t z) = j := by
  ext w : 1
  rw [AlgHom.comp_apply, point, aeval_X]
  rcases w with w | (_ | b)
  · fin_cases w
    exacts [hx, hv, hu]
  · exact ht
  · exact hz b

private theorem map_spread (s : Polynomial k) (j : R k τ →ₐ[k] A) :
    j (rename Sum.inr (s.toMvPolynomial (@none τ))) = Polynomial.aeval (j (X (.inr none))) s := by
  unfold Polynomial.toMvPolynomial
  rw [← Polynomial.aeval_algHom_apply (rename Sum.inr), rename_X,
    ← Polynomial.aeval_algHom_apply]

/-- Evaluate the two polynomials of the inverse centre. -/
theorem right_eqs (a : k) (s : Polynomial k) (j : CoordRing k (Option τ) →ₐ[k] A) :
    let b := algebraMap k A a
    let d := j (X (.inl 0))
    let c := j (X (.inl 1))
    let H := Polynomial.aeval (j (X (.inr none))) s * j (X (.inl 2)) ^ 5
    j (form E a (s.toMvPolynomial (@none τ))) = E b d c H ∧
      j (form N a (s.toMvPolynomial (@none τ))) = N b d c H := by
  have ha : j (C a) = algebraMap k A a := j.commutes a
  simp only [form, E, N, map_mul, map_sub, map_add, map_pow, map_one, ha, map_spread, and_self]

/-- Evaluate the two polynomials of the forward centre. -/
theorem left_eqs (a : k) (s : Polynomial k) (j : CoordRing k (Option τ) →ₐ[k] A) :
    let b := algebraMap k A a
    let x := j (X (.inl 0))
    let v := j (X (.inl 1))
    let h := Polynomial.aeval (j (X (.inr none))) s * j (X (.inl 2)) ^ 5
    j (form D a (s.toMvPolynomial (@none τ))) = D b x v h ∧
      j (form F a (s.toMvPolynomial (@none τ))) = F b x v h := by
  have ha : j (C a) = algebraMap k A a := j.commutes a
  simp only [form, D, F, map_mul, map_sub, map_add, map_pow, map_one, ha, map_spread, and_self]

private def rightValue (a d c : A) := c * (1 + a * d) - a * d ^ 2

private theorem right_iff (a d c H : A) :
    E a d c H = 0 ∧ N a d c H = 0 ↔
    cubic a (1-d) (c-a*d) = 0 ∧ H = rightValue a d c := by
  have he := cubic_right a d c H
  have hn : N a d c H = 0 ↔ H = rightValue a d c := by
    rw [N, rightValue, sub_eq_zero, eq_sub_iff_add_eq]
  rw [he, ← hn]
  constructor
  · rintro ⟨hE, hN⟩
    exact ⟨by rw [hN, hE, mul_zero, sub_zero], hN⟩
  · rintro ⟨hE, hN⟩
    rw [hN, mul_zero, zero_sub, neg_eq_zero] at hE
    exact ⟨hE, hN⟩

/-- For `a ≠ 0` and `SimpleTwist s`, the inverse centre ideal is prime. -/
theorem right_prime (τ : Type) {a : k} (ha : a ≠ 0) {s : Polynomial k} (hs : SimpleTwist s) :
    (Ideal.span {form E a (s.toMvPolynomial (@none τ)),
      form N a (s.toMvPolynomial (@none τ))}).IsPrime := by
  obtain ⟨A, _, _, _, x, y, hxy, lift⟩ := exists_cubic ha
  let b := algebraMap k A a
  let d := 1 - x
  let c := y + b * d
  let H := rightValue b d c
  have hH : H ≠ 0 := by
    obtain ⟨f, hx, hy⟩ := lift k 1 1 (by simp [cubic])
    intro he
    have hh := congrArg f he
    simp [H, rightValue, c, d, hx, hy] at hh
  obtain ⟨B, _, _, _, i, t, u, z, _, he, hl⟩ := exists_twist τ hs hH
  let p : R k τ →ₐ[k] B := point (i d) (i c) u t z
  have hb : i b = algebraMap k B a := i.commutes a
  have hpc : cubic (algebraMap k B a) (1 - i d) (i c - algebraMap k B a * i d) = 0 := by
    rw [← hb, ← map_mul, ← map_sub, ← map_one i, ← map_sub]
    rw [show 1 - d = x by unfold d; ring, show c - b * d = y by unfold c; ring]
    have h := congrArg i hxy
    simpa only [cubic, b, map_sub, map_add, map_mul, map_pow, map_one, map_zero] using h
  have hp : p (form E a (s.toMvPolynomial (@none τ))) = 0 ∧
      p (form N a (s.toMvPolynomial (@none τ))) = 0 := by
    rw [(right_eqs a s p).1, (right_eqs a s p).2]
    simp only [p, point, aeval_X]
    change E _ (i d) (i c) (Polynomial.aeval t s * u ^ 5) = 0 ∧
      N _ (i d) (i c) (Polynomial.aeval t s * u ^ 5) = 0
    rw [right_iff]
    refine ⟨hpc, he.trans ?_⟩
    simp only [H, rightValue, map_sub, map_mul, map_add, map_pow, map_one, hb]
  suffices Ideal.span {form E a (s.toMvPolynomial (@none τ)),
      form N a (s.toMvPolynomial (@none τ))} = RingHom.ker p by
    rw [this]; exact RingHom.ker_isPrime p
  apply kernel_from_lift p hp.1 hp.2
  intro S _ _ j hjE hjN
  let b' := algebraMap k S a
  let d' := j (X (.inl 0))
  let c' := j (X (.inl 1))
  let u' := j (X (.inl 2))
  let t' := j (X (.inr none))
  let z' := fun l => j (X (.inr (some l)))
  rw [(right_eqs a s j).1] at hjE
  rw [(right_eqs a s j).2] at hjN
  obtain ⟨h₁, h₂⟩ := (right_iff b' d' c' (Polynomial.aeval t' s * u' ^ 5)).mp ⟨hjE, hjN⟩
  obtain ⟨g, hx, hy⟩ := lift S _ _ h₁
  have hg : g b = b' := g.commutes a
  have hd : g d = d' := by rw [show d = _ from rfl, map_sub, map_one, hx, sub_sub_cancel]
  have hc : g c = c' := by rw [show c = _ from rfl, map_add, map_mul, hy, hg, hd, sub_add_cancel]
  have hh : Polynomial.aeval t' s * u' ^ 5 = g H := by
    rw [h₂]; simp only [H, rightValue, map_sub, map_mul, map_add, map_pow, map_one, hd, hc, hg]
  obtain ⟨l, hi, ht, hu, hz⟩ := hl S g t' u' z' hh
  exact ⟨l, point_ext ((hi _).trans hd) ((hi _).trans hc) hu ht hz⟩

private theorem exists_left_base {a : k} (ha : a ≠ 0) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra k L) (_ : IsDomain L) (x v h : L),
      IsUnit x ∧ IsUnit v ∧ algebraMap k L a ≠ v ∧ (∀ r : k, x ≠ algebraMap k L r) ∧
      h ≠ 0 ∧ D (algebraMap k L a) x v h = 0 ∧ F (algebraMap k L a) x v h = 0 ∧
      ∀ (S : Type) [_r : CommRing S] [_a : Algebra k S] (X V H : S),
        D (algebraMap k S a) X V H = 0 → F (algebraMap k S a) X V H = 0 → IsUnit (X * V) →
        ∃ g : L →ₐ[k] S, g x = X ∧ g v = V ∧ g h = H := by
  obtain ⟨A, _, _, _, X, Y, hxy, lift⟩ := exists_cubic ha
  let b := algebraMap k A a
  obtain ⟨f, hfX, hfY⟩ := lift k 1 1 (by simp [cubic])
  obtain ⟨g, hgX, hgY⟩ := lift k 0 (-a) (by simp [cubic]; ring)
  have hXY : X * Y ≠ 0 := by
    intro h
    have h' := congrArg f h
    simp [hfX, hfY] at h'
  let L := Localization.Away (X * Y)
  have hL : IsDomain L := IsLocalization.Away.isDomain L hXY
  let i := IsScalarTower.toAlgHom k A L
  have hi : Function.Injective i := by
    apply IsLocalization.injective L (M := Submonoid.powers (X * Y))
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hXY)
  let x := i X
  let y := i Y
  let b' := algebraMap k L a
  have hb : i b = b' := i.commutes a
  have hx : IsUnit x := IsLocalization.Away.isUnit_of_dvd (X * Y) (dvd_mul_right _ _)
  have hy : IsUnit y := IsLocalization.Away.isUnit_of_dvd (X * Y) (dvd_mul_left _ _)
  obtain ⟨v, hv⟩ := (show x ^ 2 ∣ y from (hx.pow 2).dvd)
  have hv' : IsUnit v := (IsUnit.mul_iff.mp (hv ▸ hy : IsUnit (x ^ 2 * v))).2
  obtain ⟨h, hh⟩ := (show v ^ 2 ∣ b' * (x - 1) - y from (hv'.pow 2).dvd)
  have hd : D b' x v h = 0 := by
    rw [D, ← hh, mul_comm v, ← hv]; ring
  have hf : F b' x v h = 0 := by
    have he : cubic b' x y = 0 := by
      have e := congrArg i hxy
      simpa only [cubic, x, y, map_add, map_sub, map_mul, map_one, map_zero, map_pow,
        show i (algebraMap k A a) = b' from hb] using e
    rw [hv, cubic_left b' x v h, hd, mul_zero, zero_sub] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hx.pow 2).ne_zero)
  refine ⟨L, inferInstance, inferInstance, hL, x, v, h, hx, hv', ?_, ?_, ?_, hd, hf, ?_⟩
  · intro h'
    change b' = v at h'
    have he : Y = X ^ 2 * b := hi (by rw [map_mul, map_pow, hb, h']; exact hv)
    have e := congrArg g he
    simp [hgX, hgY, ha] at e
  · intro r h'
    have he : X = algebraMap k A r := hi (h'.trans (i.commutes r).symm)
    have e := congrArg f he
    have e' := congrArg g he
    rw [hfX, f.commutes] at e
    rw [hgX, g.commutes] at e'
    exact one_ne_zero (e.trans e'.symm)
  · intro h'
    have he : b * (X - 1) - Y = 0 := by
      apply hi
      rw [map_sub, map_mul, map_sub, map_one, hb, map_zero]
      exact hh.trans (by rw [h', mul_zero])
    have e := congrArg f he
    simp [hfX, hfY] at e
  · intro S _ _ x' v' h' hd' hf' hu
    let b'' := algebraMap k S a
    have hc : cubic b'' x' (x' ^ 2 * v') = 0 := by
      rw [cubic_left _ _ _ h', show D b'' x' v' h' = 0 from hd',
        show F b'' x' v' h' = 0 from hf', mul_zero, sub_self, mul_zero]
    obtain ⟨j, hjx, hjy⟩ := lift S x' _ hc
    obtain ⟨hx', hv''⟩ := IsUnit.mul_iff.mp hu
    have hj : IsUnit (j (X * Y)) := by
      rw [map_mul, hjx, hjy]
      exact hx'.mul ((hx'.pow 2).mul hv'')
    let l : L →ₐ[k] S := IsLocalization.Away.liftAlgHom (X * Y) hj
    have hl (r : A) : l (i r) = j r := IsLocalization.Away.lift_eq (X * Y) (g := j.toRingHom) hj r
    have hlx : l x = x' := (hl _).trans hjx
    have hly : l y = x' ^ 2 * v' := (hl _).trans hjy
    have hlv : l v = v' := by
      apply (hx'.pow 2).mul_right_inj.mp
      rw [← hly, hv, map_mul, map_pow, hlx]
    refine ⟨l, hlx, hlv, (hv''.pow 2).mul_right_inj.mp ?_⟩
    have he := congrArg l hh
    rw [map_sub, map_mul, map_sub, map_one, hlx, hly, map_mul, map_pow, hlv,
      show l b' = b'' from l.commutes a] at he
    rw [← he]
    change D b'' x' v' h' = 0 at hd'
    rw [D, sub_eq_zero] at hd'
    rw [← hd']
    ring

private theorem kernel_conditions [IsDomain B] {x v : A} {a : k} {i : A →ₐ[k] B}
    {p : R k τ →ₐ[k] B} (hi : Function.Injective i) (hv : IsUnit v)
    (hav : algebraMap k A a ≠ v) (hxc : ∀ c : k, x ≠ algebraMap k A c)
    (hpx : p (X (.inl 0)) = i x) (hpv : p (X (.inl 1)) = i v) :
    X (.inl 1) ∉ RingHom.ker p ∧ C a - X (.inl 1) ∉ RingHom.ker p ∧
    (∀ c : k, X (.inl 0) - C c ∉ RingHom.ker p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RingHom.mem_ker, hpv]
    exact (hv.map i).ne_zero
  · rw [RingHom.mem_ker, map_sub, hpv, show p (C a) = i (algebraMap k A a) from
      (p.commutes a).trans (i.commutes a).symm]
    exact sub_ne_zero.mpr (hi.ne hav)
  · intro c
    rw [RingHom.mem_ker, map_sub, hpx, show p (C c) = i (algebraMap k A c) from
      (p.commutes c).trans (i.commutes c).symm]
    exact sub_ne_zero.mpr (hi.ne (hxc c))

/-- Every solution on the open set where `xv` is invertible annihilates the component ideal. -/
def LeftSpecializes (a : k) (s : Polynomial k) (P : Ideal (CoordRing k (Option τ))) : Prop :=
  ∀ (L : Type) [_f : Field L] [_a : Algebra k L] (j : CoordRing k (Option τ) →ₐ[k] L),
    j (form D a (s.toMvPolynomial (@none τ))) = 0 → j (form F a (s.toMvPolynomial (@none τ))) = 0 →
      j (X (.inl 0) * X (.inl 1)) ≠ 0 → P ≤ RingHom.ker j

private theorem full_component (τ : Type) {a : k} (ha : a ≠ 0) {s : Polynomial k}
    (hs : SimpleTwist s) :
    (∃ (P : Ideal (CoordRing k (Option τ))) (_ : P.IsPrime),
      GenericComponent (form D a (s.toMvPolynomial (@none τ)))
        (form F a (s.toMvPolynomial (@none τ))) P ∧
      X (.inl 1) ∉ P ∧ C a - X (.inl 1) ∉ P ∧ (∀ c : k, X (.inl 0) - C c ∉ P)) ∧
    ∀ (P : Ideal (CoordRing k (Option τ))) [_p : P.IsPrime],
      GenericComponent (form D a (s.toMvPolynomial (@none τ)))
        (form F a (s.toMvPolynomial (@none τ))) P →
      X (.inl 0) * X (.inl 1) ∉ P → LeftSpecializes a s P := by
  obtain ⟨A, _, _, _, x, v, h, hx, hv, hav, hxc, hh, hd, hf, lift⟩ := exists_left_base ha
  obtain ⟨B, _, _, _, i, t, u, z, hi, he, hl⟩ := exists_twist τ hs hh
  let p : R k τ →ₐ[k] B := point (i x) (i v) u t z
  have hpx : p (X (.inl 0)) = i x := aeval_X _ _
  have hpv : p (X (.inl 1)) = i v := aeval_X _ _
  have hpu : p (X (.inl 2)) = u := aeval_X _ _
  have hpt : p (X (.inr none)) = t := aeval_X _ _
  have hpD : p (form D a (s.toMvPolynomial (@none τ))) = 0 := by
    rw [(left_eqs a s p).1, hpx, hpv, hpt, hpu, he]
    simpa only [D, map_add, map_mul, map_pow, map_sub, map_one, map_zero, AlgHom.commutes]
      using congrArg i hd
  have hpF : p (form F a (s.toMvPolynomial (@none τ))) = 0 := by
    rw [(left_eqs a s p).2, hpx, hpv, hpt, hpu, he]
    simpa only [F, map_add, map_mul, map_pow, map_sub, map_one, map_zero, AlgHom.commutes]
      using congrArg i hf
  have hne : p (X (.inl 0) * X (.inl 1)) ≠ 0 := by
    rw [map_mul, hpx, hpv]
    exact ((hx.map i).mul (hv.map i)).ne_zero
  have hfac : ∀ (S : Type) [_r : CommRing S] [_a : Algebra k S] (j : R k τ →ₐ[k] S),
      j (form D a (s.toMvPolynomial (@none τ))) = 0 →
        j (form F a (s.toMvPolynomial (@none τ))) = 0 →
      IsUnit (j (X (.inl 0) * X (.inl 1))) → ∃ f : B →ₐ[k] S, f.comp p = j := by
    intro S _ _ j hjD hjF hj
    rw [(left_eqs a s j).1] at hjD
    rw [(left_eqs a s j).2] at hjF
    rw [map_mul] at hj
    obtain ⟨g, hgx, hgv, hgh⟩ := lift S _ _ _ hjD hjF hj
    obtain ⟨l, hil, ht, hu, hz⟩ := hl S g _ _ (fun b => j (X (.inr (some b)))) hgh.symm
    exact ⟨l, point_ext ((hil _).trans hgx) ((hil _).trans hgv) hu ht hz⟩
  refine ⟨⟨RingHom.ker p, RingHom.ker_isPrime p, generic_from_lift p hpD hpF hne hfac,
    kernel_conditions hi hv hav hxc hpx hpv⟩, ?_⟩
  intro P _ hp ht L _ _ j hd hf hxv
  obtain ⟨f, hf⟩ := hfac L j hd hf (isUnit_iff_ne_zero.mpr hxv)
  rw [kernel_of_component p hpD hpF hfac hp ht, ← hf]
  intro x hx
  change f (p x) = 0
  rw [show p x = 0 from hx, map_zero]

/-- For `a ≠ 0` and a simple twist, there exists a prime generic forward component with `v` and
`a-v` nonzero and `x` not a base scalar. -/
theorem left_component (τ : Type) {a : k} (ha : a ≠ 0) {s : Polynomial k} (hs : SimpleTwist s) :
    ∃ (P : Ideal (CoordRing k (Option τ))) (_ : P.IsPrime),
      GenericComponent (form D a (s.toMvPolynomial (@none τ)))
        (form F a (s.toMvPolynomial (@none τ))) P ∧
      X (.inl 1) ∉ P ∧ C a - X (.inl 1) ∉ P ∧ (∀ c : k, X (.inl 0) - C c ∉ P) :=
  (full_component τ ha hs).1

/-- For `a ≠ 0` and `SimpleTwist s`, every prime generic forward component meeting `xv ≠ 0`
satisfies `LeftSpecializes a s P`. -/
theorem left_specializes {a : k} (ha : a ≠ 0) {s : Polynomial k} (hs : SimpleTwist s)
    {P : Ideal (CoordRing k (Option τ))} [P.IsPrime]
    (hp : GenericComponent (form D a (s.toMvPolynomial (@none τ)))
      (form F a (s.toMvPolynomial (@none τ))) P)
    (ht : X (.inl 0) * X (.inl 1) ∉ P) : LeftSpecializes a s P :=
  (full_component τ ha hs).2 P hp ht

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
