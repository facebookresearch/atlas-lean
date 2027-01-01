/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import MathlibExt.RingTheory.Perfectoid.WittUntilt
public import MathlibExt.AlgebraicGeometry.PerfectoidIntegralModels

/-!
# Untilts of perfect rings as Huber pairs

Let `A` be a perfect ring of characteristic `p`, complete for a non-zero-divisor `ϖ` and closed
under division of elements almost divisible by `ϖ`. A distinguished element `ξ = p + [ϖ] ^ 2 z` of
the Witt vectors of `A` and an integrally closed subring of `A` containing the multiples of `ϖ` give
a complete uniform Tate Huber pair with ring `(𝕎 A ⧸ ξ)[1 / [ϖ]]`. Every compatible system of
`p`-power roots of its power-bounded elements consists of the images of the `p`-power roots of an
element of `A`, and an element of `A` is determined by the images of its `p`-power roots.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal

open WittVector MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open PerfectoidIntegralModels.Internal
open scoped nonZeroDivisors

section Roots

variable {p : ℕ} [hp : Fact p.Prime] {A A' : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
  [CommRing A'] [CharP A' p] [PerfectRing A' p]

/-- The `p ^ n`-th root in a perfect ring: the `n`-th iterate of `(frobeniusEquiv A p).symm`. -/
abbrev rt (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
    (a : A) (n : ℕ) : A := (frobeniusEquiv A p).symm^[n] a

/-- Corollary of `iterate_frobeniusEquiv_symm_pow_p_pow`: `rt p a n ^ p ^ n` is `a`. -/
theorem rt_pow (a : A) (n : ℕ) : rt p a n ^ p ^ n = a :=
  iterate_frobeniusEquiv_symm_pow_p_pow A p a n

/-- Corollary of `Function.iterate_zero_apply`: `rt p a 0` is `a`. -/
@[simp] theorem rt_zero_right (a : A) : rt p a 0 = a := rfl

/-- Corollary of `frobeniusEquiv_symm_pow_p`: `rt p a (n + 1) ^ p` is `rt p a n`. -/
theorem rt_succ_pow (a : A) (n : ℕ) : rt p a (n + 1) ^ p = rt p a n := by
  rw [rt, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p, rt]

/-- Corollary of `iterate_map_mul`: `rt p (a * b) n` is `rt p a n * rt p b n`. -/
theorem rt_mul (a b : A) (n : ℕ) : rt p (a * b) n = rt p a n * rt p b n :=
  iterate_map_mul (frobeniusEquiv A p).symm n a b

/-- Corollary of `iterate_map_add`: `rt p (a + b) n` is `rt p a n + rt p b n`. -/
theorem rt_add (a b : A) (n : ℕ) : rt p (a + b) n = rt p a n + rt p b n :=
  iterate_map_add (frobeniusEquiv A p).symm n a b

/-- Corollary of `iterate_map_sub`: `rt p (a - b) n` is `rt p a n - rt p b n`. -/
theorem rt_sub (a b : A) (n : ℕ) : rt p (a - b) n = rt p a n - rt p b n :=
  iterate_map_sub (frobeniusEquiv A p).symm n a b

/-- Corollary of `RingHom.map_iterate_frobeniusEquiv_symm`: `f (rt p a n)` is `rt p (f a) n`. -/
theorem map_rt (f : A →+* A') (a : A) (n : ℕ) : f (rt p a n) = rt p (f a) n :=
  RingHom.map_iterate_frobeniusEquiv_symm p f n a

/-- If `ξ = p + [ϖ] ^ 2 z`, then `ξ = p + [rt p ϖ n] z'` for some `z'`. -/
theorem exists_eq_add_teichmuller_rt {ϖ : A} {ξ z : WittVector p A}
    (h : ξ = p + teichmuller p ϖ ^ 2 * z) (n : ℕ) :
    ∃ z', ξ = p + teichmuller p (rt p ϖ n) * z' := by
  obtain ⟨k, hk⟩ : ∃ k, p ^ n = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n hp.out.ne_zero)
  refine ⟨teichmuller p (rt p ϖ n) ^ k * teichmuller p ϖ * z, ?_⟩
  have h1 : teichmuller p ϖ = teichmuller p (rt p ϖ n) * teichmuller p (rt p ϖ n) ^ k := by
    rw [← pow_succ', ← hk, ← map_pow, rt_pow]
  rw [h, sq]
  nth_rewrite 1 [h1]
  ring

/-- If `ξ = p + [ϖ] ^ 2 z` and `[ϖ] ∣ b ^ p ^ n` in `Untilt ξ`, then `[rt p ϖ n] ∣ b`. -/
theorem mk_rt_dvd_of_pow {ϖ : A} {ξ z : WittVector p A} (h : ξ = p + teichmuller p ϖ ^ 2 * z)
    (n : ℕ) {b : Untilt ξ} (hb : Untilt.mk ξ (teichmuller p ϖ) ∣ b ^ p ^ n) :
    Untilt.mk ξ (teichmuller p (rt p ϖ n)) ∣ b := by
  obtain ⟨x, rfl⟩ := Untilt.mk_surjective ξ b
  obtain ⟨z₀, hz₀⟩ := exists_eq_add_teichmuller_rt h 0
  obtain ⟨z₁, hz₁⟩ := exists_eq_add_teichmuller_rt h n
  rw [← map_pow] at hb
  have hb' := (mk_teichmuller_dvd_mk_iff hz₀ _).mp hb
  rw [mk_teichmuller_dvd_mk_iff hz₁]
  change rt p ϖ 0 ∣ constantCoeff (x ^ p ^ n) at hb'
  rw [map_pow] at hb'
  obtain ⟨c, hc⟩ := hb'
  refine ⟨rt p c n, (iterateFrobeniusEquiv A p n).injective ?_⟩
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, mul_pow, rt_pow, rt_pow]
  exact hc

/-- If `A` is `ϖ`-adically separated and `ϖ` divides every `rt p a n`, then `a = 0`. -/
theorem eq_zero_of_forall_dvd_rt {ϖ : A} [IsHausdorff (Ideal.span {ϖ}) A] {a : A}
    (h : ∀ n, ϖ ∣ rt p a n) : a = 0 := by
  refine IsHausdorff.haus (I := Ideal.span {ϖ}) (M := A) inferInstance _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h1 := pow_dvd_pow_of_dvd (h n) (p ^ n)
  rw [rt_pow] at h1
  exact (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans h1

/-- If `A` is `ϖ`-precomplete and `e (n + 1) ^ p ≡ e n` mod `ϖ`, some `a` has `rt p a n ≡ e n`. -/
theorem exists_rt_congr {ϖ : A} [IsPrecomplete (Ideal.span {ϖ}) A] (e : ℕ → A)
    (he : ∀ n, ϖ ∣ e (n + 1) ^ p - e n) : ∃ a, ∀ n, ϖ ∣ rt p a n - e n := by
  have hstep : ∀ n, ϖ ^ p ^ n ∣ e (n + 1) ^ p ^ (n + 1) - e n ^ p ^ n := by
    intro n
    have h1 : e (n + 1) ^ p ^ (n + 1) - e n ^ p ^ n = (e (n + 1) ^ p - e n) ^ p ^ n := by
      rw [sub_pow_char_pow, ← pow_mul, pow_succ']
    rw [h1]
    exact pow_dvd_pow_of_dvd (he n) _
  have hstep' : ∀ {m n}, m ≤ n → ϖ ^ p ^ m ∣ e n ^ p ^ n - e m ^ p ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have h1 : e (n + 1) ^ p ^ (n + 1) - e m ^ p ^ m = (e (n + 1) ^ p ^ (n + 1) - e n ^ p ^ n) +
          (e n ^ p ^ n - e m ^ p ^ m) := by ring
      rw [h1]
      exact dvd_add ((pow_dvd_pow _ (Nat.pow_le_pow_right hp.out.pos hmn)).trans (hstep n)) ih
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := Ideal.span {ϖ}) (M := A) inferInstance
    (f := fun n ↦ e n ^ p ^ n) (by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, dvd_sub_comm]
      exact (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans (hstep' hmn))
  refine ⟨a, fun n ↦ ?_⟩
  have ha' : ϖ ^ p ^ n ∣ a - e n ^ p ^ n := by
    have h1 := ha (p ^ n)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_sub_comm] at h1
    have h2 := hstep' (Nat.lt_pow_self hp.out.one_lt : n < p ^ n).le
    have h3 : a - e n ^ p ^ n = (a - e (p ^ n) ^ p ^ p ^ n) +
        (e (p ^ n) ^ p ^ p ^ n - e n ^ p ^ n) := by ring
    rw [h3]
    exact dvd_add h1 h2
  obtain ⟨b, hb⟩ := ha'
  refine ⟨rt p b n, (iterateFrobeniusEquiv A p n).injective ?_⟩
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, sub_pow_char_pow, rt_pow, hb, mul_pow,
    rt_pow]

end Roots

/-- A perfect ring complete for `ϖ`, with a Witt vector `p + [ϖ] ^ 2 z` and a subring `plus`. -/
structure PerfectModel (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p]
    [PerfectRing A p] where
  /-- The uniformizer. -/
  ϖ : A
  /-- The uniformizer is a non-zero-divisor. -/
  regular : ϖ ∈ A⁰
  /-- The ring `A` is complete for the uniformizer. -/
  complete : IsAdicComplete (Ideal.span {ϖ}) A
  /-- If `ϖ` divides `rt p ϖ n * a` for every `n`, then `ϖ` divides `a`. -/
  saturated : ∀ a, (∀ n, ϖ ∣ rt p ϖ n * a) → ϖ ∣ a
  /-- The distinguished Witt vector. -/
  ξ : WittVector p A
  /-- The coefficient of `[ϖ] ^ 2` in the distinguished Witt vector. -/
  z : WittVector p A
  /-- The distinguished Witt vector is `p + [ϖ] ^ 2 z`. -/
  ξ_eq : ξ = p + teichmuller p ϖ ^ 2 * z
  /-- The integrally closed subring. -/
  plus : Subring A
  /-- The subring contains the multiples of the uniformizer. -/
  plus_mem : ∀ a, ϖ * a ∈ plus
  /-- The subring is integrally closed in `A`. -/
  plus_integral : IsIntegrallyClosedIn plus A

namespace PerfectModel

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p]
  (M : PerfectModel p A)

private theorem ξ_eq_rt (n : ℕ) : ∃ z, M.ξ = p + teichmuller p (rt p M.ϖ n) * z :=
  exists_eq_add_teichmuller_rt M.ξ_eq n

/-- Divisibility by a root of the uniformizer in the untilt is tested on the zeroth
coefficient. -/
private theorem mk_rt_dvd_iff (n : ℕ) (x : WittVector p A) :
    Untilt.mk M.ξ (teichmuller p (rt p M.ϖ n)) ∣ Untilt.mk M.ξ x ↔ rt p M.ϖ n ∣ x.coeff 0 := by
  obtain ⟨z, hz⟩ := M.ξ_eq_rt n
  exact mk_teichmuller_dvd_mk_iff hz x

private theorem mk_ϖ_dvd_iff (x : WittVector p A) :
    Untilt.mk M.ξ (teichmuller p M.ϖ) ∣ Untilt.mk M.ξ x ↔ M.ϖ ∣ x.coeff 0 := by
  simpa using M.mk_rt_dvd_iff 0 x

omit [CharP A p] [PerfectRing A p] in
private theorem coeff_zero_eq (x : WittVector p A) : x.coeff 0 = constantCoeff x := rfl

/-- The integral model with ring `𝕎 A ⧸ ξ`. -/
private def integralModel : IntegralModel p (Untilt M.ξ) where
  root n := Untilt.mk M.ξ (teichmuller p (rt p M.ϖ n))
  root_pow n := by rw [← map_pow, ← map_pow, rt_succ_pow]
  regular b hb := by
    obtain ⟨z, hz⟩ := M.ξ_eq_rt 0
    exact eq_zero_of_mk_teichmuller_mul_eq_zero M.regular hz b hb
  complete := by
    have := M.complete
    obtain ⟨z, hz⟩ := M.ξ_eq_rt 0
    exact isAdicComplete_quotient M.regular hz
  dvd_of_pow n _ hb := mk_rt_dvd_of_pow M.ξ_eq n hb
  plus := (M.plus.comap constantCoeff).map (Untilt.mk M.ξ)
  plus_mem b := by
    obtain ⟨x, rfl⟩ := Untilt.mk_surjective M.ξ b
    refine ⟨teichmuller p M.ϖ * x, ?_, by rw [map_mul]; rfl⟩
    change constantCoeff (teichmuller p M.ϖ * x) ∈ M.plus
    rw [map_mul, constantCoeff_apply, teichmuller_coeff_zero]
    exact M.plus_mem _

/-- The untilt of a perfect model, as a Huber pair. -/
@[no_expose] def untilt : MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair :=
  M.integralModel.huberPair

/-- The inclusion of the integral model in the untilt. -/
@[no_expose] def inc : Untilt M.ξ →+* M.untilt.ring := M.integralModel.incl

private theorem inc_injective : Function.Injective M.inc := M.integralModel.incl_injective

/-- The image of a root of the uniformizer in the integral model. -/
abbrev root (n : ℕ) : Untilt M.ξ := Untilt.mk M.ξ (teichmuller p (rt p M.ϖ n))

/-- The roots of the uniformizer are units in the untilt. -/
theorem isUnit_inc_root (n : ℕ) : IsUnit (M.inc (M.root n)) :=
  M.integralModel.isUnit_incl_root n

private theorem mem_powerbounded_iff {x : M.untilt.ring} :
    x ∈ M.untilt.powerbounded ↔ ∀ n, ∃ b, M.inc (M.root n) * x = M.inc b := Iff.rfl

/-- The elements of the integral model are power-bounded in the untilt. -/
theorem inc_mem (b : Untilt M.ξ) : M.inc b ∈ M.untilt.powerbounded :=
  M.integralModel.incl_mem_saturation b

private theorem mem_plus_iff {x : M.untilt.ring} : x ∈ M.untilt.plus ↔
    IsIntegral (((M.plus.comap constantCoeff).map (Untilt.mk M.ξ)).map M.inc) x := Iff.rfl

/-- If `x.coeff 0` lies in `M.plus`, the image of `x` lies in the plus subring of the untilt. -/
theorem inc_mk_mem_plus {x : WittVector p A} (hx : x.coeff 0 ∈ M.plus) :
    M.inc (Untilt.mk M.ξ x) ∈ M.untilt.plus :=
  M.integralModel.incl_mem_genericPlus ⟨x, hx, rfl⟩

/-- The uniformizer is topologically nilpotent in the untilt. -/
theorem isTopologicallyNilpotent_inc_root_zero :
    IsTopologicallyNilpotent (M.inc (M.root 0)) :=
  M.integralModel.isTopologicallyNilpotent_incl_root_zero

/-- The multiplicative map from the perfect ring to its untilt. -/
def sh (a : A) : M.untilt.ring := M.inc (Untilt.mk M.ξ (teichmuller p a))

/-- The map `M.sh` is multiplicative. -/
theorem sh_mul (a b : A) : M.sh (a * b) = M.sh a * M.sh b := by
  rw [sh, map_mul, map_mul, map_mul, sh, sh]

/-- The map `M.sh` maps `1` to `1`. -/
theorem sh_one : M.sh 1 = 1 := by
  rw [sh, map_one, map_one, map_one]

/-- The map `M.sh` maps `0` to `0`. -/
theorem sh_zero : M.sh 0 = 0 := by
  rw [sh, teichmuller_zero, map_zero, map_zero]

/-- The map `M.sh` commutes with powers. -/
theorem sh_pow (a : A) (n : ℕ) : M.sh (a ^ n) = M.sh a ^ n := by
  rw [sh, map_pow, map_pow, map_pow, sh]

private theorem sh_mem (a : A) : M.sh a ∈ M.untilt.powerbounded := M.inc_mem _

/-- Two compatible systems of `p`-power roots in the integral model which are congruent modulo the
uniformizer are equal. -/
private theorem eq_of_forall_dvd_sub {x y : ℕ → Untilt M.ξ} (hx : ∀ n, x (n + 1) ^ p = x n)
    (hy : ∀ n, y (n + 1) ^ p = y n)
    (h : ∀ n, Untilt.mk M.ξ (teichmuller p M.ϖ) ∣ x n - y n) : x = y := by
  set π := Untilt.mk M.ξ (teichmuller p M.ϖ) with hπ
  have hp0 : π ∣ (p : Untilt M.ξ) := by
    have : (p : Untilt M.ξ) = Untilt.mk M.ξ (p : WittVector p A) := by rw [map_natCast]
    rw [this, hπ, mk_ϖ_dvd_iff, coeff_zero_eq, map_natCast, CharP.cast_eq_zero]
    exact dvd_zero _
  have key : ∀ m n, π ^ (m + 1) ∣ x n - y n := by
    intro m
    induction m with
    | zero => intro n; simpa using h n
    | succ m ih =>
      intro n
      rw [← hx, ← hy]
      have h1 := ih (n + 1)
      have h2 : x (n + 1) ^ p - y (n + 1) ^ p = (x (n + 1) - y (n + 1)) *
          ∑ i ∈ Finset.range p, x (n + 1) ^ i * y (n + 1) ^ (p - 1 - i) := by
        rw [mul_comm, Commute.geom_sum₂_mul (Commute.all _ _)]
      rw [h2, pow_succ]
      refine mul_dvd_mul h1 ?_
      -- the second factor is congruent to a multiple of `p`
      have h3 : π ∣ x (n + 1) - y (n + 1) := (dvd_pow_self _ m.succ_ne_zero).trans h1
      have h4 : π ∣ ∑ i ∈ Finset.range p, x (n + 1) ^ i * y (n + 1) ^ (p - 1 - i) -
          ∑ i ∈ Finset.range p, y (n + 1) ^ i * y (n + 1) ^ (p - 1 - i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ ↦ ?_
        rw [← sub_mul]
        exact (h3.trans (sub_dvd_pow_sub_pow _ _ i)).mul_right _
      have h5 : ∑ i ∈ Finset.range p, y (n + 1) ^ i * y (n + 1) ^ (p - 1 - i) =
          p * y (n + 1) ^ (p - 1) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ y (n + 1) ^ (p - 1)) fun i hi ↦ by
          rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega]
        simp
      rw [h5] at h4
      exact (dvd_sub_left (hp0.mul_right _)).mp h4
  have := M.integralModel.complete
  funext n
  refine sub_eq_zero.mp (IsHausdorff.haus (I := Ideal.span {π}) (M := Untilt M.ξ) this.toIsHausdorff
    _ fun m ↦ ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ m.le_succ).trans (key m n)

/-- An element all of whose roots are divisible by the uniformizer vanishes. -/
private theorem eq_zero_of_forall_ϖ_dvd_rt {a : A} (h : ∀ n, M.ϖ ∣ rt p a n) : a = 0 :=
  have := M.complete
  eq_zero_of_forall_dvd_rt h

private theorem dvd_coeff_zero_of_mk_eq {x y : WittVector p A}
    (h : Untilt.mk M.ξ x = Untilt.mk M.ξ y) : M.ϖ ∣ x.coeff 0 - y.coeff 0 := by
  have h1 : Untilt.mk M.ξ (teichmuller p M.ϖ) ∣ Untilt.mk M.ξ (x - y) := by
    rw [map_sub, h, sub_self]
    exact dvd_zero _
  rwa [mk_ϖ_dvd_iff, coeff_zero_eq, map_sub] at h1

/-- An element of the perfect ring is determined by the images in the untilt of its roots. -/
theorem eq_of_forall_sh_rt_eq {a b : A} (h : ∀ n, M.sh (rt p a n) = M.sh (rt p b n)) : a = b := by
  refine sub_eq_zero.mp (M.eq_zero_of_forall_ϖ_dvd_rt fun n ↦ ?_)
  have h1 := M.dvd_coeff_zero_of_mk_eq (M.inc_injective (h n))
  rwa [teichmuller_coeff_zero, teichmuller_coeff_zero, ← rt_sub] at h1

/-- A compatible system of `p`-power roots in the integral model comes from the perfect ring. -/
private theorem exists_mk_rt_eq (d : ℕ → Untilt M.ξ) (hd : ∀ n, d (n + 1) ^ p = d n) :
    ∃ a : A, ∀ n, Untilt.mk M.ξ (teichmuller p (rt p a n)) = d n := by
  choose x hx using fun n ↦ Untilt.mk_surjective M.ξ (d n)
  let e : ℕ → A := fun n ↦ (x n).coeff 0
  have he : ∀ n, M.ϖ ∣ e (n + 1) ^ p - e n := by
    intro n
    have h := M.dvd_coeff_zero_of_mk_eq (x := x (n + 1) ^ p) (y := x n) (by
      rw [map_pow, hx, hx, hd])
    rwa [coeff_zero_eq, map_pow] at h
  have := M.complete
  obtain ⟨a, ha⟩ := exists_rt_congr e he
  refine ⟨a, fun n ↦ congrFun (M.eq_of_forall_dvd_sub (x := fun n ↦ Untilt.mk M.ξ
    (teichmuller p (rt p a n))) (y := d) (fun n ↦ by rw [← map_pow, ← map_pow, rt_succ_pow]) hd
    fun n ↦ ?_) n⟩
  rw [← hx, ← map_sub, mk_ϖ_dvd_iff, coeff_zero_eq, map_sub]
  change M.ϖ ∣ (teichmuller p (rt p a n)).coeff 0 - e n
  rw [teichmuller_coeff_zero]
  exact ha n

/-- Compatible `p`-power roots in `M.untilt.powerbounded` are the `M.sh (rt p a n)` for some `a`. -/
theorem exists_sh_rt_eq (c : ℕ → M.untilt.ring) (hc : ∀ n, c n ∈ M.untilt.powerbounded)
    (hc' : ∀ n, c (n + 1) ^ p = c n) : ∃ a : A, ∀ n, M.sh (rt p a n) = c n := by
  have hroot : ∀ n m, ∃ b, M.inc (M.root n) * c m = M.inc b := fun n m ↦ hc m n
  choose b hb using hroot
  obtain ⟨a, ha⟩ := M.exists_mk_rt_eq (fun n ↦ b n n) (fun n ↦ by
    apply M.inc_injective
    rw [map_pow, ← hb, ← hb, mul_pow, ← map_pow, ← map_pow, ← map_pow, rt_succ_pow, hc'])
  have hdvd : M.ϖ ∣ a := by
    refine M.saturated a fun m ↦ ?_
    have h1 : Untilt.mk M.ξ (teichmuller p M.ϖ) ∣
        Untilt.mk M.ξ (teichmuller p (rt p M.ϖ m * a)) := by
      refine ⟨b m 0, M.inc_injective ?_⟩
      have h2 := ha 0
      rw [rt_zero_right] at h2
      rw [map_mul, map_mul, h2, map_mul, map_mul, ← hb, ← hb]
      exact mul_left_comm _ _ _
    rwa [mk_ϖ_dvd_iff, teichmuller_coeff_zero] at h1
  obtain ⟨a', rfl⟩ := hdvd
  refine ⟨a', fun n ↦ (M.isUnit_inc_root n).mul_left_cancel ?_⟩
  rw [hb, ← ha, rt_mul, map_mul, map_mul, map_mul, sh]

/-- The prime `p` times a power-bounded element of the untilt is a multiple of the uniformizer
in the integral model. -/
private theorem exists_p_mul_eq {s : M.untilt.ring} (hs : s ∈ M.untilt.powerbounded) :
    ∃ b, (p : M.untilt.ring) * s = M.inc (Untilt.mk M.ξ (teichmuller p M.ϖ) * b) := by
  obtain ⟨b, hb⟩ := M.mem_powerbounded_iff.mp hs 0
  rw [root, rt_zero_right] at hb
  have h1 : (p : Untilt M.ξ) = -(Untilt.mk M.ξ (teichmuller p M.ϖ) ^ 2 * Untilt.mk M.ξ M.z) := by
    have h2 : Untilt.mk M.ξ (p + teichmuller p M.ϖ ^ 2 * M.z) = 0 := by
      rw [Untilt.mk_eq_zero_iff, ← M.ξ_eq]
    rw [map_add, map_mul, map_pow, map_natCast] at h2
    exact eq_neg_of_add_eq_zero_left h2
  refine ⟨-(Untilt.mk M.ξ M.z * b), ?_⟩
  rw [← map_natCast M.inc p, h1, map_neg, map_mul, map_pow, map_mul, map_neg, map_mul, ← hb]
  ring

/-- Compatible roots `e n ≡ M.sh (rt p a n) + M.sh (rt p b n)` mod `p` belong to `a + b`. -/
theorem sh_rt_add_eq {a b : A} {e : ℕ → M.untilt.ring} (he : ∀ n, e n ∈ M.untilt.powerbounded)
    (he' : ∀ n, e (n + 1) ^ p = e n)
    (h : ∀ n, ∃ s ∈ M.untilt.powerbounded, e n - M.sh (rt p a n) - M.sh (rt p b n) = p * s)
    (n : ℕ) : M.sh (rt p (a + b) n) = e n := by
  obtain ⟨c, hc⟩ := M.exists_sh_rt_eq e he he'
  suffices hcab : c = a + b by rw [← hcab, hc]
  refine sub_eq_zero.mp (M.eq_zero_of_forall_ϖ_dvd_rt fun m ↦ ?_)
  obtain ⟨s, hs, hs'⟩ := h m
  obtain ⟨d, hd⟩ := M.exists_p_mul_eq hs
  rw [hd, ← hc] at hs'
  have h1 : Untilt.mk M.ξ (teichmuller p M.ϖ) ∣ Untilt.mk M.ξ (teichmuller p (rt p c m) -
      teichmuller p (rt p a m) - teichmuller p (rt p b m)) := by
    refine ⟨d, M.inc_injective ?_⟩
    rw [← hs', map_sub, map_sub, map_sub, map_sub, sh, sh, sh]
  rw [mk_ϖ_dvd_iff, coeff_zero_eq, map_sub, map_sub, constantCoeff_apply, constantCoeff_apply,
    constantCoeff_apply, teichmuller_coeff_zero, teichmuller_coeff_zero,
    teichmuller_coeff_zero] at h1
  rw [rt_sub, rt_add, ← sub_sub]
  exact h1

/-- The image `M.sh a` lies in the plus subring of the untilt iff `a ∈ M.plus`. -/
theorem sh_mem_plus_iff {a : A} : M.sh a ∈ M.untilt.plus ↔ a ∈ M.plus := by
  constructor
  · intro h
    obtain ⟨q, hq, hq0⟩ := M.mem_plus_iff.mp h
    -- lift the integral equation to the Witt vectors
    let R₀ : Subring (WittVector p A) := M.plus.comap constantCoeff
    let S : Subring M.untilt.ring := ((M.plus.comap constantCoeff).map (Untilt.mk M.ξ)).map M.inc
    let g : R₀ →+* S := ((M.inc.comp (Untilt.mk M.ξ)).comp R₀.subtype).codRestrict S
      fun x ↦ ⟨_, ⟨x, x.2, rfl⟩, rfl⟩
    have hg : Function.Surjective g := by
      rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (f := g) (p := q) (by
        rw [Polynomial.lifts_iff_coeff_lifts]
        exact fun n ↦ hg _) hq
    have hzero : M.inc (Untilt.mk M.ξ (Polynomial.eval₂ R₀.subtype (teichmuller p a) Q)) =
        M.inc 0 := by
      rw [map_zero, ← hq0, ← hQ, Polynomial.eval₂_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      rfl
    have hdvd := M.dvd_coeff_zero_of_mk_eq (y := 0)
      ((M.inc_injective hzero).trans (map_zero _).symm)
    rw [zero_coeff, sub_zero, coeff_zero_eq, Polynomial.hom_eval₂, constantCoeff_apply,
      teichmuller_coeff_zero] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    let c₀ : R₀ →+* M.plus := (constantCoeff.comp R₀.subtype).codRestrict M.plus fun x ↦ x.2
    have hQa : Polynomial.aeval a (Q.map c₀) = M.ϖ * t := by
      rw [← ht, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    have hint : IsIntegral M.plus a := by
      by_cases hdeg : (Q.map c₀).natDegree = 0
      · -- then `1` is a multiple of `ϖ`
        have h1 := (hQm.map c₀).natDegree_eq_zero.mp hdeg
        rw [h1, map_one] at hQa
        have h2 : a = M.ϖ * (t * a) := by rw [← mul_assoc, ← hQa, one_mul]
        rw [h2]
        exact isIntegral_algebraMap (R := M.plus) (x := ⟨_, M.plus_mem (t * a)⟩)
      · refine IsIntegral.of_aeval_monic (hQm.map c₀) hdeg ?_
        rw [hQa]
        exact isIntegral_algebraMap (R := M.plus) (x := ⟨_, M.plus_mem t⟩)
    have := M.plus_integral
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := M.plus) (A := A)).mp hint
    exact y.2
  · intro h
    exact M.inc_mk_mem_plus (by rwa [teichmuller_coeff_zero])

end PerfectModel

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal
