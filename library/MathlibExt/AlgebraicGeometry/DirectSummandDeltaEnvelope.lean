/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
public import MathlibExt.RingTheory.DeltaRing
import MathlibExt.AlgebraicGeometry.DirectSummandEnvelopeFlat
import MathlibExt.AlgebraicGeometry.DirectSummandPerfectDelta
import MathlibExt.RingTheory.WittVector.Basic

/-!
# `δ`-envelopes through Witt vector coordinates

Let `B` be a `δ`-ring on which the prime `p` is a nonzerodivisor, and an algebra over a ring `A`
with an ideal `J` that contains `p` and an element `d` such that `δ d` is a unit in `B`. This file
adjoins to `B`, as a `δ`-ring, elements `y₁, y₂` with `z₁ = d y₁` and `z₂ = d y₂`, and shows that
the result is flat and faithful over `A` modulo powers of `J` when `B` is flat over `A` modulo
powers of `J`, `z₁, z₂` have only Koszul relations modulo `J`, and the quotient of `B` by
`(z₁, z₂)`, up to `J B`, is flat and faithful over `A` for modules killed by `J`.

Source: cf. B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4,
2022, Proposition 3.13 (1)).
-/

open MathlibExt.RingTheory MvPolynomial
open scoped TensorProduct

namespace DirectSummandAux.Internal

universe u

namespace DeltaEnvelope

section Witt

variable (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R]

private theorem ghost_eq_sum (x : WittVector p R) (n : ℕ) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range (n + 1), (p : R) ^ i * x.coeff i ^ p ^ (n - i) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]

/-- When `p` is a nonzerodivisor, a Witt vector is determined by its ghost components. -/
private theorem witt_ext_of_ghost (hR : IsRegular (p : R)) {x y : WittVector p R}
    (h : ∀ n, WittVector.ghostComponent n x = WittVector.ghostComponent n y) : x = y := by
  ext n
  exact WittVector.coeff_eq_coeff_of_forall_ghostComponent_eq p hR.mem_nonZeroDivisors (n + 1) x y
    (fun k _ => h k) n n.lt_succ_self

/-- The coordinates of the Witt vector whose ghost components are the iterates of a Frobenius lift
on `x`. -/
private noncomputable def dworkCoeff (φ : R →+* R) (x : R) (n : ℕ) : R :=
  open Classical in
  if h : (p : R) ^ n ∣ φ^[n] x -
      ∑ i : Fin n, (p : R) ^ (i : ℕ) * dworkCoeff φ x i ^ p ^ (n - i) then h.choose else 0
termination_by n
decreasing_by exact i.2

omit hp in
private theorem dworkCoeff_spec (φ : R →+* R) (hφ : ∀ x, (p : R) ∣ φ x - x ^ p) (x : R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (p : R) ^ i * dworkCoeff p φ x i ^ p ^ (n - i) = φ^[n] x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hdvd : (p : R) ^ n ∣ φ^[n] x -
        ∑ i : Fin n, (p : R) ^ (i : ℕ) * dworkCoeff p φ x i ^ p ^ (n - i) := by
      rcases n with _ | m
      · rw [pow_zero]
        exact one_dvd _
      · rw [Function.iterate_succ_apply', ← ih m (Nat.lt_succ_self m), map_sum,
          ← Finset.sum_range (fun i => (p : R) ^ i * dworkCoeff p φ x i ^ p ^ (m + 1 - i)),
          ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := dvd_sub_pow_of_dvd_sub (hφ (dworkCoeff p φ x i)) (m - i)
        rw [← pow_mul, ← pow_succ', show m - i + 1 = m + 1 - i by omega] at h1
        rw [map_mul, map_pow, map_natCast, map_pow, ← mul_sub]
        calc (p : R) ^ (m + 1) = (p : R) ^ i * (p : R) ^ (m + 1 - i) := by
              rw [← pow_add]
              congr 1
              omega
          _ ∣ _ := mul_dvd_mul_left _ h1
    have hc : (p : R) ^ n * dworkCoeff p φ x n = φ^[n] x -
        ∑ i : Fin n, (p : R) ^ (i : ℕ) * dworkCoeff p φ x i ^ p ^ (n - i) := by
      conv_lhs => rw [dworkCoeff]
      rw [dite_eq_left hdvd]
      exact hdvd.choose_spec.symm
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one, hc, Finset.sum_range]
    ring

/-- Dwork's lemma for one element: the iterates of a Frobenius lift on `x` are the ghost components
of a Witt vector. -/
private theorem exists_witt (φ : R →+* R) (hφ : ∀ x, (p : R) ∣ φ x - x ^ p) (x : R) :
    ∃ w : WittVector p R, ∀ n, WittVector.ghostComponent n w = φ^[n] x :=
  ⟨WittVector.mk p (dworkCoeff p φ x), fun n => by
    rw [ghost_eq_sum]
    exact dworkCoeff_spec p φ hφ x n⟩

private theorem ghost_map {S : Type u} [CommRing S] (f : R →+* S) (w : WittVector p R) (n : ℕ) :
    WittVector.ghostComponent n (WittVector.map f w) = f (WittVector.ghostComponent n w) := by
  rw [ghost_eq_sum, ghost_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WittVector.map_coeff, map_mul, map_pow, map_pow, map_natCast]

/-- The Witt vector attached to `x` satisfies `W(φ) w = F w`. -/
private theorem map_eq_frobenius (hR : IsRegular (p : R)) (φ : R →+* R) (x : R)
    (w : WittVector p R) (hw : ∀ n, WittVector.ghostComponent n w = φ^[n] x) :
    WittVector.map φ w = WittVector.frobenius w := by
  apply witt_ext_of_ghost p hR
  intro n
  rw [WittVector.ghostComponent_frobenius, hw, ghost_map, hw, Function.iterate_succ_apply']

/-- The polynomials describing the Frobenius of Witt vectors are `X n ^ p` plus `p` times a
polynomial without constant term. -/
private theorem exists_frobeniusPoly (n : ℕ) : ∃ q : MvPolynomial ℕ ℤ,
    WittVector.frobeniusPoly p n = X n ^ p + C (p : ℤ) * q ∧ constantCoeff q = 0 := by
  refine ⟨WittVector.frobeniusPolyAux p n, rfl, ?_⟩
  have h : constantCoeff (WittVector.frobeniusPoly p n) = 0 := by
    have h1 := WittVector.coeff_frobenius (p := p) (0 : WittVector p ℤ) n
    have h2 : (0 : WittVector p ℤ).coeff = fun _ => 0 :=
      funext fun k => WittVector.zero_coeff p ℤ k
    rw [map_zero, h2, aeval_zero'] at h1
    exact h1.symm
  rw [show WittVector.frobeniusPoly p n =
    X n ^ p + C (p : ℤ) * WittVector.frobeniusPolyAux p n from rfl, map_add, map_pow, map_mul,
    constantCoeff_X, constantCoeff_C, zero_pow hp.out.ne_zero, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.out.ne_zero)

private theorem aeval_sub_mem (c : ℕ → R) (I : Ideal R) (hc : ∀ n, c n ∈ I)
    (q : MvPolynomial ℕ ℤ) : aeval c q - ((constantCoeff q : ℤ) : R) ∈ I := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, constantCoeff_C, eq_intCast, sub_self]
    exact I.zero_mem
  | add f g hf hg =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact I.add_mem hf hg
  | mul_X f n _ =>
    rw [map_mul, map_mul, aeval_X, constantCoeff_X, mul_zero, Int.cast_zero, sub_zero]
    exact I.mul_mem_left _ (hc n)

/-- If all coordinates of the Witt vector attached to `x` lie in an ideal, so do their images under
`δ`. -/
private theorem delta_coeff_mem [DeltaRing p R] (hR : IsRegular (p : R)) (w : WittVector p R)
    (x : R) (hw : ∀ n, WittVector.ghostComponent n w = (DeltaRing.frobenius p R)^[n] x)
    (I : Ideal R) (hI : ∀ n, w.coeff n ∈ I) (n : ℕ) : DeltaRing.delta p (w.coeff n) ∈ I := by
  obtain ⟨q, hq, hq0⟩ := exists_frobeniusPoly p n
  have h1 : DeltaRing.frobenius p R (w.coeff n) = aeval w.coeff (WittVector.frobeniusPoly p n) := by
    rw [← WittVector.coeff_frobenius, ← map_eq_frobenius p hR _ x w hw, WittVector.map_coeff]
  have h2 : DeltaRing.delta p (w.coeff n) = aeval w.coeff q := by
    apply hR.left
    change (p : R) * _ = (p : R) * _
    rw [hq, map_add, map_pow, aeval_X, map_mul, aeval_C, DeltaRing.frobenius_apply, eq_intCast,
      Int.cast_natCast] at h1
    exact add_left_cancel h1
  have h3 := aeval_sub_mem w.coeff I hI q
  rw [hq0, Int.cast_zero, sub_zero] at h3
  rw [h2]
  exact h3

/-- An ideal is stable under `δ` as soon as `δ` sends its generators into it. -/
private theorem delta_mem_span [DeltaRing p R] (s : Set R)
    (hs : ∀ x ∈ s, DeltaRing.delta p x ∈ Ideal.span s) :
    ∀ x ∈ Ideal.span s, DeltaRing.delta p x ∈ Ideal.span s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero =>
    rw [DeltaRing.delta_zero]
    exact Submodule.zero_mem _
  | add x y hx hy h₁ h₂ =>
    rw [DeltaRing.delta_add]
    exact add_mem (add_mem h₁ h₂) (addCorrection_mem _ _ hx)
  | smul a x hx h =>
    rw [smul_eq_mul, DeltaRing.delta_mul]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ h)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hx p hp.out.pos)))
      (Ideal.mul_mem_left _ _ h)

omit hp in
private theorem mk_delta_eq [DeltaRing p R] (I : Ideal R)
    (hI : ∀ x ∈ I, DeltaRing.delta p x ∈ I) {x y : R}
    (hxy : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) :
    Ideal.Quotient.mk I (DeltaRing.delta p x) = Ideal.Quotient.mk I (DeltaRing.delta p y) := by
  rw [Ideal.Quotient.eq] at hxy ⊢
  have e : x = (x - y) + y := by ring
  have h : DeltaRing.delta p x - DeltaRing.delta p y =
      DeltaRing.delta p (x - y) + DeltaRing.addCorrection p (x - y) y := by
    conv_lhs => rw [e, DeltaRing.delta_add]
    ring
  rw [h]
  exact add_mem (hI _ hxy) (addCorrection_mem _ _ hxy)

/-- The `δ`-structure on the quotient by an ideal stable under `δ`. -/
@[instance_reducible]
private noncomputable def quotDelta [DeltaRing p R] (I : Ideal R)
    (hI : ∀ x ∈ I, DeltaRing.delta p x ∈ I) : DeltaRing p (R ⧸ I) :=
  let out : R ⧸ I → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hout : ∀ x, Ideal.Quotient.mk I (out x) = x :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  { delta := fun x => Ideal.Quotient.mk I (DeltaRing.delta p (out x))
    delta_zero := by
      rw [mk_delta_eq p I hI (y := 0) (by rw [hout, map_zero]), DeltaRing.delta_zero, map_zero]
    delta_one := by
      rw [mk_delta_eq p I hI (y := 1) (by rw [hout, map_one]), DeltaRing.delta_one, map_zero]
    delta_add := fun x y => by
      rw [mk_delta_eq p I hI (y := out x + out y) (by rw [hout, map_add, hout, hout]),
        DeltaRing.delta_add, map_add, map_add, DeltaRing.map_addCorrection, hout, hout]
    delta_mul := fun x y => by
      rw [mk_delta_eq p I hI (y := out x * out y) (by rw [hout, map_mul, hout, hout]),
        DeltaRing.delta_mul]
      simp only [map_add, map_mul, map_pow, map_natCast, hout] }

omit hp in
private theorem quotDelta_mk [DeltaRing p R] (I : Ideal R)
    (hI : ∀ x ∈ I, DeltaRing.delta p x ∈ I) (x : R) :
    @DeltaRing.delta p (R ⧸ I) _ (quotDelta p I hI) (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I (DeltaRing.delta p x) :=
  mk_delta_eq p I hI (Function.surjInv_eq Ideal.Quotient.mk_surjective _)

/-- Subtracting a Verschiebung does not change the coordinate `0`, and on the other coordinates it
is the subtraction of the shifted Witt vectors. -/
private theorem coeff_sub_verschiebung (w a : WittVector p R) (n : ℕ) :
    (w - WittVector.verschiebung a).coeff (n + 1) =
      (WittVector.mk p (fun k => w.coeff (k + 1)) - a).coeff n := by
  let w₀ : WittVector p R := WittVector.mk p fun k => if k = 0 then w.coeff 0 else 0
  let w₁ : WittVector p R := WittVector.mk p fun k => w.coeff (k + 1)
  have hd : ∀ (b : WittVector p R) (k : ℕ),
      w₀.coeff k = 0 ∨ (WittVector.verschiebung b).coeff k = 0 := by
    intro b k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero b)
    · exact Or.inl (show (if k + 1 = 0 then w.coeff 0 else 0) = 0 from
        ite_eq_right (Nat.succ_ne_zero k))
  have hw : w = w₀ + WittVector.verschiebung w₁ := by
    ext k
    rw [WittVector.coeff_add_of_disjoint _ _ _ (hd w₁)]
    rcases k with _ | k
    · rw [WittVector.verschiebung_coeff_zero, add_zero]
      rfl
    · rw [WittVector.verschiebung_coeff_succ]
      change _ = (if k + 1 = 0 then w.coeff 0 else 0) + w.coeff (k + 1)
      rw [ite_eq_right (Nat.succ_ne_zero k), zero_add]
  have e : w - WittVector.verschiebung a = w₀ + WittVector.verschiebung (w₁ - a) := by
    conv_lhs => rw [hw]
    rw [map_sub]
    ring
  rw [e, WittVector.coeff_add_of_disjoint _ _ _ (hd _), WittVector.verschiebung_coeff_succ]
  change (if n + 1 = 0 then w.coeff 0 else 0) + _ = _
  rw [ite_eq_right (Nat.succ_ne_zero n), zero_add]

end Witt

section Envelope

variable (p : ℕ) [hp : Fact p.Prime] {B : Type u} [CommRing B] (σ : Type)

omit hp in
private theorem isRegular_natCast_mvPolynomial (hB : IsRegular (p : B)) (S : Type) :
    IsRegular (p : MvPolynomial S B) := by
  rw [← map_natCast (C : B →+* MvPolynomial S B)]
  refine isLeftRegular_iff_isRegular.mp fun f g hfg => ?_
  ext v
  have h := congrArg (fun q : MvPolynomial S B => q.coeff v) hfg
  simp only [coeff_C_mul] at h
  exact hB.left h

/-- The generic Witt vectors: the coordinates are the variables. -/
private noncomputable def generic (B : Type u) [CommRing B] (i : σ) :
    WittVector p (MvPolynomial (σ × ℕ) B) :=
  WittVector.mk p fun n => X (i, n)

omit hp in
private theorem generic_coeff (i : σ) (n : ℕ) :
    (generic p σ B i).coeff n = (X (i, n) : MvPolynomial (σ × ℕ) B) := rfl

private theorem map_generic {R : Type u} [CommRing R] (f : B →+* R) (i : σ) :
    WittVector.map (MvPolynomial.map f) (generic p σ B i) = generic p σ R i := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, generic_coeff, generic_coeff, map_X]

private theorem map_map_C {R : Type u} [CommRing R] (f : B →+* R) (w : WittVector p B) :
    WittVector.map (MvPolynomial.map (σ := σ × ℕ) f) (WittVector.map C w) =
      WittVector.map C (WittVector.map f w) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
    map_C]

/-- The Witt vectors of the relations `z i = d * y i`: the attached Witt vector of `z i` minus that
of `d` times the generic one. -/
private noncomputable def rel (D : WittVector p B) (Z : σ → WittVector p B) (i : σ) :
    WittVector p (MvPolynomial (σ × ℕ) B) :=
  WittVector.map C (Z i) - WittVector.map C D * generic p σ B i

private theorem rel_coeff_zero (D : WittVector p B) (Z : σ → WittVector p B) (i : σ) :
    (rel p σ D Z i).coeff 0 = C ((Z i).coeff 0) - C (D.coeff 0) * X (i, 0) := by
  have h : ∀ w : WittVector p (MvPolynomial (σ × ℕ) B),
      w.coeff 0 = WittVector.constantCoeff w := fun _ => rfl
  rw [rel, h, map_sub, map_mul, ← h, ← h, ← h, WittVector.map_coeff, WittVector.map_coeff,
    generic_coeff]

/-- The ideal generated by the coordinates of the relations. -/
private noncomputable def relIdeal (D : WittVector p B) (Z : σ → WittVector p B) :
    Ideal (MvPolynomial (σ × ℕ) B) :=
  Ideal.span (Set.range fun v : σ × ℕ => (rel p σ D Z v.1).coeff v.2)

section Delta

variable [DeltaRing p B]

/-- The Frobenius lift of the free `δ`-ring over `B`, in Witt vector coordinates. -/
private noncomputable def freeFrob (B : Type u) [CommRing B] [DeltaRing p B] :
    MvPolynomial (σ × ℕ) B →+* MvPolynomial (σ × ℕ) B :=
  eval₂Hom (C.comp (DeltaRing.frobenius p B)) fun v =>
    (WittVector.frobenius (generic p σ B v.1)).coeff v.2

private theorem freeFrob_C (b : B) :
    freeFrob p σ B (C b) = C (DeltaRing.frobenius p B b) :=
  eval₂Hom_C _ _ b

private theorem freeFrob_X (v : σ × ℕ) :
    freeFrob p σ B (X v) = (WittVector.frobenius (generic p σ B v.1)).coeff v.2 :=
  eval₂Hom_X' _ _ v

private theorem freeFrob_lift (f : MvPolynomial (σ × ℕ) B) :
    (p : MvPolynomial (σ × ℕ) B) ∣ freeFrob p σ B f - f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C b =>
    refine ⟨C (DeltaRing.delta p b), ?_⟩
    rw [freeFrob_C, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]
    ring
  | add f g hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out f g
    refine ⟨u + v - f * g * r, ?_⟩
    rw [map_add, hr]
    linear_combination hu + hv
  | mul_X f v hf =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨q, hq, -⟩ := exists_frobeniusPoly p v.2
    have hX : freeFrob p σ B (X v) =
        X v ^ p + (p : MvPolynomial (σ × ℕ) B) * aeval (generic p σ B v.1).coeff q := by
      rw [freeFrob_X, WittVector.coeff_frobenius, hq, map_add, map_pow, aeval_X, map_mul, aeval_C,
        generic_coeff, eq_intCast, Int.cast_natCast]
      rfl
    refine ⟨u * freeFrob p σ B (X v) + f ^ p * aeval (generic p σ B v.1).coeff q, ?_⟩
    rw [map_mul, mul_pow, hX]
    linear_combination (X v ^ p +
      (p : MvPolynomial (σ × ℕ) B) * aeval (generic p σ B v.1).coeff q) * hu

/-- The generic Witt vector is attached to its coordinate `0`. -/
private theorem ghost_generic (i : σ) (n : ℕ) :
    WittVector.ghostComponent n (generic p σ B i) = (freeFrob p σ B)^[n] (X (i, 0)) := by
  have hF : WittVector.map (freeFrob p σ B) (generic p σ B i) =
      WittVector.frobenius (generic p σ B i) := by
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, generic_coeff, freeFrob_X]
  induction n with
  | zero =>
    rw [ghost_eq_sum, zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_self, pow_zero,
      pow_one, generic_coeff]
    rfl
  | succ n ih =>
    rw [← WittVector.ghostComponent_frobenius, ← hF, ghost_map, ih, Function.iterate_succ_apply']

private theorem iterate_freeFrob_C (n : ℕ) (b : B) :
    (freeFrob p σ B)^[n] (C b) = C ((DeltaRing.frobenius p B)^[n] b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, freeFrob_C, Function.iterate_succ_apply']

private theorem ghost_rel (d : B) (z : σ → B) (D : WittVector p B)
    (hD : ∀ n, WittVector.ghostComponent n D = (DeltaRing.frobenius p B)^[n] d)
    (Z : σ → WittVector p B)
    (hZ : ∀ i n, WittVector.ghostComponent n (Z i) = (DeltaRing.frobenius p B)^[n] (z i)) (i : σ)
    (n : ℕ) : WittVector.ghostComponent n (rel p σ D Z i) =
      (freeFrob p σ B)^[n] (C (z i) - C d * X (i, 0)) := by
  rw [rel, map_sub, map_mul, ghost_map, ghost_map, hD, hZ, ghost_generic, iterate_map_sub,
    iterate_map_mul, iterate_freeFrob_C, iterate_freeFrob_C]

/-- The quotient of the free `δ`-ring by the coordinates of the relations is a `δ`-ring, and the
map from `B` commutes with `δ`. -/
private theorem exists_delta_quotient (hB : IsRegular (p : B)) (d : B) (z : σ → B)
    (D : WittVector p B)
    (hD : ∀ n, WittVector.ghostComponent n D = (DeltaRing.frobenius p B)^[n] d)
    (Z : σ → WittVector p B)
    (hZ : ∀ i n, WittVector.ghostComponent n (Z i) = (DeltaRing.frobenius p B)^[n] (z i)) :
    ∃ _ : DeltaRing p (MvPolynomial (σ × ℕ) B ⧸ relIdeal p σ D Z), ∀ b : B,
      Ideal.Quotient.mk (relIdeal p σ D Z) (C (DeltaRing.delta p b)) =
        DeltaRing.delta p (Ideal.Quotient.mk (relIdeal p σ D Z) (C b)) := by
  have hF := isRegular_natCast_mvPolynomial p hB (σ × ℕ)
  let δF : DeltaRing p (MvPolynomial (σ × ℕ) B) :=
    DeltaRing.ofFrobeniusLift hF (freeFrob p σ B) (freeFrob_lift p σ)
  have hφ : DeltaRing.frobenius p (MvPolynomial (σ × ℕ) B) = freeFrob p σ B :=
    DeltaRing.frobenius_ofFrobeniusLift hF (freeFrob p σ B) (freeFrob_lift p σ)
  have hstable : ∀ x ∈ relIdeal p σ D Z, DeltaRing.delta p x ∈ relIdeal p σ D Z := by
    refine delta_mem_span p _ ?_
    rintro _ ⟨v, rfl⟩
    refine delta_coeff_mem p hF (rel p σ D Z v.1) (C (z v.1) - C d * X (v.1, 0)) (fun n => ?_) _
      (fun n => (Ideal.subset_span (Set.mem_range_self (v.1, n)) :
        (fun v : σ × ℕ => (rel p σ D Z v.1).coeff v.2) (v.1, n) ∈ relIdeal p σ D Z)) v.2
    rw [hφ]
    exact ghost_rel p σ d z D hD Z hZ v.1 n
  refine ⟨quotDelta p _ hstable, fun b => ?_⟩
  rw [quotDelta_mk]
  congr 1
  apply hF.left
  change (p : MvPolynomial (σ × ℕ) B) * _ = (p : MvPolynomial (σ × ℕ) B) * _
  rw [DeltaRing.natCast_mul_delta_ofFrobeniusLift, freeFrob_C, DeltaRing.frobenius_apply, map_add,
    map_pow, map_mul, map_natCast]
  ring

end Delta

variable {σ}

/-- Over a ring `R` of characteristic `p` in which the coordinate `0` of the Witt vector of `d`
vanishes and the coordinate `1` is a unit, the coordinates `n + 1` of the relations are the images
of the variables under an automorphism followed by `θ ↦ θ ^ p`. -/
private theorem exists_automorphism {R : Type u} [CommRing R] [CharP R p] (f : B →+* R)
    (D : WittVector p B) (Z : σ → WittVector p B) (hD0 : f (D.coeff 0) = 0)
    (hD1 : IsUnit (f (D.coeff 1))) :
    ∃ τ : MvPolynomial (σ × ℕ) R ≃ₐ[R] MvPolynomial (σ × ℕ) R, ∀ v : σ × ℕ,
      MvPolynomial.map f ((rel p σ D Z v.1).coeff (v.2 + 1)) = expand p (τ (X v)) := by
  let U : WittVector p R := WittVector.mk p fun n => f (D.coeff (n + 1))
  let u : (WittVector p R)ˣ := WittVector.mkUnit (a := hD1.unit) (A := U) rfl
  have hu : (u : WittVector p R) = U := rfl
  let ζ : σ → WittVector p R := fun i => WittVector.mk p fun n => f ((Z i).coeff (n + 1))
  let c : WittVector p R →+* WittVector p (MvPolynomial (σ × ℕ) R) := WittVector.map C
  let Θ : σ → WittVector p (MvPolynomial (σ × ℕ) R) := generic p σ R
  have hc : ∀ (a : MvPolynomial (σ × ℕ) R →ₐ[R] MvPolynomial (σ × ℕ) R) (w : WittVector p R),
      WittVector.map (a : MvPolynomial (σ × ℕ) R →+* MvPolynomial (σ × ℕ) R) (c w) = c w := by
    intro a w
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff]
    exact a.commutes (w.coeff n)
  let τ₁ : MvPolynomial (σ × ℕ) R →ₐ[R] MvPolynomial (σ × ℕ) R :=
    aeval fun v => (c (ζ v.1) - c U * Θ v.1).coeff v.2
  let τ₂ : MvPolynomial (σ × ℕ) R →ₐ[R] MvPolynomial (σ × ℕ) R :=
    aeval fun v => (c ↑u⁻¹ * (c (ζ v.1) - Θ v.1)).coeff v.2
  have hτ₁ : ∀ i, WittVector.map (τ₁ : MvPolynomial (σ × ℕ) R →+* MvPolynomial (σ × ℕ) R) (Θ i) =
      c (ζ i) - c U * Θ i := fun i => by
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff]
    exact aeval_X _ (i, n)
  have hτ₂ : ∀ i, WittVector.map (τ₂ : MvPolynomial (σ × ℕ) R →+* MvPolynomial (σ × ℕ) R) (Θ i) =
      c ↑u⁻¹ * (c (ζ i) - Θ i) := fun i => by
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff]
    exact aeval_X _ (i, n)
  have hcu : c ↑u⁻¹ * c U = 1 := by rw [← map_mul, ← hu, Units.inv_mul, map_one]
  have h₁₂ : τ₁.comp τ₂ = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun v => ?_
    change τ₁ (τ₂ (X v)) = X v
    rw [show τ₂ (X v) = (c ↑u⁻¹ * (c (ζ v.1) - Θ v.1)).coeff v.2 from aeval_X _ v]
    change (τ₁ : MvPolynomial (σ × ℕ) R →+* MvPolynomial (σ × ℕ) R) _ = _
    rw [← WittVector.map_coeff, map_mul, map_sub, hc, hc, hτ₁,
      show c ↑u⁻¹ * (c (ζ v.1) - (c (ζ v.1) - c U * Θ v.1)) = Θ v.1 by
        linear_combination (Θ v.1) * hcu]
    rfl
  have h₂₁ : τ₂.comp τ₁ = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun v => ?_
    change τ₂ (τ₁ (X v)) = X v
    rw [show τ₁ (X v) = (c (ζ v.1) - c U * Θ v.1).coeff v.2 from aeval_X _ v]
    change (τ₂ : MvPolynomial (σ × ℕ) R →+* MvPolynomial (σ × ℕ) R) _ = _
    rw [← WittVector.map_coeff, map_sub, map_mul, hc, hc, hτ₂,
      show c (ζ v.1) - c U * (c ↑u⁻¹ * (c (ζ v.1) - Θ v.1)) = Θ v.1 by
        linear_combination (Θ v.1 - c (ζ v.1)) * hcu]
    rfl
  refine ⟨AlgEquiv.ofAlgHom τ₁ τ₂ h₁₂ h₂₁, fun v => ?_⟩
  obtain ⟨i, n⟩ := v
  have hDf : WittVector.map f D = WittVector.verschiebung U := by
    refine WittVector.ext fun k => ?_
    rcases k with _ | k
    · rw [WittVector.map_coeff, hD0, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
  have hFΘ : WittVector.frobenius (Θ i) = WittVector.map
      ((expand p : MvPolynomial (σ × ℕ) R →ₐ[R] MvPolynomial (σ × ℕ) R) :
        MvPolynomial (σ × ℕ) R →+* MvPolynomial (σ × ℕ) R) (Θ i) := by
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff]
    exact (expand_X p (i, k)).symm
  have hrel : WittVector.map (MvPolynomial.map f) (rel p σ D Z i) =
      c (WittVector.map f (Z i)) - WittVector.verschiebung (c U * WittVector.frobenius (Θ i)) := by
    rw [rel, map_sub, map_mul, map_map_C, map_map_C, map_generic, hDf,
      WittVector.verschiebung_mul_frobenius, WittVector.map_verschiebung]
  have hζ : (WittVector.mk p fun k => (c (WittVector.map f (Z i))).coeff (k + 1)) = c (ζ i) := by
    refine WittVector.ext fun k => ?_
    change (c (WittVector.map f (Z i))).coeff (k + 1) = _
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  change MvPolynomial.map f ((rel p σ D Z i).coeff (n + 1)) = expand p (τ₁ (X (i, n)))
  rw [← WittVector.map_coeff, hrel, coeff_sub_verschiebung, hζ, hFΘ, ← hc (expand p) (ζ i),
    ← hc (expand p) U, ← map_mul, ← map_sub, WittVector.map_coeff,
    show τ₁ (X (i, n)) = (c (ζ i) - c U * Θ i).coeff n from aeval_X _ (i, n)]
  rfl

end Envelope

section Main

/-- Let `p` be a prime and a nonzerodivisor on `B`, let `p, d ∈ J` with `δ d` a unit in `B`, and let
`B` be flat modulo powers of `J`. Let `z₁, z₂` have only Koszul relations modulo `J`, and let the
`A`-linear `π : B → T` be onto with `z₁ B + z₂ B ⊆ ker π ⊆ z₁ B + z₂ B + J B` and `T` flat and
faithful for modules killed by `J`. Then `B` maps, compatibly with `δ`, to a `δ`-ring `E` in which
`z₁, z₂` become multiples of `d` and which is flat and faithful over `A` modulo powers of `J`. -/
public theorem exists_deltaEnvelope_ring (p : ℕ) [hp : Fact p.Prime] (A B T : Type u) [CommRing A]
    [CommRing B] [DeltaRing p B] [Algebra A B] [AddCommGroup T] [Module A T]
    (hpB : IsRegular (p : B)) (d : A) (hdu : IsUnit (DeltaRing.delta p (algebraMap A B d)))
    (J : Ideal A) (hpJ : (p : A) ∈ J) (hdJ : d ∈ J)
    (hB : FlatModIdeal A J B) (z₁ z₂ : B) (π : B →ₗ[A] T) (hπs : Function.Surjective π)
    (hπ : ∀ b, π b = 0 → ∃ b₁ b₂, b - (z₁ * b₁ + z₂ * b₂) ∈ J • (⊤ : Submodule A B))
    (hz₁ : ∀ b, π (z₁ * b) = 0) (hz₂ : ∀ b, π (z₂ * b) = 0)
    (hT : ∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
      (i : N₁ →ₗ[A] N₂), Function.Injective i → (∀ r ∈ J, ∀ y : N₂, r • y = 0) →
        Function.Injective (i.lTensor T))
    (hT' : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      Subsingleton (T ⊗[A] N) → Subsingleton N)
    (h : ∀ a b : B, z₁ * a + z₂ * b ∈ J • (⊤ : Submodule A B) →
      ∃ c, a - z₂ * c ∈ J • (⊤ : Submodule A B) ∧ b + z₁ * c ∈ J • (⊤ : Submodule A B)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : DeltaRing p E) (g : B →+* E),
      (∀ x, g (DeltaRing.delta p x) = DeltaRing.delta p (g x)) ∧
      g z₁ ∈ Ideal.span {g (algebraMap A B d)} ∧ g z₂ ∈ Ideal.span {g (algebraMap A B d)} ∧
      (letI := (g.comp (algebraMap A B)).toAlgebra;
        FlatModIdeal A J E ∧ FaithfulModIdeal A J E) := by
  have hφ := fun x : B => DeltaRing.natCast_dvd_frobenius_sub_pow (p := p) x
  let z : Bool → B := fun b => cond b z₁ z₂
  obtain ⟨D, hD⟩ := exists_witt p (DeltaRing.frobenius p B) hφ (algebraMap A B d)
  choose Z hZ using fun i : Bool => exists_witt p (DeltaRing.frobenius p B) hφ (z i)
  have h0 : ∀ (w : WittVector p B) (x : B),
      (∀ n, WittVector.ghostComponent n w = (DeltaRing.frobenius p B)^[n] x) → w.coeff 0 = x := by
    intro w x hw
    have h1 := hw 0
    rw [ghost_eq_sum, zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_self, pow_zero,
      pow_one] at h1
    exact h1
  have hD1 : D.coeff 1 = DeltaRing.delta p (algebraMap A B d) := by
    have h1 := hD 1
    rw [ghost_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, h0 _ _ hD,
      Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, pow_one, pow_one, Function.iterate_one,
      DeltaRing.frobenius_apply] at h1
    exact hpB.left (add_left_cancel h1)
  obtain ⟨δQ, hδ⟩ := exists_delta_quotient p Bool hpB (algebraMap A B d) z D hD Z hZ
  let K := relIdeal p Bool D Z
  let g : B →+* MvPolynomial (Bool × ℕ) B ⧸ K := (Ideal.Quotient.mk K).comp C
  have hmem : ∀ i, g (z i) ∈ Ideal.span {g (algebraMap A B d)} := by
    intro i
    have h1 : (rel p Bool D Z i).coeff 0 ∈ K := (Ideal.subset_span (Set.mem_range_self (i, 0)) :
      (fun v : Bool × ℕ => (rel p Bool D Z v.1).coeff v.2) (i, 0) ∈ relIdeal p Bool D Z)
    rw [rel_coeff_zero, h0 _ _ hD, h0 _ _ (hZ i)] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [map_sub, map_mul, sub_eq_zero] at h2
    change Ideal.Quotient.mk K (C (z i)) ∈ _
    rw [h2]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hdJB : algebraMap A B d ∈ J.map (algebraMap A B) := Ideal.mem_map_of_mem _ hdJ
  have hpJB : (p : B) ∈ J.map (algebraMap A B) := by
    rw [← map_natCast (algebraMap A B)]
    exact Ideal.mem_map_of_mem _ hpJ
  obtain ⟨τ, hτ⟩ : ∃ τ : MvPolynomial (Bool × ℕ) (B ⧸ J.map (algebraMap A B))
      ≃ₐ[B ⧸ J.map (algebraMap A B)] MvPolynomial (Bool × ℕ) (B ⧸ J.map (algebraMap A B)),
      ∀ v : Bool × ℕ, MvPolynomial.map (Ideal.Quotient.mk (J.map (algebraMap A B)))
        ((rel p Bool D Z v.1).coeff (v.2 + 1)) = expand p (τ (X v)) := by
    rcases subsingleton_or_nontrivial (B ⧸ J.map (algebraMap A B)) with hs | hn
    · have hs' : Subsingleton (MvPolynomial (Bool × ℕ) (B ⧸ J.map (algebraMap A B))) :=
        ⟨fun a b => MvPolynomial.ext _ _ fun m => Subsingleton.elim _ _⟩
      exact ⟨AlgEquiv.refl, fun v => Subsingleton.elim _ _⟩
    · have hp0 : ((p : B ⧸ J.map (algebraMap A B))) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (J.map (algebraMap A B)))]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hpJB
      have hchar : CharP (B ⧸ J.map (algebraMap A B)) p :=
        (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
      exact exists_automorphism p (Ideal.Quotient.mk (J.map (algebraMap A B))) D Z
        (by rw [h0 _ _ hD]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hdJB)
        (by rw [hD1]; exact hdu.map _)
  have hr : ∀ i, (rel p Bool D Z i).coeff 0 - C (z i) ∈
      J • (⊤ : Submodule A (MvPolynomial (Bool × ℕ) B)) := by
    intro i
    rw [rel_coeff_zero, h0 _ _ hD, h0 _ _ (hZ i),
      show C (z i) - C (algebraMap A B d) * X (i, 0) - C (z i) =
        d • (-X (i, 0) : MvPolynomial (Bool × ℕ) B) by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A B (MvPolynomial (Bool × ℕ) B),
            MvPolynomial.algebraMap_eq]
          ring]
    exact Submodule.smul_mem_smul hdJ Submodule.mem_top
  have hK : K = Ideal.span {(rel p Bool D Z true).coeff 0, (rel p Bool D Z false).coeff 0} ⊔
      Ideal.span (Set.range fun v : Bool × ℕ => (rel p Bool D Z v.1).coeff (v.2 + 1)) := by
    rw [← Ideal.span_union]
    change Ideal.span _ = _
    congr 1
    ext x
    constructor
    · rintro ⟨⟨i, n⟩, rfl⟩
      rcases n with _ | n
      · cases i
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(i, n), rfl⟩
    · rintro ((rfl | rfl) | ⟨⟨i, n⟩, rfl⟩)
      · exact ⟨(true, 0), rfl⟩
      · exact ⟨(false, 0), rfl⟩
      · exact ⟨(i, n + 1), rfl⟩
  have hflat := EnvelopeFlat.flat_and_faithful_of_cokernel A B T J hB z₁ z₂ π hπs hπ hz₁ hz₂ hT hT'
    h (Bool × ℕ) hp.out.pos (fun v => (rel p Bool D Z v.1).coeff (v.2 + 1)) τ hτ _ _ (hr true)
    (hr false) K hK
  refine ⟨MvPolynomial (Bool × ℕ) B ⧸ K, inferInstance, δQ, g, fun b => hδ b, hmem true,
    hmem false, ?_⟩
  rw [show (g.comp (algebraMap A B)).toAlgebra =
    (inferInstance : Algebra A (MvPolynomial (Bool × ℕ) B ⧸ K)) from
      Algebra.algebra_ext _ _ fun a => rfl]
  exact hflat

end Main

end DeltaEnvelope

end DirectSummandAux.Internal
