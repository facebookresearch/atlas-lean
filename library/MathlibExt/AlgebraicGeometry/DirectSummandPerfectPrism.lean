/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RingTheory.BoundedPrisms
import MathlibExt.RingTheory.Perfectoid.FontaineThetaKernel
import MathlibExt.RingTheory.WittVector.Frobenius
import MathlibExt.AlgebraicGeometry.DirectSummandTelescope

/-!
# The perfect prism of a torsion-free perfectoid ring

Let `P` be a `p`-adically complete ring in which `p` is regular and every element is a `p`-th power
modulo `p`. Suppose some `π` in `P`, with `π ^ p` associated to `p`, divides every element whose
`p`-th power is divisible by `p`. Then `P` is isomorphic to the residue ring of a prism with
bijective Frobenius lift (`exists_perfectPrism`). When `P` is nonzero, the prism is the ring of Witt
vectors of the tilt of `P`, with the kernel of Fontaine's map `θ` as its ideal.

Source: B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4,
2022, Theorem 3.10).
-/

open MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms

namespace DirectSummandAux.Internal

universe u

namespace PerfectPrism

private theorem package (P A : Type u) [CommRing P] [CommRing A] (p : ℕ) [Fact p.Prime]
    (hreg : IsRegular (p : P)) (hA : IsRegular (p : A)) (φ : A →+* A)
    (hφ : Function.Bijective φ) (hlift : ∀ x, (p : A) ∣ φ x - x ^ p)
    (θ : A →+* P) (hs : Function.Surjective θ)
    (hcart : IsCartierIdeal (RingHom.ker θ))
    (hc : DerivedAdicCompleteness.IsCompleteRing A (completionIdeal p (RingHom.ker θ)))
    (hm : (p : A) ∈ RingHom.ker θ ⊔ (RingHom.ker θ).map φ) :
    ∃ Q : Prism.{u} p, Function.Bijective (DeltaRing.frobenius p Q.ring) ∧
      Nonempty (Q.Residue ≃+* P) := by
  let := DeltaRing.ofFrobeniusLift hA φ hlift
  have hφ' : DeltaRing.frobenius p A = φ := DeltaRing.frobenius_ofFrobeniusLift hA φ hlift
  let e := RingHom.quotientKerEquivOfSurjective hs
  have hb : HasBoundedTorsion p (RingHom.ker θ) := by
    refine ⟨0, fun x n hx => ?_⟩
    apply e.injective
    rw [pow_zero, one_mul, map_zero]
    apply (hreg.pow n).left.mul_left_eq_zero_iff.mp
    simpa only [map_mul, map_pow, map_natCast, map_zero] using congrArg e hx
  have hm' : (p : A) ∈ RingHom.ker θ ⊔ (RingHom.ker θ).map (DeltaRing.frobenius p A) := by
    rwa [hφ']
  let Q : Prism.{u} p :=
    { ring := CommRingCat.of A
      ideal := RingHom.ker θ
      cartier := hcart
      complete := hc
      p_mem := hm'
      bounded := hb }
  refine ⟨Q, ?_, ⟨e⟩⟩
  change Function.Bijective (DeltaRing.frobenius p A)
  rwa [hφ']

private theorem derived (A : Type u) [CommRing A] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : A)}) A] (I : Ideal A)
    (hc : IsAdicComplete (I.map (Ideal.Quotient.mk (Ideal.span {(p : A)})))
      (A ⧸ Ideal.span {(p : A)})) (hreg : IsRegular (p : A)) :
    DerivedAdicCompleteness.IsCompleteRing A (completionIdeal p I) :=
  Telescope.complete_of_mod (p : A) I hc hreg

private theorem unit_case (P : Type u) [CommRing P] (p : ℕ) [Fact p.Prime]
    (hu : IsUnit (p : P)) (hc : IsAdicComplete (Ideal.span {(p : P)}) P) :
    ∃ Q : Prism.{u} p, Function.Bijective (DeltaRing.frobenius p Q.ring) ∧
      Nonempty (Q.Residue ≃+* P) := by
  have ht : Ideal.span {(p : P)} = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hu
  have : Subsingleton P := by
    refine ⟨fun x y => (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : P)})).mpr ?_⟩
    intro n
    rw [SModEq.sub_mem, ht, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  have hA : IsRegular (p : P) := isLeftRegular_iff_isRegular.mp fun _ _ _ => Subsingleton.elim _ _
  refine package P P p hA hA (RingHom.id P) Function.bijective_id
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (RingHom.id P) Function.surjective_id ?_ ?_ ?_
  · intro x
    exact (x.isPrime.ne_top (Subsingleton.elim _ _)).elim
  · apply derived
    · infer_instance
    · exact hA
  · exact Subsingleton.elim (p : P) 0 ▸ Ideal.zero_mem _

section Tilt

variable {P : Type u} [CommRing P] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : P)]
  [IsAdicComplete (Ideal.span {(p : P)}) P]

local notation "W" => WittVector p (PreTilt P p)

omit [IsAdicComplete (Ideal.span {(p : P)}) P] in
private theorem frob_surj (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p) :
    Function.Surjective (frobenius (ModP P p) p) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨Ideal.Quotient.mk _ y, ?_⟩
  rw [frobenius_def, ← map_pow]
  exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)).symm

private theorem tilt_root (π : P) (hπ : Associated (π ^ p) (p : P))
    (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p) :
    ∃ t : PreTilt P p, Associated (t.untiltRoot 1) π ∧ Associated t.untilt (p : P) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨t, ht⟩ := Perfection.coeff_surjective (frob_surj hsurj) 1
    (Ideal.Quotient.mk (Ideal.span {(p : P)}) π)
  have he : Ideal.Quotient.mk (Ideal.span {(p : P)}) (PreTilt.untiltRoot t 1) =
      Ideal.Quotient.mk _ π := (PreTilt.mk_untiltRoot t 1).trans ht
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  obtain ⟨b, hb⟩ := hπ.dvd
  have hj : π ∈ Ring.jacobson P := by
    have hrad : (Ring.jacobson P).IsRadical := by
      rw [← Ideal.jacobson_bot]; exact Ideal.isRadical_jacobson _
    exact hrad (show π ∈ (Ring.jacobson P).radical from
      ⟨p, IsAdicComplete.le_jacobson (Ideal.span {(p : P)})
        (Ideal.mem_span_singleton.mpr hπ.dvd')⟩)
  let z := π ^ (p - 2) * b * a
  have hu := Ring.mem_jacobson_iff.mp hj z
  have heq : PreTilt.untiltRoot t 1 = π * (π * z + 1) := by
    have he' : π * π * π ^ (p - 2) = π ^ p := by
      rw [← pow_two, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    rw [sub_eq_iff_eq_add.mp ha, hb]
    dsimp [z]
    linear_combination -(b * a) * he'
  have h : Associated (PreTilt.untiltRoot t 1) π := heq.symm ▸ associated_mul_unit_left _ _ hu
  refine ⟨t, h, ?_⟩
  have hh : Associated (PreTilt.untiltRoot t 1 ^ p) (π ^ p) := by
    obtain ⟨u, hu⟩ := h
    exact ⟨u ^ p, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
  rw [show PreTilt.untiltRoot t 1 ^ p = PreTilt.untilt t from
    PreTilt.untiltRoot_succ_pow (q := p) (R := P) t 0] at hh
  exact hh.trans hπ

private theorem tilt_div (π : P) (hreg : IsRegular (p : P))
    (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p)
    (hker : ∀ x : P, (p : P) ∣ x ^ p → π ∣ x)
    (t : PreTilt P p) (ht : Associated (t.untiltRoot 1) π) (ht₀ : Associated t.untilt (p : P))
    (x : PreTilt P p) (hx : PreTilt.coeff 0 x = 0) : t ∣ x := by
  have hp := (Fact.out : p.Prime)
  have htdiv (n : ℕ) : t.untiltRoot (n + 1) ∣ π := by
    induction n with
    | zero => exact ht.dvd
    | succ n ih =>
      refine dvd_trans ?_ ih
      rw [← t.untiltRoot_succ_pow (n + 1)]
      exact dvd_pow_self _ hp.ne_zero
  have hdiv (n : ℕ) : t.untiltRoot n ∣ x.untiltRoot n := by
    induction n with
    | zero =>
      apply ht₀.dvd.trans
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [PreTilt.mk_untiltRoot, hx]
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨b, hb⟩ := hsurj z
      let a := t.untiltRoot (n + 1) * b
      have hd : (p : P) ∣ (x.untiltRoot (n + 1) - a) ^ p := by
        let q := Ideal.Quotient.mk (Ideal.span {(p : P)})
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q (_ ^ p) = 0
        rw [map_pow, map_sub, sub_pow_char, ← map_pow, ← map_pow,
          PreTilt.untiltRoot_succ_pow, hz, show a = _ from rfl, mul_pow,
          PreTilt.untiltRoot_succ_pow, ← map_sub, ← mul_sub, map_mul]
        rw [show q (z - b ^ p) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hb), mul_zero]
      exact (dvd_iff_dvd_of_dvd_sub ((htdiv n).trans (hker _ hd))).mpr (dvd_mul_right _ b)
  choose a ha using hdiv
  have hreg' (n : ℕ) : IsLeftRegular (t.untiltRoot n) := by
    have h : t.untiltRoot n ∣ (p : P) := dvd_trans (dvd_pow_self _ (pow_ne_zero n hp.ne_zero))
      ((PreTilt.untilt_iterate_frobeniusEquiv_symm_pow t n).symm ▸ ht₀.dvd)
    obtain ⟨b, hb⟩ := h
    exact (show IsLeftRegular (b * t.untiltRoot n) by rw [mul_comm, ← hb]; exact hreg.left).of_mul
  let q := Ideal.Quotient.mk (Ideal.span {(p : P)})
  have hq (n : ℕ) : q (a (n + 1)) ^ p = q (a n) := by
    rw [← map_pow]
    apply congrArg q
    apply hreg' n
    change t.untiltRoot n * a (n + 1) ^ p = t.untiltRoot n * a n
    rw [← ha, ← t.untiltRoot_succ_pow n, ← mul_pow, ← ha, x.untiltRoot_succ_pow]
  let y : PreTilt P p := ⟨fun n => q (a n), hq⟩
  refine ⟨y, Perfection.ext fun n => ?_⟩
  change PreTilt.coeff n x = PreTilt.coeff n (t * y)
  rw [map_mul, ← PreTilt.mk_untiltRoot, ← PreTilt.mk_untiltRoot, ha, map_mul]
  rfl

private theorem theta_generator (hreg : IsRegular (p : P))
    (t : PreTilt P p) (ht : Associated t.untilt (p : P))
    (hd : ∀ x : PreTilt P p, PreTilt.coeff 0 x = 0 → t ∣ x)
    (hs : Function.Surjective (WittVector.fontaineTheta P p)) :
    ∃ ξ : W, RingHom.ker (WittVector.fontaineTheta P p) = Ideal.span {ξ} ∧
      WittVector.constantCoeff ξ = t := by
  obtain ⟨a, ha⟩ := ht.dvd'
  obtain ⟨b, rfl⟩ := hs a
  let ξ := WittVector.teichmuller p t - (p : W) * b
  have hξ : WittVector.constantCoeff ξ = t := by
    unfold ξ
    rw [map_sub, map_mul, map_natCast, CharP.cast_eq_zero (PreTilt P p) p, zero_mul, sub_zero]
    change (WittVector.teichmuller p t).coeff 0 = t
    rw [WittVector.teichmuller_coeff_zero]
  refine ⟨ξ, ?_, hξ⟩
  apply RingHom.ker_eq_span_singleton_of_isAdicComplete p _
    (fun _ h => hreg.left.mul_left_eq_zero_iff.mp h)
  · simp [ξ, ha]
  intro x hx
  obtain ⟨d, hd'⟩ := hd (x.coeff 0) (by rw [← WittVector.mk_fontaineTheta, hx, map_zero])
  let y := WittVector.teichmuller p d
  have he : x - ξ * y ∈ Ideal.span {(p : W)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul, hξ]
    change x.coeff 0 - t * (WittVector.teichmuller p d).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, hd', sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp he
  exact ⟨y, z, by rw [sub_eq_iff_eq_add.mp hz, add_comm]⟩

private theorem tilt_regular (hreg : IsRegular (p : P))
    (t : PreTilt P p) (ht : Associated t.untilt (p : P)) : IsRegular t := by
  have h₁ (n : ℕ) : IsLeftRegular (t.untiltRoot n) := by
    have h : t.untiltRoot n ∣ (p : P) := dvd_trans (dvd_pow_self _
      (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
      ((PreTilt.untilt_iterate_frobeniusEquiv_symm_pow t n).symm ▸ ht.dvd)
    obtain ⟨b, hb⟩ := h
    exact (show IsLeftRegular (b * t.untiltRoot n) by rw [mul_comm, ← hb]; exact hreg.left).of_mul
  apply isLeftRegular_iff_isRegular.mp
  intro a b h
  refine Perfection.ext fun n => ?_
  have e := congrArg (fun z : PreTilt P p => z.untiltRoot n) h
  change PreTilt.untiltRoot (t * a) n = PreTilt.untiltRoot (t * b) n at e
  have hmul (x y : PreTilt P p) : (x * y).untiltRoot n = x.untiltRoot n * y.untiltRoot n := by
    unfold PreTilt.untiltRoot
    have hiter (i : ℕ) : (frobeniusEquiv (PreTilt P p) p).symm^[i] (x * y) =
        (frobeniusEquiv (PreTilt P p) p).symm^[i] x *
          (frobeniusEquiv (PreTilt P p) p).symm^[i] y := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_mul,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hiter, map_mul]
  rw [hmul, hmul] at e
  change PreTilt.coeff n a = PreTilt.coeff n b
  rw [← PreTilt.mk_untiltRoot, ← PreTilt.mk_untiltRoot, h₁ n e]

private theorem witt_regular {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p]
    (ξ : WittVector p k) (ht : IsRegular (WittVector.constantCoeff ξ)) : IsRegular ξ := by
  apply isLeftRegular_iff_isRegular.mp
  intro a b h
  apply sub_eq_zero.mp
  have hz : ξ * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
  have hdiv (n : ℕ) (z : WittVector p k) (h : ξ * z = 0) : (p : WittVector p k) ^ n ∣ z := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      have he := congrArg WittVector.constantCoeff h
      rw [map_mul, map_zero, ht.left.mul_left_eq_zero_iff] at he
      have hm : z ∈ Ideal.span {(p : WittVector p k)} := by
        rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]; exact he
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hm
      have hy : ξ * y = 0 := WittVector.eq_zero_of_p_mul_eq_zero _ (by
        rw [mul_assoc, mul_comm y]; exact h)
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih y hy)
  apply IsHausdorff.haus' (I := Ideal.span {(p : WittVector p k)})
  intro n
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hdiv n _ hz

omit [Fact p.Prime] [Fact ¬IsUnit (p : P)] in
private theorem unit_perturb (u z : P) (hu : IsUnit u) : IsUnit (u + (p : P) * z) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hj := IsAdicComplete.le_jacobson (Ideal.span {(p : P)}) (Ideal.mem_span_singleton_self _)
  have h := Ring.mem_jacobson_iff.mp hj (z * v)
  apply isUnit_of_mul_isUnit_left (y := v)
  rwa [add_mul, hv, mul_assoc, add_comm]

private theorem theta_p_mem (t : PreTilt P p) (ht : Associated t.untilt (p : P))
    (hs : Function.Surjective (WittVector.fontaineTheta P p)) :
    let I := RingHom.ker (WittVector.fontaineTheta P p)
    (p : W) ∈ I ⊔ I.map WittVector.frobenius := by
  let θ := WittVector.fontaineTheta P p
  obtain ⟨u, hu⟩ := ht.symm
  obtain ⟨b, hb⟩ := hs u.val
  let ξ := WittVector.teichmuller p t - (p : W) * b
  have hξ : ξ ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker]
    simp only [θ, ξ, map_sub, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast, hb,
      hu, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (WittVector.frobenius_sub_pow_mem_span b)
  have hp := (Fact.out : p.Prime)
  let d := (p : P) ^ (p - 2) * u.val ^ p - θ z
  let w := -(u.val ^ p) + (p : P) * d
  have hw : IsUnit w := unit_perturb _ _ (u.isUnit.pow p).neg
  have he : θ (WittVector.frobenius ξ) = (p : P) * w := by
    have hpow : (p : P) ^ p = (p : P) * p * (p : P) ^ (p - 2) := by
      rw [← pow_two, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    have hφ : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def]
    unfold ξ
    rw [map_sub, hφ, map_mul, map_natCast, sub_eq_iff_eq_add.mp hz, map_sub, map_mul,
      map_natCast, map_add, map_mul, map_natCast, map_pow]
    unfold w d θ
    rw [map_pow, WittVector.fontaineTheta_teichmuller, ← hu, mul_pow,
      map_pow (WittVector.fontaineTheta P p) b, hb, hpow]
    ring
  obtain ⟨v, hv⟩ := hw.exists_right_inv
  obtain ⟨a, ha⟩ := hs v
  let x := WittVector.frobenius ξ * a
  have hx : (p : W) - x ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, show x = _ from rfl, map_mul, he,
      show θ a = v from ha, mul_assoc, hv, mul_one, sub_self]
  exact Submodule.mem_sup.mpr ⟨_, hx, x, Ideal.mul_mem_right a _
    (Ideal.mem_map_of_mem WittVector.frobenius hξ), sub_add_cancel _ _⟩

omit [IsAdicComplete (Ideal.span {(p : P)}) P] in
private theorem tilt_complete (t : PreTilt P p) (ht : PreTilt.coeff 0 t = 0)
    (hd : ∀ x : PreTilt P p, PreTilt.coeff 0 x = 0 → t ∣ x) :
    IsAdicComplete (Ideal.span {t}) (PreTilt P p) := by
  let T := PreTilt P p
  let J := Ideal.span {t}
  have he (x : T) (n : ℕ) : PreTilt.coeff n (x ^ (p ^ n)) = PreTilt.coeff 0 x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, map_pow, PreTilt.coeff_pow_p, ih]
  have hiff (x y : T) (n : ℕ) :
      x ≡ y [SMOD (J ^ (p ^ n) • ⊤ : Submodule T T)] ↔ PreTilt.coeff n x = PreTilt.coeff n y := by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← sub_eq_zero, ← map_sub]
    constructor
    · rintro ⟨z, hz⟩
      rw [hz, map_mul, he, ht, zero_mul]
    · intro h
      obtain ⟨z, hz⟩ := (bijective_iterateFrobenius T p n).2 (x - y)
      rw [iterateFrobenius_def] at hz
      rw [← hz, he] at h
      rw [← hz]
      exact pow_dvd_pow_of_dvd (hd z h) _
  rw [isAdicComplete_iff]
  refine ⟨⟨fun x hx => Perfection.ext fun n => (hiff x 0 n).mp (hx _)⟩, ⟨?_⟩⟩
  intro a ha
  let b (n : ℕ) := PreTilt.coeff n (a (p ^ n))
  have hb (n : ℕ) : b (n + 1) ^ p = b n := by
    unfold b
    rw [PreTilt.coeff_pow_p]
    exact ((hiff _ _ n).mp (ha (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.le_succ n)))).symm
  let z : T := ⟨b, hb⟩
  refine ⟨z, fun n => ?_⟩
  have hn : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have eq : a (p ^ n) ≡ z [SMOD (J ^ (p ^ n) • ⊤ : Submodule T T)] :=
    (hiff _ _ n).mpr rfl
  exact (ha hn).trans (eq.mono (Submodule.pow_smul_top_le J T hn))

private theorem theta_complete (t : PreTilt P p) (ht : Associated t.untilt (p : P))
    (hd : ∀ x : PreTilt P p, PreTilt.coeff 0 x = 0 → t ∣ x)
    (ξ : W) (hξ : WittVector.constantCoeff ξ = t) :
    IsAdicComplete ((Ideal.span {ξ}).map (Ideal.Quotient.mk (Ideal.span {(p : W)})))
      (W ⧸ Ideal.span {(p : W)}) := by
  have h₀ : PreTilt.coeff 0 t = 0 := by
    rw [← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ht.dvd'
  let c : W →+* PreTilt P p := WittVector.constantCoeff
  have hc : Function.Surjective c := WittVector.constantCoeff_surjective p
  rw [← WittVector.ker_constantCoeff (p := p) (k := PreTilt P p)]
  let e := RingHom.quotientKerEquivOfSurjective hc
  rw [← IsAdicComplete.congr_ringEquiv _ e, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton]
  have he : e (Ideal.Quotient.mk (RingHom.ker c) ξ) = t := hξ
  rw [he]
  exact tilt_complete t h₀ hd

private theorem theta_ideal (π : P) (hπ : Associated (π ^ p) (p : P))
    (hreg : IsRegular (p : P)) (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p)
    (hker : ∀ x : P, (p : P) ∣ x ^ p → π ∣ x) :
    let I := RingHom.ker (WittVector.fontaineTheta P p)
    IsCartierIdeal I ∧ (p : W) ∈ I ⊔ I.map WittVector.frobenius ∧
      IsAdicComplete (I.map (Ideal.Quotient.mk (Ideal.span {(p : W)})))
        (W ⧸ Ideal.span {(p : W)}) := by
  obtain ⟨t, ht₁, ht₀⟩ := tilt_root π hπ hsurj
  obtain ⟨ξ, he, hξ⟩ := theta_generator hreg t ht₀
    (tilt_div π hreg hsurj hker t ht₁ ht₀) (surjective_fontaineTheta (frob_surj hsurj))
  have hr : IsRegular ξ := witt_regular ξ (hξ.symm ▸ tilt_regular hreg t ht₀)
  have hp_mem := theta_p_mem t ht₀ (surjective_fontaineTheta (frob_surj hsurj))
  dsimp only at hp_mem ⊢
  rw [he] at hp_mem ⊢
  refine ⟨?_, hp_mem, theta_complete t ht₀ (tilt_div π hreg hsurj hker t ht₁ ht₀) ξ hξ⟩
  intro x
  let A := Localization.Away (1 : W)
  have : Module.Flat W A := IsLocalization.flat A (Submonoid.powers (1 : W))
  refine ⟨1, x.isPrime.one_notMem, algebraMap W A ξ, isLeftRegular_iff_isRegular.mp ?_, ?_⟩
  · exact IsSMulRegular.of_flat (R := W) (S := A) (x := ξ) hr.left
  · rw [Ideal.map_span, Set.image_singleton]

end Tilt

end PerfectPrism

/-- A perfectoid ring, up to a unit in the root of `p`, is the residue ring of a perfect prism. -/
public theorem exists_perfectPrism (P : Type u) [CommRing P] (p : ℕ) [Fact p.Prime] (π : P)
    (hπ : Associated (π ^ p) (p : P)) (hreg : IsRegular (p : P))
    (hc : IsAdicComplete (Ideal.span {(p : P)}) P) (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p)
    (hker : ∀ x : P, (p : P) ∣ x ^ p → π ∣ x) :
    ∃ Q : Prism.{u} p, Function.Bijective (DeltaRing.frobenius p Q.ring) ∧
      Nonempty (Q.Residue ≃+* P) := by
  by_cases hu : IsUnit (p : P)
  · exact PerfectPrism.unit_case P p hu hc
  have : Fact ¬IsUnit (p : P) := ⟨hu⟩
  let A := WittVector p (PreTilt P p)
  have hA : IsRegular (p : A) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y h
    apply sub_eq_zero.mp
    apply WittVector.eq_zero_of_p_mul_eq_zero
    rw [mul_comm, mul_sub, sub_eq_zero]
    exact h
  have hF : Function.Surjective (frobenius (ModP P p) p) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hsurj x
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [frobenius_def, ← map_pow]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)).symm
  obtain ⟨hcart, hm, ht⟩ := PerfectPrism.theta_ideal π hπ hreg hsurj hker
  exact PerfectPrism.package P A p hreg hA WittVector.frobenius
    (WittVector.frobenius_bijective _ _)
    (fun x => Ideal.mem_span_singleton.mp (WittVector.frobenius_sub_pow_mem_span x))
    (WittVector.fontaineTheta P p) (surjective_fontaineTheta hF) hcart
    (PerfectPrism.derived A p _ ht hA) hm

end DirectSummandAux.Internal
