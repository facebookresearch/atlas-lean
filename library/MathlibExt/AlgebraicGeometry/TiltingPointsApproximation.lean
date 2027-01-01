/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineAdicSpectraValuation
public import MathlibExt.AlgebraicGeometry.IntegralTiltTheta
import MathlibExt.RingTheory.Valuation.PerfectResidue
import MathlibExt.RingTheory.WittVector.PrimitiveValuation

/-!
# The approximation lemma for perfectoid pairs

Let `P` be a perfectoid pair with a tilt model, let `v` be a point of its adic spectrum and let
`♯ : A°♭ → A°` be the multiplicative map from the integral tilt. We prove:

* `a ↦ v(a♯)` is a valuation on the integral tilt (`sharpValuation`);
* if the coefficients of `x ∈ W(A°♭)` satisfy `v(xᵢ♯) ≤ v(b♯)^{pⁱ}` for all `i`, then
  `v(θ(x)) ≤ v(b♯)`, where `θ` is Fontaine's map;
* the approximation lemma: for a suitable pseudouniformizer `π♯`, every `f` in the plus ring and
  every `n` there is an element `a` of the integral tilt such that at every point `v` either
  `v(f) = v(a♯)`, or both values are at most `v(π♯)ⁿ`
  (`TiltModel.exists_forall_valuation_eq_or_le`).

Reference: P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012); arXiv:1111.4914v1,
Corollary 6.7(i), pp. 34–35, proves an approximation of this kind over a perfectoid field. The proof
here is a different one: it applies the operator `WittVector.primitiveStep` to a Witt vector over
`f`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.IntegralTiltModels

open Filter Ideal WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair
open AffineAdicSpectra

variable {p : ℕ} [hp : Fact p.Prime] {P : PerfectoidPair p} [D : IntegralInput p P]
  (v : P.toHuberPair.Space)

/-- Modulo `pⁿ⁺¹`, the element `(a + b)♯` is the `pⁿ`-th power of the sum of the `n`-th components
of `a` and `b`. -/
private theorem coe_untilt_add_sub_mem (a b : IntegralRing p P) (n : ℕ) : ∃ r ∈ P.powerbounded,
    sharp p P (a + b) = ((a.untiltRoot n : P.powerbounded) + (b.untiltRoot n : P.powerbounded) :
      P.ring) ^ p ^ n + (p : P.ring) ^ (n + 1) * r := by
  have h := Perfection.teichmuller_sModEq (p := p) (I := Ideal.span {(p : P.powerbounded)})
    (x := a + b) (y := a.untiltRoot n + b.untiltRoot n) (n := n) (by
      rw [map_add, PreTilt.mk_untiltRoot, PreTilt.mk_untiltRoot]
      exact (map_add (PreTilt.coeff n) a b).symm)
  rw [SModEq.sub_mem, span_singleton_pow, mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  refine ⟨r, r.2, ?_⟩
  have h2 := congrArg (Subtype.val : P.powerbounded → P.ring) (sub_eq_iff_eq_add.mp hr)
  change sharp p P (a + b) = _ at h2
  rw [h2, add_comm]
  rfl

private theorem valuation_untiltRoot_pow (a : IntegralRing p P) (n : ℕ) :
    v.1.valuation ((a.untiltRoot n : P.powerbounded) : P.ring) ^ p ^ n =
      v.1.valuation (sharp p P a) := by
  rw [← map_pow, ← Subring.coe_pow, PreTilt.untiltRoot,
    PreTilt.untilt_iterate_frobeniusEquiv_symm_pow]
  rfl

/-- The function `a ↦ v(a♯)` on the integral tilt satisfies the strong triangle inequality. -/
private theorem valuation_sharp_add_le (a b : IntegralRing p P) :
    v.1.valuation (sharp p P (a + b)) ≤
      max (v.1.valuation (sharp p P a)) (v.1.valuation (sharp p P b)) := by
  by_contra! h
  obtain ⟨n, hn⟩ := (tendsto_add_atTop_nat 1 |>.eventually
    (eventually_forall_valuation_pow_mul_lt v P.p_nilpotent
      (ne_of_gt (lt_of_le_of_lt zero_le h)))).exists
  obtain ⟨r, hr, hab⟩ := coe_untilt_add_sub_mem a b n
  refine lt_irrefl (v.1.valuation (sharp p P (a + b))) ?_
  conv_lhs => rw [hab]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ (hn r hr))
  refine lt_of_le_of_lt ?_ h
  rw [map_pow]
  calc _ ≤ (max (v.1.valuation ((a.untiltRoot n : P.powerbounded) : P.ring))
        (v.1.valuation ((b.untiltRoot n : P.powerbounded) : P.ring))) ^ p ^ n :=
      pow_le_pow_left' (Valuation.map_add _ _ _) _
    _ ≤ _ := by
      rcases le_total (v.1.valuation ((a.untiltRoot n : P.powerbounded) : P.ring))
        (v.1.valuation ((b.untiltRoot n : P.powerbounded) : P.ring)) with h1 | h1
      · rw [max_eq_right h1, valuation_untiltRoot_pow]
        exact le_max_right _ _
      · rw [max_eq_left h1, valuation_untiltRoot_pow]
        exact le_max_left _ _

/-- For a point `v` of the adic spectrum of a perfectoid pair, the valuation `a ↦ v(a♯)` on the
integral tilt. -/
noncomputable def sharpValuation :
    letI := v.1.relation
    Valuation (IntegralRing p P) (ValuativeRel.ValueGroupWithZero P.ring) :=
  letI := v.1.relation
  { toFun a := v.1.valuation (sharp p P a)
    map_zero' := by rw [sharp_zero, map_zero]
    map_one' := by rw [sharp_one, map_one]
    map_mul' a b := by rw [sharp_mul, map_mul]
    map_add_le_max' := by exact valuation_sharp_add_le v }

/-- The valuation `sharpValuation v` on the integral tilt of a perfectoid pair takes the value
`v(a♯)` at `a`. -/
theorem sharpValuation_apply (a : IntegralRing p P) :
    sharpValuation v a = v.1.valuation (sharp p P a) := rfl

/-- If the coefficients of a Witt vector `x` satisfy `v(xᵢ♯) ≤ v(b♯)^{pⁱ}`, then the image of `x`
under Fontaine's map has value at most `v(b♯)`. -/
private theorem valuation_theta_le {x : WittVector p (IntegralRing p P)} {b : IntegralRing p P}
    (h : ∀ i, v.1.valuation (sharp p P (x.coeff i)) ≤ v.1.valuation (sharp p P b) ^ p ^ i) :
    v.1.valuation (theta P x : P.ring) ≤ v.1.valuation (sharp p P b) := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := (tendsto_add_atTop_nat 1 |>.eventually
    (eventually_forall_valuation_pow_mul_lt v P.p_nilpotent
      (ne_of_gt (lt_of_le_of_lt zero_le hlt)))).exists
  obtain ⟨c, hc⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
  have hp1 : v.1.valuation (p : P.ring) ≤ 1 := (valuation_lt_one v P.p_nilpotent).le
  -- `θ(x)` is the sum of the first terms of the Teichmüller expansion and a small rest
  have hx : (theta P x : P.ring) = ∑ i ∈ Finset.Iic n, (((x.coeff i).untiltRoot i :
      P.powerbounded) : P.ring) * (p : P.ring) ^ i + (p : P.ring) ^ (n + 1) * theta P c := by
    let θ : WittVector p (IntegralRing p P) →+* P.ring := P.powerbounded.subtype.comp (theta P)
    have h1 := congrArg θ (sub_eq_iff_eq_add.mp hc)
    rw [map_add, map_sum, map_mul, map_pow, map_natCast, add_comm] at h1
    refine h1.trans (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_mul, map_pow, map_natCast]
    congr 1
    refine (congrArg Subtype.val (fontaineTheta_teichmuller _)).trans ?_
    rw [RingAut.coe_pow]
    rfl
  refine lt_irrefl (v.1.valuation (theta P x : P.ring)) ?_
  conv_lhs => rw [hx]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ (hn _ (theta P c).2))
  refine lt_of_le_of_lt (Valuation.map_sum_le _ fun i _ => ?_) hlt
  rw [map_mul, map_pow]
  refine (mul_le_of_le_one_right' (pow_le_one' hp1 i)).trans ?_
  refine (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero i hp.out.ne_zero)).mp ?_
  rw [valuation_untiltRoot_pow]
  exact h i

namespace TiltModel

variable (M : TiltModel p P)

/-- Let `π` be an element of the integral tilt of a perfectoid pair with a tilt model such that `π♯`
is topologically nilpotent. Then `(π a)♯` lies in the plus ring for every `a` in the integral tilt,
that is, `π a` lies in the subring `TiltModel.integralPlus`. -/
theorem mul_mem_integralPlus {π : IntegralRing p P} (hπ : IsTopologicallyNilpotent (sharp p P π))
    (a : IntegralRing p P) : π * a ∈ M.integralPlus := by
  rw [mem_integralPlus, sharp_mul]
  exact P.mem_plus_of_isTopologicallyNilpotent
    (isTopologicallyNilpotent_mul hπ (sharp_mem_powerbounded a))

/-- **Approximation lemma.** Let `B⁺` be the subring of the elements `a` of the integral tilt of a
perfectoid pair with a tilt model such that `a♯` lies in the plus ring (`TiltModel.integralPlus`).
Let `π ∈ B⁺` and `α ∈ W(B⁺)` be such that `π♯` is a pseudouniformizer and `p + [π]α` lies in the
kernel of Fontaine's map. For every element `f` of the plus ring and every `n` there is an `a ∈ B⁺`
such that at every point `v` of the adic spectrum either `v(f) = v(a♯)`, or both `v(f)` and `v(a♯)`
are at most `v(π♯)ⁿ`. -/
theorem exists_forall_valuation_eq_or_le {π : M.integralPlus} {α : WittVector p M.integralPlus}
    (hπ : IsPseudouniformizer (sharp p P π.1))
    (h : theta P (p + teichmuller p π.1 * WittVector.map M.integralPlus.subtype α) = 0)
    {f : P.ring} (hf : f ∈ P.plus) (n : ℕ) : ∃ a ∈ M.integralPlus, ∀ v : P.toHuberPair.Space,
      v.1.valuation f = v.1.valuation (sharp p P a) ∨
        (v.1.valuation f ≤ v.1.valuation (sharp p P π.1) ^ n ∧
          v.1.valuation (sharp p P a) ≤ v.1.valuation (sharp p P π.1) ^ n) := by
  obtain ⟨x, hx⟩ := (M.mem_plus_iff (r := ⟨f, P.plus_bound hf⟩)).mp hf
  let incl : WittVector p M.integralPlus →+* WittVector p (IntegralRing p P) :=
    WittVector.map M.integralPlus.subtype
  -- `n` steps do not change the image under Fontaine's map
  set y := (primitiveStep π α)^[n] x with hy
  have hfy : f = theta P (incl y) := by
    have h1 := sub_iterate_primitiveStep_mem π α x n
    obtain ⟨z, hz⟩ := mem_span_singleton.mp h1
    have h2 := congrArg (fun w => theta P (incl w)) hz
    simp only [map_sub, map_mul, map_add, map_natCast] at h2
    rw [map_teichmuller] at h2
    have h3 : theta P (p + teichmuller p π.1 * WittVector.map M.integralPlus.subtype α) =
        p + theta P (teichmuller p (M.integralPlus.subtype π)) * theta P (incl α) := by
      rw [map_add, map_mul, map_natCast]
      rfl
    rw [← h3, h, zero_mul, sub_eq_zero] at h2
    rw [← h2]
    exact (congrArg Subtype.val hx).symm
  refine ⟨(y.coeff 0).1, (y.coeff 0).2, fun v => ?_⟩
  have hπ0 : sharpValuation v π.1 ≠ 0 := (hπ.isUnit.map v.1.valuation).ne_zero
  -- the valuation ring of the residue field
  obtain ⟨V, _, _, _, _, _, ρ, hρ, -⟩ := (sharpValuation v).exists_perfect_valuationRing
    (p := p) M.integralPlus (fun a ha => valuation_le_one v (M.mem_integralPlus.mp ha)) hπ0
    (M.mul_mem_integralPlus hπ.isTopologicallyNilpotent)
  have hρπ : ¬IsUnit (ρ π) := fun hu => by
    have h1 := (hρ π 1).mp (hu.dvd)
    refine absurd (valuation_lt_one v hπ.isTopologicallyNilpotent) (not_lt.mpr ?_)
    rw [Subring.coe_one, map_one] at h1
    exact h1
  -- divisibility in the Witt vectors of `V` bounds the values
  have hbound : ∀ {w : WittVector p M.integralPlus} {b : M.integralPlus},
      teichmuller p (ρ b) ∣ WittVector.map ρ w →
        v.1.valuation (theta P (incl w) : P.ring) ≤ v.1.valuation (sharp p P b.1) :=
      fun {w b} hw => by
    refine valuation_theta_le v fun i => ?_
    have h1 := teichmuller_dvd_iff.mp hw i
    rw [map_coeff, ← map_pow, hρ, Subring.coe_pow, map_pow] at h1
    exact h1
  have hmap : WittVector.map ρ y =
      (primitiveStep (ρ π) (WittVector.map ρ α))^[n] (WittVector.map ρ x) := by
    rw [hy]
    exact (Function.Semiconj.iterate_right (f := WittVector.map ρ)
      (map_primitiveStep ρ π α) n) x
  rcases dvd_iterate_primitiveStep hρπ (WittVector.map ρ α) (WittVector.map ρ x) n with h1 | h1
  · rw [← hmap, map_coeff] at h1
    left
    refine le_antisymm (hfy ▸ hbound h1) (not_lt.mp fun hlt => ?_)
    -- the remainder of `y = [y₀] + p z` has smaller value than `y₀♯`
    have hyz := eq_teichmuller_add_p_mul_teichTail y
    have h2 : teichmuller p (ρ (y.coeff 0)) ∣ WittVector.map ρ (teichTail y) := by
      rw [← teichmuller_dvd_p_mul_iff]
      have h3 := congrArg (WittVector.map ρ) hyz
      rw [map_add, map_teichmuller, map_mul, map_natCast] at h3
      rw [h3] at h1
      exact (dvd_add_right dvd_rfl).mp h1
    have h4 : sharp p P (y.coeff 0).1 = f - p * (theta P (incl (teichTail y)) : P.ring) := by
      have h5 := congrArg (fun w => (theta P (incl w) : P.ring)) hyz
      simp only [map_add, map_mul, map_natCast] at h5
      rw [map_teichmuller, Subring.coe_add, fontaineTheta_teichmuller, ← hfy] at h5
      rw [h5]
      exact (add_sub_cancel_right _ _).symm
    refine lt_irrefl (v.1.valuation (sharp p P (y.coeff 0).1)) ?_
    conv_lhs => rw [h4]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt hlt ?_)
    rw [map_mul]
    calc _ ≤ v.1.valuation (p : P.ring) * v.1.valuation (sharp p P (y.coeff 0).1) :=
          mul_le_mul_right (hbound h2) _
      _ < v.1.valuation (sharp p P (y.coeff 0).1) :=
          mul_lt_of_lt_one_left (lt_of_le_of_lt zero_le hlt) (valuation_lt_one v P.p_nilpotent)
  · rw [← hmap, ← map_pow, ← map_pow] at h1
    right
    have h2 := hbound h1
    have h3 := teichmuller_dvd_iff.mp h1 0
    rw [pow_zero, pow_one, map_coeff, hρ] at h3
    rw [Subring.coe_pow, sharp_pow, map_pow] at h2
    rw [Subring.coe_pow, map_pow] at h3
    exact ⟨hfy ▸ h2, h3⟩

end TiltModel

end MathlibExt.AlgebraicGeometry.IntegralTiltModels
