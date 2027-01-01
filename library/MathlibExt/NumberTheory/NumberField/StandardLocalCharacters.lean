/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Complex
public import MathlibExt.NumberTheory.NumberField.Completion.FiniteLiesOverInstances
public import MathlibExt.NumberTheory.NumberField.Completion.FiniteLiesOverRamificationIndex
public import MathlibExt.NumberTheory.PadicCircleCharacters
public import Mathlib.RingTheory.DedekindDomain.Different
import MathlibExt.NumberTheory.NumberField.AdeleLocallyCompact
import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
import Mathlib.Tactic

/-!
# Standard additive characters at the places of a number field

At a finite place the rational character uses the positive exponential. At infinity it uses the
negative exponential. Pullback by the local trace gives the character of the completion.
-/

noncomputable section

namespace NumberField.LocalCharacter

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField NumberField.LiesOver nonZeroDivisors

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The rational $p$-adic character.** At $u/p^n$ with $u\in\mathbb Z_p$, the value is
$\exp(2\pi i r/p^n)$, where $r$ represents the residue of $u$ modulo $p^n$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
public def padic : AddChar ℚ_[p] Circle :=
  (MathlibExt.NumberTheory.padic_circle_characters p).choose

private theorem padic_residue (n : ℕ) (u : ℤ_[p]) :
    padic p ((u : ℚ_[p]) / (p : ℚ_[p]) ^ n) = ZMod.toCircle (PadicInt.toZModPow n u) :=
  (MathlibExt.NumberTheory.padic_circle_characters p).choose_spec.2.1 n u

private theorem padic_continuous : Continuous (padic p) :=
  (MathlibExt.NumberTheory.padic_circle_characters p).choose_spec.1

private theorem representation (x : ℚ_[p]) :
    ∃ (n : ℕ) (u : ℤ_[p]), x = (u : ℚ_[p]) / (p : ℚ_[p]) ^ n := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  let n := (-x.valuation).toNat
  have hn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hu : ‖x * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul hx hn, Padic.valuation_pow,
      Padic.valuation_p, mul_one]
    dsimp [n]
    omega
  exact ⟨n, ⟨_, hu⟩, (mul_div_cancel_right₀ x hn).symm⟩

variable {p} in
private theorem padic_kernel {x : ℚ_[p]} : padic p x = 1 ↔ x ∈ PadicInt.subring p := by
  constructor
  · obtain ⟨n, u, rfl⟩ := representation p x
    intro h
    have hz : PadicInt.toZModPow n u = 0 := ZMod.injective_toCircle <| by
      rw [← padic_residue, h, AddChar.map_zero_eq_one]
    have hd : (p : ℤ_[p]) ^ n ∣ u := by
      apply Ideal.mem_span_singleton.mp
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact hz
    obtain ⟨b, hb⟩ := hd
    have hn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [hb, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, mul_div_cancel_left₀ _ hn]
    exact b.property
  · intro hx
    let u : ℤ_[p] := ⟨x, hx⟩
    have hzero : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    simpa only [pow_zero, div_one, show PadicInt.toZModPow 0 u = 0 from Subsingleton.elim ..,
      AddChar.map_zero_eq_one] using padic_residue p 0 u

private theorem padic_generator (n : ℕ) :
    (padic p (1 / (p : ℚ_[p]) ^ n) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n) := by
  have h := congrArg Subtype.val (padic_residue p n 1)
  rw [PadicInt.coe_one, map_one] at h
  exact h.trans (by simpa only [Nat.cast_one, Nat.cast_pow, mul_one] using
    (ZMod.toCircle_natCast (N := p ^ n) 1))

variable {p} in
/-- **Normalization and uniqueness at a rational prime.** Among additive characters of
$\mathbb Q_p$ into the unit circle, exactly $\psi_p$ is continuous, has kernel $\mathbb Z_p$,
and sends $p^{-n}$ to $\exp(2\pi i/p^n)$ for every $n\ge 0$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
public theorem padic_characterization {χ : AddChar ℚ_[p] Circle} :
    (Continuous χ ∧ (∀ x, χ x = 1 ↔ x ∈ PadicInt.subring p) ∧
      ∀ n : ℕ, (χ (1 / (p : ℚ_[p]) ^ n) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n)) ↔ χ = padic p := by
  constructor
  · rintro ⟨hc, -, hg⟩
    apply AddChar.ext
    intro x
    obtain ⟨n, u, rfl⟩ := representation p x
    let t : ℚ_[p] := 1 / (p : ℚ_[p]) ^ n
    have ht : χ t = padic p t := Subtype.ext ((hg n).trans (padic_generator p n).symm)
    have hscale : Continuous (fun z : ℤ_[p] ↦ (z : ℚ_[p]) / (p : ℚ_[p]) ^ n) :=
      continuous_subtype_val.div_const _
    apply congr_fun (PadicInt.denseRange_natCast.equalizer (hc.comp hscale)
      ((padic_continuous p).comp hscale) _) u
    funext k
    change χ (((k : ℤ_[p]) : ℚ_[p]) / _) = padic p (((k : ℤ_[p]) : ℚ_[p]) / _)
    have hk : ((k : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n = k • t := by
      simp [t, nsmul_eq_mul, div_eq_mul_inv]
    rw [hk, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, ht]
  · rintro rfl
    exact ⟨padic_continuous p, fun _ ↦ padic_kernel, padic_generator p⟩

private theorem pullback_ne_one {G H : Type*} [AddMonoid G] [AddMonoid H] (χ : AddChar H Circle)
    (hχ : χ ≠ 1) (f : G →+ H) (hf : Function.Surjective f) : χ.compAddMonoidHom f ≠ 1 := by
  intro h
  apply hχ
  apply AddChar.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact DFunLike.congr_fun h x

/-- **The archimedean trace character.** On a finite real field extension $F$, put
$\psi_F(x)=\exp(-2\pi i\operatorname{Tr}_{F/\mathbb R}(x))$. In particular this is
$\exp(-2\pi i x)$ on $\mathbb R$ and $\exp(-4\pi i\operatorname{Re}x)$ on $\mathbb C$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
@[expose] public def archimedean (L : Type*) [Field L] [Algebra ℝ L] : AddChar L Circle :=
  Real.fourierChar⁻¹.compAddMonoidHom (Algebra.trace ℝ L).toAddMonoidHom

private theorem archimedean_ne_one (L : Type*) [Field L] [Algebra ℝ L] [FiniteDimensional ℝ L] :
    archimedean L ≠ 1 :=
  pullback_ne_one _ (by simpa using Real.fourierChar_ne_one) _ (Algebra.trace_surjective ℝ L)

private theorem archimedean_continuous (L : Type*) [NormedField L] [NormedAlgebra ℝ L]
    [FiniteDimensional ℝ L] : Continuous (archimedean L) :=
  (Real.continuous_fourierChar.comp continuous_neg).comp
    (Algebra.trace ℝ L).continuous_of_finiteDimensional

section Infinite

open InfinitePlace.Completion

variable {K : Type*} [Field K] (v : InfinitePlace K)

/-- **The character of an infinite completion.** If $\sigma_v$ identifies $K_v$ with $F=\mathbb R$
or $\mathbb C$, put $\psi_v(x)=\exp(-2\pi i\operatorname{Tr}_{F/\mathbb R}(\sigma_v x))$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
public def infinite : AddChar v.Completion Circle := by
  classical
  exact if h : v.IsReal then (archimedean ℝ).compAddMonoidHom
    (extensionEmbeddingOfIsReal h).toAddMonoidHom
  else (archimedean ℂ).compAddMonoidHom (extensionEmbedding v).toAddMonoidHom

/-- **Standard character at infinity.** The additive character of $K_v$ is continuous and
nontrivial. Its value at $x$ is $\exp(-2\pi i m_v\operatorname{Re}(\sigma_v x))$, where
$m_v=1$ at a real place and $m_v=2$ at a complex place: the complex trace is twice the real part.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
private theorem infinite_spec : Continuous (infinite v) ∧ infinite v ≠ 1 ∧
    ∀ x, infinite v x = Real.fourierChar (-(v.mult * (extensionEmbedding v x).re)) := by
  classical
  by_cases hv : v.IsReal
  · rw [infinite, dite_eq_left hv]
    constructor
    · change Continuous (fun x : v.Completion ↦ archimedean ℝ (extensionEmbeddingOfIsReal hv x))
      exact (archimedean_continuous ℝ).comp (isometry_extensionEmbeddingOfIsReal hv).continuous
    refine ⟨pullback_ne_one (archimedean ℝ) (archimedean_ne_one ℝ)
      (extensionEmbeddingOfIsReal hv).toAddMonoidHom (surjective_extensionEmbeddingOfIsReal hv), ?_⟩
    intro x
    change Real.fourierChar (-(Algebra.trace ℝ ℝ (extensionEmbeddingOfIsReal hv x))) = _
    rw [Algebra.trace_self_apply, ← extensionEmbeddingOfIsReal_apply hv x, Complex.ofReal_re,
      InfinitePlace.mult_isReal ⟨v, hv⟩]
    simp
  · rw [infinite, dite_eq_right hv]
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hv
    constructor
    · change Continuous (fun x : v.Completion ↦ archimedean ℂ (extensionEmbedding v x))
      exact (archimedean_continuous ℂ).comp (isometry_extensionEmbedding v).continuous
    refine ⟨pullback_ne_one (archimedean ℂ) (archimedean_ne_one ℂ)
      (extensionEmbedding v).toAddMonoidHom (surjective_extensionEmbedding_of_isComplex hc), ?_⟩
    intro x
    change Real.fourierChar (-(Algebra.trace ℝ ℂ (extensionEmbedding v x))) = _
    rw [Algebra.trace_complex_apply, InfinitePlace.mult_isComplex ⟨v, hc⟩]
    norm_num

end Infinite

section Finite

open Rat.HeightOneSpectrum
open scoped Valued

variable {K : Type*} [Field K] [NumberField K]
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]

local notation "E" => v.adicCompletion ℚ
local notation "F" => w.adicCompletion K
local notation "A" => v.adicCompletionIntegers ℚ
local notation "B" => w.adicCompletionIntegers K

private local instance instPrimeFact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

/-- **The character of a finite completion.** Let $w$ lie above the rational place $v$ at $p$.
Identifying $E=\mathbb Q_v$ with $\mathbb Q_p$, put
$\psi_w(x)=\psi_p(\operatorname{Tr}_{K_w/E}(x))$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
@[expose] public def finite : AddChar F Circle :=
  let prime : Fact (primesEquiv v).val.Prime := ⟨(primesEquiv v).property⟩
  ((@padic (primesEquiv v) prime).compAddMonoidHom
    (adicCompletion.padicEquiv v).toAlgEquiv.toAddMonoidHom).compAddMonoidHom
    (Algebra.trace E F).toAddMonoidHom

private theorem padic_ne_one : padic p ≠ 1 := by
  apply AddChar.ne_one_iff.mpr
  refine ⟨(p : ℚ_[p])⁻¹, ?_⟩
  intro h
  have hi := padic_kernel.mp h
  change ‖(p : ℚ_[p])⁻¹‖ ≤ 1 at hi
  rw [norm_inv, Padic.norm_p, inv_inv] at hi
  exact (not_le_of_gt (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)) hi

variable {v} in
private theorem downstairs_integral {z : E} :
    adicCompletion.padicEquiv v z ∈ PadicInt.subring (primesEquiv v) ↔
      z ∈ (algebraMap A E).range := by
  let e := adicCompletion.padicEquiv v
  have hb := adicCompletion.padicEquiv_bijOn v
  constructor
  · intro hz
    obtain ⟨a, ha, he⟩ := hb.surjOn hz
    exact ⟨⟨a, ha⟩, e.injective he⟩
  · rintro ⟨a, rfl⟩
    exact hb.mapsTo a.property

private local instance instCompletionTower : IsScalarTower A B F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private local instance instCompletionSeparable : Algebra.IsSeparable E F := by
  let hc : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  infer_instance

local notation "integerMapTorsionFree" => Module.isTorsionFree_iff_algebraMap_injective.mpr
  (adicCompletionIntegersMap_injective v w)

/-- **The inverse different at a finite place.** For $w$ above $v$, the fractional ideal
$\mathfrak d_{w/v}^{-1}$ is the inverse of the different of $\mathcal O_w$ over the completed
base ring $\mathcal O_v\cong\mathbb Z_p$, using the inclusion induced by completion.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
@[expose] public def inverseDifferent : FractionalIdeal B⁰ F := by
  let htf : Module.IsTorsionFree A B := integerMapTorsionFree
  exact (differentIdeal A B : FractionalIdeal B⁰ F)⁻¹

private theorem integers_integralClosure : IsIntegralClosure B A F := by
  let localMap : IsLocalHom (algebraMap A B) :=
    ((IsLocalRing.local_hom_tfae (algebraMap A B)).out 1 5).mpr
      (comap_maximalIdeal_adicCompletionIntegersMap v w)
  let valAlg : Algebra A ↥(Valued.v (R := F)).integer := inferInstanceAs (Algebra A B)
  let valTower : IsScalarTower A ↥(Valued.v (R := F)).integer F := instCompletionTower v w
  let valLocal : IsLocalHom (algebraMap A ↥(Valued.v (R := F)).integer) := localMap
  exact Valuation.integer_isIntegralClosure_of_isAdicComplete A E F _ (Valued.v (R := F))

/-- **The standard finite character and its conductor.** For every place $w$ of a number field
above the rational finite place $v$, the trace character $\psi_w$ is continuous and nontrivial.
The set of $a\in K_w$ satisfying $\psi_w(ax)=1$ for all $x\in\mathcal O_w$ is precisely
$\mathfrak d_{w/v}^{-1}$, the inverse of the different of $\mathcal O_w$ over $\mathbb Z_p$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
private theorem finite_spec : Continuous (finite v w) ∧ finite v w ≠ 1 ∧
    {a : F | ∀ x : B, finite v w (a * x) = 1} = (inverseDifferent v w : Set F) := by
  let e := adicCompletion.padicEquiv v
  constructor
  · change Continuous (fun x : F ↦ padic _ (e (Algebra.trace E F x)))
    exact (padic_continuous _).comp (e.continuous.comp
      (Algebra.trace E F).continuous_of_finiteDimensional)
  constructor
  · exact pullback_ne_one _ (pullback_ne_one _ (padic_ne_one _) e.toAlgEquiv.toAddMonoidHom
      e.surjective) _ (Algebra.trace_surjective E F)
  · let htf : Module.IsTorsionFree A B := integerMapTorsionFree
    let hclosure : IsIntegralClosure B A F := integers_integralClosure v w
    change {a : F | ∀ x : B, finite v w (a * x) = 1} =
      (((differentIdeal A B : FractionalIdeal B⁰ F)⁻¹ : FractionalIdeal B⁰ F) : Set F)
    rw [coeIdeal_differentIdeal A E F B, inv_inv]
    ext a
    change (∀ x : B, finite v w (a * x) = 1) ↔ a ∈ FractionalIdeal.dual A E 1
    rw [FractionalIdeal.mem_dual one_ne_zero]
    have hk (y : F) : finite v w y = 1 ↔ Algebra.trace E F y ∈ (algebraMap A E).range :=
      padic_kernel.trans (downstairs_integral (v := v))
    constructor
    · intro h x hx
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff B⁰).mp hx
      exact (hk _).mp (h b)
    · intro h b
      exact (hk _).mpr (h b ((FractionalIdeal.mem_one_iff B⁰).mpr ⟨b, rfl⟩))

end Finite

open InfinitePlace.Completion Rat.HeightOneSpectrum

/-- **The standard local additive characters and their conductors.** For a number field $K$:

* At a rational prime $p$ there is exactly one continuous additive character into the circle
  with kernel $\mathbb Z_p$ and values $\psi_p(p^{-n})=\exp(2\pi i/p^n)$ for $n\ge 0$.
* At infinity the trace pullback of $t\mapsto\exp(-2\pi i t)$ is continuous and nontrivial.
  It has value $\exp(-2\pi i m_v\operatorname{Re}(\sigma_v x))$, with $m_v=1$ or $2$ according
  as $v$ is real or complex; $\operatorname{Tr}_{\mathbb C/\mathbb R}(z)=2\operatorname{Re}z$.
* At a finite place $w$ above $p$, the character $x\mapsto\psi_p(\operatorname{Tr}(x))$ is
  continuous and nontrivial. The set of $a\in K_w$ for which $\psi_w(ax)=1$ for all
  $x\in\mathcal O_w$ equals the inverse different $\mathfrak d_{w/p}^{-1}$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
public theorem standardLocalCharacters (K : Type*) [Field K] [NumberField K] :
    (∀ (p : ℕ) [Fact p.Prime], ∃! χ : AddChar ℚ_[p] Circle,
      Continuous χ ∧ (∀ x, χ x = 1 ↔ x ∈ PadicInt.subring p) ∧
      ∀ n : ℕ, (χ (1 / (p : ℚ_[p]) ^ n) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n)) ∧
    ((∀ z : ℂ, Algebra.trace ℝ ℂ z = 2 * z.re) ∧
      ∀ v : InfinitePlace K, Continuous (infinite v) ∧ infinite v ≠ 1 ∧
        ∀ x, infinite v x = Real.fourierChar (-(v.mult * (extensionEmbedding v x).re))) ∧
    ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal],
      (∀ x, finite v w x = @padic (primesEquiv v) ⟨(primesEquiv v).property⟩
        (adicCompletion.padicEquiv v (Algebra.trace (v.adicCompletion ℚ) (w.adicCompletion K) x))) ∧
      Continuous (finite v w) ∧ finite v w ≠ 1 ∧
      {a : w.adicCompletion K | ∀ x : w.adicCompletionIntegers K, finite v w (a * x) = 1} =
        (inverseDifferent v w : Set (w.adicCompletion K)) := by
  refine ⟨?_, ⟨Algebra.trace_complex_apply, infinite_spec⟩, ?_⟩
  · intro p hp
    exact ⟨padic p, padic_characterization.mpr rfl, fun _ h ↦ padic_characterization.mp h⟩
  · intro v w h
    exact ⟨fun _ ↦ rfl, finite_spec v w⟩

end NumberField.LocalCharacter
