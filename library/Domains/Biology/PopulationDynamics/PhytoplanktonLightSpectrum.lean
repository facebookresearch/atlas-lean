/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SaturableElimination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two phytoplankton species competing for a continuous light spectrum

Depth increases downwards. Species `false` and `true` are species 1 and 2, respectively.
The action-spectrum conversion factors are one. Integrals use Lebesgue measure and the usual
Lean convention of zero for a nonintegrable integrand. The critical absorbed flux for Monod
kinetics is a *local* break-even point, not the water-column persistence criterion.

The spectral index below is equation (22) of arXiv:2109.02634. The journal article instead
normalizes the two spectra separately in its equation (23). These conventions agree for equal
positive total absorption, but need not agree for unequal totals.

Sources: C. M. Heggerud, K.-Y. Lam and H. Wang, *Niche differentiation in the light spectrum
promotes coexistence of phytoplankton species: a spatial modelling approach*, J. Math. Biol.
86 (2023), 54, doi:10.1007/s00285-023-01890-z; arXiv:2109.02634, §§2–4 and Appendix.
-/

@[expose] public section

namespace PhytoplanktonLightSpectrum

open MeasureTheory Set Filter
open scoped Topology
open MathlibExt.Biology.Biophysics.SaturableElimination
  (steadyConc steadyConc_nonneg mmRate_steadyConc eq_steadyConc_of_mmRate_eq)
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate mmRate_strictMono)

/-- Real coefficients of the autonomous two-species water column: depth `L`, incident spectrum,
background attenuation, and each species' absorption spectrum, growth law, depth-dependent death
rate, diffusivity and downward advection. This data type alone imposes no sign or smoothness
conditions. The wavelength variable is in nm.

Hypotheses: real coefficient data; no physical sign assumptions are built into this structure.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, §2, equations (1)–(4). -/
structure Column where
  L : ℝ
  incident : ℝ → ℝ
  background : ℝ → ℝ
  absorb : Bool → ℝ → ℝ
  growth : Bool → ℝ → ℝ
  death : Bool → ℝ → ℝ
  diffusion : Bool → ℝ
  drift : Bool → ℝ

/-- Lebesgue measure restricted to the visible band `[400,700]` nm.

Hypotheses: none.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equation (2). -/
noncomputable def visible : Measure ℝ := volume.restrict (Icc 400 700)

/-- For any depth `x`, cumulative biomasses `p₁,p₂` and wavelength `l`, the Beer–Lambert
intensity is `Iin(l) exp(-Kbg(l)x - k₁(l)p₁ - k₂(l)p₂)`. In the column, `pⱼ = ∫₀ˣ uⱼ`.
The expression itself is defined for arbitrary real inputs.

Hypotheses: real depth, wavelength and two cumulative biomasses; no sign restrictions.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equation (3); journal equation (2). -/
noncomputable def Column.light (m : Column) (x : ℝ) (p : Bool → ℝ) (l : ℝ) : ℝ :=
  m.incident l * Real.exp (-(m.background l * x) - m.absorb false l * p false -
    m.absorb true l * p true)

/-- At zero depth with no biomass above it, the spectral intensity is the incident intensity
at every wavelength, for arbitrary coefficients.

Hypotheses: zero depth and zero cumulative biomass for each species.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, derived from equation (3). -/
@[simp] theorem Column.light_surface (m : Column) (l : ℝ) : m.light 0 0 l = m.incident l := by
  simp [Column.light]

/-- Increasing either or both cumulative biomasses cannot increase the intensity at a fixed
wavelength and depth. The incident intensity and both absorptions at this wavelength must be
nonnegative; the depth and background attenuation may be any reals.

Hypotheses: nonnegative incident intensity at the wavelength under consideration.
Both absorption coefficients are nonnegative at that wavelength.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, derived from equation (3). -/
theorem Column.light_antitone (m : Column) (x l : ℝ) (hI : 0 ≤ m.incident l)
    (hk : ∀ i, 0 ≤ m.absorb i l) : Antitone (fun p => m.light x p l) := by
  intro p q hpq
  apply mul_le_mul_of_nonneg_left _ hI
  apply Real.exp_le_exp.mpr
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left (hpq false) (hk false)) _)
    (mul_le_mul_of_nonneg_left (hpq true) (hk true))

/-- The absorbed flux of species `i` at depth `x` is the integral of its absorption spectrum
multiplied by the Beer–Lambert intensity for cumulative biomasses `p`, over `[400,700]` nm.
The action factor is one; the integral is zero by convention if not integrable.

Hypotheses: the conversion factor from absorption to action is one.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (2)–(3). -/
noncomputable def Column.photons (m : Column) (i : Bool) (x : ℝ) (p : Bool → ℝ) : ℝ :=
  ∫ l, m.absorb i l * m.light x p l ∂visible

/-- With absorbed flux `γᵢ` evaluated at depth `x` and cumulative biomasses `p`, the local
per-capita rate is `gᵢ(γᵢ) - dᵢ(x)`. No sign restrictions are imposed by the formula.

Hypotheses: none beyond the column data and choice of species, depth and cumulative biomasses.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equation (6). -/
noncomputable def Column.netGrowth (m : Column) (i : Bool) (x : ℝ) (p : Bool → ℝ) : ℝ :=
  m.growth i (m.photons i x p) - m.death i x

/-- For Monod growth `g(s)=V s/(K+s)` with `K>0`, nonnegative absorbed flux and death rate
`0 ≤ d(x) < V`, net growth is positive precisely above the critical flux `d(x)K/(V-d(x))`.
At equality the rate is zero. This is a pointwise criterion, not a persistence theorem.

Hypotheses: the focal growth law is Monod with maximum `V` and half-saturation `K > 0`.
At the given depth the death rate is nonnegative and strictly below `V`.
The absorbed flux is nonnegative.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, derived here from equations (5) and (6). -/
theorem Column.monod_critical_flux (m : Column) (i : Bool) (x : ℝ) (p : Bool → ℝ) {V K : ℝ}
    (hg : m.growth i = mmRate V K) (hK : 0 < K)
    (hd : 0 ≤ m.death i x) (hV : m.death i x < V) (hs : 0 ≤ m.photons i x p) :
    (0 < m.netGrowth i x p ↔ m.death i x * K / (V - m.death i x) < m.photons i x p) ∧
    (m.netGrowth i x p = 0 ↔ m.photons i x p = m.death i x * K / (V - m.death i x)) := by
  let d := m.death i x
  let c := steadyConc V K d
  have hc : 0 ≤ c := steadyConc_nonneg hK.le hd hV
  have he : mmRate V K c = m.death i x := mmRate_steadyConc (hd.trans_lt hV) hK hV
  have hm := mmRate_strictMono (hd.trans_lt hV) hK
  rw [Column.netGrowth, hg, sub_pos, sub_eq_zero]
  have hi := hm.lt_iff_lt (show c ∈ Ici 0 from hc) (show m.photons i x p ∈ Ici 0 from hs)
  rw [he] at hi
  have hc_eq : c = m.death i x * K / (V - m.death i x) := rfl
  rw [← hc_eq]
  exact ⟨hi, ⟨fun h => eq_steadyConc_of_mmRate_eq hK hV hs h, fun h => h ▸ he⟩⟩

/-- Spectral niche differentiation: the visible-band integral of `|a-b|` divided by the sum of
the integrals of `|a|` and `|b|`. The ecological index uses integrable spectra and a positive
denominator; Lean's total division assigns zero at zero denominator.

Hypotheses: no restrictions for the formula; the ecological ratio assumes positive total mass.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 4.1, equation (22). -/
noncomputable def nicheIndex (a b : ℝ → ℝ) : ℝ :=
  (∫ l, |a l - b l| ∂visible) / ((∫ l, |a l| ∂visible) + ∫ l, |b l| ∂visible)

/-- For any two integrable real spectra on the visible band the niche index belongs to `[0,1]`,
including the zero-denominator case under Lean's division convention.

Hypotheses: both real spectra are integrable on the visible band.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 4.1; derived by integration. -/
theorem nicheIndex_mem_unit {a b : ℝ → ℝ} (ha : Integrable a visible) (hb : Integrable b visible) :
    nicheIndex a b ∈ Icc 0 1 := by
  have hden := add_nonneg (integral_nonneg (μ := visible) fun l => abs_nonneg (a l))
    (integral_nonneg (μ := visible) fun l => abs_nonneg (b l))
  refine ⟨div_nonneg (integral_nonneg fun _ => abs_nonneg _) hden, ?_⟩
  rcases hden.eq_or_lt with hz | hp
  · simp [nicheIndex, ← hz]
  · apply (div_le_one hp).2
    rw [← integral_add ha.abs hb.abs]
    exact integral_mono (ha.sub hb).abs (ha.abs.add hb.abs) fun l => abs_sub _ _

/-- With integrable spectra and positive combined integral of absolute absorption, zero niche
index means that the two spectra agree almost everywhere on the visible band, and conversely.

Hypotheses: both spectra are integrable on the visible band.
Their combined integral of absolute absorption is positive.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 4.1 and §4.2. -/
theorem nicheIndex_eq_zero_iff {a b : ℝ → ℝ} (ha : Integrable a visible) (hb : Integrable b visible)
    (hden : 0 < (∫ l, |a l| ∂visible) + ∫ l, |b l| ∂visible) :
    nicheIndex a b = 0 ↔ a =ᵐ[visible] b := by
  rw [nicheIndex, div_eq_zero_iff, or_iff_left hden.ne', integral_eq_zero_iff_of_nonneg
    (f := fun l => |a l - b l|) (fun _ => abs_nonneg _) (ha.sub hb).abs]
  constructor <;> intro h <;> filter_upwards [h] with l hl
  · exact sub_eq_zero.mp (abs_eq_zero.mp hl)
  · simp [hl]

/-- For nonnegative (almost everywhere), integrable spectra with positive combined `L¹` mass,
the preprint's niche index is one exactly when their positive supports are disjoint almost
everywhere in the visible band. No pointwise conclusion at a null set is asserted.

Hypotheses: both spectra are integrable on the visible band.
Both spectra are nonnegative almost everywhere on that band.
Their combined integral of absolute absorption is positive.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 4.1 and proof of Corollary 4.2. -/
theorem nicheIndex_eq_one_iff {a b : ℝ → ℝ} (ha : Integrable a visible) (hb : Integrable b visible)
    (ha₀ : ∀ᵐ l ∂visible, 0 ≤ a l) (hb₀ : ∀ᵐ l ∂visible, 0 ≤ b l)
    (hden : 0 < (∫ l, |a l| ∂visible) + ∫ l, |b l| ∂visible) :
    nicheIndex a b = 1 ↔ ∀ᵐ l ∂visible, a l = 0 ∨ b l = 0 := by
  rw [nicheIndex, div_eq_one_iff_eq hden.ne', ← integral_add ha.abs hb.abs,
    integral_eq_iff_of_ae_le (f := fun l => |a l - b l|) (g := fun l => |a l| + |b l|)
      (ha.sub hb).abs (ha.abs.add hb.abs)
      (Eventually.of_forall fun l => abs_sub (a l) (b l))]
  constructor
  · intro h
    filter_upwards [h, ha₀, hb₀] with l he h₁ h₂
    change |a l - b l| = |a l| + |b l| at he
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂] at he
    rcases le_total (a l) (b l) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at he
      exact Or.inl (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he
      exact Or.inr (by linarith)
  · intro h
    filter_upwards [h] with l hl
    rcases hl with hl | hl <;> simp [hl]

/-- Absorption is effectively separated when almost every visible wavelength is dark or is
unused by at least one of the two species. The spectra may overlap on a dark band of positive
measure, so their unweighted niche index need not be one.

Hypotheses: the incident intensity and both absorption spectra are evaluated on `[400,700]`.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (2)–(3); the illuminated-band
form of the decoupling argument in Corollary 4.2 is derived here. -/
def Column.OpticallySeparated (m : Column) : Prop :=
  ∀ᵐ l ∂visible, m.incident l = 0 ∨ m.absorb false l = 0 ∨ m.absorb true l = 0

/-- In an effectively separated column, changing only the competitor's biomass cannot change
the focal species' photon flux, even when both absorption spectra are positive on a dark band.

Hypotheses: at almost every wavelength, the incident intensity or one absorption vanishes.
The biomass vectors agree in the focal coordinate.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (2)–(3) and proof of Corollary 4.2;
the case of overlap on dark wavelengths is derived here. -/
theorem Column.photons_eq_of_opticallySeparated (m : Column) (i : Bool) (x : ℝ) {p q : Bool → ℝ}
    (h : m.OpticallySeparated) (hi : p i = q i) : m.photons i x p = m.photons i x q := by
  apply integral_congr_ae
  filter_upwards [h] with l hl
  rcases hl with hI | hk
  · simp [Column.light, hI]
  · cases i <;> rcases hk with hk | hk <;> simp [Column.light, hk, hi]

/-- If the two spectra have disjoint support almost everywhere on the visible band, changing
only the competitor's cumulative biomass leaves the focal species' absorbed flux unchanged, at
any depth. This identity holds for arbitrary real intensities and cumulative biomasses.

Hypotheses: at almost every visible wavelength, one of the two absorption coefficients vanishes.
The two biomass vectors agree in the focal component.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, proof of Corollary 4.2. -/
theorem Column.photons_eq_of_disjoint (m : Column) (i : Bool) (x : ℝ) {p q : Bool → ℝ}
    (h : ∀ᵐ l ∂visible, m.absorb false l = 0 ∨ m.absorb true l = 0) (hi : p i = q i) :
    m.photons i x p = m.photons i x q :=
  m.photons_eq_of_opticallySeparated i x (h.mono fun _ hl => Or.inr hl) hi

/-- For depth `L`, diffusivity `D`, drift `α`, and potential `h`, a nonzero Robin eigenmode at
`μ` is a profile `φ`, nonzero somewhere in `[0,L]`, whose flux `J=Dφ'-αφ` is continuous, zero at
both ends, and satisfies `J'=-(h+μ)φ` in the interior. The derivative of `φ` is taken within
`[0,L]`. Positive diffusivity is part of the definition, so `(J+αφ)/D` is well-defined.

Hypotheses: `D > 0` is required of every Robin mode.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 3.1, equation (7). -/
def RobinMode (L D α : ℝ) (h : ℝ → ℝ) (μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < D ∧ (∃ x ∈ Icc 0 L, φ x ≠ 0) ∧ ∃ J : ℝ → ℝ, ContinuousOn J (Icc 0 L) ∧ J 0 = 0 ∧ J L = 0 ∧
    (∀ x ∈ Icc 0 L, HasDerivWithinAt φ ((J x + α * φ x) / D) (Icc 0 L) x) ∧
    ∀ x ∈ Ioo 0 L, HasDerivAt J (-(h x + μ) * φ x) x

/-- The principal eigenvalue is the least real Robin eigenvalue for the column. Its eigenmode
can be chosen strictly positive throughout `[0,L]`. This relational form never assigns a
default number to nonexistent spectral data. It is intended for `L,D>0` and continuous `h`.

Hypotheses: no existence assumption; positivity of a mode and minimality are defining conditions.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 3.1 and proof of Lemma A.1. -/
def IsPrincipal (L D α : ℝ) (h : ℝ → ℝ) (μ : ℝ) : Prop :=
  (∃ φ, RobinMode L D α h μ φ ∧ ∀ x ∈ Icc 0 L, 0 < φ x) ∧
    ∀ ν φ, RobinMode L D α h ν φ → μ ≤ ν

/-- The invader sees the net growth of the other species in the light field shaded by the resident
alone. At depth `x`, the resident biomass coordinate is `∫₀ˣ v(y) dy` and the invader's is zero.

Hypotheses: the resident is species `i` with density profile `v`; the action factors are one.
Sources: Heggerud, Lam and Wang, journal Proposition 3.4, equations (13)–(14). -/
noncomputable def Column.invasionPotential (m : Column) (i : Bool) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  m.netGrowth (!i) x (fun j => if j = i then ∫ y in 0..x, v y else 0)

/-- A resident profile of species `i` shades the *other* species at depth `x` through the
resident's integrated biomass on `[0,x]`. The invader's cumulative biomass is zero. `μ` is the
principal Robin eigenvalue of the invader for exactly that potential.

Hypotheses: the chosen resident profile enters only its own species’ shading coordinate.
Sources: Heggerud, Lam and Wang, journal Proposition 3.4, equations (13)–(14). -/
def Column.InvasionRate (m : Column) (i : Bool) (v : ℝ → ℝ) (μ : ℝ) : Prop :=
  IsPrincipal m.L (m.diffusion (!i)) (m.drift (!i))
    (m.invasionPotential i v) μ

/-- With almost-everywhere separation on illuminated wavelengths, an invader's principal eigenvalue
in the presence of *any* resident profile is precisely its empty-column eigenvalue. In
particular, a negative empty-column eigenvalue remains negative in the resident's presence.

Hypotheses: at almost every illuminated wavelength, one species has zero absorption.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, proof of Corollary 4.2; the extension to
spectral overlap on dark wavelengths is derived here. -/
theorem Column.invasionRate_iff_of_opticallySeparated (m : Column) (i : Bool) (v : ℝ → ℝ) (μ : ℝ)
    (h : m.OpticallySeparated) :
    m.InvasionRate i v μ ↔ IsPrincipal m.L (m.diffusion (!i)) (m.drift (!i))
      (fun x => m.netGrowth (!i) x 0) μ := by
  unfold Column.InvasionRate
  have he (x : ℝ) : m.photons (!i) x (fun j => if j = i then ∫ y in 0..x, v y else 0) =
      m.photons (!i) x 0 := m.photons_eq_of_opticallySeparated (!i) x h (by cases i <;> rfl)
  have eqPot : m.invasionPotential i v = fun x => m.netGrowth (!i) x 0 := by
    funext x
    simp only [Column.invasionPotential, Column.netGrowth, he]
  rw [eqPot]

/-- An invader into a resident with disjoint visible absorption has the empty-column eigenvalue.

Hypotheses: at almost every visible wavelength one species' absorption is zero.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, proof of Corollary 4.2. -/
theorem Column.invasionRate_iff_of_disjoint (m : Column) (i : Bool) (v : ℝ → ℝ) (μ : ℝ)
    (h : ∀ᵐ l ∂visible, m.absorb false l = 0 ∨ m.absorb true l = 0) :
    m.InvasionRate i v μ ↔ IsPrincipal m.L (m.diffusion (!i)) (m.drift (!i))
      (fun x => m.netGrowth (!i) x 0) μ :=
  m.invasionRate_iff_of_opticallySeparated i v μ (h.mono fun _ hl => Or.inr hl)

/-- A principal invasion eigenvalue `μ` gives a positive separated mode `U(t,x)=exp(-μt)φ(x)`
for the invader equation linearized at the resident. Its spatial flux `J` is zero at both ends,
`∂ₓU=(J+αU)/D`, `∂ₜU=-μU` and `∂ₓJ=(-μ-h)U`, where `h` is the invasion potential. Thus `U`
grows for a negative eigenvalue and decays for a positive one. This concerns the invader block,
not nonlinear stability of the two-species system.

Hypotheses: `μ` is a principal invasion eigenvalue at the specified resident profile.
The mode is asserted on the closed water column, with the flux equation in its interior.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.4 and system (14);
the time dependence is derived here. -/
theorem Column.linearized_invader_mode {m : Column} {i : Bool} {v : ℝ → ℝ} {μ : ℝ}
    (hμ : m.InvasionRate i v μ) : ∃ φ : ℝ → ℝ, (∀ x ∈ Icc 0 m.L, 0 < φ x) ∧
    let u := fun t x => Real.exp (-μ * t) * φ x
    ∀ t : ℝ, ∃ J : ℝ → ℝ, ContinuousOn J (Icc 0 m.L) ∧ J 0 = 0 ∧ J m.L = 0 ∧
      (∀ x ∈ Icc 0 m.L, HasDerivWithinAt (u t)
        ((J x + m.drift (!i) * u t x) / m.diffusion (!i)) (Icc 0 m.L) x) ∧
      ∀ x ∈ Ioo 0 m.L, HasDerivAt (fun s => u s x) (-μ * u t x) t ∧
        HasDerivAt J ((-μ - m.invasionPotential i v x) * u t x) x := by
  obtain ⟨φ, ⟨_, _, F, hF, hF₀, hFL, hφ', hF'⟩, hφ⟩ := hμ.1
  refine ⟨φ, hφ, ?_⟩
  intro u t
  dsimp only [u]
  let c := Real.exp (-μ * t)
  refine ⟨fun x => c * F x, continuousOn_const.mul hF, by simp [hF₀], by simp [hFL], ?_, ?_⟩
  · intro x hx
    apply ((hφ' x hx).const_mul c).congr_deriv
    dsimp only [c]
    ring
  · intro x hx
    constructor
    · apply ((((hasDerivAt_id t).const_mul (-μ)).exp).mul_const (φ x)).congr_deriv
      simp only [id_eq, mul_one]
      ring
    · apply ((hF' x hx).const_mul c).congr_deriv
      dsimp only [c]
      ring

/-- For `L,D>0` and a continuous potential `h` on `[0,L]`, if its exponentially weighted
integral `∫₀ᴸ exp((α/D)x) h(x) dx` is positive, every principal Robin eigenvalue is negative.
The no-flux boundary condition cancels the endpoint terms in the logarithmic derivative.

Hypotheses: the column length is strictly positive; the principal mode has positive diffusivity.
The potential is continuous on the closed column.
The given number is a principal Robin eigenvalue.
The exponentially weighted integral of the potential is positive.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Lemma A.1(i) and Corollary 3.3. -/
theorem IsPrincipal.neg_of_weighted_integral_pos {L D α μ : ℝ} {h : ℝ → ℝ}
    (hm : IsPrincipal L D α h μ) (hL : 0 < L) (hh : ContinuousOn h (Icc 0 L))
    (hpos : 0 < ∫ x in 0..L, Real.exp (α / D * x) * h x) : μ < 0 := by
  obtain ⟨φ, ⟨hD, _, J, hJ, hJ₀, hJL, hφ', hJ'⟩, hφ⟩ := hm.1
  let w := fun x : ℝ => Real.exp (α / D * x)
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hc : ContinuousOn φ (Icc 0 L) := fun x hx => (hφ' x hx).continuousWithinAt
  let F := fun x => -(w x * J x / φ x)
  have hF : ContinuousOn F (Icc 0 L) :=
    ((hw.continuousOn.mul hJ).div hc fun x hx => (hφ x hx).ne').neg
  let R := fun x => w x * (h x + μ) + w x * J x ^ 2 / (D * φ x ^ 2)
  have hF' (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt F (R x) x := by
    have h₁ := (hφ' x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h₂ := hJ' x hx
    have h₃ : HasDerivAt w (w x * (α / D)) x := by
      simpa [w] using (((hasDerivAt_id x).const_mul (α / D)).exp)
    apply (((h₃.mul h₂).div h₁ (hφ x (Ioo_subset_Icc_self hx)).ne').neg).congr_deriv
    dsimp only [R, Pi.mul_apply]
    field_simp [hD.ne', (hφ x (Ioo_subset_Icc_self hx)).ne']
    ring
  by_contra! hμ
  have hle := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hL.le hF
    (fun x hx => (hF' x hx).hasDerivWithinAt) ((hw.continuousOn.mul hh).integrableOn_Icc)
    (fun x (_ : x ∈ Ioo 0 L) => show w x * h x ≤ R x by
      dsimp only [R]
      have hw₀ : 0 ≤ w x := (Real.exp_pos _).le
      have ht := div_nonneg (mul_nonneg hw₀ (sq_nonneg (J x))) (mul_nonneg hD.le (sq_nonneg (φ x)))
      nlinarith [mul_nonneg hw₀ hμ])
  simp only [F, hJ₀, hJL, mul_zero, zero_div, neg_zero, sub_zero] at hle
  exact hpos.not_ge hle

/-- A stationary density pair on `[0,L]` is nonnegative. For each species it either vanishes
on the column or solves the zero-eigenvalue, zero-flux equation with the potential equal to
its net growth in the light field shaded by the two cumulative density profiles.

Hypotheses: the stationary mode of each nonzero species requires positive diffusivity.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (1), (3), (6) at steady state. -/
def Column.Equilibrium (m : Column) (v : Bool → ℝ → ℝ) : Prop :=
  (∀ i x, x ∈ Icc 0 m.L → 0 ≤ v i x) ∧ ∀ i, EqOn (v i) 0 (Icc 0 m.L) ∨
    RobinMode m.L (m.diffusion i) (m.drift i)
      (fun x => m.netGrowth i x (fun j => ∫ y in 0..x, v j y)) 0 (v i)

/-- The monoculture of `i` with profile `v`: the density at species `i` is `v`, and the
other species' density is identically zero.

Hypotheses: any real density profile and a choice of resident species.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2. -/
def monoculture (i : Bool) (v : ℝ → ℝ) (j : Bool) : ℝ → ℝ := if j = i then v else 0

/-- A nonnegative profile `v` which is nonzero somewhere on `[0,L]` yields a monoculture
equilibrium exactly when it solves the scalar zero-flux equation with self-shading and zero
competitor biomass. This is a characterization, not an existence assumption.

Hypotheses: the resident is nonnegative throughout the closed column.
It is nonzero at some depth in that column.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2 and proof of Theorem 4.3. -/
theorem Column.monoculture_equilibrium_iff (m : Column) (i : Bool) (v : ℝ → ℝ)
    (hv : ∀ x ∈ Icc 0 m.L, 0 ≤ v x) (hne : ∃ x ∈ Icc 0 m.L, v x ≠ 0) :
    m.Equilibrium (monoculture i v) ↔ RobinMode m.L (m.diffusion i) (m.drift i)
      (fun x => m.netGrowth i x (fun j => if j = i then ∫ y in 0..x, v y else 0)) 0 v := by
  have hm (x : ℝ) : (fun j => ∫ y in 0..x, monoculture i v j y) =
      (fun j => if j = i then ∫ y in 0..x, v y else 0) := by
    funext j
    by_cases hj : j = i <;> simp [monoculture, hj]
  have hself : monoculture i v i = v := by simp [monoculture]
  constructor
  · intro h
    rcases h.2 i with hz | he
    · obtain ⟨x, hx, hne'⟩ := hne
      exact (hne' (by simpa [monoculture] using hz hx)).elim
    · simpa only [hm, hself] using he
  · intro he
    refine ⟨?_, ?_⟩
    · intro j x hx
      by_cases hj : j = i <;> simp [monoculture, hj, hv x hx]
    · intro j
      by_cases hj : j = i
      · subst j
        exact Or.inr (by simpa only [hm, hself] using he)
      · exact Or.inl (by simp [monoculture, hj, EqOn])

/-- Regular coefficient regime: positive depth and diffusivities, continuous strictly positive
mortality on the column, nonnegative measurable background on the band, integrable nonnegative
incident light and bounded integrable nonnegative absorption spectra. Growth vanishes at zero,
has positive derivative at nonnegative flux, and has a finite saturation limit. The net rates
are continuously differentiable on the physical depth/biomass domain, nonincreasing in depth
and strictly decreasing in the focal cumulative biomass. These last conditions are the
single-species parts of the monotonicity assumption; no strict cross-effect is imposed.

Hypotheses: this predicate on coefficient data imposes the conditions listed above.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (1)–(6), condition (H);
Jiang, Lam, Lou and Wang (2019), §1 (positive mortality) and §3 (regularity and comparison). -/
structure Column.Regular (m : Column) : Prop where
  depth_pos : 0 < m.L
  diffusion_pos : ∀ i, 0 < m.diffusion i
  death_cont : ∀ i, ContinuousOn (m.death i) (Icc 0 m.L)
  death_pos : ∀ i x, x ∈ Icc 0 m.L → 0 < m.death i x
  incident_int : Integrable m.incident visible
  incident_nonneg : ∀ᵐ l ∂visible, 0 ≤ m.incident l
  background_meas : AEStronglyMeasurable m.background visible
  background_nonneg : ∀ᵐ l ∂visible, 0 ≤ m.background l
  absorb_int : ∀ i, Integrable (m.absorb i) visible
  absorb_nonneg : ∀ i, ∀ᵐ l ∂visible, 0 ≤ m.absorb i l
  absorb_bdd : ∀ i, ∃ B : ℝ, ∀ᵐ l ∂visible, m.absorb i l ≤ B
  growth_zero : ∀ i, m.growth i 0 = 0
  growth_increasing : ∀ i s, 0 ≤ s → ∃ v > 0, HasDerivWithinAt (m.growth i) v (Ici 0) s
  growth_sat : ∀ i, ∃ M : ℝ, Tendsto (m.growth i) atTop (𝓝 M)
  rate_smooth : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × (Bool → ℝ) => m.netGrowth i z.1 z.2)
    (Icc 0 m.L ×ˢ Ici 0)
  depth_mono : ∀ i p, 0 ≤ p → AntitoneOn (fun x => m.netGrowth i x p) (Icc 0 m.L)
  self_shading : ∀ i x p, x ∈ Icc 0 m.L → 0 ≤ p → ∀ s, 0 ≤ s → ∃ v < 0,
    HasDerivWithinAt (fun r => m.netGrowth i x (Function.update p i r)) v (Ici 0) s

/-- The strict part of condition (H) for a regular column: for each focal species the depth
partial and the partial with respect to the *other* species' cumulative biomass are negative
throughout the physical domain. Regularity already requires the negative own-biomass partial.
In particular, overlap only at dark wavelengths cannot supply the required cross-effect.

Hypotheses: derivatives within the respective closed physical intervals are used at endpoints.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, condition (H) after equation (6). -/
def Column.StrictInteraction (m : Column) : Prop := ∀ i x p, x ∈ Icc 0 m.L → 0 ≤ p →
  (∃ d < 0, HasDerivWithinAt (fun y => m.netGrowth i y p) d (Icc 0 m.L) x) ∧
    ∃ d < 0, HasDerivWithinAt (fun r => m.netGrowth i x (Function.update p (!i) r))
      d (Ici 0) (p (!i))

/-- Effective optical separation rules out the strict cross derivative in condition (H): at
fixed own biomass the net growth is constant as a function of the other biomass. This remains
true even if the two absorption spectra overlap on a set of positive measure.

Hypotheses: the column depth is nonnegative.
Almost every visible wavelength has zero incident light or zero absorption by one species.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (2)–(6) and condition (H);
the incompatibility for overlap only on dark wavelengths is derived here. -/
theorem Column.OpticallySeparated.not_strictInteraction {m : Column} (hs : m.OpticallySeparated)
    (hL : 0 ≤ m.L) : ¬m.StrictInteraction := by
  intro hH
  let p : Bool → ℝ := fun _ => 1
  have hp : 0 ≤ p := fun _ => zero_le_one
  obtain ⟨d, hd, hder⟩ := (hH false 0 p ⟨le_rfl, hL⟩ hp).2
  have hconst : (fun r => m.netGrowth false 0 (Function.update p (!false) r)) =
      fun _ => m.netGrowth false 0 p := by
    funext r
    unfold Column.netGrowth
    rw [m.photons_eq_of_opticallySeparated false 0 (p := Function.update p (!false) r)
      (q := p) hs (by simp)]
  rw [hconst] at hder
  have h₁ : HasDerivAt (fun _ : ℝ => m.netGrowth false 0 p) d 1 :=
    hder.hasDerivAt (Ici_mem_nhds zero_lt_one)
  exact hd.ne (h₁.unique (hasDerivAt_const 1 _))

/-- A regular column's net growth in the absence of both species is continuous in depth.

Hypotheses: the coefficient data are regular, in particular the net rate is continuously
differentiable on the physical domain.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 3.1 and equation (6). -/
theorem Column.Regular.continuousOn_emptyGrowth {m : Column} (hm : m.Regular) (i : Bool) :
    ContinuousOn (fun x => m.netGrowth i x 0) (Icc 0 m.L) := by
  let z (x : ℝ) : ℝ × (Bool → ℝ) := (x, 0)
  let F (p : ℝ × (Bool → ℝ)) := m.netGrowth i p.1 p.2
  let X := Icc (0 : ℝ) m.L
  let S := X ×ˢ Ici (0 : Bool → ℝ)
  have hz : ContinuousOn z X :=
    (continuous_id.prodMk (continuous_const (y := (0 : Bool → ℝ)))).continuousOn
  have hmz : MapsTo z X S := fun _ hx => ⟨hx, fun _ => (le_rfl : (0 : ℝ) ≤ 0)⟩
  have hF : ContinuousOn F S := (hm.rate_smooth i).continuousOn
  change ContinuousOn (F ∘ z) X
  exact ContinuousOn.comp (g := F) (f := z) (s := X) (t := S) hF hz hmz

/-- The two-species solution relation: each nonnegative density is jointly continuous on the
closed forward cylinder. At positive times its continuous spatial flux `J=D∂ₓu-αu` vanishes
at `0,L` (one-sided spatial derivatives there). In the interior `∂ₜu=J'+fu`, where `f` uses
both cumulative profiles from the surface to the current depth. The values at time zero are
the initial conditions; no equation is imposed there.

Hypotheses: both diffusivities are strictly positive.
Densities are nonnegative and meet the regularity, zero-flux and evolution conditions.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, system (1) and equations (3), (6). -/
def Column.Solution (m : Column) (u : ℝ → Bool → ℝ → ℝ) : Prop := ∀ i,
  0 < m.diffusion i ∧ ContinuousOn (fun z : ℝ × ℝ => u z.1 i z.2) (Ici 0 ×ˢ Icc 0 m.L) ∧
  (∀ t ≥ 0, ∀ x ∈ Icc 0 m.L, 0 ≤ u t i x) ∧ ∀ t > 0, ∃ J : ℝ → ℝ,
    ContinuousOn J (Icc 0 m.L) ∧ J 0 = 0 ∧ J m.L = 0 ∧
    (∀ x ∈ Icc 0 m.L, HasDerivWithinAt (u t i)
      ((J x + m.drift i * u t i x) / m.diffusion i) (Icc 0 m.L) x) ∧
    ∀ x ∈ Ioo 0 m.L, ∃ b : ℝ, HasDerivAt J b x ∧ HasDerivAt (fun s => u s i x)
      (b + m.netGrowth i x (fun j => ∫ y in 0..x, u t j y) * u t i x) t

/-- Condition (P): in the absence of both species each species' net growth potential has a
strictly negative principal Robin eigenvalue, at its own diffusivity and advection.

Hypotheses: each empty-column eigenvalue uses the transport coefficients of that species.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2, condition (P). -/
def Column.Viable (m : Column) : Prop := ∀ i, ∃ μ < 0,
  IsPrincipal m.L (m.diffusion i) (m.drift i) (fun x => m.netGrowth i x 0) μ

/-- Uniform approach of the two time-dependent densities to `v` in the closed column of depth
`L`: for every positive tolerance, eventually both component errors are below it at every depth.

Hypotheses: no regularity assumptions on the two time-dependent densities or limiting profiles.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2; Jiang et al. (2019),
Proposition 3.11 (convergence in the continuous-profile space). -/
def Approaches (L : ℝ) (u : ℝ → Bool → ℝ → ℝ) (v : Bool → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ i x, x ∈ Icc 0 L → |u t i x - v i x| < ε

/-- Each axis has a unique nonzero nonnegative equilibrium profile (equality on the water
column). It is strictly positive and attracts all nonzero solutions starting on that axis.

Hypotheses: profiles and uniform convergence are restricted to the closed column `[0,L]`.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2 and Corollary 3.3. -/
def Column.HasMonocultureAttractor (m : Column) (i : Bool) : Prop :=
  ∃ v, (∀ x ∈ Icc 0 m.L, 0 < v x) ∧ m.Equilibrium (monoculture i v) ∧
    (∀ w, m.Equilibrium (monoculture i w) → (∃ x ∈ Icc 0 m.L, w x ≠ 0) → EqOn w v (Icc 0 m.L)) ∧
    ∀ u, m.Solution u → (∃ x ∈ Icc 0 m.L, 0 < u 0 i x) → EqOn (u 0 (!i)) 0 (Icc 0 m.L) →
      Approaches m.L u (monoculture i v)

/-- Both species persist uniformly in total biomass: one positive lower bound, independent of
the solution, bounds the liminf of the lesser biomass whenever each component is initially
nonzero somewhere in the column. There is also an equilibrium positive at every depth for both
species. It is Lyapunov stable in the uniform norm, and all sufficiently close nonnegative
solutions approach that *same* equilibrium uniformly. Neighborhoods are in the two-profile
space on `[0,L]`.

Hypotheses: the quantified trajectories are nonnegative solutions initially containing both species.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.6(i)–(ii). The published
Proposition 3.6(ii) says stable, not locally asymptotically stable; the latter is the preprint's
conclusion. -/
def Column.PersistentCoexistence (m : Column) : Prop :=
  (∃ δ > 0, ∀ u, m.Solution u → (∀ i, ∃ x ∈ Icc 0 m.L, 0 < u 0 i x) →
    δ ≤ liminf (fun t => min (∫ x in 0..m.L, u t false x) (∫ x in 0..m.L, u t true x)) atTop) ∧
  ∃ v, m.Equilibrium v ∧ (∀ i x, x ∈ Icc 0 m.L → 0 < v i x) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ u, m.Solution u →
      (∀ i x, x ∈ Icc 0 m.L → |u 0 i x - v i x| < δ) →
      ∀ t ≥ 0, ∀ i x, x ∈ Icc 0 m.L → |u t i x - v i x| < ε) ∧
    ∃ δ > 0, ∀ u, m.Solution u → (∀ i x, x ∈ Icc 0 m.L → |u 0 i x - v i x| < δ) →
      Approaches m.L u v

/-- Maximal unweighted niche differentiation implies effective optical separation. The converse
is not required: the source index compares absorption even at wavelengths with no incident light.

Hypotheses: both spectra are integrable and nonnegative almost everywhere on the visible band.
The preprint's spectral niche index equals one.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 4.1 and Corollary 4.2. -/
theorem Column.opticallySeparated_of_index_one {m : Column}
    (hi : ∀ i, Integrable (m.absorb i) visible) (hk : ∀ i, ∀ᵐ l ∂visible, 0 ≤ m.absorb i l)
    (hs : nicheIndex (m.absorb false) (m.absorb true) = 1) : m.OpticallySeparated := by
  have hd : 0 < (∫ l, |m.absorb false l| ∂visible) + ∫ l, |m.absorb true l| ∂visible := by
    apply lt_of_le_of_ne (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _))
    intro h
    simp [nicheIndex, ← h] at hs
  have hdis := (nicheIndex_eq_one_iff (hi _) (hi _) (hk _)
    (hk _) hd).1 hs
  exact hdis.mono fun _ hl => Or.inr hl

/-- If the regular column has two viable species and niche index one, each invader has a
negative principal eigenvalue in the presence of *every* resident profile. This proves the
spectral step of disjoint-niche coexistence without invoking a persistence theorem.

Hypotheses: `m.Regular` supplies integrable nonnegative spectra on the visible band.
Hypotheses: both empty-column principal eigenvalues are negative (condition (P)).
Hypotheses: the spectral niche index is one.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, proof of Corollary 4.2. -/
theorem Column.mutual_invasion_of_index_one {m : Column} (hm : m.Regular) (hp : m.Viable)
    (hs : nicheIndex (m.absorb false) (m.absorb true) = 1) (i : Bool) (v : ℝ → ℝ) :
    ∃ μ < 0, m.InvasionRate i v μ := by
  obtain ⟨μ, hμ, he⟩ := hp (!i)
  exact ⟨μ, hμ, (m.invasionRate_iff_of_opticallySeparated i v μ
    (m.opticallySeparated_of_index_one hm.absorb_int hm.absorb_nonneg hs)).2 he⟩

end PhytoplanktonLightSpectrum
