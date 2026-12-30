/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.NoetherianUFD

/-!
# Zero sets and vanishing ideals of convergent germs

For a set `X ⊆ ℂⁿ`, a germ `g ∈ 𝒪ₙ = holomorphicGerms n` *vanishes on the set germ of `X` at the
origin* (`holomorphicGerms.VanishesOn g X`) if a representative of `g` vanishes on `X` near `0`.
These germs form the ideal `holomorphicGerms.vanishingIdeal X`, written `I(X)`.

Since `𝒪ₙ` is Noetherian, an ideal `𝔞` has a finite generating set; the common zeros of
representatives of the elements of such a set form a set `holomorphicGerms.zeroSet 𝔞`, written
`Z(𝔞)`. Only its
germ at the origin is meaningful: for any finite set whose span has the same radical as `𝔞`, in
particular for any finite generating set, the common zero set is the same near `0`
(`holomorphicGerms.eventually_mem_zeroSet_iff_of_span_eq`).

We prove the elementary half of the analytic Nullstellensatz, `√𝔞 ⊆ I(Z(𝔞))`, and reduce the
other half to prime ideals: if `I(Z(𝔭)) ⊆ 𝔭` for every prime `𝔭`, then `I(Z(𝔞)) = √𝔞` for every
ideal `𝔞` (`holomorphicGerms.vanishingIdeal_zeroSet_eq_radical_of_forall_isPrime`). The prime
case is proved for `𝔭 = 0`; for `n = 0` we prove `I(Z(𝔞)) = 𝔞` for every ideal of `𝒪₀`, whose
only prime ideal is `0`. We also show how zero sets and vanishing transform under a linear change of
coordinates.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGerms.VanishesOn`,
  `holomorphicGerms.vanishingIdeal` and `holomorphicGerms.zeroSet`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.radical_le_vanishingIdeal_zeroSet` and
  `holomorphicGerms.vanishingIdeal_zeroSet_eq_radical_of_forall_isPrime` (the reduction to prime
  ideals).
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.vanishingIdeal_zeroSet_bot` and
  `holomorphicGerms.vanishingIdeal_zeroSet_of_isPrime_of_dim_zero`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.vanishesOn_comapEquiv_zeroSet_map_iff`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

namespace holomorphicGerms

variable {n : ℕ}

/-! ### Representatives of sums, products and powers -/

theorem analyticRep_eventuallyEq_iff {g : holomorphicGerms n} {f : (Fin n → ℂ) → ℂ} :
    analyticRep g =ᶠ[𝓝 0] f ↔ (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g := by
  rw [← Germ.coe_eq, coe_analyticRep, eq_comm]

theorem analyticRep_zero_eventuallyEq :
    analyticRep (0 : holomorphicGerms n) =ᶠ[𝓝 0] 0 :=
  analyticRep_eventuallyEq_iff.2 rfl

theorem analyticRep_one_eventuallyEq :
    analyticRep (1 : holomorphicGerms n) =ᶠ[𝓝 0] 1 :=
  analyticRep_eventuallyEq_iff.2 rfl

theorem analyticRep_add_eventuallyEq (a b : holomorphicGerms n) :
    analyticRep (a + b) =ᶠ[𝓝 0] analyticRep a + analyticRep b := by
  rw [analyticRep_eventuallyEq_iff, Germ.coe_add, coe_analyticRep, coe_analyticRep]
  rfl

theorem analyticRep_mul_eventuallyEq (a b : holomorphicGerms n) :
    analyticRep (a * b) =ᶠ[𝓝 0] analyticRep a * analyticRep b := by
  rw [analyticRep_eventuallyEq_iff, Germ.coe_mul, coe_analyticRep, coe_analyticRep]
  rfl

theorem analyticRep_pow_eventuallyEq (a : holomorphicGerms n) (k : ℕ) :
    analyticRep (a ^ k) =ᶠ[𝓝 0] analyticRep a ^ k := by
  rw [analyticRep_eventuallyEq_iff, Germ.coe_pow, coe_analyticRep]
  rfl

/-! ### Vanishing on a set germ -/

/-- The germ `g` vanishes on the set germ of `X` at the origin: a representative of `g` vanishes on
`X` near `0`. -/
def VanishesOn (g : holomorphicGerms n) (X : Set (Fin n → ℂ)) : Prop :=
  ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ X → analyticRep g z = 0

/-- Vanishing can be checked on any representative. -/
theorem vanishesOn_iff_of_eventuallyEq {g : holomorphicGerms n} {X : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → ℂ} (hf : analyticRep g =ᶠ[𝓝 0] f) :
    VanishesOn g X ↔ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ X → f z = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, hf] with z hz hfz hzX
    rw [← hfz, hz hzX]
  · filter_upwards [h, hf] with z hz hfz hzX
    rw [hfz, hz hzX]

theorem vanishesOn_ofAnalyticAt {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    {X : Set (Fin n → ℂ)} :
    VanishesOn (ofAnalyticAt f hf) X ↔ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ X → f z = 0 :=
  vanishesOn_iff_of_eventuallyEq (analyticRep_eventuallyEq_iff.2 rfl)

/-- Vanishing on a set germ passes to smaller set germs. -/
theorem VanishesOn.mono {g : holomorphicGerms n} {X Y : Set (Fin n → ℂ)} (hg : VanishesOn g X)
    (h : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ Y → z ∈ X) : VanishesOn g Y := by
  filter_upwards [hg, h] with z hz hYX hzY
  exact hz (hYX hzY)

/-- The ideal `I(X)` of germs vanishing on the set germ of `X` at the origin. -/
def vanishingIdeal (X : Set (Fin n → ℂ)) : Ideal (holomorphicGerms n) where
  carrier := {g | VanishesOn g X}
  zero_mem' := by
    filter_upwards [analyticRep_zero_eventuallyEq] with z hz _
    rw [hz, Pi.zero_apply]
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, analyticRep_add_eventuallyEq a b] with z hza hzb hz hzX
    rw [hz, Pi.add_apply, hza hzX, hzb hzX, add_zero]
  smul_mem' c {b} hb := by
    filter_upwards [hb, analyticRep_mul_eventuallyEq c b] with z hzb hz hzX
    rw [smul_eq_mul, hz, Pi.mul_apply, hzb hzX, mul_zero]

@[simp]
theorem mem_vanishingIdeal {g : holomorphicGerms n} {X : Set (Fin n → ℂ)} :
    g ∈ vanishingIdeal X ↔ VanishesOn g X :=
  Iff.rfl

/-- Vanishing ideals are radical: if `gᵏ` vanishes on `X`, so does `g`. -/
theorem VanishesOn.of_pow {g : holomorphicGerms n} {X : Set (Fin n → ℂ)} {k : ℕ}
    (h : VanishesOn (g ^ k) X) : VanishesOn g X := by
  filter_upwards [h, analyticRep_pow_eventuallyEq g k] with z hz hpow hzX
  have := hz hzX
  rw [hpow, Pi.pow_apply] at this
  exact pow_eq_zero_iff'.1 this |>.1

/-! ### Zero sets of ideals -/

/-- A finite generating set of an ideal of the Noetherian ring `𝒪ₙ`, chosen once and for all. -/
def generators (I : Ideal (holomorphicGerms n)) : Finset (holomorphicGerms n) :=
  (IsNoetherian.noetherian I).choose

theorem span_generators (I : Ideal (holomorphicGerms n)) :
    Ideal.span (generators I : Set (holomorphicGerms n)) = I :=
  (IsNoetherian.noetherian I).choose_spec

/-- A representative of the zero set germ `Z(I)` of an ideal: the common zeros of the
representatives of a finite generating set. Only its germ at the origin is meaningful. -/
def zeroSet (I : Ideal (holomorphicGerms n)) : Set (Fin n → ℂ) :=
  {z | ∀ g ∈ generators I, analyticRep g z = 0}

/-- Every element of `I` vanishes on `Z(I)`. -/
theorem le_vanishingIdeal_zeroSet (I : Ideal (holomorphicGerms n)) :
    I ≤ vanishingIdeal (zeroSet I) := by
  conv_lhs => rw [← span_generators I]
  rw [Ideal.span_le]
  intro g hg
  exact Eventually.of_forall fun z hz => hz g hg

/-- **Analytic Nullstellensatz, easy half.** `√I ⊆ I(Z(I))`. -/
theorem radical_le_vanishingIdeal_zeroSet (I : Ideal (holomorphicGerms n)) :
    I.radical ≤ vanishingIdeal (zeroSet I) := by
  rintro f ⟨k, hk⟩
  exact VanishesOn.of_pow (le_vanishingIdeal_zeroSet I hk)

/-- For any finite set `S` of elements of the radical `√I`, near the origin `Z(I)` lies in the
common zero set of the representatives of `S`. A finite set of elements of `I` is the special
case. -/
theorem eventually_mem_zeroSet_imp {I : Ideal (holomorphicGerms n)}
    {S : Finset (holomorphicGerms n)}
    (hS : (S : Set (holomorphicGerms n)) ⊆ I.radical) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ zeroSet I → ∀ g ∈ S, analyticRep g z = 0 := by
  have h : ∀ g ∈ S, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ zeroSet I → analyticRep g z = 0 :=
    fun g hg => radical_le_vanishingIdeal_zeroSet I (hS hg)
  filter_upwards [(Finset.eventually_all S).2 h] with z hz hzI g hg
  exact hz g hg hzI

/-- Near the origin, `Z(I)` is the common zero set of the representatives of any finite set `S`
whose span has the same radical as `I`. A finite generating set of `I` is the special case. -/
theorem eventually_mem_zeroSet_iff_of_span_eq {I : Ideal (holomorphicGerms n)}
    {S : Finset (holomorphicGerms n)}
    (hS : (Ideal.span (S : Set (holomorphicGerms n))).radical = I.radical) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ zeroSet I ↔ ∀ g ∈ S, analyticRep g z = 0 := by
  have h1 := eventually_mem_zeroSet_imp (I := I) (S := S) (fun g hg => by
    rw [← hS]; exact Ideal.le_radical (Ideal.subset_span hg))
  -- conversely, each chosen generator vanishes on the zero set of `S`
  have hT : Ideal.span (S : Set (holomorphicGerms n)) ≤
      vanishingIdeal {z | ∀ s ∈ S, analyticRep s z = 0} := by
    rw [Ideal.span_le]
    intro s hs
    exact Eventually.of_forall fun z hz => hz s hs
  have h2 : ∀ g ∈ generators I, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      (∀ s ∈ S, analyticRep s z = 0) → analyticRep g z = 0 := by
    intro g hg
    have hgI : g ∈ I := (span_generators I) ▸ Ideal.subset_span hg
    have hgr : g ∈ (Ideal.span (S : Set (holomorphicGerms n))).radical := by
      rw [hS]; exact Ideal.le_radical hgI
    obtain ⟨k, hk⟩ := hgr
    exact VanishesOn.of_pow (hT hk)
  filter_upwards [h1, (Finset.eventually_all _).2 h2] with z hz1 hz2
  exact ⟨hz1, fun hz g hg => hz2 g hg hz⟩

/-- `Z` reverses inclusions, near the origin: if `I ⊆ √J`, then near the origin `Z(J)` lies in
`Z(I)`. The inclusion `I ⊆ J` is the special case. -/
theorem eventually_mem_zeroSet_of_le {I J : Ideal (holomorphicGerms n)} (h : I ≤ J.radical) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ zeroSet J → z ∈ zeroSet I := by
  filter_upwards [eventually_mem_zeroSet_imp (I := J) (S := generators I)
    (fun g hg => h ((span_generators I) ▸ Ideal.subset_span hg))] with z hz hzJ
  exact hz hzJ

theorem vanishingIdeal_zeroSet_mono {I J : Ideal (holomorphicGerms n)} (h : I ≤ J.radical) :
    vanishingIdeal (zeroSet I) ≤ vanishingIdeal (zeroSet J) :=
  fun _ hf => VanishesOn.mono hf (eventually_mem_zeroSet_of_le h)

/-- **Reduction of the analytic Nullstellensatz to prime ideals.** If `I(Z(𝔭)) ⊆ 𝔭` for every
prime ideal `𝔭` of `𝒪ₙ`, then `I(Z(I)) = √I` for every ideal `I`. -/
theorem vanishingIdeal_zeroSet_eq_radical_of_forall_isPrime
    (h : ∀ 𝔭 : Ideal (holomorphicGerms n), 𝔭.IsPrime → vanishingIdeal (zeroSet 𝔭) ≤ 𝔭)
    (I : Ideal (holomorphicGerms n)) : vanishingIdeal (zeroSet I) = I.radical := by
  refine le_antisymm ?_ (radical_le_vanishingIdeal_zeroSet I)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun 𝔭 h𝔭 => ?_
  exact (vanishingIdeal_zeroSet_mono (h𝔭.1.trans Ideal.le_radical)).trans (h 𝔭 h𝔭.2)

/-! ### The zero ideal and the case `n = 0` -/

/-- A germ vanishing near the origin is zero. -/
theorem eq_zero_of_eventually_analyticRep_eq_zero {g : holomorphicGerms n}
    (h : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), analyticRep g z = 0) : g = 0 := by
  rw [← ofAnalyticAt_analyticRep g]
  have h0 : (0 : holomorphicGerms n) = ofAnalyticAt 0 analyticAt_const := rfl
  rw [h0, ← Subtype.coe_inj, coe_ofAnalyticAt, coe_ofAnalyticAt, Filter.Germ.coe_eq]
  exact h

/-- `I(Z(0)) = 0`: the zero set germ of the zero ideal is a whole neighbourhood of the origin. -/
theorem vanishingIdeal_zeroSet_bot :
    vanishingIdeal (zeroSet (⊥ : Ideal (holomorphicGerms n))) = ⊥ := by
  refine le_antisymm (fun f hf => ?_) bot_le
  have hgen : ∀ g ∈ generators (⊥ : Ideal (holomorphicGerms n)), g = 0 := fun g hg => by
    have : g ∈ (⊥ : Ideal (holomorphicGerms n)) := (span_generators ⊥) ▸ Ideal.subset_span hg
    exact (Submodule.mem_bot _).1 this
  have hZ : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ zeroSet (⊥ : Ideal (holomorphicGerms n)) := by
    filter_upwards [analyticRep_zero_eventuallyEq (n := n)] with z hz g hg
    rw [hgen g hg, hz, Pi.zero_apply]
  rw [Submodule.mem_bot]
  apply eq_zero_of_eventually_analyticRep_eq_zero
  filter_upwards [hf, hZ] with z hz hzZ
  exact hz hzZ

/-- **Analytic Nullstellensatz for `𝒪₀`.** Every ideal `𝔭` of `𝒪₀ ≃+* ℂ` satisfies
`I(Z(𝔭)) = 𝔭`: it is `0`, where `I(Z(0)) = 0`, or all of `𝒪₀`. The prime case, where the only prime
ideal is `0`, is the special case. -/
theorem vanishingIdeal_zeroSet_of_isPrime_of_dim_zero {𝔭 : Ideal (holomorphicGerms 0)} :
    vanishingIdeal (zeroSet 𝔭) = 𝔭 := by
  by_cases hbot : 𝔭 = ⊥
  · rw [hbot, vanishingIdeal_zeroSet_bot]
  obtain ⟨g, hg𝔭, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hu : IsUnit g := by
    rw [isUnit_iff_evalAtZero_ne_zero]
    exact fun h0 => hg0 (evalAtZero_injective_zero (h0.trans (map_zero _).symm))
  have htop : 𝔭 = ⊤ := Ideal.eq_top_of_isUnit_mem _ hg𝔭 hu
  exact le_antisymm (le_top.trans_eq htop.symm) (le_vanishingIdeal_zeroSet 𝔭)

/-! ### Linear changes of coordinates -/

theorem analyticRep_comapEquiv_eventuallyEq (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ))
    (g : holomorphicGerms n) :
    analyticRep (comapEquiv A g) =ᶠ[𝓝 0] analyticRep g ∘ A := by
  rw [analyticRep_eventuallyEq_iff, comapEquiv_apply]
  rfl

private theorem tendsto_continuousLinearEquiv (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) :
    Tendsto A (𝓝 0) (𝓝 0) := by
  simpa using A.continuous.tendsto 0

/-- Vanishing on a set germ is transported by a linear change of coordinates: `g ∘ A` vanishes on
`A⁻¹(X)` if and only if `g` vanishes on `X`. -/
theorem vanishesOn_comapEquiv_iff (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n)
    (X : Set (Fin n → ℂ)) : VanishesOn (comapEquiv A g) (A ⁻¹' X) ↔ VanishesOn g X := by
  rw [vanishesOn_iff_of_eventuallyEq (analyticRep_comapEquiv_eventuallyEq A g)]
  refine ⟨fun h => ?_, fun h => tendsto_continuousLinearEquiv A h⟩
  have h' := tendsto_continuousLinearEquiv A.symm h
  filter_upwards [h'] with z hz hzX
  simpa using hz (by simpa using hzX)

/-- Near the origin, the zero set of the image of `I` under the change of coordinates `A` is
`A⁻¹(Z(I))`. -/
theorem eventually_mem_zeroSet_map_iff (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ))
    (I : Ideal (holomorphicGerms n)) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      z ∈ zeroSet (I.map (comapEquiv A)) ↔ A z ∈ zeroSet I := by
  classical
  have hspan : Ideal.span (((generators I).image (comapEquiv A) : Finset _) :
      Set (holomorphicGerms n)) = I.map (comapEquiv A) := by
    rw [Finset.coe_image, ← Ideal.map_span, span_generators]
  have hrep : ∀ g ∈ generators I, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      analyticRep (comapEquiv A g) z = analyticRep g (A z) :=
    fun g _ => analyticRep_comapEquiv_eventuallyEq A g
  filter_upwards [eventually_mem_zeroSet_iff_of_span_eq (congrArg Ideal.radical hspan),
    (Finset.eventually_all _).2 hrep] with z hz hrz
  rw [hz]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h g hg => (hrz g hg) ▸ h g hg, fun h g hg => (hrz g hg).trans (h g hg)⟩

/-- A germ vanishes on `Z(I)` if and only if its transform by a linear change of coordinates
vanishes on the zero set of the transformed ideal. -/
theorem vanishesOn_comapEquiv_zeroSet_map_iff (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ))
    (I : Ideal (holomorphicGerms n)) (g : holomorphicGerms n) :
    VanishesOn (comapEquiv A g) (zeroSet (I.map (comapEquiv A))) ↔ VanishesOn g (zeroSet I) := by
  rw [← vanishesOn_comapEquiv_iff A g (zeroSet I)]
  have h := eventually_mem_zeroSet_map_iff A I
  exact ⟨fun hv => hv.mono (h.mono fun z hz hzA => hz.2 hzA),
    fun hv => hv.mono (h.mono fun z hz hzZ => hz.1 hzZ)⟩

end holomorphicGerms

end MathlibExt.SeveralComplexVariables
