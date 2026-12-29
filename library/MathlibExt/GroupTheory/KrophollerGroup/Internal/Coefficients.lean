/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.KrophollerGroup.Internal.Resolution

/-!
# Coefficient modules for the Kropholler group

Let `G` be the Kropholler group, acting on the double covers `Cover` of its sites, and let `V` be
the rational permutation module of the sites. This file studies the `ℚG`-module `oddRep` of all
rational functions on `Cover` that change sign under the deck transformation, its submodule
`coeffRep` of functions of finite support, and the quotient `germRep`.

## Main definitions

* `oddRep`, `coeffRep`, `germRep`: the three modules, forming the short exact sequence
  `coeffComplex`.
* `AlmostInvariant f`: every element of the stabiliser of the base site changes `f` at finitely
  many points only.
* `radialSum r f`: the alternating sum over the levels of the values of `f` at the radius `r`.
* `baseVector`: the odd function supported over the base site.

## Main results

* `subsingleton_ext_one_siteRep`: `Ext¹(V, oddRep)` vanishes.
* `AlmostInvariant.exists_radialSum`: the radial sums of an almost invariant function are finite
  and invariant under `x` and `y` at all large radii; `radialSum_genT_inv`: `t⁻¹` changes their
  sign.
* `baseVector_almostInvariant`, `baseVector_ne`: the function `baseVector` is almost invariant,
  and is no combination of almost invariant functions of the form given by the last differential of
  the exact sequence for `G`, even up to functions of finite support.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.KrophollerGroup

open CategoryTheory CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted
open scoped commutatorElement

/-! ### The coefficient modules

The Kropholler group acts on the functions on the double covers that change sign under the deck
transformation. The coefficient module consists of those of finite support. -/

/-- The action on all functions on the double covers. -/
def funRep : Representation ℚ KrophollerGroup (Cover → ℚ) where
  toFun g := LinearMap.funLeft ℚ ℚ (g⁻¹ • ·)
  map_one' := by ext; simp [LinearMap.funLeft_apply]
  map_mul' g h := by ext; simp [LinearMap.funLeft_apply, mul_smul]

private lemma funRep_apply (g : KrophollerGroup) (f : Cover → ℚ) (p : Cover) :
    funRep g f p = f (g⁻¹ • p) := rfl

/-- The functions that change sign under the deck transformation. -/
def oddFun : Submodule ℚ (Cover → ℚ) where
  carrier := {f | ∀ p, f p.flip = -f p}
  zero_mem' p := by simp
  add_mem' {f g} hf hg p := by simp [hf p, hg p, add_comm]
  smul_mem' c f hf p := by simp [hf p]

/-- The action on functions preserves oddness under the deck transformation. -/
lemma oddFun_stable (g : KrophollerGroup) : oddFun ≤ oddFun.comap (funRep g) := fun f hf p => by
  rw [funRep_apply, funRep_apply, ← Cover.flip_smul]
  exact hf _

/-- The representation on the functions that change sign under the deck transformation. -/
abbrev oddRep : Rep ℚ KrophollerGroup := Rep.of (funRep.subrepresentation oddFun oddFun_stable)

/-- The action of `g` on an odd function is precomposition by the action of `g⁻¹`. -/
lemma oddRep_apply (g : KrophollerGroup) (f : oddFun) (p : Cover) :
    (oddRep.ρ g f).1 p = f.1 (g⁻¹ • p) := rfl

/-- The submodule of odd functions of finite support. -/
def finOdd : Submodule ℚ oddFun where
  carrier := {f | (Function.support f.1).Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (Set.Finite.union hf hg).subset (Function.support_add _ _)
  smul_mem' c f hf := Set.Finite.subset hf (Function.support_const_smul_subset c f.1)

/-- The action on odd functions preserves finite support. -/
lemma finOdd_stable (g : KrophollerGroup) : finOdd ≤ finOdd.comap (oddRep.ρ g) := fun f hf => by
  refine (Set.Finite.image (g • ·) hf).subset fun p hp => ?_
  exact ⟨g⁻¹ • p, hp, smul_inv_smul g p⟩

/-- The coefficient module: odd functions of finite support. -/
abbrev coeffRep : Rep ℚ KrophollerGroup := oddRep.subrepresentation finOdd finOdd_stable

/-- Odd functions modulo those of finite support. -/
abbrev germRep : Rep ℚ KrophollerGroup := oddRep.quotient finOdd finOdd_stable

/-- The complex of finitely supported odd functions, all odd functions and their quotient. -/
abbrev coeffComplex : ShortComplex (Rep ℚ KrophollerGroup) :=
  ShortComplex.mk (oddRep.subtype finOdd finOdd_stable) (oddRep.mkQ finOdd finOdd_stable) (by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_))
    exact (Submodule.Quotient.mk_eq_zero _).2 f.2)

/-- The complex of coefficient modules is short exact. -/
lemma coeffComplex_shortExact : coeffComplex.ShortExact where
  exact := Rep.exact_of_forall fun f hf => ⟨⟨f, (Submodule.Quotient.mk_eq_zero _).1 hf⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-! ### Elements of the stabiliser acting by the deck transformation -/

private lemma genX_inv_smul_cover (p : Cover) : genX⁻¹ • p = (coverShift 0).symm p := by
  rw [inv_smul_eq_iff, genX_smul_cover, Equiv.apply_symm_apply]

private lemma genY_inv_smul_cover (p : Cover) : genY⁻¹ • p = (coverShift 1).symm p := by
  rw [inv_smul_eq_iff, genY_smul_cover, Equiv.apply_symm_apply]

private lemma commutator_smul_cover (p : Cover) : ⁅genX, genY⁆ • p =
    ⟨p.radius, p.level, p.point, p.sheet + (potential p.radius (p.point - omegaPow 1) +
      potential p.radius (p.point - omegaPow 2))⟩ := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, genY_inv_smul_cover,
    genX_inv_smul_cover, genY_smul_cover, genX_smul_cover, ← curvature_eq p.radius p.level p.point]
  ext
  · rfl
  · rfl
  · simp; ring
  · simp; ring
  · simp only [coverShift_apply_sheet, coverShift_symm_apply_sheet, coverShift_apply_radius,
      coverShift_symm_apply_radius, coverShift_apply_level, coverShift_symm_apply_level,
      coverShift_apply_point, coverShift_symm_apply_point, add_zero]
    rw [show p.point - omegaPow (p.level + 1) - omegaPow p.level + omegaPow (p.level + 1) =
      p.point - omegaPow p.level by abel]
    linear_combination -h2 (edgeSign p.radius (p.level + 1) (p.point - omegaPow (p.level + 1))) -
      h2 (edgeSign p.radius p.level (p.point - omegaPow (p.level + 1) - omegaPow p.level))

/-- The conjugate of the commutator of `x` and `y` by `(xⁱ yʲ)⁻¹`. -/
def probe (i j : ℤ) : KrophollerGroup :=
  (genX ^ i * genY ^ j)⁻¹ * ⁅genX, genY⁆ * (genX ^ i * genY ^ j)

private lemma probe_mem (i j : ℤ) : probe i j ∈ torsionGroup := by
  have h : ⁅genX, genY⁆ ∈ torsionGroup := Subgroup.commutator_mem_commutator genX_mem genY_mem
  simpa [probe] using torsionGroup_normal.conj_mem _ h (genX ^ i * genY ^ j)⁻¹

/-- The probe flips the sheet if the translated point has size greater than the radius plus 7. -/
lemma probe_smul (i j : ℤ) (p : Cover) (h : (p.radius : ℝ) + 7 <
    size (p.point + (i • omegaPow p.level + j • omegaPow (p.level + 1)))) :
    probe i j • p = p.flip := by
  set g := genX ^ i * genY ^ j with hg
  have hs : (g • p).site =
      ⟨p.level, p.point + (i • omegaPow p.level + j • omegaPow (p.level + 1))⟩ := by
    rw [Cover.site_smul, hg, mul_smul, genY_zpow_smul, genX_zpow_smul]
    ext <;> simp [Cover.site] <;> ring
  have hp : (g • p).point = p.point + (i • omegaPow p.level + j • omegaPow (p.level + 1)) :=
    congrArg Site.point hs
  have hc : ⁅genX, genY⁆ • g • p = (g • p).flip := by
    rw [commutator_smul_cover, curvature_eq_one _ _ (by rw [Cover.radius_smul, hp]; exact h)]
    rfl
  rw [probe, ← hg, mul_smul, mul_smul, hc, Cover.flip_smul, inv_smul_smul]

/-- Some element of `torsionGroup` sends the given point to the opposite sheet. -/
lemma exists_smul_eq_flip (p : Cover) : ∃ a ∈ torsionGroup, a • p = p.flip := by
  obtain ⟨i, j, -, h⟩ := exists_far p.level p.point (p.radius + 8)
  refine ⟨probe i j, probe_mem i j, probe_smul i j p (lt_of_lt_of_le ?_ h)⟩
  push_cast
  linarith [size_nonneg p.point]

private lemma Cover.flip_flip (p : Cover) : p.flip.flip = p := by
  have h2 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
  ext <;> simp [Cover.flip, h2]

/-- If `a` flips `p` and an odd function agrees at `a⁻¹ • p` and `p`, it vanishes at `p`. -/
lemma eq_zero_of_flip {f : oddFun} {a : KrophollerGroup} {p : Cover}
    (hf : f.1 (a⁻¹ • p) = f.1 p) (ha : a • p = p.flip) : f.1 p = 0 := by
  have h1 : a⁻¹ • p = p.flip := by
    rw [inv_smul_eq_iff, ← Cover.flip_smul, ha, Cover.flip_flip]
  rw [h1, f.2 p] at hf
  linarith

/-! ### Vanishing of the first extension group -/

private lemma finsum_nat_eq_add {f : ℕ → ℚ} {J : ℕ} (hJ : ∀ j ≥ J, f j = 0) :
    ∑ᶠ j, f j = f 0 + ∑ᶠ j, f (j + 1) := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (J + 1)) f fun j hj => by
      by_contra h
      exact hj (hJ j (by simp at h; lia)),
    finsum_eq_sum_of_support_subset (s := Finset.range J) (fun j => f (j + 1)) fun j hj => by
      by_contra h
      exact hj (hJ (j + 1) (by simp at h; lia)),
    Finset.sum_range_succ', add_comm]

/-- The first extension group of `siteRep` by `oddRep` vanishes. -/
theorem subsingleton_ext_one_siteRep : Subsingleton (Abelian.Ext siteRep oddRep 1) := by
  obtain ⟨A, hA, hfin, hle, hmem⟩ := exists_finite_filtration
  have hinv : ∀ n, IsUnit (Nat.card (A n) : ℚ) := fun n => by
    have := hfin n
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.card_pos.ne')
  refine Rep.subsingleton_ext_one_ofMulAction hA origin
    (fun n g hg => torsionGroup_smul (hle n hg) origin) exists_smul_origin hmem hfin hinv oddRep
    fun F => ?_
  -- the value of `F` at the `j`-th shift of `s`, as an odd function
  let τ : Rep.Telescope A → Rep.Telescope A := Rep.Telescope.shift hA
  let G : ℕ → Rep.Telescope A → oddFun := fun j s => F.hom (MonoidAlgebra.single (τ^[j] s) 1)
  have hτ : ∀ (j : ℕ) (g : KrophollerGroup) (s : Rep.Telescope A), τ^[j] (g • s) = g • τ^[j] s := by
    intro j g s
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
                   exact Rep.Telescope.shift_smul hA g _
  have hG : ∀ (j : ℕ) (g : KrophollerGroup) (s : Rep.Telescope A) (p : Cover),
      (G j (g • s)).1 p = (G j s).1 (g⁻¹ • p) := by
    intro j g s p
    have h1 : G j (g • s) = oddRep.ρ g (G j s) := by
      change F.hom (MonoidAlgebra.single (τ^[j] (g • s)) 1) = _
      rw [hτ, ← Rep.hom_comm_apply]
      congr 1
      exact (Representation.ofMulAction_single g (τ^[j] s) 1).symm
    rw [h1]; rfl
  -- for every point the values vanish eventually
  have hev : ∀ (s : Rep.Telescope A) (p : Cover), ∃ J, ∀ j ≥ J, (G j s).1 p = 0 := by
    rintro ⟨n, s⟩ p
    induction s using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ha, hap⟩ := exists_smul_eq_flip (g⁻¹ • p)
      obtain ⟨m, hm⟩ := hmem a (torsionGroup_smul ha origin)
      refine ⟨m, fun j hj => ?_⟩
      have h1 : (g * a * g⁻¹) • p = p.flip := by
        rw [mul_smul, mul_smul, hap, ← Cover.flip_smul, smul_inv_smul]
      refine eq_zero_of_flip (a := g * a * g⁻¹) ?_ h1
      rw [← hG]
      have h2 : τ^[j] ⟨n, (g : KrophollerGroup ⧸ A n)⟩ =
          ⟨n + j, (g : KrophollerGroup ⧸ A (n + j))⟩ := Rep.Telescope.iterate_shift hA n j g
      have h4 : (g * a * g⁻¹) • (⟨n + j, (g : KrophollerGroup ⧸ A (n + j))⟩ : Rep.Telescope A) =
          ⟨n + j, (g : KrophollerGroup ⧸ A (n + j))⟩ := by
        refine Rep.Telescope.mk_eq_mk rfl ?_
        have h3 := (A (n + j)).inv_mem (hA (show m ≤ n + j by lia) hm)
        simpa [mul_assoc] using h3
      have h5 : G j ((g * a * g⁻¹) • ⟨n, (g : KrophollerGroup ⧸ A n)⟩) =
          G j ⟨n, (g : KrophollerGroup ⧸ A n)⟩ := by
        change F.hom (MonoidAlgebra.single (τ^[j] _) 1) = F.hom (MonoidAlgebra.single (τ^[j] _) 1)
        rw [hτ, h2, h4]
      rw [h5]
  let Φ : Rep.Telescope A → oddFun := fun s => ⟨fun p => ∑ᶠ j, (G j s).1 p, fun p => by
    simp only [(G _ s).2 p, finsum_neg_distrib]⟩
  have hΦ : ∀ (g : KrophollerGroup) (s : Rep.Telescope A), Φ (g • s) = oddRep.ρ g (Φ s) :=
    fun g s => Subtype.ext (funext fun p => finsum_congr fun j => hG j g s p)
  have hΦ' : ∀ s, (Rep.ofMulActionHom oddRep Φ hΦ).hom (MonoidAlgebra.single s 1) = Φ s := fun s =>
    (Rep.ofMulActionHom_single oddRep Φ hΦ s 1).trans (one_smul ℚ _)
  refine ⟨Rep.ofMulActionHom oddRep Φ hΦ, Rep.ofMulAction_hom_ext fun s => ?_⟩
  have h1 : (Rep.ofMulActionMap ℚ τ (Rep.Telescope.shift_smul hA) ≫
      Rep.ofMulActionHom oddRep Φ hΦ).hom (MonoidAlgebra.single s 1) = Φ (τ s) := by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, ← hΦ']
    congr 1
    exact MonoidAlgebra.mapDomainLinearMap_single τ 1 s
  have h2 : (Rep.ofMulActionHom oddRep Φ hΦ - Rep.ofMulActionMap ℚ τ (Rep.Telescope.shift_smul hA) ≫
      Rep.ofMulActionHom oddRep Φ hΦ).hom (MonoidAlgebra.single s 1) = Φ s - Φ (τ s) := by
    rw [← h1, ← hΦ']; rfl
  refine Eq.trans ?_ h2.symm
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨J, hJ⟩ := hev s p
  have h3 := finsum_nat_eq_add hJ
  change (G 0 s).1 p = (∑ᶠ j, (G j s).1 p) - ∑ᶠ j, (G j (τ s)).1 p
  rw [h3]
  have h4 : ∀ j, G (j + 1) s = G j (τ s) := fun j => rfl
  simp only [h4, add_sub_cancel_right]

/-! ### The radius-wise sums -/

/- The point of the first sheet over a site in the double cover of a given radius. -/
private def firstSheet (r : ℕ) (q : Site) : Cover := ⟨r, q.level, q.point, 0⟩

private lemma firstSheet_injective (r : ℕ) : Function.Injective (firstSheet r) := fun q q' h => by
  have h1 := congrArg Cover.level h
  have h2 := congrArg Cover.point h
  exact Site.ext h1 h2

/- The alternating sum over the levels of the values of an odd function at a given radius. -/
private def radialSum (r : ℕ) (f : oddFun) : ℚ :=
  ∑ᶠ q : Site, (-1 : ℚ) ^ q.level * f.1 (firstSheet r q)

/- The function has finite support at the given radius. -/
private def FiniteAt (r : ℕ) (f : oddFun) : Prop := {p : Cover | p.radius = r ∧ f.1 p ≠ 0}.Finite

private lemma FiniteAt.support {r : ℕ} {f : oddFun} (hf : FiniteAt r f) :
    (Function.support fun q : Site => (-1 : ℚ) ^ q.level * f.1 (firstSheet r q)).Finite := by
  refine (Set.Finite.preimage (firstSheet_injective r).injOn hf).subset fun q hq => ?_
  exact ⟨rfl, right_ne_zero_of_mul hq⟩

private lemma FiniteAt.smul {r : ℕ} {f : oddFun} (hf : FiniteAt r f) (g : KrophollerGroup) :
    FiniteAt r (oddRep.ρ g f) := by
  refine (Set.Finite.image (g • ·) hf).subset fun p hp => ?_
  exact ⟨g⁻¹ • p, ⟨by rw [Cover.radius_smul]; exact hp.1, hp.2⟩, smul_inv_smul g p⟩

private lemma FiniteAt.add {r : ℕ} {f g : oddFun} (hf : FiniteAt r f) (hg : FiniteAt r g) :
    FiniteAt r (f + g) := by
  refine (Set.Finite.union hf hg).subset fun p hp => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, hp.1, true_and, not_or, not_not] at h
  exact hp.2 (by simp [h.1, h.2])

private lemma FiniteAt.neg {r : ℕ} {f : oddFun} (hf : FiniteAt r f) : FiniteAt r (-f) := by
  refine Set.Finite.subset hf fun p hp => ⟨hp.1, fun h => hp.2 (by simp [h])⟩

private lemma radialSum_add {r : ℕ} {f g : oddFun} (hf : FiniteAt r f) (hg : FiniteAt r g) :
    radialSum r (f + g) = radialSum r f + radialSum r g := by
  rw [radialSum, radialSum, radialSum, ← finsum_add_distrib hf.support hg.support]
  refine finsum_congr fun q => ?_
  simp [mul_add]

private lemma radialSum_neg (r : ℕ) (f : oddFun) : radialSum r (-f) = -radialSum r f := by
  rw [radialSum, radialSum, ← finsum_neg_distrib]
  refine finsum_congr fun q => ?_
  simp

private lemma radialSum_sub {r : ℕ} {f g : oddFun} (hf : FiniteAt r f) (hg : FiniteAt r g) :
    radialSum r (f - g) = radialSum r f - radialSum r g := by
  rw [sub_eq_add_neg, radialSum_add hf hg.neg, radialSum_neg, ← sub_eq_add_neg]

/-- Each element of `torsionGroup` changes the odd function at only finitely many points. -/
def AlmostInvariant (f : oddFun) : Prop := ∀ a ∈ torsionGroup, oddRep.ρ a f - f ∈ finOdd

/- An odd function of finite support vanishes at all large radii. -/
private lemma exists_radius {f : oddFun} (hf : f ∈ finOdd) :
    ∃ N, ∀ p : Cover, N ≤ p.radius → f.1 p = 0 := by
  obtain ⟨N, hN⟩ := (Set.Finite.image Cover.radius hf).bddAbove
  refine ⟨N + 1, fun p hp => ?_⟩
  by_contra h
  have := hN ⟨p, h, rfl⟩
  lia

/- At large radii an almost invariant function is unchanged by a given element of the
stabiliser, hence vanishes where that element changes the sheet. -/
private lemma AlmostInvariant.exists_vanishing {f : oddFun} (hf : AlmostInvariant f)
    {a : KrophollerGroup}
    (ha : a ∈ torsionGroup) : ∃ N, ∀ p : Cover, N ≤ p.radius → a • p = p.flip → f.1 p = 0 := by
  obtain ⟨N, hN⟩ := exists_radius (hf a ha)
  exact ⟨N, fun p hp hap => eq_zero_of_flip (sub_eq_zero.1 (hN p hp)) hap⟩

/- At large radii the support of an almost invariant function stays inside the ball, and does not
leave it under the probes of length `8`. -/
private lemma AlmostInvariant.exists_bound {f : oddFun} (hf : AlmostInvariant f) :
    ∃ N, ∀ p : Cover, N ≤ p.radius → f.1 p ≠ 0 → size p.point + 1 ≤ p.radius ∧
      size (p.point + (8 : ℤ) • omegaPow p.level) ≤ p.radius + 7 ∧
      size (p.point + (8 : ℤ) • omegaPow (p.level + 1)) ≤ p.radius + 7 := by
  obtain ⟨N₁, h₁⟩ := hf.exists_vanishing (probe_mem 8 0)
  obtain ⟨N₂, h₂⟩ := hf.exists_vanishing (probe_mem (-8) 0)
  obtain ⟨N₃, h₃⟩ := hf.exists_vanishing (probe_mem 0 8)
  obtain ⟨N₄, h₄⟩ := hf.exists_vanishing (probe_mem 0 (-8))
  refine ⟨N₁ + N₂ + N₃ + N₄, fun p hp hne => ?_⟩
  have k₁ : size (p.point + ((8 : ℤ) • omegaPow p.level + (0 : ℤ) • omegaPow (p.level + 1))) ≤
      p.radius + 7 := not_lt.1 fun h => hne (h₁ p (by lia) (probe_smul 8 0 p h))
  have k₂ : size (p.point + ((-8 : ℤ) • omegaPow p.level + (0 : ℤ) • omegaPow (p.level + 1))) ≤
      p.radius + 7 := not_lt.1 fun h => hne (h₂ p (by lia) (probe_smul (-8) 0 p h))
  have k₃ : size (p.point + ((0 : ℤ) • omegaPow p.level + (8 : ℤ) • omegaPow (p.level + 1))) ≤
      p.radius + 7 := not_lt.1 fun h => hne (h₃ p (by lia) (probe_smul 0 8 p h))
  have k₄ : size (p.point + ((0 : ℤ) • omegaPow p.level + (-8 : ℤ) • omegaPow (p.level + 1))) ≤
      p.radius + 7 := not_lt.1 fun h => hne (h₄ p (by lia) (probe_smul 0 (-8) p h))
  refine ⟨?_, by simpa using k₁, by simpa using k₃⟩
  obtain ⟨i, j, hij, h⟩ := exists_far p.level p.point 8
  have h' : size p.point + 8 ≤ p.radius + 7 := by
    refine le_trans (by exact_mod_cast h) ?_
    rcases hij with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    exacts [k₁, k₂, k₃, k₄]
  linarith

/- An edge inside the support of an almost invariant function carries the trivial sign. -/
private lemma edgeSign_eq_zero_of_bound (r : ℕ) (n : ℤ) (u : ℤ × ℤ) (h : size u + 1 ≤ r)
    (h' : size (u + (8 : ℤ) • omegaPow n) ≤ r + 7) : edgeSign r n u = 0 := by
  by_cases hn : n = 0
  · subst hn; exact edgeSign_zero r u
  · refine edgeSign_eq_zero r n u (by linarith) (not_lt.1 fun hlt => ?_)
    have h1 := size_add_le_of_lt n hn u 8 (by norm_num) (by linarith)
    rw [show ((8 : ℕ) : ℝ) - 1 = 7 by norm_num] at h1
    change _ ≤ size (u + (8 : ℤ) • omegaPow n) at h1
    linarith

/- The points of bounded size form a finite set. -/
private lemma finite_size_le (B : ℝ) : {u : ℤ × ℤ | size u ≤ B}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine ((Set.finite_Icc (-(4 * M : ℤ)) (4 * M)).prod
    (Set.finite_Icc (-(4 * M : ℤ)) (4 * M))).subset fun u hu => ?_
  have hu' : size u ≤ M := le_trans hu hM
  have h1 : |realEmb u - conjEmb u| ≤ size u := abs_sub _ _
  have h2 : |realEmb u| ≤ size u := le_add_of_nonneg_right (abs_nonneg _)
  have h3 : realEmb u - conjEmb u = u.2 * √5 := by
    rw [realEmb, conjEmb, ← Real.goldenRatio_sub_goldenConj]; ring
  have h5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
  have h6 : |(u.2 : ℝ)| ≤ M := by
    have h7 : |(u.2 : ℝ)| * √5 ≤ M := by
      rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √5)] at h1
      linarith
    nlinarith [abs_nonneg (u.2 : ℝ)]
  have h8 : |(u.1 : ℝ)| ≤ 3 * M := by
    have h9 : (u.1 : ℝ) = realEmb u - u.2 * Real.goldenRatio := by rw [realEmb]; ring
    have h10 : |(u.2 : ℝ) * Real.goldenRatio| ≤ 2 * M := by
      rw [abs_mul, abs_of_pos Real.goldenRatio_pos]
      nlinarith [abs_nonneg (u.2 : ℝ), Real.goldenRatio_lt_two, Real.goldenRatio_pos]
    rw [h9]
    linarith [abs_sub (realEmb u) (u.2 * Real.goldenRatio)]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [abs_le] at h6 h8
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (-(4 * M : ℤ) : ℝ) ≤ u.1 := by push_cast; linarith
    exact_mod_cast this
  · have : (u.1 : ℝ) ≤ (4 * M : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · have : (-(4 * M : ℤ) : ℝ) ≤ u.2 := by push_cast; linarith
    exact_mod_cast this
  · have : (u.2 : ℝ) ≤ (4 * M : ℤ) := by push_cast; linarith
    exact_mod_cast this

private lemma omegaPow_injective : Function.Injective omegaPow := fun m n h => by
  have h1 := congrArg realEmb h
  rw [realEmb_omegaPow, realEmb_omegaPow] at h1
  exact zpow_right_injective₀ Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' h1

private lemma smul_firstSheet_cases (g : KrophollerGroup) (r : ℕ) (q : Site) :
    g⁻¹ • firstSheet r (g • q) = firstSheet r q ∨
      g⁻¹ • firstSheet r (g • q) = (firstSheet r q).flip := by
  have h1 : (g⁻¹ • firstSheet r (g • q)).radius = r := by rw [Cover.radius_smul]; rfl
  have h2 : (g⁻¹ • firstSheet r (g • q)).site = q := by
    rw [Cover.site_smul]
    exact inv_smul_smul g q
  have h3 := congrArg Site.level h2
  have h4 := congrArg Site.point h2
  have h5 : ∀ x : ZMod 2, x = 0 ∨ x = 0 + 1 := by decide
  rcases h5 (g⁻¹ • firstSheet r (g • q)).sheet with h | h
  · exact Or.inl (Cover.ext h1 h3 h4 h)
  · exact Or.inr (Cover.ext h1 h3 h4 h)

/- A level-preserving element that carries no sign on the support of `f` at radius `r` does not
change the radius-wise sum of `f`. -/
private lemma radialSum_smul_eq {g : KrophollerGroup} (hg : ∀ q : Site,
    (g • q).level = q.level) {r : ℕ}
    {f : oddFun} (h : ∀ q, f.1 (firstSheet r q) ≠ 0 → g • firstSheet r q = firstSheet r (g • q)) :
    radialSum r (oddRep.ρ g f) = radialSum r f := by
  rw [radialSum, ← finsum_comp_equiv (MulAction.toPerm g), radialSum]
  refine finsum_congr fun q => ?_
  rw [MulAction.toPerm_apply, hg, oddRep_apply]
  congr 1
  by_cases h0 : f.1 (firstSheet r q) = 0
  · rcases smul_firstSheet_cases g r q with h1 | h1
    · rw [h1]
    · rw [h1, f.2, h0, neg_zero]
  · rw [← h q h0, inv_smul_smul]

private lemma genT_smul_firstSheet (r : ℕ) (q : Site) :
    genT • firstSheet r q = firstSheet r (genT • q) := by
  rw [genT_smul_cover, genT_smul]; rfl

/- The generator `t⁻¹` changes the sign of the radius-wise sums. -/
private lemma radialSum_genT_inv (r : ℕ) (f : oddFun) :
    radialSum r (oddRep.ρ genT⁻¹ f) = -radialSum r f := by
  rw [radialSum, ← finsum_comp_equiv (MulAction.toPerm genT⁻¹), radialSum, ← finsum_neg_distrib]
  refine finsum_congr fun q => ?_
  have h1 : genT⁻¹ • q = ⟨q.level + 1, q.point⟩ := by
    rw [inv_smul_eq_iff, genT_smul]; ext <;> simp
  rw [MulAction.toPerm_apply, oddRep_apply, inv_inv, genT_smul_firstSheet, smul_inv_smul, h1]
  change (-1 : ℚ) ^ (q.level + 1) * _ = _
  rw [zpow_add_one₀ (by norm_num)]
  ring

/- The invariance of the radius-wise sums of an almost invariant function. -/
private lemma AlmostInvariant.exists_radialSum {f : oddFun} (hf : AlmostInvariant f) :
    ∃ N, ∀ r, N ≤ r → FiniteAt r f ∧ radialSum r (oddRep.ρ genX f) = radialSum r f ∧
      radialSum r (oddRep.ρ genY f) = radialSum r f := by
  obtain ⟨N, hN⟩ := hf.exists_bound
  refine ⟨N, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · -- both the point and the level are confined to finite sets
    have hB := finite_size_le (2 * r + 7)
    have hL : {n : ℤ | (8 : ℤ) • omegaPow n ∈ {u : ℤ × ℤ | size u ≤ 2 * r + 7}}.Finite := by
      refine Set.Finite.preimage (Function.Injective.injOn fun m n h => omegaPow_injective ?_) hB
      exact smul_right_injective (ℤ × ℤ) (show (8 : ℤ) ≠ 0 by norm_num) h
    refine (((hL.prod hB).prod (Set.finite_univ (α := ZMod 2))).image
      fun q => (⟨r, q.1.1, q.1.2, q.2⟩ : Cover)).subset ?_
    rintro ⟨i, n, u, ε⟩ ⟨rfl, hne⟩
    obtain ⟨h1, h2, -⟩ := hN _ hr hne
    refine ⟨((n, u), ε), ⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
    · have h3 : size ((8 : ℤ) • omegaPow n) ≤ size (u + (8 : ℤ) • omegaPow n) + size u := by
        unfold size
        rw [realEmb_add, conjEmb_add]
        have h4 := abs_sub_abs_le_abs_add (realEmb ((8 : ℤ) • omegaPow n)) (realEmb u)
        have h5 := abs_sub_abs_le_abs_add (conjEmb ((8 : ℤ) • omegaPow n)) (conjEmb u)
        rw [add_comm (realEmb u), add_comm (conjEmb u)]
        linarith
      change size _ ≤ _
      dsimp only at h1 h2
      linarith
    · change size _ ≤ _
      dsimp only at h1
      have := size_nonneg u
      linarith
  · refine radialSum_smul_eq (fun q => by rw [genX_smul]) fun q hq => ?_
    obtain ⟨h1, h2, -⟩ := hN (firstSheet r q) hr hq
    have h3 : edgeSign r q.level q.point = 0 := edgeSign_eq_zero_of_bound r _ _ h1 h2
    rw [genX_smul_cover, genX_smul]
    ext <;> simp [firstSheet, h3]
  · refine radialSum_smul_eq (fun q => by rw [genY_smul]) fun q hq => ?_
    obtain ⟨h1, -, h2⟩ := hN (firstSheet r q) hr hq
    have h3 : edgeSign r (q.level + 1) q.point = 0 := edgeSign_eq_zero_of_bound r _ _ h1 h2
    rw [genY_smul_cover, genY_smul]
    ext <;> simp [firstSheet, h3]

/-! ### The distinguished almost invariant function -/

open Classical in
/-- The odd function supported over the base site with value one on the first sheet. -/
def baseVector : oddFun :=
  ⟨fun p => if p.site = origin then (if p.sheet = 0 then 1 else -1) else 0, fun p => by
    have h : p.flip.site = p.site := rfl
    have h2 : ∀ x : ZMod 2, x + 1 = 0 ↔ ¬x = 0 := by decide
    have h3 : p.flip.sheet = p.sheet + 1 := rfl
    simp only [h, h3, h2]
    by_cases h4 : p.site = origin <;> by_cases h5 : p.sheet = 0 <;> simp [h4, h5]⟩

/- Every group element acts without sign near a given site when the radius is large. -/
private lemma exists_smul_mk (g : KrophollerGroup) : ∀ q : Site, ∃ N, ∀ r, N ≤ r → ∀ ε : ZMod 2,
    g • (⟨r, q.level, q.point, ε⟩ : Cover) = ⟨r, (g • q).level, (g • q).point, ε⟩ := by
  have hs : ∀ (n : ℤ) (u : ℤ × ℤ), ∃ N : ℕ, ∀ r, N ≤ r → edgeSign r n u = 0 := by
    intro n u
    obtain ⟨N, hN⟩ := exists_nat_ge (max (size u) (size (u + omegaPow n)))
    refine ⟨N, fun r hr => edgeSign_eq_zero r n u ?_ ?_⟩
    · exact (le_max_left _ _).trans (hN.trans (by exact_mod_cast hr))
    · exact (le_max_right _ _).trans (hN.trans (by exact_mod_cast hr))
  induction g using group_induction with
  | one => intro q; exact ⟨0, fun r _ ε => by rw [one_smul, one_smul]⟩
  | mul g h hg hh =>
    intro q
    obtain ⟨N, hN⟩ := hh q
    obtain ⟨N', hN'⟩ := hg (h • q)
    exact ⟨N + N', fun r hr ε => by
      rw [mul_smul, hN r (by lia), hN' r (by lia), mul_smul]⟩
  | inv g hg =>
    intro q
    obtain ⟨N, hN⟩ := hg (g⁻¹ • q)
    refine ⟨N, fun r hr ε => ?_⟩
    rw [inv_smul_eq_iff, hN r hr, smul_inv_smul]
  | x =>
    intro q
    obtain ⟨N, hN⟩ := hs q.level q.point
    exact ⟨N, fun r hr ε => by rw [genX_smul_cover, genX_smul]; ext <;> simp [hN r hr]⟩
  | y =>
    intro q
    obtain ⟨N, hN⟩ := hs (q.level + 1) q.point
    exact ⟨N, fun r hr ε => by rw [genY_smul_cover, genY_smul]; ext <;> simp [hN r hr]⟩
  | t => intro q; exact ⟨0, fun r _ ε => by rw [genT_smul_cover, genT_smul]; rfl⟩

/-- The distinguished odd function is almost invariant. -/
lemma baseVector_almostInvariant : AlmostInvariant baseVector := by
  intro a ha
  obtain ⟨N, hN⟩ := exists_smul_mk a⁻¹ origin
  have hfix : ∀ q : Site, a⁻¹ • q = q := torsionGroup_smul (inv_mem ha)
  refine Set.Finite.subset (((Set.finite_Iio N).prod (Set.finite_univ (α := ZMod 2))).image
    fun q => (⟨q.1, 0, 0, q.2⟩ : Cover)) ?_
  rintro ⟨r, n, u, ε⟩ hp
  have hp' : baseVector.1 (a⁻¹ • ⟨r, n, u, ε⟩) - baseVector.1 ⟨r, n, u, ε⟩ ≠ 0 := hp
  have hsite : (a⁻¹ • (⟨r, n, u, ε⟩ : Cover)).site = ⟨n, u⟩ := by
    rw [Cover.site_smul]; exact hfix _
  by_cases h0 : (⟨n, u⟩ : Site) = origin
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ u = 0 := ⟨congrArg Site.level h0, congrArg Site.point h0⟩
    refine ⟨(r, ε), ⟨?_, trivial⟩, rfl⟩
    by_contra hr
    refine hp' ?_
    have h1 := hN r (not_lt.1 hr) ε
    rw [hfix] at h1
    rw [show (⟨r, 0, 0, ε⟩ : Cover) = ⟨r, origin.level, origin.point, ε⟩ from rfl, h1, sub_self]
  · refine absurd ?_ hp'
    have h1 : baseVector.1 (a⁻¹ • ⟨r, n, u, ε⟩) = 0 := by
      refine ite_eq_right ?_
      rw [hsite]; exact h0
    have h2 : baseVector.1 ⟨r, n, u, ε⟩ = 0 := ite_eq_right h0
    rw [h1, h2, sub_zero]

private lemma radialSum_baseVector (r : ℕ) : radialSum r baseVector = 1 := by
  rw [radialSum, finsum_eq_single _ origin fun q hq => ?_]
  · have h : baseVector.1 (firstSheet r origin) = 1 := (ite_eq_left rfl).trans (ite_eq_left rfl)
    rw [h]; simp [origin]
  · have h : baseVector.1 (firstSheet r q) = 0 := ite_eq_right hq
    rw [h, mul_zero]

/-- Modulo finite support, no almost invariant triple gives the base vector via `diff₃`. -/
theorem baseVector_ne {n₁ n₂ n₃ w : oddFun} (h₁ : AlmostInvariant n₁) (h₂ : AlmostInvariant n₂)
    (h₃ : AlmostInvariant n₃) (hw : w ∈ finOdd)
    (h : baseVector = (-n₁ - oddRep.ρ genT⁻¹ (oddRep.ρ genY n₁)) + (n₂ - oddRep.ρ genY n₂) +
      (oddRep.ρ genX n₃ - n₃) + w) : False := by
  obtain ⟨N₁, k₁⟩ := h₁.exists_radialSum
  obtain ⟨N₂, k₂⟩ := h₂.exists_radialSum
  obtain ⟨N₃, k₃⟩ := h₃.exists_radialSum
  obtain ⟨N₄, k₄⟩ := exists_radius hw
  let r := N₁ + N₂ + N₃ + N₄
  obtain ⟨f₁, -, y₁⟩ := k₁ r (by lia)
  obtain ⟨f₂, -, y₂⟩ := k₂ r (by lia)
  obtain ⟨f₃, x₃, -⟩ := k₃ r (by lia)
  have fw : FiniteAt r w := by
    refine Set.finite_empty.subset fun p hp => hp.2 (k₄ p ?_)
    rw [hp.1]; lia
  have sw : radialSum r w = 0 := by
    rw [radialSum]
    refine (finsum_congr fun q => ?_).trans finsum_zero
    rw [k₄ (firstSheet r q) (show N₄ ≤ r by lia), mul_zero]
  have key := congrArg (radialSum r) h
  have g₁ : FiniteAt r (-n₁ - oddRep.ρ genT⁻¹ (oddRep.ρ genY n₁)) := by
    rw [sub_eq_add_neg]; exact f₁.neg.add ((f₁.smul _).smul _).neg
  have g₂ : FiniteAt r (n₂ - oddRep.ρ genY n₂) := by
    rw [sub_eq_add_neg]; exact f₂.add (f₂.smul _).neg
  have g₃ : FiniteAt r (oddRep.ρ genX n₃ - n₃) := by
    rw [sub_eq_add_neg]; exact (f₃.smul _).add f₃.neg
  rw [radialSum_baseVector, radialSum_add ((g₁.add g₂).add g₃) fw, radialSum_add (g₁.add g₂) g₃,
    radialSum_add g₁ g₂, radialSum_sub f₁.neg ((f₁.smul _).smul _), radialSum_neg,
    radialSum_genT_inv, y₁, radialSum_sub f₂ (f₂.smul _), y₂, radialSum_sub (f₃.smul _) f₃, x₃,
    sw] at key
  norm_num at key

end MathlibExt.GroupTheory.KrophollerGroup
