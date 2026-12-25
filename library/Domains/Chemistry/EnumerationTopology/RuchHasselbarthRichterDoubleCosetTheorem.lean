/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.EnumerationTopology.LigandAssignments
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Ruch–Hässelbarth–Richter double coset theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Young subgroup.** For a map $f_0 : \{0, \dots, n-1\} \to \{0, \dots, m-1\}$, a permutation
$\sigma$ of $\{0, \dots, n-1\}$ lies in the Young subgroup $S_\lambda$ of $f_0$ if
$f_0 \circ \sigma = f_0$.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§4, p. 162), where it is the stabilizer of a map of the given
content. -/
def InYoung {n m : ℕ} (f₀ : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) : Prop := f₀ ∘ ⇑σ = f₀

/-- **Same left coset of the Young subgroup.** Permutations $\pi$ and $\pi'$ of
$\{0, \dots, n-1\}$ lie in the same left coset of the Young subgroup of $f_0$ if
$\pi^{-1}\pi'$ lies in it.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§4, p. 162). -/
def leftCosetRel {n m : ℕ} (f₀ : Fin n → Fin m) (π π' : Equiv.Perm (Fin n)) : Prop :=
  InYoung f₀ (π⁻¹ * π')

/-- **Same double coset.** For a subgroup $G$ of the permutations of $\{0, \dots, n-1\}$,
permutations $\pi$ and $\pi'$ lie in the same double coset $G\pi S_\lambda$ if
$\pi' = g\pi s$ for some $g \in G$ and some $s$ in the Young subgroup of $f_0$.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (Theorem 4.2, p. 162). -/
def doubleCosetRel {n m : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m)
    (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∃ g ∈ G, ∃ s, InYoung f₀ s ∧ π' = g * π * s

private theorem comp_perm_mem_contentMaps {n m : ℕ} {lam : Fin m → ℕ} {f : Fin n → Fin m}
    (hf : f ∈ contentMaps (Fin n) (Fin m) lam) (σ : Equiv.Perm (Fin n)) :
    f ∘ ⇑σ ∈ contentMaps (Fin n) (Fin m) lam := by
  intro j
  let e : {x : Fin n // f x = j} ≃ {x : Fin n // f (σ x) = j} :=
    { toFun := fun x => ⟨σ⁻¹ x.1, by simp [x.2]⟩
      invFun := fun y => ⟨σ y.1, y.2⟩
      left_inv := fun ⟨x, _⟩ => by simp
      right_inv := fun ⟨y, _⟩ => by simp }
  exact (Nat.card_congr e.symm).trans (hf j)

private theorem inYoung_inv {n m : ℕ} {f₀ : Fin n → Fin m} {σ : Equiv.Perm (Fin n)}
    (h : InYoung f₀ σ) : InYoung f₀ σ⁻¹ := by
  funext x
  have hx := congrFun h (σ⁻¹ x)
  simpa using hx.symm

private theorem inYoung_mul {n m : ℕ} {f₀ : Fin n → Fin m} {σ τ : Equiv.Perm (Fin n)}
    (hσ : InYoung f₀ σ) (hτ : InYoung f₀ τ) : InYoung f₀ (σ * τ) := by
  funext x
  simp only [Function.comp_apply, Equiv.Perm.coe_mul]
  exact (congrFun hσ (τ x)).trans (congrFun hτ x)

private theorem leftCosetRel_iff_comp_inv_eq {n m : ℕ} (f₀ : Fin n → Fin m)
    (π π' : Equiv.Perm (Fin n)) :
    f₀ ∘ ⇑π⁻¹ = f₀ ∘ ⇑π'⁻¹ ↔ leftCosetRel f₀ π π' := by
  constructor
  · intro h
    funext x
    simpa [Equiv.Perm.mul_apply] using congrFun h (π' x)
  · intro h
    funext x
    simpa [Equiv.Perm.mul_apply] using congrFun h (π'⁻¹ x)

private theorem exists_perm_comp_inv_eq {n m : ℕ} {lam : Fin m → ℕ} {f₀ f : Fin n → Fin m}
    (hf₀ : f₀ ∈ contentMaps (Fin n) (Fin m) lam)
    (hf : f ∈ contentMaps (Fin n) (Fin m) lam) :
    ∃ π : Equiv.Perm (Fin n), f₀ ∘ ⇑π⁻¹ = f := by
  classical
  let e : ∀ j : Fin m, {x : Fin n // f₀ x = j} ≃ {x : Fin n // f x = j} := fun j =>
    Fintype.equivOfCardEq <| by
      simpa only [Nat.card_eq_fintype_card] using (hf₀ j).trans (hf j).symm
  let π : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv e
  refine ⟨π, funext fun x => ?_⟩
  exact (Equiv.ofFiberEquiv_map e (π⁻¹ x)).symm.trans (congrArg f (π.apply_symm_apply x))

private theorem doubleCosetRel_iff_isSameIsomer {n m : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m)
    (π π' : Equiv.Perm (Fin n)) :
    doubleCosetRel G f₀ π π' ↔
      IsSameIsomer G (f₀ ∘ ⇑π⁻¹) (f₀ ∘ ⇑π'⁻¹) := by
  constructor
  · rintro ⟨g, hg, s, hs, rfl⟩
    refine ⟨⟨g, hg⟩, fun x => ?_⟩
    have hsmul : ((⟨g, hg⟩ : G)⁻¹ • x) = g⁻¹ x := rfl
    rw [hsmul]
    have hs' := inYoung_inv hs
    simp only [Function.comp_apply, mul_inv_rev, Equiv.Perm.mul_apply]
    exact congrFun hs' (π⁻¹ (g⁻¹ x))
  · rintro ⟨⟨g, hg⟩, h⟩
    refine ⟨g, hg, π⁻¹ * g⁻¹ * π', ?_, by group⟩
    funext x
    have hsmul : ((⟨g, hg⟩ : G)⁻¹ • π' x) = g⁻¹ (π' x) := rfl
    have hx := h (π' x)
    rw [hsmul] at hx
    simpa [Equiv.Perm.mul_apply] using hx.symm

private noncomputable def doubleCosetSizeEquiv {n m : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m) (π : Equiv.Perm (Fin n)) :
    G × {σ : Equiv.Perm (Fin n) // InYoung f₀ σ} ≃
      {π' : Equiv.Perm (Fin n) // doubleCosetRel G f₀ π π'} ×
        {g : Equiv.Perm (Fin n) // g ∈ G ∧ InYoung f₀ (π⁻¹ * g * π)} :=
  let g₀ (π' : {x : Equiv.Perm (Fin n) // doubleCosetRel G f₀ π x}) : Equiv.Perm (Fin n) :=
    Classical.choose π'.2
  have hg₀ (π' : {x // doubleCosetRel G f₀ π x}) : g₀ π' ∈ G :=
    (Classical.choose_spec π'.2).1
  let s₀ (π' : {x // doubleCosetRel G f₀ π x}) : Equiv.Perm (Fin n) :=
    Classical.choose (Classical.choose_spec π'.2).2
  have hs₀ (π' : {x // doubleCosetRel G f₀ π x}) : InYoung f₀ (s₀ π') :=
    (Classical.choose_spec (Classical.choose_spec π'.2).2).1
  have hπ' (π' : {x // doubleCosetRel G f₀ π x}) : π'.1 = g₀ π' * π * s₀ π' :=
    (Classical.choose_spec (Classical.choose_spec π'.2).2).2
  { toFun := fun ⟨g, σ⟩ =>
      let π' : {x // doubleCosetRel G f₀ π x} :=
        ⟨g.1 * π * σ.1, g.1, g.2, σ.1, σ.2, rfl⟩
      have hconj : π⁻¹ * ((g₀ π')⁻¹ * g.1) * π = s₀ π' * σ.1⁻¹ := by
        have hmul : g.1 * π * σ.1 = g₀ π' * π * s₀ π' := hπ' π'
        calc π⁻¹ * ((g₀ π')⁻¹ * g.1) * π
            = π⁻¹ * (g₀ π')⁻¹ * (g.1 * π * σ.1) * σ.1⁻¹ := by group
          _ = π⁻¹ * (g₀ π')⁻¹ * (g₀ π' * π * s₀ π') * σ.1⁻¹ := by rw [hmul]
          _ = s₀ π' * σ.1⁻¹ := by group
      ⟨π', ⟨(g₀ π')⁻¹ * g.1, G.mul_mem (G.inv_mem (hg₀ π')) g.2,
        hconj.symm ▸ inYoung_mul (hs₀ π') (inYoung_inv σ.2)⟩⟩
    invFun := fun ⟨π', h⟩ =>
      have hprod : (g₀ π' * h.1) * π * ((π⁻¹ * h.1 * π)⁻¹ * s₀ π') = π'.1 := by
        calc (g₀ π' * h.1) * π * ((π⁻¹ * h.1 * π)⁻¹ * s₀ π')
            = g₀ π' * π * s₀ π' := by group
          _ = π'.1 := (hπ' π').symm
      ⟨⟨g₀ π' * h.1, G.mul_mem (hg₀ π') h.2.1⟩,
        ⟨(π⁻¹ * h.1 * π)⁻¹ * s₀ π', inYoung_mul (inYoung_inv h.2.2) (hs₀ π')⟩⟩
    left_inv := fun ⟨g, σ⟩ => by
      dsimp only
      let π' : {x // doubleCosetRel G f₀ π x} :=
        ⟨g.1 * π * σ.1, g.1, g.2, σ.1, σ.2, rfl⟩
      ext : 2
      · change g₀ π' * ((g₀ π')⁻¹ * g.1) = g.1
        group
      · change (π⁻¹ * ((g₀ π')⁻¹ * g.1) * π)⁻¹ * s₀ π' = σ.1
        have hmul : g₀ π' * π * s₀ π' = g.1 * π * σ.1 := (hπ' π').symm
        calc (π⁻¹ * ((g₀ π')⁻¹ * g.1) * π)⁻¹ * s₀ π'
            = π⁻¹ * g.1⁻¹ * (g₀ π' * π * s₀ π') := by group
          _ = π⁻¹ * g.1⁻¹ * (g.1 * π * σ.1) := by rw [hmul]
          _ = σ.1 := by group
    right_inv := fun ⟨π', h⟩ => by
      dsimp only
      have hprod : (g₀ π' * h.1) * π * ((π⁻¹ * h.1 * π)⁻¹ * s₀ π') = π'.1 := by
        calc (g₀ π' * h.1) * π * ((π⁻¹ * h.1 * π)⁻¹ * s₀ π')
            = g₀ π' * π * s₀ π' := by group
          _ = π'.1 := (hπ' π').symm
      let π'' : {x // doubleCosetRel G f₀ π x} :=
        ⟨(g₀ π' * h.1) * π * ((π⁻¹ * h.1 * π)⁻¹ * s₀ π'),
          g₀ π' * h.1, G.mul_mem (hg₀ π') h.2.1,
          (π⁻¹ * h.1 * π)⁻¹ * s₀ π',
          inYoung_mul (inYoung_inv h.2.2) (hs₀ π'), rfl⟩
      have heq : π'' = π' := Subtype.ext hprod
      refine Prod.ext heq (Subtype.ext ?_)
      change (g₀ π'')⁻¹ * (g₀ π' * h.1) = h.1
      rw [heq]
      group }

private theorem finsum_subgroup_eq_finset_sum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (G : Subgroup (Equiv.Perm (Fin n))) (F : Equiv.Perm (Fin n) → M) :
    ∑ᶠ g ∈ G, F g =
      ∑ g ∈ (Set.toFinite (G : Set (Equiv.Perm (Fin n)))).toFinset, F g := by
  have hcoe : (∑ᶠ g ∈ G, F g) = ∑ᶠ g ∈ (G : Set (Equiv.Perm (Fin n))), F g := rfl
  rw [hcoe, finsum_mem_eq_finite_toFinset_sum]

private theorem burnside_aux {n m : ℕ} (lam : Fin m → ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m)
    (hf₀ : f₀ ∈ contentMaps (Fin n) (Fin m) lam)
    [MulAction G (contentMaps (Fin n) (Fin m) lam)]
    (hsmul : ∀ (g : G) (f : contentMaps (Fin n) (Fin m) lam),
      (g • f : contentMaps (Fin n) (Fin m) lam).1 = f.1 ∘ ⇑g.1⁻¹) :
    (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) = (Nat.card G : ℚ)⁻¹ *
      ∑ᶠ g ∈ G, (Nat.card
        {f // f ∈ contentMaps (Fin n) (Fin m) lam ∧ f ∘ ⇑g = f} : ℚ) := by
  classical
  let Ω := contentMaps (Fin n) (Fin m) lam
  have hisom : ∀ a b : Ω,
      IsSameIsomer G (a : Fin n → Fin m) b ↔ MulAction.orbitRel G Ω b a := by
    intro a b
    have hrel : MulAction.orbitRel G Ω b a ↔ ∃ g : G, g • a = b :=
      MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff
    rw [hrel]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, Subtype.ext (funext fun x => ?_)⟩
      have hs := congrFun (hsmul g a) x
      exact hs.trans (hg x).symm
    · rintro ⟨g, hg⟩
      refine ⟨g, fun x => ?_⟩
      have hs := congrFun (hsmul g a) x
      exact ((congrFun (congrArg Subtype.val hg) x).symm.trans hs)
  have eOrb : Isomers G (Fin n) (Fin m) lam ≃ MulAction.orbitRel.Quotient G Ω :=
    { toFun := Quot.lift (Quotient.mk (MulAction.orbitRel G Ω)) fun a b h =>
        @Quotient.sound _ (MulAction.orbitRel G Ω) _ _
          ((MulAction.orbitRel G Ω).symm ((hisom a b).mp h))
      invFun := fun q => Quotient.liftOn q (Quot.mk _) fun a b h =>
        Quot.sound ((hisom a b).mpr ((MulAction.orbitRel G Ω).symm h))
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  let toIsom (π : Equiv.Perm (Fin n)) : Isomers G (Fin n) (Fin m) lam :=
    Quot.mk _ ⟨f₀ ∘ ⇑π⁻¹, comp_perm_mem_contentMaps hf₀ π⁻¹⟩
  let fromIsom (f : Ω) : Quot (doubleCosetRel G f₀) :=
    Quot.mk _ (Classical.choose (exists_perm_comp_inv_eq hf₀ f.2))
  let eDC : Quot (doubleCosetRel G f₀) ≃ Isomers G (Fin n) (Fin m) lam :=
    { toFun := Quot.lift toIsom fun _ _ h =>
        Quot.sound ((doubleCosetRel_iff_isSameIsomer G f₀ _ _).mp h)
      invFun := Quot.lift fromIsom fun f₁ f₂ h => Quot.sound <| by
        rw [doubleCosetRel_iff_isSameIsomer,
          Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f₁.2),
          Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f₂.2)]
        exact h
      left_inv := fun q => Quot.inductionOn q fun π => Quot.sound <| by
        have hspec := Classical.choose_spec (exists_perm_comp_inv_eq hf₀
          (comp_perm_mem_contentMaps hf₀ π⁻¹))
        rw [doubleCosetRel_iff_isSameIsomer, hspec]
        exact ⟨1, fun x => by simp⟩
      right_inv := fun q => Quot.inductionOn q fun f => by
        dsimp only [toIsom, fromIsom]
        congr 1
        exact Subtype.ext (Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f.2)) }
  have hcard_dc :
      Nat.card (Quot (doubleCosetRel G f₀)) = Nat.card (MulAction.orbitRel.Quotient G Ω) :=
    Nat.card_congr (eDC.trans eOrb)
  let s : Finset (Equiv.Perm (Fin n)) := (Set.toFinite (G : Set (Equiv.Perm (Fin n)))).toFinset
  let eG : s ≃ G :=
    { toFun := fun g => ⟨g.1, (Set.Finite.mem_toFinset _).mp g.2⟩
      invFun := fun g => ⟨g.1, (Set.Finite.mem_toFinset _).mpr g.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eSigma : (Σ g : s, MulAction.fixedBy Ω (eG g)) ≃
      MulAction.orbitRel.Quotient G Ω × G :=
    (Equiv.sigmaCongrLeft eG).trans (MulAction.sigmaFixedByEquivOrbitsProdGroup G Ω)
  have hburn_nat :
      (∑ g ∈ s, Nat.card {f : Fin n → Fin m // f ∈ Ω ∧ f ∘ ⇑g = f}) =
        Nat.card (Quot (doubleCosetRel G f₀)) * Nat.card G := by
    have hfix : ∀ g : G,
        Nat.card (MulAction.fixedBy Ω g) =
          Nat.card {f : Fin n → Fin m // f ∈ Ω ∧ f ∘ ⇑g.1 = f} := fun g => by
      have eFix :
          MulAction.fixedBy Ω g ≃
            {f : Fin n → Fin m // f ∈ Ω ∧ f ∘ ⇑g.1 = f} :=
        { toFun := fun f => ⟨f.1.1, f.1.2, by
            funext x
            have h1 := congrFun (congrArg Subtype.val f.2) (g.1 x)
            have h2 := congrFun (hsmul g f.1) (g.1 x)
            have h3 : f.1.1 (g.1⁻¹ (g.1 x)) = f.1.1 (g.1 x) := h2.symm.trans h1
            simpa using h3.symm⟩
          invFun := fun f => ⟨⟨f.1, f.2.1⟩, Subtype.ext <| funext fun x => by
            have h2 := congrFun (hsmul g ⟨f.1, f.2.1⟩) x
            have h3 := congrFun f.2.2 (g.1⁻¹ x)
            exact h2.trans (by simpa using h3.symm)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Nat.card_congr eFix
    have hcard_sig := Nat.card_congr eSigma
    rw [Nat.card_sigma, Nat.card_prod, ← hcard_dc] at hcard_sig
    rw [← Finset.sum_coe_sort s]
    calc (∑ g : s, Nat.card {f : Fin n → Fin m // f ∈ Ω ∧ f ∘ ⇑g.1 = f})
        = ∑ g : s, Nat.card (MulAction.fixedBy Ω (eG g)) :=
          Finset.sum_congr rfl fun g _ => (hfix (eG g)).symm
      _ = Nat.card (Quot (doubleCosetRel G f₀)) * Nat.card G := hcard_sig
  have hburnQ :
      (∑ g ∈ s, (Nat.card {f : Fin n → Fin m // f ∈ Ω ∧ f ∘ ⇑g = f} : ℚ)) =
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) * (Nat.card G : ℚ) := by
    exact_mod_cast hburn_nat
  have hGne : (Nat.card G : ℚ) ≠ 0 := by
    have : Nonempty G := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [finsum_subgroup_eq_finset_sum]
  change (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) =
    (Nat.card G : ℚ)⁻¹ * ∑ g ∈ s, (Nat.card {f // f ∈ Ω ∧ f ∘ ⇑g = f} : ℚ)
  rw [hburnQ, mul_comm (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ), inv_mul_cancel_left₀ hGne]

private theorem burnside_doubleCoset {n m : ℕ} (lam : Fin m → ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m)
    (hf₀ : f₀ ∈ contentMaps (Fin n) (Fin m) lam) :
    (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) = (Nat.card G : ℚ)⁻¹ *
      ∑ᶠ g ∈ G, (Nat.card
        {f // f ∈ contentMaps (Fin n) (Fin m) lam ∧ f ∘ ⇑g = f} : ℚ) := by
  let instMA : MulAction G (contentMaps (Fin n) (Fin m) lam) :=
    { smul := fun g f => ⟨f.1 ∘ ⇑g.1⁻¹, comp_perm_mem_contentMaps f.2 g.1⁻¹⟩
      one_smul := fun _ => Subtype.ext rfl
      mul_smul := fun g₁ g₂ f => Subtype.ext <| funext fun x => by
        change f.1 (((g₁ * g₂ : G).1)⁻¹ x) = f.1 ((g₂.1)⁻¹ ((g₁.1)⁻¹ x))
        rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply] }
  exact @burnside_aux n m lam G f₀ hf₀ instMA fun _ _ => rfl

private abbrev OrbitIdx {n : ℕ} (g : Equiv.Perm (Fin n)) : Type :=
  {x : Fin n // x ∉ g.support} ⊕ g.cycleFactorsFinset

private def orbitWeight {n : ℕ} (g : Equiv.Perm (Fin n)) : OrbitIdx g → ℕ :=
  Sum.elim (fun _ => 1) (fun c => c.1.support.card)

private noncomputable def orbitMap {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : OrbitIdx g :=
  if hx : x ∈ g.support then
    Sum.inr ⟨g.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩
  else Sum.inl ⟨x, hx⟩

private theorem orbitMap_apply_self {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitMap g (g x) = orbitMap g x := by
  by_cases hx : x ∈ g.support
  · have hgx : g x ∈ g.support :=
      Equiv.Perm.mem_support.mpr (mt g.injective.eq_iff.mp (Equiv.Perm.mem_support.mp hx))
    have hsc : g.cycleOf (g x) = g.cycleOf x :=
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl g x)).cycleOf_eq.symm
    simp only [orbitMap, hx, hgx, ↓reduceDIte]
    exact congrArg Sum.inr (Subtype.ext hsc)
  · have hfx : g x = x := Equiv.Perm.notMem_support.mp hx
    rw [hfx]

private theorem orbitMap_eq_inl_iff {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n)
    (y : {y : Fin n // y ∉ g.support}) :
    orbitMap g x = Sum.inl y ↔ x = y.1 := by
  unfold orbitMap
  split_ifs with hx
  · simp only [false_iff]
    intro h
    cases h
    exact y.2 hx
  · simp [Subtype.ext_iff]

private theorem orbitMap_eq_inr_iff {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n)
    (c : g.cycleFactorsFinset) :
    orbitMap g x = Sum.inr c ↔ x ∈ c.1.support := by
  unfold orbitMap
  split_ifs with hx
  · constructor
    · intro h
      have heq : g.cycleOf x = c.1 := by
        simpa using congrArg Subtype.val (Sum.inr.inj h)
      rw [← heq, Equiv.Perm.mem_support_cycleOf_iff]
      exact ⟨Equiv.Perm.SameCycle.refl g x, hx⟩
    · intro hxc
      refine congrArg Sum.inr (Subtype.ext ?_)
      by_contra hne
      have hdisj := g.cycleFactorsFinset_pairwise_disjoint
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx) c.2 hne
      have h1 : x ∈ (g.cycleOf x).support :=
        Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl g x, hx⟩
      rcases hdisj x with hleft | hright
      · exact (Equiv.Perm.mem_support.mp h1) hleft
      · exact (Equiv.Perm.mem_support.mp hxc) hright
  · simp only [false_iff]
    intro hxc
    exact hx (Equiv.Perm.mem_cycleFactorsFinset_support_le c.2 hxc)

private theorem orbitMap_surjective {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Function.Surjective (orbitMap g) := by
  rintro (y | c)
  · exact ⟨y.1, (orbitMap_eq_inl_iff g y.1 y).mpr rfl⟩
  · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1
    have hpos : 0 < c.1.support.card := Nat.lt_of_lt_of_le (by decide) hcyc.two_le_card_support
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (orbitMap_eq_inr_iff g x c).mpr hx⟩

private theorem card_fiber_orbitMap {n : ℕ} (g : Equiv.Perm (Fin n)) (ω : OrbitIdx g) :
    Nat.card {x : Fin n // orbitMap g x = ω} = orbitWeight g ω := by
  rcases ω with y | c
  · let e : {x : Fin n // orbitMap g x = Sum.inl y} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨y.1, (orbitMap_eq_inl_iff g y.1 y).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext ((orbitMap_eq_inl_iff g x y).mp hx).symm
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans Nat.card_unique
  · let e : {x : Fin n // orbitMap g x = Sum.inr c} ≃ c.1.support :=
      { toFun := fun x => ⟨x.1, (orbitMap_eq_inr_iff g x.1 c).mp x.2⟩
        invFun := fun x => ⟨x.1, (orbitMap_eq_inr_iff g x.1 c).mpr x.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl

private theorem fixedMap_const_on_orbit {n m : ℕ} {g : Equiv.Perm (Fin n)} {f : Fin n → Fin m}
    (hf : f ∘ ⇑g = f) {x y : Fin n} (hxy : orbitMap g x = orbitMap g y) : f x = f y := by
  cases horb : orbitMap g x with
  | inl z =>
      have hx := (orbitMap_eq_inl_iff g x z).mp horb
      have hy := (orbitMap_eq_inl_iff g y z).mp (hxy.symm.trans horb)
      rw [hx, hy]
  | inr c =>
      have hx : x ∈ c.1.support := (orbitMap_eq_inr_iff g x c).mp horb
      have hy : y ∈ c.1.support := (orbitMap_eq_inr_iff g y c).mp (hxy.symm.trans horb)
      obtain ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
      obtain ⟨k, rfl⟩ := hcyc.exists_pow_eq (Equiv.Perm.mem_support.mp hx)
        (Equiv.Perm.mem_support.mp hy)
      have hpow : ∀ i : ℕ, (c.1 ^ i) x ∈ c.1.support ∧ (g ^ i) x = (c.1 ^ i) x := by
        intro i
        induction i with
        | zero => exact ⟨hx, rfl⟩
        | succ i ih =>
            have hc_mem : c.1 ((c.1 ^ i) x) ∈ c.1.support := by
              rw [Equiv.Perm.mem_support]
              exact mt c.1.injective.eq_iff.mp (Equiv.Perm.mem_support.mp ih.1)
            refine ⟨by simpa [pow_succ'] using hc_mem, ?_⟩
            simp only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
            rw [ih.2, (hagree _ ih.1).symm]
      have hfpow : ∀ i : ℕ, f ((g ^ i) x) = f x := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
            simp only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
            exact (congrFun hf ((g ^ i) x)).trans ih
      rw [← (hpow k).2, hfpow k]

private noncomputable def orbitFunEquiv {n m : ℕ} (g : Equiv.Perm (Fin n)) :
    {f : Fin n → Fin m // f ∘ ⇑g = f} ≃ (OrbitIdx g → Fin m) :=
  { toFun := fun f ω => f.1 (Classical.choose (orbitMap_surjective g ω))
    invFun := fun h => ⟨h ∘ orbitMap g, funext fun x => congrArg h (orbitMap_apply_self g x)⟩
    left_inv := fun ⟨_, hf⟩ => Subtype.ext <| funext fun x =>
      fixedMap_const_on_orbit hf (Classical.choose_spec (orbitMap_surjective g (orbitMap g x)))
    right_inv := fun h => funext fun ω =>
      congrArg h (Classical.choose_spec (orbitMap_surjective g ω)) }

private theorem comp_orbitMap_mem_contentMaps_iff {n m : ℕ} {lam : Fin m → ℕ}
    (g : Equiv.Perm (Fin n)) (h : OrbitIdx g → Fin m) :
    h ∘ orbitMap g ∈ contentMaps (Fin n) (Fin m) lam ↔
      (∑ ω : OrbitIdx g, Finsupp.single (h ω) (orbitWeight g ω)) =
        Finsupp.equivFunOnFinite.symm lam := by
  have hfiber : ∀ j : Fin m,
      Nat.card {x : Fin n // (h ∘ orbitMap g) x = j} =
        (∑ ω : OrbitIdx g, Finsupp.single (h ω) (orbitWeight g ω)) j := by
    intro j
    dsimp only [Function.comp_apply]
    let e : {x : Fin n // h (orbitMap g x) = j} ≃
        Σ ω : {ω : OrbitIdx g // h ω = j}, {x : Fin n // orbitMap g x = ω.1} :=
      { toFun := fun x => ⟨⟨orbitMap g x.1, x.2⟩, ⟨x.1, rfl⟩⟩
        invFun := fun ⟨ω, x⟩ => ⟨x.1, by simp [x.2, ω.2]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, hx⟩⟩ => by cases hx; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [card_fiber_orbitMap, Finset.sum_apply', Finsupp.single_apply]
    classical
    have hfil :
        (∑ ω : {ω : OrbitIdx g // h ω = j}, orbitWeight g ω.1) =
          ∑ ω ∈ Finset.univ.filter (fun ω : OrbitIdx g => h ω = j), orbitWeight g ω := by
      let esub : {ω : OrbitIdx g // h ω = j} ≃
          ↥(Finset.univ.filter (fun ω : OrbitIdx g => h ω = j)) :=
        { toFun := fun ω => ⟨ω.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩⟩
          invFun := fun ω => ⟨ω.1, (Finset.mem_filter.mp ω.2).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun ω : OrbitIdx g => h ω = j))]
      exact Fintype.sum_equiv esub _ _ fun _ => rfl
    rw [hfil, Finset.sum_filter]
  constructor
  · intro hm
    ext j
    rw [← hfiber j, hm j]
    rfl
  · intro heq j
    rw [hfiber j, heq]
    rfl

private theorem psumPart_eq_prod_orbitIdx {n m : ℕ} (g : Equiv.Perm (Fin n)) :
    MvPolynomial.psumPart (Fin m) ℚ g.partition =
      ∏ ω : OrbitIdx g, ∑ j : Fin m,
        (MvPolynomial.X j : MvPolynomial (Fin m) ℚ) ^ orbitWeight g ω := by
  rw [MvPolynomial.psumPart, Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
    Equiv.Perm.cycleType_def, Multiset.map_map, Multiset.map_replicate,
    Multiset.prod_replicate, Fintype.prod_sum_type]
  simp_rw [Function.comp_apply]
  have h1 :
      (g.cycleFactorsFinset.1.map fun x => MvPolynomial.psum (Fin m) ℚ x.support.card).prod =
        ∏ c : g.cycleFactorsFinset, ∑ j : Fin m,
          (MvPolynomial.X j : MvPolynomial (Fin m) ℚ) ^ orbitWeight g (Sum.inr c) := by
    rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort g.cycleFactorsFinset]
    rfl
  have h2 :
      MvPolynomial.psum (Fin m) ℚ 1 ^ (Fintype.card (Fin n) - g.support.card) =
        ∏ x : {x : Fin n // x ∉ g.support}, ∑ j : Fin m,
          (MvPolynomial.X j : MvPolynomial (Fin m) ℚ) ^ orbitWeight g (Sum.inl x) := by
    change MvPolynomial.psum (Fin m) ℚ 1 ^ (Fintype.card (Fin n) - g.support.card) =
      ∏ _ : {x : Fin n // x ∉ g.support}, MvPolynomial.psum (Fin m) ℚ 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [h1, h2, mul_comm]

private theorem coeff_psumPart_eq_card {n m : ℕ} (lam : Fin m → ℕ)
    (g : Equiv.Perm (Fin n)) :
    (MvPolynomial.psumPart (Fin m) ℚ g.partition).coeff
        (Finsupp.equivFunOnFinite.symm lam) =
      (Nat.card {f // f ∈ contentMaps (Fin n) (Fin m) lam ∧ f ∘ ⇑g = f} : ℚ) := by
  classical
  rw [psumPart_eq_prod_orbitIdx, Fintype.prod_sum]
  have hprod : ∀ h : OrbitIdx g → Fin m,
      (∏ ω : OrbitIdx g,
        (MvPolynomial.X (h ω) : MvPolynomial (Fin m) ℚ) ^ orbitWeight g ω) =
        MvPolynomial.monomial (∑ ω : OrbitIdx g, Finsupp.single (h ω) (orbitWeight g ω))
          (1 : ℚ) := by
    intro h
    have aux : ∀ s : Finset (OrbitIdx g),
        (∏ ω ∈ s, (MvPolynomial.X (h ω) : MvPolynomial (Fin m) ℚ) ^ orbitWeight g ω) =
          MvPolynomial.monomial (∑ ω ∈ s, Finsupp.single (h ω) (orbitWeight g ω)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact aux Finset.univ
  have hsum_poly :
      (∑ h : OrbitIdx g → Fin m,
        ∏ ω : OrbitIdx g,
          (MvPolynomial.X (h ω) : MvPolynomial (Fin m) ℚ) ^ orbitWeight g ω) =
        ∑ h : OrbitIdx g → Fin m,
          MvPolynomial.monomial (∑ ω : OrbitIdx g, Finsupp.single (h ω) (orbitWeight g ω))
            (1 : ℚ) :=
    Finset.sum_congr rfl fun h _ => hprod h
  rw [hsum_poly, MvPolynomial.coeff_sum]
  have hcoeff :
      (∑ h : OrbitIdx g → Fin m,
        (MvPolynomial.monomial (∑ ω : OrbitIdx g, Finsupp.single (h ω) (orbitWeight g ω))
          (1 : ℚ)).coeff (Finsupp.equivFunOnFinite.symm lam)) =
        ∑ h : OrbitIdx g → Fin m,
          if h ∘ orbitMap g ∈ contentMaps (Fin n) (Fin m) lam then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun h _ => by
      rw [MvPolynomial.coeff_monomial, comp_orbitMap_mem_contentMaps_iff]
      split_ifs <;> rfl
  rw [hcoeff]
  have hboole :
      (∑ h : OrbitIdx g → Fin m,
        if h ∘ orbitMap g ∈ contentMaps (Fin n) (Fin m) lam then (1 : ℚ) else 0) =
        (Nat.card {h : OrbitIdx g → Fin m //
          h ∘ orbitMap g ∈ contentMaps (Fin n) (Fin m) lam} : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hboole]
  let e : {f : Fin n → Fin m // f ∈ contentMaps (Fin n) (Fin m) lam ∧ f ∘ ⇑g = f} ≃
      {h : OrbitIdx g → Fin m // h ∘ orbitMap g ∈ contentMaps (Fin n) (Fin m) lam} :=
    { toFun := fun f => ⟨orbitFunEquiv g ⟨f.1, f.2.2⟩, by
        have hl := congrArg Subtype.val ((orbitFunEquiv g).symm_apply_apply ⟨f.1, f.2.2⟩)
        change ((orbitFunEquiv g).symm (orbitFunEquiv g ⟨f.1, f.2.2⟩)).1 ∈ _
        rw [hl]
        exact f.2.1⟩
      invFun := fun h => ⟨h.1 ∘ orbitMap g, h.2,
        ((orbitFunEquiv g).symm h.1).2⟩
      left_inv := fun f => Subtype.ext <| by
        change ((orbitFunEquiv g).symm (orbitFunEquiv g ⟨f.1, f.2.2⟩)).1 = f.1
        exact congrArg Subtype.val ((orbitFunEquiv g).symm_apply_apply ⟨f.1, f.2.2⟩)
      right_inv := fun h => Subtype.ext <| (orbitFunEquiv g).right_inv h.1 }
  exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr e).symm

private theorem inYoung_id_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    InYoung (id : Fin n → Fin n) σ ↔ σ = 1 :=
  ⟨fun h => Equiv.Perm.ext (congrFun h), fun h => h ▸ rfl⟩

private theorem doubleCosetRel_alternating4_iff (π π' : Equiv.Perm (Fin 4)) :
    doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4) π π' ↔
      Equiv.Perm.sign π = Equiv.Perm.sign π' := by
  constructor
  · rintro ⟨g, hg, s, hs, rfl⟩
    obtain rfl := (inYoung_id_iff s).mp hs
    rw [mul_one, map_mul, Equiv.Perm.mem_alternatingGroup.mp hg, one_mul]
  · intro h
    refine ⟨π' * π⁻¹, ?_, 1, (inYoung_id_iff 1).mpr rfl, by group⟩
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, ← h, mul_inv_cancel]

private theorem card_doubleCoset_alternating4 :
    Nat.card (Quot (doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4))) = 2 := by
  let e : Quot (doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4)) ≃ Bool :=
    { toFun := Quot.lift (fun π => decide (Equiv.Perm.sign π = 1)) fun π π' h => by
        simp [(doubleCosetRel_alternating4_iff π π').mp h]
      invFun := fun b => if b then Quot.mk _ 1 else Quot.mk _ (Equiv.swap 0 1)
      left_inv := fun q => Quot.inductionOn q fun π => by
        dsimp only
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
        · simp only [h, decide_true, ↓reduceIte]
          exact Quot.sound ((doubleCosetRel_alternating4_iff 1 π).mpr h.symm)
        · have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
            Equiv.Perm.sign_swap (by decide)
          have hdec : decide (Equiv.Perm.sign π = 1) = false :=
            decide_eq_false (by rw [h]; decide)
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Quot.sound ((doubleCosetRel_alternating4_iff _ π).mpr (hs.trans h.symm))
      right_inv := fun b => by
        cases b <;> simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Ruch–Hässelbarth–Richter double coset theorem.** Let $n \ge 1$, let
$\lambda = (\lambda_0, \dots, \lambda_{m-1})$ be a composition of $n$ into $m$ positive parts,
let $G$ be a subgroup of the permutation group $S_n$ of the sites $\{0, \dots, n-1\}$, and let
$f_0$ be a ligand assignment of content $\lambda$, a map from the sites to
$\{0, \dots, m-1\}$ taking each value $j$ exactly $\lambda_j$ times. Write $S_\lambda$ for the
Young subgroup $\{\sigma : f_0 \circ \sigma = f_0\}$ and $\Omega_\lambda$ for the set of ligand
assignments of content $\lambda$. There is a map $\varphi : S_n \to \Omega_\lambda$ with
$\varphi(\pi) = f_0 \circ \pi^{-1}$ such that

1. $\varphi(\sigma\pi) = \varphi(\pi) \circ \sigma^{-1}$;
2. $\varphi$ induces a bijection from the left cosets $\pi S_\lambda$ onto $\Omega_\lambda$ and a
   bijection from the double cosets $G\pi S_\lambda$ onto the isomers of content $\lambda$, the
   orbits of $G$ on $\Omega_\lambda$ for the action $f \mapsto f \circ g^{-1}$;
3. an element $g \in G$ fixes $\varphi(\pi)$ exactly when $\pi^{-1} g \pi \in S_\lambda$, and
   $|G\pi S_\lambda| \cdot |G \cap \pi S_\lambda \pi^{-1}| = |G| \cdot |S_\lambda|$;
4. the number of double cosets equals $|G|^{-1} \sum_{g \in G} N(g)$, where $N(g)$ is the number
   of $f \in \Omega_\lambda$ with $f \circ g = f$, and equals the coefficient of
   $x_0^{\lambda_0} \cdots x_{m-1}^{\lambda_{m-1}}$ in
   $|G|^{-1} \sum_{g \in G} \prod_c p_{|c|}$, where $c$ runs over the cycles of $g$, fixed
   points included, and $p_k = x_0^k + \dots + x_{m-1}^k$.

Moreover, for the alternating group $A_4$ of the four sites $\{0, 1, 2, 3\}$ and $f_0$ the
identity map, four distinct ligands, there are $2$ double cosets.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (Theorem 4.2, p. 162, for the bijection with double cosets in (2);
9.2, p. 204, for Burnside's counting in (4)). G. Pólya, *Kombinatorische Anzahlbestimmungen für
Gruppen, Graphen und chemische Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 57, pp. 215–216),
for counting isomers by substituting power sums into the cycle index in (4). S. Fujita,
*Combinatorial enumeration of cubane derivatives as three-dimensional entities. V. Gross
enumeration by the double coset representation method*, MATCH Commun. Math. Comput. Chem. 67
(2012), 687–712 (§1, p. 688), crediting E. Ruch, W. Hässelbarth and B. Richter, *Doppelnebenklassen
als Klassenbegriff und Nomenklaturprinzip für Isomere und ihre Abzählung*, Theor. Chim. Acta 19
(1970), 288–300, among the works that use double cosets in place of Pólya's theorem. The cited
sources do not state (1), (3) or the case of $A_4$; they are part of the target statement to prove
here. -/
public theorem ruch_hasselbarth_richter_double_coset :
    (∀ (n m : ℕ) (lam : Fin m → ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m),
      1 ≤ n → (∀ j, 0 < lam j) → ∑ j, lam j = n → f₀ ∈ contentMaps (Fin n) (Fin m) lam →
      ∃ φ : Equiv.Perm (Fin n) → contentMaps (Fin n) (Fin m) lam,
        (∀ π, (φ π : Fin n → Fin m) = f₀ ∘ ⇑π⁻¹) ∧
        (∀ σ π, (φ (σ * π) : Fin n → Fin m) = (φ π : Fin n → Fin m) ∘ ⇑σ⁻¹) ∧
        (∃ e : Quot (leftCosetRel f₀) ≃ contentMaps (Fin n) (Fin m) lam,
          ∀ π, e (Quot.mk _ π) = φ π) ∧
        (∃ e : Quot (doubleCosetRel G f₀) ≃ Isomers G (Fin n) (Fin m) lam,
          ∀ π, e (Quot.mk _ π) = Quot.mk _ (φ π)) ∧
        (∀ π, ∀ g ∈ G, ((φ π : Fin n → Fin m) ∘ ⇑g⁻¹ = (φ π : Fin n → Fin m) ↔
          InYoung f₀ (π⁻¹ * g * π))) ∧
        (∀ π, Nat.card {π' // doubleCosetRel G f₀ π π'} *
            Nat.card {g // g ∈ G ∧ InYoung f₀ (π⁻¹ * g * π)} =
          Nat.card G * Nat.card {σ // InYoung f₀ σ}) ∧
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) = (Nat.card G : ℚ)⁻¹ *
          ∑ᶠ g ∈ G, (Nat.card {f // f ∈ contentMaps (Fin n) (Fin m) lam ∧ f ∘ ⇑g = f} : ℚ) ∧
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) =
          ((Nat.card G : ℚ)⁻¹ • ∑ᶠ g ∈ G, MvPolynomial.psumPart (Fin m) ℚ g.partition).coeff
            (Finsupp.equivFunOnFinite.symm lam)) ∧
    Nat.card (Quot (doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4))) = 2 := by
  refine ⟨fun n m lam G f₀ _ _ _ hf₀ => ?_, card_doubleCoset_alternating4⟩
  let φ : Equiv.Perm (Fin n) → contentMaps (Fin n) (Fin m) lam :=
    fun π => ⟨f₀ ∘ ⇑π⁻¹, comp_perm_mem_contentMaps hf₀ π⁻¹⟩
  refine ⟨φ, fun _ => rfl, fun σ π => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    simp [φ, mul_inv_rev]
  · refine ⟨{ toFun := Quot.lift φ fun π π' h =>
                Subtype.ext ((leftCosetRel_iff_comp_inv_eq f₀ π π').mpr h)
              invFun := fun f => Quot.mk _ (Classical.choose (exists_perm_comp_inv_eq hf₀ f.2))
              left_inv := fun q => Quot.inductionOn q fun π => Quot.sound <| by
                rw [← leftCosetRel_iff_comp_inv_eq]
                exact Classical.choose_spec (exists_perm_comp_inv_eq hf₀ (φ π).2)
              right_inv := fun f =>
                Subtype.ext (Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f.2)) },
      fun _ => rfl⟩
  · refine ⟨{ toFun := Quot.lift (fun π => Quot.mk _ (φ π)) fun π π' h =>
                Quot.sound ((doubleCosetRel_iff_isSameIsomer G f₀ π π').mp h)
              invFun := Quot.lift
                (fun f => Quot.mk _ (Classical.choose (exists_perm_comp_inv_eq hf₀ f.2)))
                fun f₁ f₂ h => Quot.sound <| by
                  rw [doubleCosetRel_iff_isSameIsomer,
                    Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f₁.2),
                    Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f₂.2)]
                  exact h
              left_inv := fun q => Quot.inductionOn q fun π => Quot.sound <| by
                rw [doubleCosetRel_iff_isSameIsomer,
                  Classical.choose_spec (exists_perm_comp_inv_eq hf₀ (φ π).2)]
                exact ⟨1, fun x => by change (φ π : Fin n → Fin m) x = _; simp⟩
              right_inv := fun q => Quot.inductionOn q fun f => by
                dsimp only
                congr 1
                exact Subtype.ext (Classical.choose_spec (exists_perm_comp_inv_eq hf₀ f.2)) },
      fun _ => rfl⟩
  · intro π g _
    dsimp only [φ]
    constructor
    · intro h
      have hinv : InYoung f₀ (π⁻¹ * g * π)⁻¹ := by
        funext x
        simpa [mul_inv_rev, Equiv.Perm.mul_apply] using congrFun h (π x)
      have h' := inYoung_inv hinv
      rwa [inv_inv] at h'
    · intro h
      have hi := inYoung_inv h
      funext x
      simpa [mul_inv_rev, Equiv.Perm.mul_apply] using congrFun hi (π⁻¹ x)
  · intro π
    have hcard := Nat.card_congr (doubleCosetSizeEquiv G f₀ π)
    simpa only [Nat.card_prod] using hcard.symm
  · exact burnside_doubleCoset lam G f₀ hf₀
  · have hburn := burnside_doubleCoset lam G f₀ hf₀
    rw [hburn, MvPolynomial.coeff_smul, smul_eq_mul]
    congr 1
    rw [finsum_subgroup_eq_finset_sum, finsum_subgroup_eq_finset_sum, MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun g _ => (coeff_psumPart_eq_card lam g).symm

end WantedExt.Chemistry.EnumerationTopology
