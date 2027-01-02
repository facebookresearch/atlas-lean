/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.VirtualLattice

/-!
# Induction on a trivial-intersection section

Extend a function on a subgroup by zero and use the Frobenius sum. On a section whose
distinct translates are disjoint the induced function agrees with the original function.
This permits computation of its first and second moments inside the subgroup.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb ClassFunction

variable {G : Type} [Group G] [Fintype G]

open Classical in
/-- **Induction of a subgroup function.** For a subgroup $H$ of a finite group $G$, extend
$f:H\to\mathbb C$ by zero. The induced function at $g\in G$ is the sum of $f(x^{-1}gx)$
over those $x\in G$ with $x^{-1}gx\in H$, divided by $|H|$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, (5.4)–(5.5))][dade1971blocknotes]. -/
@[expose] public noncomputable def sectionInd (H : Subgroup G) (f : H → ℂ) : G → ℂ :=
  induced H (fun y ↦ if h : y ∈ H then f ⟨y, h⟩ else 0)

open Classical in
private theorem section_formula (H : Subgroup G) (f : H → ℂ) (g : G) : sectionInd H f g =
    (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨_, h⟩ else 0 := by
  rw [sectionInd, induced_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x⁻¹ * g * x ∈ H <;> simp only [h, ↓reduceIte, ↓reduceDIte]

open Classical in
private theorem sum_extension (H : Subgroup G) [Fintype H] (f : H → ℂ) :
    (∑ g : G, if h : g ∈ H then f ⟨g, h⟩ else 0) = ∑ h : H, f h := by
  let v (y : G) := if h : y ∈ H then f ⟨y, h⟩ else 0
  change ∑ g, v g = _
  calc
    _ = ∑ g ∈ Finset.univ.filter (· ∈ H), v g := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : g ∈ H <;> simp [v, h]
    _ = ∑ h : H, v h := Finset.sum_subtype _ (by simp) _
    _ = _ := by simp [v]

/-- **Induction preserves the mean.** The mean value of a function induced from a subgroup
$H$ of a finite group $G$ is its mean value on $H$. For a virtual character this is the
multiplicity of the trivial character, with its sign.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, Proposition 5.9)][dade1971blocknotes]. -/
public theorem section_mean (H : Subgroup G) [Fintype H] (f : H → ℂ) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, sectionInd H f g = (Nat.card H : ℂ)⁻¹ * ∑ h : H, f h := by
  classical
  let v (y : G) := if h : y ∈ H then f ⟨y, h⟩ else 0
  have he (x : G) : ∑ g : G, v (x⁻¹ * g * x) = ∑ g, v g := by
    apply Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv
    intro g
    change v (x⁻¹ * g * x) = v (x⁻¹ * g * (x⁻¹)⁻¹)
    rw [inv_inv]
  simp_rw [section_formula]
  change (Nat.card G : ℂ)⁻¹ * (∑ g : G, (Nat.card H : ℂ)⁻¹ * ∑ x : G, v (x⁻¹ * g * x)) = _
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [mul_left_comm, inv_mul_cancel_left₀ (NeZero.ne _)]
  exact congrArg (_ * ·) (sum_extension H f)

private theorem section_project (H : Subgroup G) (f : H → ℂ) (u : G → ℂ)
    (hu : ∀ x g : G, u (x⁻¹ * g * x) = u g) (g : G) :
    sectionInd H f g * u g = sectionInd H (fun h ↦ f h * u h.val) g := by
  classical
  rw [section_formula, section_formula, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h
  · rw [hu]
  · rw [zero_mul]

/-- **Restriction on the support of a trivially intersecting function.** Suppose $f$ is a
class function on $H$ and any element of $G$ conjugating one point of its support into
its support belongs to $H$. At every support point, its induced value equals its local value.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, Proposition 5.14)][dade1971blocknotes]. -/
public theorem sectionInd_on_support (H : Subgroup G) (f : H → ℂ)
    (hc : ∀ x y : H, f (x⁻¹ * y * x) = f y)
    (hti : ∀ a b : H, f a ≠ 0 → f b ≠ 0 → ∀ x : G, x⁻¹ * a.val * x = b.val → x ∈ H)
    (g : H) (hg : f g ≠ 0) : sectionInd H f g.val = f g := by
  classical
  have ht (x : G) : (if h : x⁻¹ * g.val * x ∈ H then f ⟨_, h⟩ else 0) =
      if x ∈ H then f g else 0 := by
    by_cases hx : x ∈ H
    · let y : H := ⟨x, hx⟩
      have hm : x⁻¹ * g.val * x ∈ H := (y⁻¹ * g * y).property
      rw [dite_eq_left hm, ite_eq_left hx]
      exact hc y g
    · rw [ite_eq_right hx]
      split_ifs with h
      · exact not_not.mp fun hn ↦ hx (hti g ⟨_, h⟩ hg hn x rfl)
      · rfl
  rw [section_formula, Finset.sum_congr rfl (fun x _ ↦ ht x)]
  let instH : Fintype H := Fintype.ofFinite H
  have hk := sum_extension H (fun _ ↦ f g)
  simpa only [ite_eq_dite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (NeZero.ne _)] using
    congrArg (fun z : ℂ ↦ (Nat.card H : ℂ)⁻¹ * z) hk

/-- **Isometry for a trivially intersecting support.** Suppose the support of a class function
$f$ on $H$ is inverse-closed and only elements of $H$ transport one support point to another.
For its induction $F$ the mean of $F(g)F(g^{-1})$ on $G$ equals the mean of $f(h)f(h^{-1})$
on $H$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, Proposition 5.15, (5.16))][dade1971blocknotes]. -/
public theorem section_norm (H : Subgroup G) [Fintype H] (f : H → ℂ)
    (hc : ∀ x y : H, f (x⁻¹ * y * x) = f y) (hinv : ∀ h : H, f h ≠ 0 → f h⁻¹ ≠ 0)
    (hti : ∀ a b : H, f a ≠ 0 → f b ≠ 0 → ∀ x : G, x⁻¹ * a.val * x = b.val → x ∈ H) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, sectionInd H f g * sectionInd H f g⁻¹ =
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, f h * f h⁻¹ := by
  let u (g : G) := sectionInd H f g⁻¹
  have hu (x g : G) : u (x⁻¹ * g * x) = u g := by
    simp only [u, mul_inv_rev, inv_inv, mul_assoc]
    simpa only [sectionInd, mul_assoc] using induced_conj H _ x g⁻¹
  have he : (fun h : H ↦ f h * u h.val) = fun h : H ↦ f h * f h⁻¹ := by
    funext h
    by_cases hz : f h = 0
    · simp [hz]
    · rw [show u h.val = f h⁻¹ from sectionInd_on_support H f hc hti h⁻¹ (hinv h hz)]
  change (Nat.card G : ℂ)⁻¹ * ∑ g, sectionInd H f g * u g = _
  simp_rw [section_project H f u hu, he]
  exact section_mean H _

private theorem section_character (H : Subgroup G) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) :
    InCharacterLattice (sectionInd H ρ.character) := by
  classical
  let instQ : Fintype (Representation.InducedCharacter.RightCosets H) := Fintype.ofFinite _
  obtain ⟨hfin, _, _, hχ⟩ := ρ.finrank_ind_and_character
  have he : sectionInd H ρ.character = (Representation.ind H.subtype ρ).character :=
    funext fun g ↦ (hχ g).symm
  rw [he]
  exact character_in_lattice _

/-- **Induction carries the virtual lattice into the virtual lattice.** If $f$ is an integral
combination of the irreducible characters of $H\le G$ then its induction from $H$ to $G$ is
an integral combination of ordinary irreducible characters of $G$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, Proposition 5.8 and (5.18))][dade1971blocknotes]. -/
public theorem section_lattice (H : Subgroup G) [Fintype H] {f : H → ℂ}
    (hf : InCharacterLattice f) :
    InCharacterLattice (sectionInd H f) := by
  classical
  obtain ⟨b, hb⟩ := hf
  let u (i : Irr H) := sectionInd H (Irr.charFun H i)
  have hi (i : Irr H) : InCharacterLattice (u i) := by
    change InCharacterLattice (sectionInd H _)
    rw [← Irr.charFun_repBundle]
    exact section_character H (Irr.repBundle H i).val.ρ
  have he : sectionInd H f = fun g ↦ ∑ i, (b i : ℂ) * u i g := by
    funext g
    let w (i : Irr H) (y : G) := if h : y ∈ H then Irr.charFun H i ⟨y, h⟩ else 0
    have hcon : sectionInd H f = induced H (fun y ↦ ∑ i, (b i : ℂ) * w i y) := by
      apply induced_congr
      intro y hy
      simp only [dite_eq_left hy, w, hb]
    rw [hcon, induced_sum]
    simp only [induced_const_mul]
    rfl
  rw [he]
  exact lattice_combination b u hi

/-- **Vanishing off the conjugates of the support.** The induction to $G$ of a function
$f$ on $H$ vanishes at $g$ if $g$ is not conjugate to any support point of $f$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, Proposition 5.14)][dade1971blocknotes]. -/
public theorem section_zero (H : Subgroup G) (f : H → ℂ) {g : G}
    (hg : ∀ y : H, IsConj g y.val → f y = 0) : sectionInd H f g = 0 := by
  classical
  rw [section_formula, Finset.sum_eq_zero, mul_zero]
  intro x _
  split_ifs with h
  · exact hg _ (isConj_iff.mpr ⟨x⁻¹, by simp only [inv_inv]⟩)
  · rfl

/-- **A character coefficient constant on an inducing support.** Let a function $f$ on $H$
have mean one, and let its induction have virtual coefficients $a_i$. If $\chi_i(h^{-1})=c$
whenever $f(h)\ne0$, then $a_i=c$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, Proposition 5.7; §14, (14.18))][dade1971blocknotes]. -/
public theorem section_coefficient (H : Subgroup G) [Fintype H] (f : H → ℂ) (a : Irr G → ℤ)
    (ha : ∀ g, sectionInd H f g = ∑ i, (a i : ℂ) * Irr.charFun G i g)
    (hm : (Nat.card H : ℂ)⁻¹ * ∑ y, f y = 1) (i : Irr G) (c : ℂ)
    (hc : ∀ y : H, f y ≠ 0 → Irr.charFun G i y.val⁻¹ = c) : (a i : ℂ) = c := by
  let u (g : G) := Irr.charFun G i g⁻¹
  have hu (x g : G) : u (x⁻¹ * g * x) = u g := by
    simp only [u, mul_inv_rev, inv_inv, mul_assoc]
    simpa only [mul_assoc, inv_inv] using Irr.charFun_classfun G i g⁻¹ x⁻¹
  have he (y : H) : f y * u y.val = f y * c := by
    by_cases hz : f y = 0
    · simp [hz]
    · rw [show u y.val = c from hc y hz]
  rw [← coeff_eval _ _ ha i]
  change (Nat.card G : ℂ)⁻¹ * ∑ g, sectionInd H f g * u g = c
  simp_rw [section_project H f u hu]
  rw [section_mean]
  simp_rw [he]
  rw [← Finset.sum_mul, ← mul_assoc, hm, one_mul]

end MathlibExt.GroupTheory.GlaubermanZStar
