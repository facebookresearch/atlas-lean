/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.ClosedSupport
public import MathlibExt.GroupTheory.BrauerSuzuki.Retraction
import MathlibExt.RepresentationTheory.InducedCharacter
import MathlibExt.RepresentationTheory.SolomonInduction
import MathlibExt.RepresentationTheory.CharacterInnerProduct

/-!
# Integrality of multiplication by the local trace

Pull the representation back along a retraction on each hyperelementary subgroup.
Its trace agrees with the class function there by conjugacy of the retracted element
and its 2-part. Multiply Solomon's decomposition of one by that class function and use
ordinary induction and tensor products to obtain integral coefficients.
-/

noncomputable section
namespace BrauerSuzuki

open Finset BurnsidePaqb Representation CharacterTheory

variable {G : Type} [Group G] [Fintype G] {L V : Type*} [Group L] [Finite L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma solomon (f : G → ℂ) (hf : IsClassFun G f) :
    ∃ (k : ℕ) (H : Fin k → Subgroup G) (a : Fin k → ℤ),
      (∀ i, ∃ q : ℕ, q.Prime ∧ ∃ C : Subgroup G, C ≤ H i ∧ IsCyclic C ∧
        (Nat.card C).Coprime q ∧ (∀ g ∈ H i, ∀ c ∈ C, g * c * g⁻¹ ∈ C) ∧
        (∀ g ∈ H i, ∃ n : ℕ, g ^ q ^ n ∈ C)) ∧
      f = ∑ i, (a i : ℂ) • ClassFunction.induced (H i) f := by
  classical
  obtain ⟨k, H, a, hs, h1⟩ :=
    ClassFunction.exists_one_eq_sum_zsmul_induced_one_of_hyperelementary (G := G)
  refine ⟨k, H, a, hs, ?_⟩
  funext g
  have he (i : Fin k) : (↑(ClassFunction.induced (H i) (fun _ => (1 : ℚ)) g) : ℂ) =
      ClassFunction.induced (H i) (fun _ => (1 : ℂ)) g := by
    rw [ClassFunction.induced_apply, ClassFunction.induced_apply]
    simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    split <;> simp
  have h2 := congrArg (fun r : ℚ => (r : ℂ)) (h1 g)
  simp only [Rat.cast_one, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, he] at h2
  rw [Finset.sum_apply]
  calc
    _ = f g * 1 := by rw [mul_one]
    _ = _ := by
      rw [h2, mul_sum]
      apply sum_congr rfl
      intro i _
      have hp := ClassFunction.induced_mul_of_conj_invariant (H i) (fun _ => (1 : ℂ)) f
        (fun x y => by simpa using hf y x⁻¹) g
      simp only [one_mul] at hp
      rw [Pi.smul_apply, smul_eq_mul, ← hp]
      ring

private lemma induced_integral (f : G → ℂ) (H : Subgroup G) (σ : Representation ℂ H V)
    (hs : ∀ x : H, f x = σ.character x) (i j : Irr G) :
    ∃ n : ℤ, coord j (ClassFunction.induced H f * Irr.charFun G i) = (n : ℂ) := by
  classical
  let := Fintype.ofFinite (InducedCharacter.RightCosets H)
  have := (finrank_ind_and_character σ).1
  let ρ := ind H.subtype σ
  have hρ : ClassFunction.induced H f = ρ.character := by
    funext g
    rw [InducedCharacter.character_ind_eq_induced, ClassFunction.induced_apply,
      ClassFunction.induced_apply]
    congr 1
    apply sum_congr rfl
    intro t _
    split_ifs with h
    · exact hs ⟨_, h⟩
    · rfl
  let X : Representation ℂ G ↥(Irr.repBundle G i).1 := (Irr.repBundle G i).1.ρ
  let Y : Representation ℂ G ↥(Irr.repBundle G j).1 := (Irr.repBundle G j).1.ρ
  have hx : Irr.charFun G i = X.character := funext (Irr.charFun_eq_repBundle_char G i)
  have hy : Irr.charFun G j = Y.character := funext (Irr.charFun_eq_repBundle_char G j)
  refine ⟨intertwiningRank Y (ρ.tprod X), ?_⟩
  rw [hρ, hx, ← char_tensor, Int.cast_natCast, intertwiningRank_eq_charInner,
    charInner_character_eq_sum_inv, ← hy]
  rfl

omit [Fintype G] [FiniteDimensional ℂ V] in
private lemma restriction [Finite G] (φ : G →* L) (P : Sylow 2 L) (ρ : Representation ℂ P V)
    (e : ℕ) (he : TwoExponent G e) (f : G → ℂ)
    (h : ∀ (g : G) (x : P), IsConj (φ (g ^ e)) (x : L) → f g = ρ.character x)
    (H : Subgroup G) (S : Sylow 2 H) (r : H →* S) (hr : ∀ s : S, r s = s) :
    ∃ σ : Representation ℂ H V, ∀ x : H, f x = σ.character x := by
  let ψ := φ.comp (H.subtype.comp (S : Subgroup H).subtype)
  obtain ⟨a, ha⟩ := conjugate_into P ψ S.isPGroup
  let ι : S →* P := ((MulAut.conj a).toMonoidHom.comp ψ).codRestrict (P : Subgroup L) ha
  refine ⟨MonoidHom.comp ρ (ι.comp r), fun x => ?_⟩
  apply h x (ι (r x))
  obtain ⟨_, hconj⟩ := retraction_conjugate S r hr (he.pull H.subtype H.subtype_injective) x
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
  apply IsConj.trans (b := ψ (r x))
  · refine isConj_iff.mpr ⟨φ (u : G), ?_⟩
    have hh := congrArg (φ.comp H.subtype) hu
    simpa only [ψ, map_mul, map_inv, MonoidHom.comp_apply, Subgroup.subtype_apply,
      Subgroup.coe_pow] using hh
  · exact isConj_iff.mpr ⟨a, rfl⟩

/-- Let `φ` be a homomorphism between finite groups, with a Sylow 2-subgroup `P` of the
codomain, and let `e` extract 2-parts in the domain. Suppose the class function `f` agrees
at each element with the character of a finite-dimensional complex representation of `P`
on any conjugate in `P` of the image of its 2-part. Multiplication by `f` has integral
entries in the irreducible character basis of the domain. -/
public theorem virtual_trace (φ : G →* L) (P : Sylow 2 L) (ρ : Representation ℂ P V)
    (e : ℕ) (he : TwoExponent G e) (f : G → ℂ) (hf : IsClassFun G f)
    (h : ∀ (g : G) (x : P), IsConj (φ (g ^ e)) (x : L) → f g = ρ.character x)
    (i j : Irr G) : ∃ n : ℤ, coord j (f * Irr.charFun G i) = (n : ℂ) := by
  classical
  obtain ⟨k, H, a, hu, hsum⟩ := solomon f hf
  have hterm (t : Fin k) : ∃ n : ℤ,
      coord j (ClassFunction.induced (H t) f * Irr.charFun G i) = (n : ℂ) := by
    obtain ⟨q, hq, C, hle, hcyc, hc, hn, hpow⟩ := hu t
    let S : Sylow 2 (H t) := Classical.arbitrary _
    obtain ⟨r, hr, _⟩ := exists_retraction (H t) S q hq C hle hcyc hc hn hpow
    obtain ⟨σ, hs⟩ := restriction φ P ρ e he f h (H t) S r hr
    exact induced_integral f (H t) σ hs i j
  choose b hb using hterm
  refine ⟨∑ t, a t * b t, ?_⟩
  conv_lhs => rw [hsum]
  simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hb, Int.cast_sum,
    Int.cast_mul]

end BrauerSuzuki
