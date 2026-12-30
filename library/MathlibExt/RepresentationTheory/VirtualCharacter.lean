/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
import MathlibExt.RepresentationTheory.CharacterInvEqConj

/-!
# Virtual characters of finite groups

Conjugation fixes each irreducible character, so it fixes every integral linear combination.
A virtual character of positive degree and norm one is an irreducible character.
-/

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.VirtualRepresentationWanted

/-- **Virtual complex representations and their characters.** Let $G$ be a finite group and let
$\mathrm{Irr}(G)$ be the set of isomorphism classes of irreducible complex representations of $G$.
A virtual complex representation of $G$ is a formal sum $\sum_U a_U[U]$ with $a_U \in \mathbb{Z}$,
given by its coefficients $a : \mathrm{Irr}(G) \to \mathbb{Z}$. Its virtual character is the class
function $f : G \to \mathbb{C}$, $f(g) = \sum_c (a_c : \mathbb{C}) \chi_c(g)$, where $\chi_c$ is the
trace character `BurnsidePaqb.Irr.charFun` of $c$ (defined via `FDRep.character`).

Source: P. Webb, *A Course in Finite Group Representation Theory*, author's copy of 23 February
2016, §9.5, pp. 156–157, for virtual characters and the identification with the integer span.
https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf -/
def virtualCharacter
    (G : Type) [Group G] [Fintype G] (a : BurnsidePaqb.Irr G → ℤ) :
    { f : G → ℂ // BurnsidePaqb.IsClassFun G f ∧
      ∀ g : G, f g = ∑ c : BurnsidePaqb.Irr G, (a c : ℂ) * BurnsidePaqb.Irr.charFun G c g } := by
  refine ⟨fun g => ∑ c, (a c : ℂ) * BurnsidePaqb.Irr.charFun G c g, ?_, fun _ => rfl⟩
  intro g h
  simp only [BurnsidePaqb.Irr.charFun_classfun]

end WantedExt.RepresentationTheory.VirtualRepresentationWanted

namespace CharacterTheory

open BurnsidePaqb WantedExt.RepresentationTheory.VirtualRepresentationWanted

/-- **Recognizing irreducible virtual characters.** Let $\theta$ be an integral linear combination
of the irreducible complex characters of a finite group $G$. If its value at the identity is
positive and $|G|^{-1} \sum_{g \in G} |\theta(g)|^2 = 1$, then $\theta$ is the character of an
irreducible complex representation of $G$. The degree $\theta(1)$ is real since each irreducible
character takes its dimension at the identity.

Source: C. Teleman, *Representation Theory*, Lent 2005, §18.1, paragraph after Theorem 18.2,
p. 41 (not read; unverified), for the integral character lattice. -/
theorem eq_charFun_of_virtualCharacter_norm_one {G : Type} [Group G] [Fintype G] {θ : G → ℂ}
    (hθ : θ ∈ Set.range (fun a => (virtualCharacter G a).val)) (hpos : 0 < (θ 1).re)
    (hnorm : (Nat.card G : ℝ)⁻¹ * ∑ g, ‖θ g‖ ^ 2 = 1) :
    ∃ c : Irr G, θ = Irr.charFun G c := by
  classical
  obtain ⟨a, ha⟩ := hθ
  have hexp (g : G) : θ g = ∑ c, (a c : ℂ) * Irr.charFun G c g :=
    (congrFun ha.symm g).trans ((virtualCharacter G a).property.2 g)
  have hconj (g : G) : starRingEnd ℂ (θ g) = ∑ c, (a c : ℂ) * Irr.charFun G c g⁻¹ := by
    simp only [hexp, map_sum, map_mul, map_intCast, Irr.charFun_eq_repBundle_char,
      char_inv_eq_conj]
  have hsum : (Nat.card G : ℂ)⁻¹ * ∑ g, θ g * starRingEnd ℂ (θ g) = 1 := by
    simpa only [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_one] using
      congrArg Complex.ofReal hnorm
  -- Orthogonality turns the norm into a sum of integer squares.
  have hsq : ∑ c, a c ^ 2 = 1 := by
    suffices ∑ i, (a i : ℂ) ^ 2 = 1 by exact_mod_cast this
    rw [← hsum]
    simp_rw [hconj, hexp, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    trans ∑ j, (a i : ℂ) * a j * (if i = j then 1 else 0)
    · simp [mul_ite, sq]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← charInner_orth G i j, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsq.trans_ne one_ne_zero)
  have hc1 : a c ^ 2 = 1 := by
    have hle := Finset.single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) hc
    have hgt : 0 < a c ^ 2 := lt_of_le_of_ne (sq_nonneg _) hne.symm
    exact le_antisymm (hle.trans_eq hsq) hgt
  have hzero : ∀ i ∈ Finset.univ.erase c, a i = 0 := by
    rw [← Finset.sum_sq_eq_zero_iff, Finset.sum_erase_eq_sub hc, hsq, hc1, sub_self]
  have hsingle (g : G) : θ g = (a c : ℂ) * Irr.charFun G c g := by
    rw [hexp, Finset.sum_eq_single_of_mem c hc]
    exact fun i hi hne => by simp [hzero i (Finset.mem_erase.mpr ⟨hne, hi⟩)]
  rcases sq_eq_one_iff.mp hc1 with h | h
  · exact ⟨c, funext fun g => by simp [hsingle, h]⟩
  · exact (hpos.not_ge (by simp [hsingle, h, Irr.charFun_one, Nat.cast_nonneg])).elim

end CharacterTheory
