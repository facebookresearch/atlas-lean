/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Kernel
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters

/-!
# Dade's mixed-involution identity

Constancy of a character on the products of a fixed element with a conjugacy class
turns a sum into a product identity. Applying it to two paired classes gives the
full norm conclusion when the character does not vanish on the second element.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

private theorem mixed_product {G : Type} [Group G] [Fintype G] (t s : G) (c : Irr G)
    (hm : ∀ x ∈ conjClass s, Irr.charFun G c (t * x) = Irr.charFun G c (t * s)) :
    Irr.charFun G c t * Irr.charFun G c s = Irr.charFun G c 1 * Irr.charFun G c (t * s) := by
  let χ := Irr.charFun G c
  have hsame (x : G) (hx : x ∈ conjClass s) : χ (x * t) = χ (t * s) := by
    apply Eq.trans _ (hm x hx)
    simp only [χ, Irr.charFun_eq_repBundle_char, Representation.char_mul_comm _ t x]
  have h := sum_charFun_translate c s t
  change (∑ x ∈ conjClass s, χ (x * t)) = _ at h
  rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul] at h
  have hn : (conjClass s).card ≠ 0 := Finset.card_ne_zero.mpr ⟨s, mem_conjClass_iff.mpr (.refl s)⟩
  have hd : χ 1 ≠ 0 := by
    let V := (Irr.repBundle G c).val
    have hs : CategoryTheory.Simple V := (Irr.repBundle G c).property
    let ρ : Representation ℂ G V := V.ρ
    have hr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
    have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    change Irr.charFun G c 1 ≠ 0
    rw [Irr.charFun_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  change (conjClass s).card * χ (t * s) = (conjClass s).card * χ s / χ 1 * χ t at h
  have hcan : χ (t * s) = χ s / χ 1 * χ t :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) (by linear_combination h)
  change χ t * χ s = χ 1 * χ (t * s)
  rw [hcan]
  field_simp

/-- **Two mixed classes force a full character norm.** Let $G$ be a finite group, $t$ an
involution, $s\in G$, and $\chi$ an ordinary irreducible character with $\chi(s)\ne0$. Suppose
$\chi(tx)$ is constant as $x$ varies through the conjugacy class of $s$, and is also constant
on the conjugacy class of $ts$ as a function of $x$. Then $|\chi(t)|=\chi(1)$. No order or
commutation hypothesis on $s$ is needed for this implication. In the application $s$ is a second
involution and the two constancy hypotheses require separate group and block theoretic arguments.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.11 and (15.14), pp. 326–327)][dade1971simple]. -/
public theorem full_norm_of_mixed_classes {G : Type} [Group G] [Fintype G] (t s : G) (c : Irr G)
    (ht : orderOf t = 2) (hs : Irr.charFun G c s ≠ 0)
    (h1 : ∀ x ∈ conjClass s, Irr.charFun G c (t * x) = Irr.charFun G c (t * s))
    (h2 : ∀ x ∈ conjClass (t * s), Irr.charFun G c (t * x) = Irr.charFun G c s) :
    ‖Irr.charFun G c t‖ = Module.finrank ℂ (Irr.repBundle G c).val := by
  let χ := Irr.charFun G c
  have htt : t * (t * s) = s := by
    rw [← mul_assoc, ← sq, (orderOf_eq_prime_iff.mp ht).1, one_mul]
  have he1 := mixed_product t s c h1
  have he2 := mixed_product t (t * s) c (fun x hx ↦ (h2 x hx).trans (congrArg (χ ·) htt.symm))
  rw [htt] at he2
  have he : χ t ^ 2 = χ 1 ^ 2 := by
    apply mul_right_cancel₀ hs
    change χ t * χ s = χ 1 * χ (t * s) at he1
    change χ t * χ (t * s) = χ 1 * χ s at he2
    linear_combination χ t * he1 + χ 1 * he2
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) he
  simp only [χ, norm_pow, Irr.charFun_one, Complex.norm_natCast] at hn
  nlinarith [norm_nonneg (Irr.charFun G c t),
    Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ (Irr.repBundle G c).val)]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
