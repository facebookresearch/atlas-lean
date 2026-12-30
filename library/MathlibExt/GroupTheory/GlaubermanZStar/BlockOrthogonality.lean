/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalCharacters
public import MathlibExt.GroupTheory.GlaubermanZStar.Isolation
import MathlibExt.GroupTheory.GlaubermanZStar.OddEvenTrace
import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter

/-!
# Odd-even column orthogonality in the principal block

Evaluate the trace on the integral group basis and on its ordinary simple summands.
Averaging a character over conjugation removes its degree from the resulting formula.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing BurnsidePaqb

variable {G : Type} [Group G] [Fintype G]

private theorem conjugate_sum_central (g : G) :
    (∑ x : G, of ℂ G (x * g * x⁻¹)) ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  apply Subalgebra.mem_center_iff.mpr
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of s =>
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.mulLeft s)
    intro x
    rw [← map_mul, ← map_mul]
    change of ℂ G (s * (x * g * x⁻¹)) = of ℂ G (s * x * g * (s * x)⁻¹ * s)
    simp [mul_inv_rev, mul_assoc]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

private theorem conjugate_average {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] (g h : G) :
    ρ.character 1 * ∑ x : G, ρ.character (x * g * x⁻¹ * h) =
      (Nat.card G : ℂ) * (ρ.character g * ρ.character h) := by
  let a := ∑ x : G, of ℂ G (x * g * x⁻¹)
  obtain ⟨c, hc⟩ := exists_scalar_of_central ρ a (Subalgebra.mem_center_iff.mp
    (conjugate_sum_central g))
  have hA : ∑ x : G, ρ (x * g * x⁻¹) = c • (1 : Module.End ℂ V) := by
    have hE : ρ.asAlgebraHom a = c • 1 := LinearMap.ext (hc ·)
    simpa only [a, map_sum, Representation.asAlgebraHom_of] using hE
  have htr (v : G) : ∑ x : G, ρ.character (x * g * x⁻¹ * v) = c * ρ.character v := by
    have H := congrArg (fun L : Module.End ℂ V ↦ LinearMap.trace ℂ V (L * ρ v)) hA
    simpa only [Representation.character, Finset.sum_mul, map_sum, ρ.map_mul, smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul] using H
  have hone := htr 1
  simp only [mul_one, Representation.char_conj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at hone
  rw [htr, mul_left_comm, ← mul_assoc, hone.symm, mul_assoc]

private theorem irr_average (i : Irr G) (g h : G) :
    Irr.charFun G i 1 * ∑ x : G, Irr.charFun G i (x * g * x⁻¹ * h) =
      (Nat.card G : ℂ) * (Irr.charFun G i g * Irr.charFun G i h) := by
  let V := (Irr.repBundle G i).val
  have hV : CategoryTheory.Simple V := (Irr.repBundle G i).property
  let ρ : Representation ℂ G V := V.ρ
  have hρ : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
  simpa only [Irr.charFun_eq_repBundle_char] using conjugate_average ρ g h

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    [CharP (ResidueField R) 2] [IsNoetherianRing R]

/-- **Orthogonality for columns with unequal two-parts of orders.** Let $R$ be a Noetherian
local domain of characteristic zero and residue characteristic two mapping to $\mathbb C$.
If $|g|\mid n|h|$ implies $n$ is even, the sum of $\chi(g)\chi(h)$ over the ordinary
irreducible characters of the principal block is zero.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, Theorem 12.13, (12.14))][dade1971blocknotes]. -/
public theorem sum_principal_even_period (φ : R →+* ℂ) {g h : G}
    (hdiv : ∀ n, orderOf g ∣ n * orderOf h → Even n) :
    ∑ i ∈ principalBlock G φ, Irr.charFun G i g * Irr.charFun G i h = 0 := by
  let e := principalIdempotent R G
  have heir : IsIdempotentElem e.val := congrArg Subtype.val (principal_spec R G).1.eq
  have hz := sum_coeff_even_period (g := g) (h := h⁻¹) (by simpa only [orderOf_inv] using hdiv)
    heir e.property
  have hsum (x : G) :
      ∑ i ∈ principalBlock G φ, Irr.charFun G i 1 * Irr.charFun G i (x * g * x⁻¹ * h) =
        (Nat.card G : ℂ) * φ (e.val.coeff (h⁻¹ * x * g⁻¹ * x⁻¹)) := by
    rw [principal_coeff_eq_sum, ← mul_assoc, mul_inv_cancel₀ (NeZero.ne _), one_mul]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  apply (mul_eq_zero.mp (show (Nat.card G : ℂ) * _ = 0 from ?_)).resolve_left (NeZero.ne _)
  rw [Finset.mul_sum]
  simp_rw [← irr_average, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hsum, ← Finset.mul_sum, ← map_sum, hz, map_zero, mul_zero]

/-- **Odd-even principal-block orthogonality.** Let $G$ be finite and $R$ a commutative
Noetherian local domain of characteristic zero and residue characteristic two, with a ring
map $f:R\to\mathbb C$. For $g$ of even order and $h$ of odd order, the sum of
$\chi(g)\chi(h)$ over the ordinary irreducible characters in the principal block is zero.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, Theorem 12.13, (12.14))][dade1971blocknotes]. -/
public theorem sum_principal_odd_even (φ : R →+* ℂ) {g h : G} (hg : Even (orderOf g))
    (hh : Odd (orderOf h)) :
    ∑ i ∈ principalBlock G φ, Irr.charFun G i g * Irr.charFun G i h = 0 := by
  apply sum_principal_even_period
  exact fun n hd ↦ even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp
    ((even_iff_two_dvd.mp hg).trans hd)).resolve_right hh.not_two_dvd_nat)

omit [Fintype G] in
/-- **Nonzero degree of an ordinary irreducible character.** An irreducible complex character
$\chi$ of a finite group has nonzero degree $\chi(1)$, the dimension of its representation.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.7)–(4.8))][dade1971blocknotes]. -/
public theorem degree_ne_zero [Finite G] (i : Irr G) : Irr.charFun G i 1 ≠ 0 := by
  let instG : Fintype G := Fintype.ofFinite G
  let V := (Irr.repBundle G i).val
  have hs : CategoryTheory.Simple V := (Irr.repBundle G i).property
  let ρ : Representation ℂ G V := V.ρ
  have hir : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
  have hnt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [Irr.charFun_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'

/-- **Average on a translated conjugacy class.** Let $\chi$ be an ordinary irreducible character
of a finite group $G$. The average of $\chi(xgx^{-1}h)$ over all $x\in G$ is
$\chi(g)\chi(h)/\chi(1)$. No condition on $g$ or $h$ is required.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.31); §6, proof of Theorem 6.8)][dade1971blocknotes]. -/
public theorem average_simple_product (i : Irr G) (g h : G) :
    (Nat.card G : ℂ)⁻¹ * ∑ x : G, Irr.charFun G i (x * g * x⁻¹ * h) =
      Irr.charFun G i g * Irr.charFun G i h / Irr.charFun G i 1 := by
  apply (eq_div_iff (degree_ne_zero i)).mpr
  rw [mul_right_comm, mul_assoc, irr_average, inv_mul_cancel_left₀ (NeZero.ne _)]

/-- **Even-order vanishing moment for an isolated involution.** Let $G$ be finite and $t^2=1$.
Suppose no conjugate of $t$ distinct from $t$ commutes with it. For every even-order element
$g$, the sum of $\chi(t)^2\chi(g)/\chi(1)$ over the ordinary characters of the principal
block is zero. Coefficients are taken over a commutative Noetherian local domain of
characteristic zero and residue characteristic two with a ring map to $\mathbb C$.

Source: Consequence of the odd-even case of [E. C. Dade, *Character Theory Pertaining to
Finite Simple Groups* (§12, Theorem 12.13)][dade1971blocknotes] by conjugacy averaging. -/
public theorem principal_even_moment (φ : R →+* ℂ) {t g : G} (ht : t * t = 1)
    (hiso : ∀ x : G, (x * t * x⁻¹) * t = t * (x * t * x⁻¹) → x * t * x⁻¹ = t)
    (hg : Even (orderOf g)) :
    ∑ i ∈ principalBlock G φ, (Irr.charFun G i t ^ 2 / Irr.charFun G i 1) *
      Irr.charFun G i g = 0 := by
  have hc (x : G) := sum_principal_odd_even φ hg (odd_orderOf_mul_of_isolated ht hiso
    (isConj_iff.mpr ⟨x, rfl⟩))
  have hav (i : Irr G) : (Nat.card G : ℂ) * (Irr.charFun G i t ^ 2 / Irr.charFun G i 1) =
      ∑ x : G, Irr.charFun G i (x * t * x⁻¹ * t) := by
    apply (mul_left_cancel₀ (degree_ne_zero i))
    rw [irr_average, mul_left_comm, mul_comm (Irr.charFun G i 1),
      div_mul_cancel₀ _ (degree_ne_zero i), sq]
  apply (mul_eq_zero.mp (show (Nat.card G : ℂ) * _ = 0 from ?_)).resolve_left (NeZero.ne _)
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, hav, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm (Irr.charFun G _ (_ * _ * _ * _)), hc, Finset.sum_const_zero]

end MathlibExt.GroupTheory.GlaubermanZStar
