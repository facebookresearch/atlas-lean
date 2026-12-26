/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.AmbiguousReducedForms
public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroup
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
public import Mathlib.Algebra.Group.Subgroup.Finite
public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroupCard
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Genus theory: the elements of order dividing two in the form class group

For $D < 0$ with $D \equiv 0, 1 \pmod 4$, the form class group of positive definite forms of
discriminant $D$ (`BinaryQuadraticForm.FormClass.posDefSubgroup`) has $h(D)$ elements
(`BinaryQuadraticForm.FormClass.card_posDefSubgroup`), and its elements of order dividing $2$ are
the classes of the primitive reduced forms $(a, b, c)$ with $b = 0$, $b = a$ or $a = c$
(`MetaMathlibExt.nat_card_posDefSubgroup_twoTorsion`), counted by Gauss. For a fundamental
discriminant $D < 0$ there are $2^{\omega(D) - 1}$ of them, so $2^{\omega(D) - 1}$ divides
$h(D)$ (`MetaMathlibExt.two_pow_dvd_gaussClassNumber`).
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

open BinaryQuadraticForm BinaryQuadraticForm.FormClass

/-- The primitive reduced forms of discriminant $d$, the finite set counted by `gaussClassNumber`.
-/
noncomputable def primitiveReducedForms (d : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (reducedFormsOfDiscriminant d).filter fun q => Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2 = 1

/-- Membership in `primitiveReducedForms d`: a primitive Gauss-reduced form of discriminant $d$. -/
theorem mem_primitiveReducedForms {d : ℤ} {q : ℤ × ℤ × ℤ} :
    q ∈ primitiveReducedForms d ↔ IsGaussReduced q.1 q.2.1 q.2.2 ∧
      discrim q.1 q.2.1 q.2.2 = d ∧ Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2 = 1 := by
  unfold primitiveReducedForms
  rw [Finset.mem_filter, GaussClassNumberTotient.mem_reducedForms, and_assoc]

/-- `primitiveReducedForms d` has `gaussClassNumber d` elements. -/
theorem card_primitiveReducedForms (d : ℤ) :
    (primitiveReducedForms d).card = gaussClassNumber d := by
  unfold primitiveReducedForms gaussClassNumber
  congr 1

variable {D : ℤ} [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)]

omit [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
/-- The class of a primitive reduced form is its own inverse exactly when $b = 0$, $b = a$ or
$a = c$. -/
theorem mk_eq_inv_iff {a b c : ℤ} (hred : IsGaussReduced a b c) {hd : discrim a b c = D}
    {hp : Int.gcd (Int.gcd a b : ℤ) c = 1} :
    mk a b c hd hp = (mk a b c hd hp)⁻¹ ↔ b = 0 ∨ b = a ∨ a = c := by
  rw [inv_mk, mk_eq_mk_iff]
  constructor
  · intro h
    by_cases hbd : |b| = a ∨ a = c
    · rcases hbd with hb | hac
      · right; left
        have := hred.boundary (Or.inl hb)
        rwa [abs_of_nonneg this] at hb
      · exact Or.inr (Or.inr hac)
    · push Not at hbd
      have hred' : IsGaussReduced a (-b) c := by
        refine ⟨hred.pos, ?_, by rw [abs_neg]; exact hred.abs_le, hred.le, ?_⟩
        · rw [discrim_neg_middle]; exact hred.2.1
        · rintro (h1 | h1)
          · rw [abs_neg] at h1; exact absurd h1 hbd.1
          · exact absurd h1 hbd.2
      have := GaussClassNumberTotient.eq_of_equiv_of_reduced (F := (a, b, c)) (G := (a, -b, c))
        hred hred' h
      simp only [Prod.mk.injEq, true_and, and_true] at this
      left; linarith
  · rintro (h0 | hba | hac)
    · subst h0; simpa using ProperlyEquivalent.refl (a, 0, c)
    · subst hba
      have := properlyEquivalent_translate b b c (-1)
      have e : (b, b + 2 * b * (-1), b * (-1) ^ 2 + b * (-1) + c) = (b, -b, c) := by
        simp only [Prod.mk.injEq]; refine ⟨trivial, by ring, by ring⟩
      rwa [e] at this
    · subst hac
      exact properlyEquivalent_swap a b a

/-- The elements of order dividing $2$ of the form class group of positive definite forms: the
kernel of $x \mapsto x^2$ (Mathlib's `powMonoidHom 2`). -/
noncomputable def twoTorsion (hD : D < 0) : Subgroup (posDefSubgroup D hD) :=
  (powMonoidHom 2 : posDefSubgroup D hD →* posDefSubgroup D hD).ker

private theorem mem_twoTorsion_iff (hD : D < 0) (x : posDefSubgroup D hD) :
    x ∈ twoTorsion hD ↔ x = x⁻¹ := by
  rw [twoTorsion, MonoidHom.mem_ker, powMonoidHom_apply, sq, mul_eq_one_iff_eq_inv]

/-- The primitive reduced forms $(a, b, c)$ of discriminant $d$ with $b = 0$, $b = a$ or $a = c$.
-/
noncomputable def ambiguousReducedForms (d : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (primitiveReducedForms d).filter fun q => q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2

/-- **The classes of order dividing $2$ are the ambiguous reduced forms.** For $D < 0$ with
$D \equiv 0$ or $1 \pmod 4$, the number of elements $x$ with $x^2 = 1$ in the form class group of
positive definite forms of discriminant $D$ is the number of primitive reduced forms $(a, b, c)$ of
discriminant $D$ with $b = 0$, $b = a$ or $a = c$: the inverse of the class of $(a, b, c)$ is the
class of $(a, -b, c)$, and a reduced form is properly equivalent to $(a, -b, c)$ exactly in these
cases. This is the identification of the ambiguous classes with these reduced forms recalled at
`BinaryQuadraticForm.ncard_ambiguous_reduced_forms`. -/
theorem nat_card_posDefSubgroup_twoTorsion (hD : D < 0) :
    Nat.card (twoTorsion hD) = (ambiguousReducedForms D).card := by
  have hbij : Function.Bijective fun q : ambiguousReducedForms D =>
      (⟨ofReduced hD ⟨q.1, (Finset.mem_filter.1 q.2).1⟩, by
        obtain ⟨q, hq⟩ := q
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
        rw [mem_twoTorsion_iff, Subtype.ext_iff]
        obtain ⟨hr, hd, hp⟩ := mem_primitiveReducedForms.1 hq1
        exact (mk_eq_inv_iff (hd := hd) (hp := hp) hr).2 hq2⟩ : twoTorsion hD) := by
    constructor
    · rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
      have := (ofReduced_bijective hD).1 (congrArg Subtype.val h)
      have h2 : q = q' := congrArg Subtype.val this
      exact Subtype.ext h2
    · rintro ⟨x, hx⟩
      obtain ⟨⟨q, hq⟩, rfl⟩ := (ofReduced_bijective hD).2 x
      have hamb : q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2 := by
        rw [mem_twoTorsion_iff, Subtype.ext_iff] at hx
        obtain ⟨hr, hd, hp⟩ := mem_primitiveReducedForms.1 hq
        exact (mk_eq_inv_iff (hd := hd) (hp := hp) hr).1 hx
      exact ⟨⟨q, Finset.mem_filter.2 ⟨hq, hamb⟩⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
private theorem ncard_eq_card_ambiguousReducedForms (d : ℕ) (hD : D = -(d : ℤ)) :
    {q : ℤ × ℤ × ℤ | IsGaussReduced q.1 q.2.1 q.2.2 ∧
      discrim q.1 q.2.1 q.2.2 = -(d : ℤ) ∧ Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2 = 1 ∧
      (q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2)}.ncard = (ambiguousReducedForms D).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [ambiguousReducedForms, Finset.coe_filter, mem_primitiveReducedForms, hD,
    Set.mem_ofPred_eq, and_assoc]

end MetaMathlibExt

namespace MetaMathlibExt

open BinaryQuadraticForm BinaryQuadraticForm.FormClass

/-- **The number of classes of order dividing $2$.** Let $\Delta < 0$ with
$\Delta \equiv 0$ or $1 \pmod 4$, and let $\omega(\Delta)$ be the number of distinct primes dividing
$\Delta$. The elements $x$ with $x^2 = 1$ of the form class group of positive definite forms of
discriminant $\Delta$ number $2^{\omega(\Delta)}$ if $\Delta \equiv 0 \pmod{32}$,
$2^{\omega(\Delta) - 2}$ if $\Delta \equiv 4 \pmod{16}$, and $2^{\omega(\Delta) - 1}$ otherwise.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint
arXiv:2405.06456v2, proof of Proposition 7.6, p. 21: "the classical fact (see e.g.
[10, Proposition 3.11] and the isomorphism in [10, (3.19)])" giving the $2$-rank
$\rho_2(\mathrm{cl}(\Delta))$ in these three cases, [10] being D. A. Cox, *Primes of the form*
$x^2 + ny^2$. The count is `BinaryQuadraticForm.ncard_ambiguous_reduced_forms` with
$d = |\Delta|$. -/
theorem nat_card_twoTorsion {D : ℤ} [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)]
    (hD : D < 0) :
    (D % 32 = 0 → Nat.card (twoTorsion hD) = 2 ^ D.natAbs.primeFactors.card) ∧
      (D % 16 = 4 → Nat.card (twoTorsion hD) = 2 ^ (D.natAbs.primeFactors.card - 2)) ∧
      (D % 32 ≠ 0 → D % 16 ≠ 4 →
        Nat.card (twoTorsion hD) = 2 ^ (D.natAbs.primeFactors.card - 1)) := by
  have h4 : D % 4 = 0 ∨ D % 4 = 1 := Fact.out
  set d := D.natAbs with hd
  have hdD : D = -(d : ℤ) := by rw [hd]; omega
  have hd0 : 0 < d := by omega
  have hmod : d % 4 = 0 ∨ d % 4 = 3 := by omega
  obtain ⟨h1, h2, h3⟩ := ncard_ambiguous_reduced_forms d hd0 hmod
  rw [ncard_eq_card_ambiguousReducedForms d hdD,
    ← nat_card_posDefSubgroup_twoTorsion hD] at h1 h2 h3
  refine ⟨fun h => h3 (by omega), fun h => h2 (by omega), fun h h' => h1 (by omega) (by omega)⟩

/-- A fundamental discriminant $D < 0$ is not a square, satisfies $D \equiv 0$ or
$1 \pmod 4$, and satisfies $D \not\equiv 0 \pmod{32}$ and $D \not\equiv 4 \pmod{16}$. -/
private theorem not_isSquare_and_mod_of_fundamental {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    ¬ IsSquare D ∧ (D % 4 = 0 ∨ D % 4 = 1) ∧ D % 32 ≠ 0 ∧ D % 16 ≠ 4 := by
  refine ⟨not_isSquare_of_neg hD.1,
    (ImaginaryQuadraticDiscriminant.isFundamentalImaginaryQuadraticDiscriminant_isImaginary hD).2,
    ?_⟩
  rcases hD.2 with ⟨-, h⟩ | ⟨m, rfl, -, hm4⟩
  · omega
  · omega

/-- **Genus theory: $2^{\omega(D) - 1}$ divides $h(D)$.** For every fundamental discriminant
$D < 0$, $2^{\omega(D) - 1}$ divides the Gauss class number $h(D)$, where $\omega(D)$ is the number
of distinct primes dividing $D$. The elements of order dividing $2$ of the form class group, which
has $h(D)$ elements (`BinaryQuadraticForm.FormClass.card_posDefSubgroup`), form a subgroup with
$2^{\omega(D) - 1}$ elements (`MetaMathlibExt.nat_card_twoTorsion`, as
$D \not\equiv 0 \pmod{32}$ and $D \not\equiv 4 \pmod{16}$ for a fundamental $D$), and Lagrange's
theorem gives the divisibility.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint
arXiv:2405.06456v2, proof of Proposition 2.6, p. 8: "By the theory of genera, see e.g.
[10, Proposition 3.11 & Theorem 6.1], we have that $|\mathrm{cl}(D)[2]| = 2^{\omega(D)-1}$. In
particular, $2^{\omega(D)-1} \mid h(D)$." -/
theorem two_pow_dvd_gaussClassNumber {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    2 ^ (D.natAbs.primeFactors.card - 1) ∣ gaussClassNumber D := by
  obtain ⟨hsq, h4, h32, h16⟩ := not_isSquare_and_mod_of_fundamental hD
  have : Fact (¬ IsSquare D) := ⟨hsq⟩
  have : Fact (D % 4 = 0 ∨ D % 4 = 1) := ⟨h4⟩
  rw [← card_posDefSubgroup hD.1, ← (nat_card_twoTorsion hD.1).2.2 h32 h16]
  exact Subgroup.card_subgroup_dvd_card _

/-- **Genus theory bound on the prime divisors of a fundamental discriminant.** For every
fundamental discriminant $D < 0$, $\omega(D) - 1 \le v_2(h(D))$, where $\omega(D)$ is the number of
distinct primes dividing $D$, $h(D)$ is the Gauss class number and $v_2(h(D))$ is the largest
integer $k$ with $2^k \mid h(D)$.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint
arXiv:2405.06456v2, proof of Proposition 2.6, p. 8: "So $\omega(D) - 1 \le v_2(h(D))$, where
$v_2(h(D))$ denotes the largest integer $k$ such that $2^k \mid h(D)$." -/
theorem card_primeFactors_sub_one_le_padicValNat_gaussClassNumber {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    D.natAbs.primeFactors.card - 1 ≤ padicValNat 2 (gaussClassNumber D) := by
  have h0 : gaussClassNumber D ≠ 0 := by
    obtain ⟨hsq, h4, -, -⟩ := not_isSquare_and_mod_of_fundamental hD
    have : Fact (¬ IsSquare D) := ⟨hsq⟩
    have : Fact (D % 4 = 0 ∨ D % 4 = 1) := ⟨h4⟩
    have := finite_posDefSubgroup hD.1
    rw [← card_posDefSubgroup hD.1]
    exact Nat.card_pos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le h0).1 (two_pow_dvd_gaussClassNumber hD)

end MetaMathlibExt
