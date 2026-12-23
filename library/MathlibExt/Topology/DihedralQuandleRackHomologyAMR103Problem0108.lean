/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quandle
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Third rack homology of dihedral quandles

For an odd prime `p`, the third integral rack homology of the dihedral quandle on
`ZMod p` is additively equivalent to `ℤ × ZMod p`. The two coordinates are
augmentation and evaluation of a mod-`p` cocycle. The proof uses an integral averaging
homotopy and computes the degree-three cocycles in a basis of products of divided powers.


## Attribution
Source: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, Geom. Topol. Monogr. 4
(2002), Conjecture 5.12 (R. Fenn, C. Rourke, B. Sanderson). UnsolvedMath record UM-10400108
(`AMR-103-0108`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Topology.DihedralQuandleRackHomologyAMR103Problem0108Wanted

/-- The rack chain group `C_m(R_p) = ℤ[R_pᵐ]`, free abelian on `m`-tuples of elements of `ZMod p`
(the underlying set of `Quandle.Dihedral p`). -/
abbrev RackChain (p m : ℕ) : Type :=
  (Fin m → ZMod p) →₀ ℤ

/-- Delete the `j`-th entry of `x`. -/
def rackFaceDelete {p m : ℕ} (x : Fin (m + 1) → ZMod p) (j : Fin (m + 1)) : Fin m → ZMod p :=
  x ∘ j.succAbove

/-- Act by the `j`-th entry on the entries before it, then delete the `j`-th entry:
`(x₁ * xⱼ, …, xⱼ₋₁ * xⱼ, xⱼ₊₁, …)`, where `a * b = 2b - a` is Mathlib's dihedral quandle action
`Quandle.dihedralAct p b a` (the quandle `Quandle.Dihedral p` on `ZMod p`, written `b ◃ a`). -/
def rackFaceAct {p m : ℕ} (x : Fin (m + 1) → ZMod p) (j : Fin (m + 1)) : Fin m → ZMod p :=
  fun k => if j.succAbove k < j then Quandle.dihedralAct p (x j) (x (j.succAbove k))
    else x (j.succAbove k)

/-- The rack boundary `∂ : C_{m+1} → C_m`, `∂(x) = ∑_{i=2}^{m+1} (-1)^i (dᵢ⁰ x - dᵢ¹ x)` with `dᵢ⁰`
deleting and `dᵢ¹` acting (Fenn–Rourke–Sanderson; Niebrzydowski–Przytycki, Definition 1.1(i)); the
position `i` is `j + 1` for `j : Fin (m + 1)`. -/
noncomputable def rackBoundary (p m : ℕ) : RackChain p (m + 1) →ₗ[ℤ] RackChain p m :=
  Finsupp.linearCombination ℤ fun x => ∑ j : Fin (m + 1),
    if (j : ℕ) = 0 then 0 else
      (-1 : ℤ) ^ ((j : ℕ) + 1) •
        (Finsupp.single (rackFaceDelete x j) 1 - Finsupp.single (rackFaceAct x j) 1)

/-- The third rack homology group `H₃ᴿ(R_p) = ker ∂₃ / im ∂₄`. -/
abbrev rackH3 (p : ℕ) : Type :=
  LinearMap.ker (rackBoundary p 2) ⧸
    (LinearMap.range (rackBoundary p 3)).comap (LinearMap.ker (rackBoundary p 2)).subtype

/-- The Fenn–Rourke–Sanderson conjecture (Ohtsuki, Problems on invariants of knots and
3-manifolds, Conjecture 5.12) for odd primes: `H₃ᴿ(R_p) ≅ ℤ ⊕ ℤ/p`. -/
def fennRourkeSandersonConjecture : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → Nonempty (rackH3 p ≃+ ℤ × ZMod p)

open scoped BigOperators

variable {p : ℕ}

private noncomputable abbrev gen {m : ℕ} (x : Fin m → ZMod p) : RackChain p m :=
  Finsupp.single x 1

private lemma gen_ext {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : RackChain p m →ₗ[ℤ] M} (h : ∀ x, f (gen x) = g (gen x)) : f = g := by
  apply Finsupp.lhom_ext
  intro x a
  have ha : Finsupp.single x a = a • gen x := by
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [ha, map_zsmul, map_zsmul, h]

private abbrev reflect (x y : ZMod p) : ZMod p := 2 * y - x

local infixl:70 " ◁ " => reflect

private lemma reflect_self (x : ZMod p) : x ◁ x = x := by
  change 2 * x - x = x
  ring

private lemma reflect_reflect (x y z : ZMod p) :
    (x ◁ y) ◁ z = (x ◁ z) ◁ (y ◁ z) := by
  change 2 * z - (2 * y - x) = 2 * (2 * z - y) - (2 * z - x)
  ring

private lemma boundary₃ (x y z : ZMod p) :
    rackBoundary p 2 (gen ![x, y, z]) =
      (gen ![x, z] - gen ![x ◁ y, z]) - (gen ![x, y] - gen ![x ◁ z, y ◁ z]) := by
  have d1 : rackFaceDelete ![x, y, z] ((0 : Fin 2).succ) = ![x, z] := by
    funext i
    fin_cases i <;> rfl
  have a1 : rackFaceAct ![x, y, z] ((0 : Fin 2).succ) = ![x ◁ y, z] := by
    funext i
    fin_cases i <;> rfl
  have d2 : rackFaceDelete ![x, y, z] ((0 : Fin 1).succ.succ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  have a2 : rackFaceAct ![x, y, z] ((0 : Fin 1).succ.succ) = ![x ◁ z, y ◁ z] := by
    funext i
    fin_cases i <;> rfl
  simp only [rackBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  rw [d1, a1, d2, a2]
  norm_num
  abel

private lemma boundary₄ (x y z w : ZMod p) :
    rackBoundary p 3 (gen ![x, y, z, w]) =
      (gen ![x, z, w] - gen ![x ◁ y, z, w]) -
      (gen ![x, y, w] - gen ![x ◁ z, y ◁ z, w]) +
      (gen ![x, y, z] - gen ![x ◁ w, y ◁ w, z ◁ w]) := by
  have d1 : rackFaceDelete ![x, y, z, w] ((0 : Fin 3).succ) = ![x, z, w] := by
    funext i
    fin_cases i <;> rfl
  have a1 : rackFaceAct ![x, y, z, w] ((0 : Fin 3).succ) = ![x ◁ y, z, w] := by
    funext i
    fin_cases i <;> rfl
  have d2 : rackFaceDelete ![x, y, z, w] ((0 : Fin 2).succ.succ) = ![x, y, w] := by
    funext i
    fin_cases i <;> rfl
  have a2 : rackFaceAct ![x, y, z, w] ((0 : Fin 2).succ.succ) = ![x ◁ z, y ◁ z, w] := by
    funext i
    fin_cases i <;> rfl
  have d3 : rackFaceDelete ![x, y, z, w] ((0 : Fin 1).succ.succ.succ) = ![x, y, z] := by
    funext i
    fin_cases i <;> rfl
  have a3 : rackFaceAct ![x, y, z, w] ((0 : Fin 1).succ.succ.succ) = ![x ◁ w, y ◁ w, z ◁ w] := by
    funext i
    fin_cases i <;> rfl
  simp only [rackBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  rw [d1, a1, d2, a2, d3, a3]
  norm_num
  abel

private lemma tuple_eq_triple {A : Type*} (x : Fin 3 → A) : ![x 0, x 1, x 2] = x := by
  funext i
  fin_cases i <;> rfl

private lemma tuple_eq_quadruple {A : Type*} (x : Fin 4 → A) : ![x 0, x 1, x 2, x 3] = x := by
  funext i
  fin_cases i <;> rfl

private lemma boundary_sq (c : RackChain p 4) :
    rackBoundary p 2 (rackBoundary p 3 c) = 0 := by
  suffices (rackBoundary p 2).comp (rackBoundary p 3) = 0 from LinearMap.congr_fun this c
  apply gen_ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← tuple_eq_quadruple x, boundary₄]
  simp only [map_add, map_sub, boundary₃, ← reflect_reflect]
  abel

/-- The sum of coefficients of a rack chain. -/
private noncomputable def augmentation (m : ℕ) : RackChain p m →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

@[simp]
private lemma augmentation_gen {m : ℕ} (x : Fin m → ZMod p) :
    augmentation m (gen x) = 1 := by
  simp [augmentation]

private lemma augmentation_boundary (c : RackChain p 4) :
    augmentation 3 (rackBoundary p 3 c) = 0 := by
  suffices (augmentation 3).comp (rackBoundary p 3) = 0 from LinearMap.congr_fun this c
  apply gen_ext
  intro x
  rw [← tuple_eq_quadruple x]
  simp [LinearMap.comp_apply, boundary₄]

private lemma sum_reflect_right [NeZero p] {M : Type*} [AddCommMonoid M]
    (z : ZMod p) (f : ZMod p → M) :
    (∑ y : ZMod p, f (y ◁ z)) = ∑ y : ZMod p, f y :=
  (Quandle.dihedralAct.inv p z).bijective.sum_comp f

private lemma sum_reflect_left [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (h : (2 : ZMod p) ≠ 0) (x : ZMod p) (f : ZMod p → M) :
    (∑ y : ZMod p, f (x ◁ y)) = ∑ y : ZMod p, f y := by
  have hinj : Function.Injective (fun y => x ◁ y) := by
    intro y z hyz
    apply mul_left_cancel₀ h
    exact sub_left_inj.mp hyz
  exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp hinj) f

/-- Signed sums of insertions into two-tuples. -/
private noncomputable def averagePair [NeZero p] : RackChain p 2 →ₗ[ℤ] RackChain p 3 :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ y : ZMod p, (gen ![x 0, y, x 1] - gen ![x 1, y, x 1] - gen ![x 1, x 1, y])

/-- Signed sums of insertions into three-tuples. -/
private noncomputable def averageTriple [NeZero p] : RackChain p 3 →ₗ[ℤ] RackChain p 4 :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ y : ZMod p, (gen ![x 0, y, x 1, x 2] - gen ![x 1, y, x 1, x 2] -
      gen ![x 1, x 1, y, x 2] + gen ![x 2, x 2, y, x 2] + gen ![x 2, x 2, x 2, y])

private lemma averagePair_gen [NeZero p] (a b : ZMod p) :
    averagePair (gen ![a, b]) =
      ∑ y : ZMod p, (gen ![a, y, b] - gen ![b, y, b] - gen ![b, b, y]) := by
  simp [averagePair]

private lemma averageTriple_gen [NeZero p] (a b c : ZMod p) :
    averageTriple (gen ![a, b, c]) =
      ∑ y : ZMod p, (gen ![a, y, b, c] - gen ![b, y, b, c] -
        gen ![b, b, y, c] + gen ![c, c, y, c] + gen ![c, c, c, y]) := by
  simp [averageTriple]

/-- The sum of the constant three-tuples. -/
private noncomputable def diagonalSum [NeZero p] : RackChain p 3 :=
  ∑ y : ZMod p, gen ![y, y, y]

private lemma average_spec_gen [Fact p.Prime] (h : (2 : ZMod p) ≠ 0) (a b c : ZMod p) :
    rackBoundary p 3 (averageTriple (gen ![a, b, c])) +
      averagePair (rackBoundary p 2 (gen ![a, b, c])) =
        (p : ℤ) • gen ![a, b, c] - diagonalSum := by
  simp only [averageTriple_gen, map_sum, map_add, map_sub, boundary₄, reflect_self,
    sub_self, zero_sub, zero_add, boundary₃, averagePair_gen, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, ← natCast_zsmul, diagonalSum]
  rw [sum_reflect_left h a (fun y => gen ![y, b, c]),
    sum_reflect_left h b (fun y => gen ![y, b, c]),
    sum_reflect_left h b (fun y => gen ![y, y, c]),
    sum_reflect_left h c (fun y => gen ![y, y, c]),
    sum_reflect_left h c (fun y => gen ![y, y, y]),
    sum_reflect_right b (fun y => gen ![a ◁ b, y, c]),
    sum_reflect_right c (fun y => gen ![a ◁ c, y, b ◁ c]),
    sum_reflect_right b (fun y => gen ![b, y, c]),
    sum_reflect_right c (fun y => gen ![b ◁ c, y, b ◁ c]),
    sum_reflect_right c (fun y => gen ![b ◁ c, b ◁ c, y]),
    sum_reflect_right c (fun y => gen ![c, c, y])]
  abel

private lemma average_spec [Fact p.Prime] (h : (2 : ZMod p) ≠ 0) (c : RackChain p 3) :
    rackBoundary p 3 (averageTriple c) + averagePair (rackBoundary p 2 c) =
      (p : ℤ) • c - augmentation 3 c • diagonalSum := by
  suffices (rackBoundary p 3).comp averageTriple + averagePair.comp (rackBoundary p 2) =
      (p : ℤ) • LinearMap.id - (augmentation 3).smulRight diagonalSum by
    exact LinearMap.congr_fun this c
  apply gen_ext
  intro x
  rw [← tuple_eq_triple x]
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, augmentation_gen, one_smul] using
      average_spec_gen h (x 0) (x 1) (x 2)

private noncomputable abbrev cycles (p : ℕ) := LinearMap.ker (rackBoundary p 2)

private noncomputable abbrev boundaries (p : ℕ) : Submodule ℤ (cycles p) :=
  (LinearMap.range (rackBoundary p 3)).comap (cycles p).subtype

/-- The sum of the coefficients of any representative of a homology class. -/
private noncomputable def homologyAug (p : ℕ) : rackH3 p →ₗ[ℤ] ℤ :=
  (boundaries p).liftQ ((augmentation 3).comp (cycles p).subtype) (by
    intro x hx
    change x.val ∈ LinearMap.range (rackBoundary p 3) at hx
    rcases hx with ⟨y, hy⟩
    change augmentation 3 x.val = 0
    rw [← hy, augmentation_boundary])

/-- The cycle given by a single constant three-tuple. -/
private noncomputable def constantCycle (a : ZMod p) : cycles p :=
  ⟨gen ![a, a, a], by
    simp only [cycles, LinearMap.mem_ker, boundary₃, reflect_self, sub_self]⟩

private lemma zmod_two_ne_zero [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h => hp ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left
    (Fact.out : p.Prime).ne_one)

private lemma reduced_torsion [Fact p.Prime] (hp : p ≠ 2) (c : rackH3 p)
    (hc : homologyAug p c = 0) : (p : ℤ) • c = 0 := by
  obtain ⟨c, rfl⟩ := (boundaries p).mkQ_surjective c
  change augmentation 3 c.val = 0 at hc
  have hker := LinearMap.mem_ker.mp c.property
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (p : ℤ) • c.val ∈ LinearMap.range (rackBoundary p 3)
  exact ⟨averageTriple c.val, by
    simpa only [hker, map_zero, add_zero, hc, zero_smul, sub_zero] using
      average_spec (zmod_two_ne_zero hp) c.val⟩

/-- Whether the two gaps on either side of a cut are at most `q`. -/
private def oneCut (q d a : ℕ) : Prop :=
  a ≤ d ∧ a ≤ q ∧ d - a ≤ q

/-- Whether two ordered cuts divide the total degree into three bounded gaps. -/
private def twoCuts (q d a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ d ∧ a ≤ q ∧ b - a ≤ q ∧ d - b ≤ q

/-- Whether three ordered cuts divide the total degree into four bounded gaps. -/
private def threeCuts (q d a b c : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a ≤ q ∧ b - a ≤ q ∧ c - b ≤ q ∧ d - c ≤ q

/-- The factor arising from reflection of a prefix of degree `a`. -/
private def paritySign {R : Type*} [Zero R] [One R] (a : ℕ) : R :=
  if a % 2 = 0 then 0 else 1

@[simp]
private lemma paritySign_zero {R : Type*} [Zero R] [One R] : (paritySign 0 : R) = 0 := by
  simp [paritySign]

@[simp]
private lemma paritySign_one {R : Type*} [Zero R] [One R] : (paritySign 1 : R) = 1 := by
  simp [paritySign]

/-- In positive even total degree, insertion of a cut at `1` gives a primitive
for a cocycle whose coefficient at the exceptional pair vanishes. In odd total
degree the final cut serves the same purpose. -/
private lemma cut_exact {R : Type*} [CommRing R] {q d : ℕ} (hq : 2 ≤ q) (he : q % 2 = 0)
    (F : ℕ → ℕ → R) (hF : ∀ a b, ¬ twoCuts q d a b → F a b = 0)
    (hδ : ∀ a b c, threeCuts q d a b c →
      paritySign a * F b c - paritySign b * F a c + paritySign c * F a b = 0)
    (h₀ : d = 0 → F 0 0 = 0)
    (h₁ : d = q + 2 → F 1 (q + 1) = 0) :
    ∃ G : ℕ → R, (∀ a, ¬ oneCut q d a → G a = 0) ∧
      ∀ a b, twoCuts q d a b →
        F a b = paritySign a * G b - paritySign b * G a := by
  classical
  by_cases hd : d % 2 = 0
  · by_cases hz : d = 0
    · refine ⟨0, fun _ _ => rfl, ?_⟩
      intro a b hab
      unfold twoCuts at hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb, h₀ hz]
    let H : ℕ → R := fun a => if a = 0 then -F 0 1 else F 1 a
    have hH (a : ℕ) (ha : ¬oneCut q d a) : H a = 0 := by
      by_cases ha0 : a = 0
      · subst a
        have hn : ¬twoCuts q d 0 1 := by
          unfold oneCut at ha
          unfold twoCuts
          omega
        simp [H, hF _ _ hn]
      by_cases hn : twoCuts q d 1 a
      · have ha' : a = q + 1 := by
          unfold oneCut at ha
          unfold twoCuts at hn
          omega
        subst a
        by_cases hd' : d = q + 2
        · simp [H, h₁ hd']
        · have ht : threeCuts q d 1 (q + 1) (q + 3) := by
            unfold threeCuts
            unfold twoCuts at hn
            omega
          have hna : ¬twoCuts q d (q + 1) (q + 3) := by
            unfold twoCuts
            omega
          have hnb : ¬twoCuts q d 1 (q + 3) := by
            unfold twoCuts
            omega
          have ho₁ : (q + 1) % 2 ≠ 0 := by omega
          have ho₃ : (q + 3) % 2 ≠ 0 := by omega
          have hh := hδ _ _ _ ht
          simp [paritySign, ho₁, ho₃, hF _ _ hna, hF _ _ hnb] at hh
          simp [H, hh]
      · simp [H, ha0, hF _ _ hn]
    refine ⟨H, hH, ?_⟩
    intro a b hab
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        have ht : threeCuts q d 0 0 1 := by
          unfold twoCuts at hab
          unfold threeCuts
          omega
        simpa [paritySign] using hδ _ _ _ ht
      · have ht : threeCuts q d 0 1 b := by
          unfold twoCuts at hab
          unfold threeCuts
          omega
        have hh := hδ _ _ _ ht
        simp only [paritySign_zero, paritySign_one, zero_mul, one_mul, zero_sub] at hh
        simp [H, mul_neg]
        linear_combination -hh
    · have hb : b ≠ 0 := by
        unfold twoCuts at hab
        omega
      have ht : threeCuts q d 1 a b := by
        unfold twoCuts at hab
        unfold threeCuts
        omega
      have hh := hδ _ _ _ ht
      rw [paritySign_one, one_mul] at hh
      simp [H, ha, hb]
      linear_combination hh
  · let G : ℕ → R := fun a => -F a d
    refine ⟨G, ?_, ?_⟩
    · intro a ha
      have hn : ¬twoCuts q d a d := by
        unfold oneCut at ha
        unfold twoCuts
        omega
      simp [G, hF _ _ hn]
    · intro a b hab
      have ht : threeCuts q d a b d := by
        unfold twoCuts at hab
        unfold threeCuts
        omega
      have hh := hδ _ _ _ ht
      have hsign : (paritySign d : R) = 1 := by simp [paritySign, hd]
      rw [hsign, one_mul] at hh
      simp only [G, mul_neg]
      linear_combination hh

section Polynomial

variable [Fact p.Prime]

/-- A power divided by the factorial of its exponent. -/
private noncomputable def dividedPower (i : ℕ) (x : ZMod p) : ZMod p :=
  x ^ i * (i.factorial : ZMod p)⁻¹

private lemma factorial_ne_zero {i : ℕ} (hi : i < p) : (i.factorial : ZMod p) ≠ 0 :=
  ((IsUnit.natCast_factorial_iff_of_charP (A := ZMod p) p).2 hi).ne_zero

/-- Evaluate the coefficients in the basis of products of divided powers. -/
private noncomputable def evaluate :
    (n : ℕ) → ((Fin n → Fin p) → ZMod p) → (Fin n → ZMod p) → ZMod p
  | 0, C, _ => C Fin.elim0
  | n + 1, C, x =>
      ∑ i : Fin p, (dividedPower i (x 0) * evaluate n (fun e => C (Fin.cons i e)) (Fin.tail x))

private lemma evaluate_univariate_injective :
    Function.Injective (fun C : Fin p → ZMod p => fun x : ZMod p =>
      ∑ i : Fin p, (dividedPower i x * C i)) := by
  intro C D h
  let v : Fin p → ZMod p := fun i => (i.val.factorial : ZMod p)⁻¹ * (C i - D i)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (ZMod.finEquiv p).injective
    intro j
    simpa only [v, mul_sub, ← mul_assoc, ← Finset.sum_sub_distrib, dividedPower] using
      sub_eq_zero.mpr (congrFun h (ZMod.finEquiv p j))
  funext i
  have hi : v i = 0 := congrFun hv i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
    (inv_ne_zero (factorial_ne_zero i.isLt)))

private lemma evaluate_injective (n : ℕ) :
    Function.Injective (evaluate (p := p) n) := by
  induction n with
  | zero =>
    intro C D h
    funext e
    rw [Subsingleton.elim e Fin.elim0]
    exact congrFun h Fin.elim0
  | succ n ih =>
    intro C D h
    have htail (x : Fin n → ZMod p) :
        (fun i => evaluate n (fun e => C (Fin.cons i e)) x) =
          fun i => evaluate n (fun e => D (Fin.cons i e)) x := by
      apply evaluate_univariate_injective
      funext y
      simpa only [evaluate, Fin.cons_zero, Fin.tail_cons] using congrFun h (Fin.cons y x)
    funext e
    have hs := ih (funext fun x => congrFun (htail x) (e 0))
    simpa only [Fin.cons_self_tail] using congrFun hs (Fin.tail e)

private lemma evaluate_surjective (n : ℕ) :
    Function.Surjective (evaluate (p := p) n) := by
  apply ((Fintype.bijective_iff_injective_and_card _).2 ⟨evaluate_injective n, ?_⟩).2
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma dividedPower_add (i : Fin p) (x y : ZMod p) :
    dividedPower i (x + y) =
      ∑ k ∈ Finset.antidiagonal (i : ℕ), (dividedPower k.1 x * dividedPower k.2 y) := by
  rw [dividedPower, (Commute.all x y).add_pow', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hu : IsUnit (i.val.factorial : ZMod p) :=
    (IsUnit.natCast_factorial_iff_of_charP p).2 i.isLt
  rw [nsmul_eq_mul, Nat.castChoose_eq hu hk]
  simp only [Ring.inverse_eq_inv, dividedPower]
  calc
    _ = ((i.val.factorial : ZMod p) * (i.val.factorial : ZMod p)⁻¹) *
        (x ^ k.1 * (k.1.factorial : ZMod p)⁻¹ * (y ^ k.2 * (k.2.factorial : ZMod p)⁻¹)) := by
      ring
    _ = _ := by rw [mul_inv_cancel₀ hu.ne_zero, one_mul]

/-- Evaluate a coefficient function in one variable. -/
private noncomputable def evalOne (x : ZMod p) (A : Fin p → ZMod p) : ZMod p :=
  ∑ i : Fin p, (dividedPower i x * A i)

private lemma eval₂ (C : (Fin 2 → Fin p) → ZMod p) (x y : ZMod p) :
    evaluate 2 C ![x, y] = evalOne x (fun i => evalOne y (fun j => C ![i, j])) := rfl

private lemma eval₃ (C : (Fin 3 → Fin p) → ZMod p) (x y z : ZMod p) :
    evaluate 3 C ![x, y, z] =
      evalOne x (fun i => evalOne y (fun j => evalOne z (fun k => C ![i, j, k]))) := rfl

private lemma eval₄ (C : (Fin 4 → Fin p) → ZMod p) (x y z w : ZMod p) :
    evaluate 4 C ![x, y, z, w] =
      evalOne x (fun i => evalOne y (fun j => evalOne z (fun k =>
        evalOne w (fun l => C ![i, j, k, l])))) := rfl

private lemma evalOne_zero (x : ZMod p) : evalOne x (fun _ => 0) = 0 := by
  simp [evalOne]

private lemma evalOne_sub (x : ZMod p) (A B : Fin p → ZMod p) :
    evalOne x A - evalOne x B = evalOne x (fun i => A i - B i) := by
  simp only [evalOne, mul_sub, Finset.sum_sub_distrib]

private lemma evalOne_add (x : ZMod p) (A B : Fin p → ZMod p) :
    evalOne x A + evalOne x B = evalOne x (fun i => A i + B i) := by
  simp only [evalOne, mul_add, Finset.sum_add_distrib]

private lemma evalOne_mul (x r : ZMod p) (A : Fin p → ZMod p) :
    r * evalOne x A = evalOne x (fun i => r * A i) := by
  simp only [evalOne, Finset.mul_sum, mul_left_comm]

private lemma evalOne_neg_arg (x : ZMod p) (A : Fin p → ZMod p) :
    evalOne (-x) A = evalOne x (fun i => (-1 : ZMod p) ^ (i : ℕ) * A i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [dividedPower, neg_eq_neg_one_mul x, mul_pow, dividedPower]
  ring

/-- The coefficient obtained by merging two consecutive exponents, extended by zero. -/
private noncomputable def merged (A : Fin p → ZMod p) (i j : Fin p) : ZMod p :=
  if h : i.val + j.val < p then A ⟨i.val + j.val, h⟩ else 0

private lemma merged_evalOne (A : Fin p → Fin p → ZMod p) (i j : Fin p) (x : ZMod p) :
    merged (fun k => evalOne x (A k)) i j =
      evalOne x (fun l => merged (fun k => A k l) i j) := by
  by_cases h : i.val + j.val < p
  · simp [merged, h]
  · simp [merged, h, evalOne_zero]

private lemma evalOne_add_arg (x y : ZMod p) (A : Fin p → ZMod p) :
    evalOne (x + y) A =
      evalOne x (fun i => evalOne y (fun j => merged A i j)) := by
  classical
  let f : Fin p × Fin p → ℕ := fun ij => ij.1.val + ij.2.val
  let g : Fin p × Fin p → ZMod p :=
    fun ij => dividedPower ij.1 x * (dividedPower ij.2 y * merged A ij.1 ij.2)
  calc
    _ = ∑ k : Fin p, (∑ ij ∈ Finset.antidiagonal (k : ℕ),
        (dividedPower ij.1 x * dividedPower ij.2 y * A k)) := by
      simp only [evalOne, dividedPower_add, Finset.sum_mul]
    _ = ∑ k : Fin p, (∑ ij ∈ Finset.univ.filter (fun ij => f ij = k.val), g ij) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      symm
      refine Finset.sum_nbij (fun ij => (ij.1.val, ij.2.val)) ?_ ?_ ?_ ?_
      · intro ij hij
        simpa [f] using (Finset.mem_filter.mp hij).2
      · intro ij _ ij' _ hh
        exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Fin.ext (congrArg Prod.snd hh))
      · rintro ⟨a, b⟩ hab
        have h : a + b = k.val := Finset.mem_antidiagonal.mp hab
        refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ?_, rfl⟩
        simpa [f] using h
      · intro ij hij
        have hk : ij.1.val + ij.2.val = k.val := (Finset.mem_filter.mp hij).2
        have hlt : ij.1.val + ij.2.val < p := hk ▸ k.isLt
        have heq : (⟨_, hlt⟩ : Fin p) = k := Fin.ext hk
        simp [g, merged, hlt, heq, mul_assoc]
    _ = ∑ ij ∈ Finset.univ.filter (fun ij => f ij ∈ Finset.range p), g ij := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∑ ij ∈ Finset.univ.filter (fun ij => f ij = k),
        g ij) p]
      exact Finset.sum_fiberwise_eq_sum_filter _ _ _ _
    _ = ∑ ij, g ij := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij _ => ?_
      by_cases h : f ij < p
      · simp [h]
      · change ¬ij.1.val + ij.2.val < p at h
        simp [f, h, g, merged]
    _ = _ := by
      simp only [evalOne, Fintype.sum_prod_type, g, Finset.mul_sum]

private lemma one_sub_sign (n : ℕ) :
    (1 : ZMod p) - (-1) ^ n = 2 * paritySign n := by
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases hn : n % 2 = 0
  · simp [paritySign, hn]
  · have hn' : n % 2 = 1 := by omega
    simp [paritySign, hn', sub_neg_eq_add, one_add_one_eq_two]

/-- Pull back the third rack boundary to successive differences and the last coordinate. -/
private def coboundary₂ (f : (Fin 2 → ZMod p) → ZMod p) (x y z : ZMod p) : ZMod p :=
  f ![x + y, z] - f ![-x + y, z] - (f ![x, y + z] - f ![-x, -y + z])

/-- Pull back the fourth rack boundary to successive differences and the last coordinate. -/
private def coboundary₃ (f : (Fin 3 → ZMod p) → ZMod p) (x y z w : ZMod p) : ZMod p :=
  f ![x + y, z, w] - f ![-x + y, z, w] -
    (f ![x, y + z, w] - f ![-x, -y + z, w]) +
    (f ![x, y, z + w] - f ![-x, -y, -z + w])

/-- The coefficients of a coboundary in degree three. -/
private noncomputable def coeffDiff₂ (C : (Fin 2 → Fin p) → ZMod p) (i j k : Fin p) :
    ZMod p :=
  2 * (paritySign i.val * merged (fun b => C ![b, k]) i j -
       paritySign (i.val + j.val) * merged (fun b => C ![i, b]) j k)

/-- The coefficients of a coboundary in degree four. -/
private noncomputable def coeffDiff₃ (C : (Fin 3 → Fin p) → ZMod p) (i j k l : Fin p) :
    ZMod p :=
  2 * (paritySign i.val * merged (fun b => C ![b, k, l]) i j -
       paritySign (i.val + j.val) * merged (fun b => C ![i, b, l]) j k +
       paritySign (i.val + j.val + k.val) * merged (fun b => C ![i, j, b]) k l)

private lemma eval_coboundary₂ (C : (Fin 2 → Fin p) → ZMod p) (x y z : ZMod p) :
    coboundary₂ (evaluate 2 C) x y z =
      evaluate 3 (fun e => coeffDiff₂ C (e 0) (e 1) (e 2)) ![x, y, z] := by
  simp only [coboundary₂, eval₂, eval₃]
  simp_rw [evalOne_add_arg, evalOne_neg_arg, merged_evalOne, evalOne_mul, evalOne_sub]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  change _ = coeffDiff₂ C i j k
  simp only [coeffDiff₂, mul_sub, ← mul_assoc, ← one_sub_sign, pow_add]
  ring

private lemma eval_coboundary₃ (C : (Fin 3 → Fin p) → ZMod p) (x y z w : ZMod p) :
    coboundary₃ (evaluate 3 C) x y z w =
      evaluate 4 (fun e => coeffDiff₃ C (e 0) (e 1) (e 2) (e 3)) ![x, y, z, w] := by
  simp only [coboundary₃, eval₃, eval₄]
  simp_rw [evalOne_add_arg, evalOne_neg_arg, merged_evalOne, evalOne_mul, evalOne_sub,
    evalOne_add]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  funext l
  change _ = coeffDiff₃ C i j k l
  simp only [coeffDiff₃, mul_sub, mul_add, ← mul_assoc, ← one_sub_sign, pow_add]
  ring

/-- A two-variable coefficient, extended by zero past the degree bounds. -/
private noncomputable def coeff₂ (C : (Fin 2 → Fin p) → ZMod p) (a b : ℕ) : ZMod p :=
  if h : a < p ∧ b < p then C ![⟨a, h.1⟩, ⟨b, h.2⟩] else 0

/-- A three-variable coefficient, extended by zero past the degree bounds. -/
private noncomputable def coeff₃ (C : (Fin 3 → Fin p) → ZMod p) (a b c : ℕ) : ZMod p :=
  if h : a < p ∧ b < p ∧ c < p then C ![⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2⟩] else 0

/-- A two-variable coefficient indexed by total degree and the first partial degree. -/
private noncomputable def oneCutCoeff (C : (Fin 2 → Fin p) → ZMod p) (d a : ℕ) : ZMod p :=
  if a ≤ d then coeff₂ C a (d - a) else 0

/-- A three-variable coefficient indexed by total degree and two partial degrees. -/
private noncomputable def twoCutCoeff (C : (Fin 3 → Fin p) → ZMod p) (d a b : ℕ) : ZMod p :=
  if a ≤ b ∧ b ≤ d then coeff₃ C a (b - a) (d - b) else 0

private lemma oneCutCoeff_zero (C : (Fin 2 → Fin p) → ZMod p) (d a : ℕ)
    (h : ¬oneCut (p - 1) d a) : oneCutCoeff C d a = 0 := by
  simp only [oneCutCoeff, coeff₂]
  split_ifs with h₁ h₂
  · unfold oneCut at h
    omega
  · rfl
  · rfl

private lemma twoCutCoeff_zero (C : (Fin 3 → Fin p) → ZMod p) (d a b : ℕ)
    (h : ¬twoCuts (p - 1) d a b) : twoCutCoeff C d a b = 0 := by
  simp only [twoCutCoeff, coeff₃]
  split_ifs with h₁ h₂
  · unfold twoCuts at h
    omega
  · rfl
  · rfl

private lemma oneCutCoeff_fin (C : (Fin 2 → Fin p) → ZMod p) (i j : Fin p) :
    oneCutCoeff C (i.val + j.val) i.val = C ![i, j] := by
  simp [oneCutCoeff, coeff₂, i.isLt, j.isLt]

private lemma twoCutCoeff_fin (C : (Fin 3 → Fin p) → ZMod p) (i j k : Fin p) :
    twoCutCoeff C (i.val + j.val + k.val) i.val (i.val + j.val) = C ![i, j, k] := by
  simp [twoCutCoeff, coeff₃, i.isLt, j.isLt, k.isLt]

private lemma coeffDiff₂_cuts (C : (Fin 2 → Fin p) → ZMod p) (i j k : Fin p) :
    coeffDiff₂ C i j k =
      2 * (paritySign i.val * oneCutCoeff C (i.val + j.val + k.val) (i.val + j.val) -
        paritySign (i.val + j.val) * oneCutCoeff C (i.val + j.val + k.val) i.val) := by
  have hs : i.val + j.val + k.val - i.val = j.val + k.val := by omega
  by_cases hij : i.val + j.val < p <;> by_cases hjk : j.val + k.val < p <;>
    simp [coeffDiff₂, oneCutCoeff, coeff₂, merged, hs, i.isLt, k.isLt, hij, hjk,
      Nat.le_add_right_of_le (Nat.le_add_right i.val j.val)]

private lemma coeffDiff₃_cuts (C : (Fin 3 → Fin p) → ZMod p) (i j k l : Fin p) :
    coeffDiff₃ C i j k l =
      2 * (paritySign i.val *
            twoCutCoeff C (i.val + j.val + k.val + l.val) (i.val + j.val) (i.val + j.val + k.val) -
        paritySign (i.val + j.val) *
            twoCutCoeff C (i.val + j.val + k.val + l.val) i.val (i.val + j.val + k.val) +
        paritySign (i.val + j.val + k.val) *
            twoCutCoeff C (i.val + j.val + k.val + l.val) i.val (i.val + j.val)) := by
  have hs : i.val + j.val + k.val - i.val = j.val + k.val := by omega
  have ht : i.val + j.val + k.val + l.val - (i.val + j.val) = k.val + l.val := by omega
  have hle₁ : i.val ≤ i.val + j.val + k.val := by omega
  have hle₂ : i.val + j.val ≤ i.val + j.val + k.val + l.val := by omega
  by_cases hij : i.val + j.val < p <;> by_cases hjk : j.val + k.val < p <;>
    by_cases hkl : k.val + l.val < p <;>
      simp [coeffDiff₃, twoCutCoeff, coeff₃, merged, hs, ht, hle₁, hle₂,
        i.isLt, j.isLt, k.isLt, l.isLt, hij, hjk, hkl]

private lemma evaluated_zero (n : ℕ) (x : Fin n → ZMod p) :
    evaluate n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evaluate, ih]

private lemma coboundary₃_coeff_zero (C : (Fin 3 → Fin p) → ZMod p)
    (h : ∀ x y z w, coboundary₃ (evaluate 3 C) x y z w = 0) :
    ∀ i j k l, coeffDiff₃ C i j k l = 0 := by
  have he : evaluate 4 (fun e => coeffDiff₃ C (e 0) (e 1) (e 2) (e 3)) =
      evaluate 4 (fun _ => 0) := by
    funext x
    rw [← tuple_eq_quadruple x, ← eval_coboundary₃, h, evaluated_zero]
  intro i j k l
  exact congrFun (evaluate_injective 4 he) ![i, j, k, l]

private lemma threeCuts_coeff_zero (C : (Fin 3 → Fin p) → ZMod p)
    (h : ∀ i j k l, coeffDiff₃ C i j k l = 0)
    (h₂ : (2 : ZMod p) ≠ 0) (d a b c : ℕ) (habc : threeCuts (p - 1) d a b c) :
    paritySign a * twoCutCoeff C d b c -
      paritySign b * twoCutCoeff C d a c + paritySign c * twoCutCoeff C d a b = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold threeCuts at habc
  let i : Fin p := ⟨a, by omega⟩
  let j : Fin p := ⟨b - a, by omega⟩
  let k : Fin p := ⟨c - b, by omega⟩
  let l : Fin p := ⟨d - c, by omega⟩
  have hs : i.val + j.val = b := by dsimp [i, j]; omega
  have ht : i.val + j.val + k.val = c := by dsimp [i, j, k]; omega
  have hd : i.val + j.val + k.val + l.val = d := by dsimp [i, j, k, l]; omega
  have hr := h i j k l
  rw [coeffDiff₃_cuts, hd, ht, hs] at hr
  exact (mul_eq_zero.mp hr).resolve_left h₂

private lemma exact_cocycle (hp : p ≠ 2) (D : (Fin 3 → Fin p) → ZMod p)
    (hD : ∀ x y z w, coboundary₃ (evaluate 3 D) x y z w = 0)
    (h₀ : twoCutCoeff D 0 0 0 = 0) (h₁ : twoCutCoeff D (p + 1) 1 p = 0) :
    ∃ B : (Fin 2 → Fin p) → ZMod p, ∀ x y z,
      evaluate 3 D ![x, y, z] = coboundary₂ (evaluate 2 B) x y z := by
  have hprime : p.Prime := Fact.out
  have hge : 3 ≤ p := by have := hprime.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  have ht := zmod_two_ne_zero hp
  have hdiff := coboundary₃_coeff_zero D hD
  have hex (d : ℕ) := cut_exact (q := p - 1) (d := d)
    (by omega) (by omega) (twoCutCoeff D d) (twoCutCoeff_zero D d)
    (threeCuts_coeff_zero D hdiff ht d)
    (fun h => by simpa [h] using h₀)
    (fun h => by
      have hd : d = p + 1 := by omega
      have he : p - 1 + 1 = p := by omega
      simpa [hd, he] using h₁)
  let G (d : ℕ) := (hex d).choose
  have hG (d : ℕ) : (∀ a, ¬oneCut (p - 1) d a → G d a = 0) ∧
      ∀ a b, twoCuts (p - 1) d a b →
        twoCutCoeff D d a b = paritySign a * G d b - paritySign b * G d a :=
    (hex d).choose_spec
  let B : (Fin 2 → Fin p) → ZMod p :=
    fun e => (2 : ZMod p)⁻¹ * G ((e 0).val + (e 1).val) (e 0).val
  have hB (d a : ℕ) : 2 * oneCutCoeff B d a = G d a := by
    by_cases h : oneCut (p - 1) d a
    · unfold oneCut at h
      have ha : a ≤ d := by omega
      have ha' : a < p := by omega
      have hd : d - a < p := by omega
      simp [oneCutCoeff, coeff₂, ha, ha', hd, B, Nat.add_sub_of_le ha, ht]
    · rw [oneCutCoeff_zero B d a h, (hG d).1 a h, mul_zero]
  have hcoeff (i j k : Fin p) : D ![i, j, k] = coeffDiff₂ B i j k := by
    let d := i.val + j.val + k.val
    have hv : twoCuts (p - 1) d i.val (i.val + j.val) := by
      have := i.isLt
      have := j.isLt
      have := k.isLt
      unfold twoCuts
      dsimp [d]
      omega
    rw [← twoCutCoeff_fin D i j k, (hG d).2 _ _ hv, coeffDiff₂_cuts, mul_sub,
      mul_left_comm 2 (paritySign i.val), mul_left_comm 2 (paritySign (i.val + j.val)),
      hB, hB]
  refine ⟨B, fun x y z => ?_⟩
  rw [eval_coboundary₂]
  congr 1
  funext e
  have he := hcoeff (e 0) (e 1) (e 2)
  rwa [tuple_eq_triple e] at he

/-- Coefficients of the constant cochain. -/
private noncomputable def constantCoeffs (e : Fin 3 → Fin p) : ZMod p :=
  if e 0 = 0 then if e 1 = 0 then if e 2 = 0 then 1 else 0 else 0 else 0

/-- Coefficients supported on odd first cuts and second cut `p` in total degree `p + 1`. -/
private noncomputable def torsionCoeffs (e : Fin 3 → Fin p) : ZMod p :=
  if (e 0).val + (e 1).val = p ∧ (e 2).val = 1 ∧ (e 0).val % 2 = 1 then 1 else 0

private lemma evalOne_single (x : ZMod p) (i : Fin p) (a : ZMod p) :
    evalOne x (fun j => if j = i then a else 0) = dividedPower i x * a := by
  classical
  unfold evalOne
  rw [Finset.sum_eq_single i] <;> simp_all

private lemma evalOne_cond (x : ZMod p) (b : Prop) [Decidable b] (A : Fin p → ZMod p) :
    evalOne x (fun i => if b then A i else 0) = if b then evalOne x A else 0 := by
  by_cases hb : b <;> simp [hb, evalOne_zero]

private lemma evaluate_constant (x y z : ZMod p) :
    evaluate 3 constantCoeffs ![x, y, z] = 1 := by
  rw [eval₃]
  simp only [constantCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one]
  change evalOne x (fun i => evalOne y (fun j => evalOne z
    (fun k => if i = 0 then if j = 0 then if k = 0 then 1 else 0 else 0 else 0))) = 1
  simp_rw [evalOne_cond, evalOne_single]
  simp [dividedPower]

open scoped Classical in
private lemma twoCutCoeff_torsion (d a b : ℕ) :
    twoCutCoeff (p := p) torsionCoeffs d a b =
      if d = p + 1 ∧ twoCuts (p - 1) d a b ∧ b = p ∧ a % 2 = 1 then 1 else 0 := by
  by_cases h : twoCuts (p - 1) d a b
  · have hp : 0 < p := (Fact.out : p.Prime).pos
    have h' := h
    unfold twoCuts at h'
    have h₁ : a ≤ b ∧ b ≤ d := by omega
    have h₂ : a < p ∧ b - a < p ∧ d - b < p := by omega
    have hsum : a + (b - a) = b := by omega
    have heq : (b = p ∧ d - b = 1 ∧ a % 2 = 1) ↔
        (d = p + 1 ∧ b = p ∧ a % 2 = 1) := by omega
    simp only [twoCutCoeff, coeff₃, torsionCoeffs, h, h₁, h₂, and_true, true_and,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (if a + (b - a) = p ∧ d - b = 1 ∧ a % 2 = 1 then 1 else 0) = _
    simp [hsum, heq]
  · simp [twoCutCoeff_zero _ _ _ _ h, h]

private lemma torsion_cut_cocycle (hp : p ≠ 2) {d a b c : ℕ}
    (habc : threeCuts (p - 1) d a b c) :
    paritySign a * twoCutCoeff (p := p) torsionCoeffs d b c -
      paritySign b * twoCutCoeff torsionCoeffs d a c +
      paritySign c * twoCutCoeff torsionCoeffs d a b = 0 := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  have htwo := hprime.two_le
  simp only [twoCutCoeff_torsion]
  by_cases hd : d = p + 1
  · subst d
    unfold threeCuts at habc
    by_cases hc : c = p
    · subst c
      by_cases hb : b = p
      · subst b
        have hn : ¬twoCuts (p - 1) (p + 1) p p := by unfold twoCuts; omega
        simp [hn, paritySign, hodd]
      · have hza : (a % 2 = 0) ↔ ¬a % 2 = 1 := by omega
        have hzb : (b % 2 = 0) ↔ ¬b % 2 = 1 := by omega
        have hac : a % 2 = 1 → twoCuts (p - 1) (p + 1) a p := by
          unfold twoCuts
          omega
        have hbc : b % 2 = 1 → twoCuts (p - 1) (p + 1) b p := by
          unfold twoCuts
          omega
        by_cases ha : a % 2 = 1 <;> by_cases hb' : b % 2 = 1 <;>
          simp [hb, ha, hb', paritySign, hza, hzb, hac, hbc]
    · by_cases hb : b = p
      · have hce : c % 2 = 0 := by omega
        simp [hc, paritySign, hce]
      · simp [hc, hb]
  · simp [hd]

private lemma torsion_cocycle (hp : p ≠ 2) (x y z w : ZMod p) :
    coboundary₃ (evaluate 3 torsionCoeffs) x y z w = 0 := by
  rw [eval_coboundary₃, ← evaluated_zero 4 ![x, y, z, w]]
  congr 1
  funext e
  let i := e 0
  let j := e 1
  let k := e 2
  let l := e 3
  let d := i.val + j.val + k.val + l.val
  have hv : threeCuts (p - 1) d i.val (i.val + j.val) (i.val + j.val + k.val) := by
    have := i.isLt
    have := j.isLt
    have := k.isLt
    have := l.isLt
    unfold threeCuts
    dsimp [d]
    omega
  change coeffDiff₃ torsionCoeffs i j k l = 0
  rw [coeffDiff₃_cuts, torsion_cut_cocycle hp hv, mul_zero]

private lemma cocycle_decomposition (hp : p ≠ 2) (C : (Fin 3 → Fin p) → ZMod p)
    (hC : ∀ x y z w, coboundary₃ (evaluate 3 C) x y z w = 0) :
    ∃ (a b : ZMod p) (B : (Fin 2 → Fin p) → ZMod p), ∀ x y z,
      evaluate 3 C ![x, y, z] = a + b * evaluate 3 torsionCoeffs ![x, y, z] +
        coboundary₂ (evaluate 2 B) x y z := by
  have hprime : p.Prime := Fact.out
  have hge : 3 ≤ p := by have := hprime.two_le; omega
  let u : Fin p := ⟨1, by omega⟩
  let v : Fin p := ⟨p - 1, by omega⟩
  let a := C ![0, 0, 0]
  let b := C ![u, v, u]
  let D : (Fin 3 → Fin p) → ZMod p :=
    fun e => C e - a * constantCoeffs e - b * torsionCoeffs e
  have heval (x y z : ZMod p) : evaluate 3 D ![x, y, z] =
      evaluate 3 C ![x, y, z] - a - b * evaluate 3 torsionCoeffs ![x, y, z] := by
    have h := evaluate_constant (p := p) x y z
    calc
      _ = evaluate 3 C ![x, y, z] - a * evaluate 3 constantCoeffs ![x, y, z] -
          b * evaluate 3 torsionCoeffs ![x, y, z] := by
        simp only [eval₃]
        simp_rw [evalOne_mul, evalOne_sub, D]
      _ = _ := by rw [h, mul_one]
  have hD (x y z w : ZMod p) : coboundary₃ (evaluate 3 D) x y z w = 0 := by
    have hc := hC x y z w
    have ht := torsion_cocycle hp x y z w
    simp only [coboundary₃] at hc ht
    simp only [coboundary₃, heval]
    linear_combination hc - b * ht
  have h₀ : twoCutCoeff D 0 0 0 = 0 := by
    have h := twoCutCoeff_fin D (0 : Fin p) 0 0
    change twoCutCoeff D 0 0 0 = D ![0, 0, 0] at h
    rw [h]
    simp [D, a, constantCoeffs, torsionCoeffs]
  have hsum : u.val + v.val = p := by dsimp [u, v]; omega
  have htotal : u.val + v.val + u.val = p + 1 := by rw [hsum]
  have hu : u ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change 1 = 0 at hh
    omega
  have hc : constantCoeffs (p := p) ![u, v, u] = 0 := by simp [constantCoeffs, hu]
  have ht : torsionCoeffs (p := p) ![u, v, u] = 1 := by
    change (if u.val + v.val = p ∧ u.val = 1 ∧ u.val % 2 = 1 then 1 else 0) = 1
    simp [hsum, u]
  have h₁ : twoCutCoeff D (p + 1) 1 p = 0 := by
    have h := twoCutCoeff_fin D u v u
    rw [htotal, hsum] at h
    change twoCutCoeff D (p + 1) 1 p = D ![u, v, u] at h
    rw [h]
    simp [D, b, hc, ht]
  obtain ⟨B, hB⟩ := exact_cocycle hp D hD h₀ h₁
  refine ⟨a, b, B, fun x y z => ?_⟩
  have hh := hB x y z
  rw [heval] at hh
  linear_combination hh

end Polynomial

/-- Linear evaluation of a cochain on rack chains. -/
private noncomputable def cochain {m : ℕ} (f : (Fin m → ZMod p) → ZMod p) :
    RackChain p m →ₗ[ℤ] ZMod p :=
  Finsupp.linearCombination ℤ f

private lemma cochain_gen {m : ℕ} (f : (Fin m → ZMod p) → ZMod p) (x : Fin m → ZMod p) :
    cochain f (gen x) = f x := by
  simp [cochain]

/-- Consecutive differences and the final entry of a two-tuple. -/
private def differences₂ (x : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![x 0 - x 1, x 1]

/-- Consecutive differences and the final entry of a three-tuple. -/
private def differences₃ (x : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![x 0 - x 1, x 1 - x 2, x 2]

private lemma cochain_boundary₃ [Fact p.Prime] (f : (Fin 2 → ZMod p) → ZMod p) (a b c : ZMod p) :
    cochain (fun t => f (differences₂ t)) (rackBoundary p 2 (gen ![a, b, c])) =
      coboundary₂ f (a - b) (b - c) c := by
  rw [boundary₃]
  simp only [map_sub, cochain_gen]
  change f ![a - c, c] - f ![2 * b - a - c, c] -
    (f ![a - b, b] - f ![2 * c - a - (2 * c - b), 2 * c - b]) = _
  have h₁ : a - b + (b - c) = a - c := by ring
  have h₂ : -(a - b) + (b - c) = 2 * b - a - c := by ring
  have h₃ : b - c + c = b := by ring
  have h₄ : 2 * c - a - (2 * c - b) = -(a - b) := by ring
  have h₅ : -(b - c) + c = 2 * c - b := by ring
  simp only [coboundary₂, h₁, h₂, h₃, h₄, h₅]

private lemma cochain_boundary₄ [Fact p.Prime] (f : (Fin 3 → ZMod p) → ZMod p) (a b c d : ZMod p) :
    cochain (fun t => f (differences₃ t)) (rackBoundary p 3 (gen ![a, b, c, d])) =
      coboundary₃ f (a - b) (b - c) (c - d) d := by
  rw [boundary₄]
  simp only [map_sub, map_add, cochain_gen]
  change f ![a - c, c - d, d] - f ![2 * b - a - c, c - d, d] -
    (f ![a - b, b - d, d] - f ![2 * c - a - (2 * c - b), 2 * c - b - d, d]) +
    (f ![a - b, b - c, c] -
      f ![2 * d - a - (2 * d - b), 2 * d - b - (2 * d - c), 2 * d - c]) = _
  have h₁ : a - b + (b - c) = a - c := by ring
  have h₂ : -(a - b) + (b - c) = 2 * b - a - c := by ring
  have h₃ : b - c + (c - d) = b - d := by ring
  have h₄ : 2 * c - a - (2 * c - b) = -(a - b) := by ring
  have h₅ : -(b - c) + (c - d) = 2 * c - b - d := by ring
  have h₆ : c - d + d = c := by ring
  have h₇ : 2 * d - a - (2 * d - b) = -(a - b) := by ring
  have h₈ : 2 * d - b - (2 * d - c) = -(b - c) := by ring
  have h₉ : -(c - d) + d = 2 * d - c := by ring
  simp only [coboundary₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

/-- Evaluate the torsion cocycle on integer chains. -/
private noncomputable def torsionEvaluation [Fact p.Prime] : RackChain p 3 →ₗ[ℤ] ZMod p :=
  cochain fun x => evaluate 3 torsionCoeffs (differences₃ x)

private lemma torsionEvaluation_boundary [Fact p.Prime] (hp : p ≠ 2) (x : RackChain p 4) :
    torsionEvaluation (rackBoundary p 3 x) = 0 := by
  suffices torsionEvaluation.comp (rackBoundary p 3) = 0 from LinearMap.congr_fun this x
  apply gen_ext
  intro t
  rw [← tuple_eq_quadruple t]
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, torsionEvaluation, cochain_boundary₄,
    torsion_cocycle hp]

/-- The additive homology invariant induced by the torsion cocycle. -/
private noncomputable def homologyTorsion [Fact p.Prime] (hp : p ≠ 2) : rackH3 p →ₗ[ℤ] ZMod p :=
  (boundaries p).liftQ (torsionEvaluation.comp (cycles p).subtype) (by
    intro x hx
    change x.val ∈ LinearMap.range (rackBoundary p 3) at hx
    rcases hx with ⟨y, hy⟩
    change torsionEvaluation x.val = 0
    rw [← hy, torsionEvaluation_boundary hp])

private abbrev ModChain (p m : ℕ) := (Fin m → ZMod p) →₀ ZMod p

/-- Reduce the coefficients of a chain modulo `p`. -/
private noncomputable def reduceChain (m : ℕ) : RackChain p m →ₗ[ℤ] ModChain p m :=
  Finsupp.mapRange.linearMap (Int.castAddHom (ZMod p)).toIntLinearMap

private lemma reduceChain_gen {m : ℕ} (x : Fin m → ZMod p) :
    reduceChain m (gen x) = Finsupp.single x 1 := by
  change Finsupp.mapRange (fun z : ℤ => (z : ZMod p)) Int.cast_zero (gen x) = _
  rw [Finsupp.mapRange_single, Int.cast_one]

private lemma reduceChain_surjective (m : ℕ) :
    Function.Surjective (reduceChain (p := p) m) :=
  Finsupp.mapRange_surjective (fun z : ℤ => (z : ZMod p)) Int.cast_zero
    ZMod.intCast_surjective

/-- The fourth boundary with coefficients in `ZMod p`. -/
private noncomputable def modBoundary (p : ℕ) : ModChain p 4 →ₗ[ZMod p] ModChain p 3 :=
  Finsupp.linearCombination _ fun t => reduceChain 3 (rackBoundary p 3 (gen t))

private lemma modBoundary_reduce (x : RackChain p 4) :
    modBoundary p (reduceChain 4 x) = reduceChain 3 (rackBoundary p 3 x) := by
  suffices ((modBoundary p).restrictScalars ℤ).comp (reduceChain 4) =
      (reduceChain 3).comp (rackBoundary p 3) from LinearMap.congr_fun this x
  apply gen_ext
  intro t
  simp [modBoundary, reduceChain_gen]

private lemma reduceChain_divisible {m : ℕ} (hp : p ≠ 0) (c : RackChain p m)
    (hc : reduceChain m c = 0) : ∃ d : RackChain p m, c = (p : ℤ) • d := by
  let d := Finsupp.mapRange (fun z : ℤ => z / (p : ℤ)) (Int.zero_ediv _) c
  refine ⟨d, ?_⟩
  ext t
  have ht := DFunLike.congr_fun hc t
  change ((c t : ℤ) : ZMod p) = 0 at ht
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
  have hp' : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp
  change c t = (p : ℤ) * (c t / (p : ℤ))
  rw [hk, Int.mul_ediv_cancel_left _ hp']

private lemma vanishing_of_cocycles [Fact p.Prime] (hp : p ≠ 2) (c : cycles p)
    (ha : augmentation 3 c.val = 0) (ht : torsionEvaluation c.val = 0)
    (f : ModChain p 3 →ₗ[ZMod p] ZMod p)
    (hf : ∀ d : RackChain p 4, f (reduceChain 3 (rackBoundary p 3 d)) = 0) :
    f (reduceChain 3 c.val) = 0 := by
  let f₀ : (Fin 3 → ZMod p) → ZMod p :=
    fun t => f (Finsupp.single ![t 0 + t 1 + t 2, t 1 + t 2, t 2] 1)
  obtain ⟨C, hC⟩ := evaluate_surjective 3 f₀
  have hlin : (f.restrictScalars ℤ).comp (reduceChain 3) =
      cochain (fun x => evaluate 3 C (differences₃ x)) := by
    apply gen_ext
    intro t
    rw [← tuple_eq_triple t]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, reduceChain_gen,
      cochain_gen, hC]
    change f (Finsupp.single ![t 0, t 1, t 2] 1) =
      f (Finsupp.single ![t 0 - t 1 + (t 1 - t 2) + t 2, t 1 - t 2 + t 2, t 2] 1)
    have h₁ : t 0 - t 1 + (t 1 - t 2) + t 2 = t 0 := by ring
    have h₂ : t 1 - t 2 + t 2 = t 1 := by ring
    rw [h₁, h₂]
  have hcoc (x y z w : ZMod p) : coboundary₃ (evaluate 3 C) x y z w = 0 := by
    have h := hf (gen ![x + y + z + w, y + z + w, z + w, w])
    change ((f.restrictScalars ℤ).comp (reduceChain 3))
      (rackBoundary p 3 (gen ![x + y + z + w, y + z + w, z + w, w])) = 0 at h
    rw [hlin, cochain_boundary₄] at h
    have h₁ : x + y + z + w - (y + z + w) = x := by ring
    have h₂ : y + z + w - (z + w) = y := by ring
    simpa only [h₁, h₂, add_sub_cancel_right] using h
  obtain ⟨a, b, B, hB⟩ := cocycle_decomposition hp C hcoc
  have hf' : cochain (fun x => evaluate 3 C (differences₃ x)) =
      (augmentation 3).smulRight a + b • torsionEvaluation +
        (cochain fun x => evaluate 2 B (differences₂ x)).comp (rackBoundary p 2) := by
    apply gen_ext
    intro t
    rw [← tuple_eq_triple t]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, cochain_gen, augmentation_gen, one_smul, smul_eq_mul,
      cochain_boundary₃, torsionEvaluation]
    exact hB (t 0 - t 1) (t 1 - t 2) (t 2)
  change ((f.restrictScalars ℤ).comp (reduceChain 3)) c.val = 0
  rw [hlin, hf']
  simp [ha, ht, LinearMap.mem_ker.mp c.property]

/-- Augmentation and the cocycle detect integral homology classes. A class killed by
both vanishes modulo `p` by duality, then lies in the image of multiplication by `p`
on reduced integral homology. -/
private lemma homology_detect [Fact p.Prime] (hp : p ≠ 2) (h : rackH3 p)
    (ha : homologyAug p h = 0) (ht : homologyTorsion hp h = 0) : h = 0 := by
  obtain ⟨c, rfl⟩ := (boundaries p).mkQ_surjective h
  change augmentation 3 c.val = 0 at ha
  change torsionEvaluation c.val = 0 at ht
  let I := LinearMap.range (modBoundary p)
  have hc : reduceChain 3 c.val ∈ I := by
    by_contra h
    have hn : I.mkQ (reduceChain 3 c.val) ≠ 0 := by
      simpa only [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hn
    apply hφ
    exact vanishing_of_cocycles hp c ha ht (φ.comp I.mkQ) (fun x => by
      have hk : I.mkQ (modBoundary p (reduceChain 4 x)) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact ⟨reduceChain 4 x, rfl⟩
      rw [LinearMap.comp_apply, ← modBoundary_reduce, hk, map_zero])
  obtain ⟨v, hv⟩ := hc
  obtain ⟨d, rfl⟩ := reduceChain_surjective 4 v
  have hz : reduceChain 3 (c.val - rackBoundary p 3 d) = 0 := by
    rw [map_sub, ← modBoundary_reduce, hv, sub_self]
  have hprime : p.Prime := Fact.out
  obtain ⟨e, he⟩ := reduceChain_divisible hprime.ne_zero _ hz
  have hnp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hprime.ne_zero
  have hker : rackBoundary p 2 e = 0 := by
    apply (smul_eq_zero_iff_right hnp).mp
    rw [← map_smul, ← he, map_sub, LinearMap.mem_ker.mp c.property, boundary_sq, sub_zero]
  have haug : augmentation 3 e = 0 := by
    apply (smul_eq_zero_iff_right hnp).mp
    rw [← map_smul, ← he, map_sub, ha, augmentation_boundary, sub_zero]
  let e' : cycles p := ⟨e, LinearMap.mem_ker.mpr hker⟩
  have htors := reduced_torsion hp ((boundaries p).mkQ e') haug
  let d' : cycles p := ⟨rackBoundary p 3 d, LinearMap.mem_ker.mpr (boundary_sq d)⟩
  have hd : (boundaries p).mkQ d' = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨d, rfl⟩
  have hce : c = d' + (p : ℤ) • e' := by
    apply Subtype.ext
    change c.val = rackBoundary p 3 d + (p : ℤ) • e
    rw [← he]
    abel
  rw [hce, map_add, map_smul, hd, htors, add_zero]

section Cycle

variable [Fact p.Prime]

private lemma torsion_eval_last (i j : Fin p) (z : ZMod p) :
    evalOne z (fun k => torsionCoeffs ![i, j, k]) =
      if i.val + j.val = p ∧ i.val % 2 = 1 then z else 0 := by
  let u : Fin p := ⟨1, (Fact.out : p.Prime).one_lt⟩
  have hu (k : Fin p) : k.val = 1 ↔ k = u :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases h : i.val + j.val = p ∧ i.val % 2 = 1
  · have ht (k : Fin p) : torsionCoeffs ![i, j, k] = if k = u then 1 else 0 := by
      change (if i.val + j.val = p ∧ k.val = 1 ∧ i.val % 2 = 1 then 1 else 0) = _
      simp [h.1, h.2, hu]
    simp_rw [ht]
    rw [evalOne_single]
    change dividedPower 1 z * 1 = _
    simp [h, dividedPower]
  · have ht (k : Fin p) : torsionCoeffs ![i, j, k] = 0 := by
      change (if i.val + j.val = p ∧ k.val = 1 ∧ i.val % 2 = 1 then 1 else 0) = 0
      have hk : ¬(i.val + j.val = p ∧ k.val = 1 ∧ i.val % 2 = 1) :=
        fun hh => h ⟨hh.1, hh.2.2⟩
      simp [hk]
    simp [ht, h, evalOne_zero]

private lemma torsionEvaluation_constant :
    torsionEvaluation (constantCycle (0 : ZMod p)).val = 0 := by
  change cochain (fun x => evaluate 3 torsionCoeffs (differences₃ x))
      (gen ![0, 0, 0]) = 0
  rw [cochain_gen]
  change evaluate 3 torsionCoeffs ![(0 : ZMod p) - 0, 0 - 0, 0] = 0
  simp only [sub_zero, eval₃]
  simp_rw [torsion_eval_last, ite_self, evalOne_zero]

/-- The chain formed by consecutive pairs with first entry zero. -/
private noncomputable def consecutiveCycle (p : ℕ) [Fact p.Prime] : cycles p :=
  ⟨∑ t : ZMod p, gen ![0, t, t + 1], by
    rw [LinearMap.mem_ker]
    simp only [map_sum, boundary₃, reflect, sub_zero, Finset.sum_sub_distrib]
    have h (t : ZMod p) : 2 * (t + 1) - t = (t + 1) + 1 := by ring
    simp_rw [h]
    have h₁ : (∑ t : ZMod p, gen ![0, t + 1]) = ∑ t : ZMod p, gen ![0, t] :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => gen ![0, t])
    have h₂ : (∑ t : ZMod p, gen ![2 * (t + 1), t + 1 + 1]) =
        ∑ t : ZMod p, gen ![2 * t, t + 1] :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => gen ![2 * t, t + 1])
    rw [h₁, h₂, sub_self]⟩

private lemma sum_pow_top :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  classical
  have h (x : ZMod p) (hx : x ∈ (Finset.univ : Finset (ZMod p)).erase 0) :
      x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega),
    add_zero, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    Nat.cast_sub hp.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The contribution of one pair of exponents on the consecutive-pair cycle. -/
private noncomputable def cycleTerm (t : ZMod p) (i j : Fin p) : ZMod p :=
  if i.val + j.val = p ∧ i.val % 2 = 1 then
    (i.val.factorial : ZMod p)⁻¹ * (j.val.factorial : ZMod p)⁻¹ *
      -(t ^ i.val + t ^ (i.val + 1))
  else 0

private lemma evaluate_torsion_cycle (hp : p ≠ 2) (t : ZMod p) :
    evaluate 3 torsionCoeffs ![-t, -1, t + 1] =
      ∑ i : Fin p, (∑ j : Fin p, cycleTerm t i j) := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [eval₃]
  simp_rw [torsion_eval_last]
  simp only [evalOne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + j.val = p ∧ i.val % 2 = 1
  · have hsign : (-t) ^ i.val * (-1 : ZMod p) ^ j.val = -(t ^ i.val) := by
      calc
        _ = (-1 : ZMod p) ^ (i.val + j.val) * t ^ i.val := by
          rw [pow_add, neg_eq_neg_one_mul t, mul_pow]
          ring
        _ = _ := by rw [h.1, hodd.neg_one_pow, neg_one_mul]
    simp only [cycleTerm, h.1, h.2, true_and, ite_true, dividedPower]
    calc
      _ = ((-t) ^ i.val * (-1 : ZMod p) ^ j.val) *
          ((i.val.factorial : ZMod p)⁻¹ * (j.val.factorial : ZMod p)⁻¹) * (t + 1) := by ring
      _ = _ := by rw [hsign, pow_succ]; ring
  · simp [cycleTerm, h]

private lemma sum_cycleTerm (hp : p ≠ 2) (i j : Fin p) :
    (∑ t : ZMod p, cycleTerm t i j) =
      if i.val = p - 2 ∧ j.val = 2 then
        (i.val.factorial : ZMod p)⁻¹ * (j.val.factorial : ZMod p)⁻¹
      else 0 := by
  have hprime : p.Prime := Fact.out
  have hge : 3 ≤ p := by have := hprime.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  have hi := i.isLt
  by_cases h : i.val + j.val = p ∧ i.val % 2 = 1
  · rw [show (∑ t : ZMod p, cycleTerm t i j) =
        (i.val.factorial : ZMod p)⁻¹ * (j.val.factorial : ZMod p)⁻¹ *
          -(∑ t : ZMod p, (t ^ i.val + t ^ (i.val + 1))) by
      simp only [cycleTerm, h.1, h.2, true_and, ite_true, ← Finset.sum_neg_distrib,
        Finset.mul_sum]]
    have hsmall : i.val < Fintype.card (ZMod p) - 1 := by
      rw [ZMod.card]
      omega
    rw [Finset.sum_add_distrib, FiniteField.sum_pow_lt_card_sub_one _ _ hsmall, zero_add]
    by_cases hi' : i.val = p - 2
    · have he : i.val + 1 = p - 1 := by omega
      have hj : j.val = 2 := by omega
      rw [he, sum_pow_top]
      simp [hi', hj]
    · have hlt : i.val + 1 < Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
      simp [hi', FiniteField.sum_pow_lt_card_sub_one _ _ hlt]
  · have hn : ¬(i.val = p - 2 ∧ j.val = 2) := by omega
    simp [cycleTerm, h, hn]

private lemma torsionEvaluation_consecutive (hp : p ≠ 2) :
    torsionEvaluation (consecutiveCycle p).val ≠ 0 := by
  have hprime : p.Prime := Fact.out
  have hge : 3 ≤ p := by have := hprime.two_le; omega
  let a : Fin p := ⟨p - 2, by omega⟩
  let b : Fin p := ⟨2, by omega⟩
  change torsionEvaluation (∑ t : ZMod p, gen ![0, t, t + 1]) ≠ 0
  rw [map_sum]
  have ht (t : ZMod p) : torsionEvaluation (gen ![0, t, t + 1]) =
      ∑ i : Fin p, (∑ j : Fin p, cycleTerm t i j) := by
    rw [torsionEvaluation, cochain_gen]
    change evaluate 3 torsionCoeffs ![0 - t, t - (t + 1), t + 1] = _
    rw [zero_sub, show t - (t + 1) = -1 by ring, evaluate_torsion_cycle hp]
  simp_rw [ht]
  have hswap : (∑ t : ZMod p, (∑ i : Fin p, (∑ j : Fin p, cycleTerm t i j))) =
      ∑ i : Fin p, (∑ j : Fin p, (∑ t : ZMod p, cycleTerm t i j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hterm (i j : Fin p) : (∑ t : ZMod p, cycleTerm t i j) =
      if i = a then if j = b then
        (i.val.factorial : ZMod p)⁻¹ * (j.val.factorial : ZMod p)⁻¹ else 0 else 0 := by
    have ha : i.val = p - 2 ↔ i = a := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hb : j.val = 2 ↔ j = b := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [sum_cycleTerm hp]
    simp only [ha, hb]
    by_cases h : i = a <;> simp [h]
  simp_rw [hterm]
  have hj (i : Fin p) :
      (∑ j : Fin p, (if i = a then if j = b then
        (i.val.factorial : ZMod p)⁻¹ * (j.val.factorial : ZMod p)⁻¹ else 0 else 0)) =
        if i = a then (i.val.factorial : ZMod p)⁻¹ * (b.val.factorial : ZMod p)⁻¹ else 0 := by
    by_cases h : i = a <;> simp [h]
  simp_rw [hj]
  simpa using mul_ne_zero (inv_ne_zero (factorial_ne_zero a.isLt))
    (inv_ne_zero (factorial_ne_zero b.isLt))

end Cycle

/--
Resolved true: Niebrzydowski and Przytycki proved that the third rack homology of the dihedral
quandle `R_p` is `ℤ ⊕ ℤ/p` for every odd prime `p`. Source: T. Ohtsuki (ed.), Problems on invariants
of knots and 3-manifolds, Geom. Topol. Monogr. 4 (2002), Conjecture 5.12 (R. Fenn, C. Rourke, B.
Sanderson); resolution: M. Niebrzydowski and J. H. Przytycki, Homology of dihedral quandles, J. Pure
Appl. Algebra 213 (2009), 742-755, arXiv:math/0611803, Section 3, "The proof of the
Fenn-Rourke-Sanderson conjecture": H₃ᴿ(R_p) = ℤ ⊕ ℤ_p for p an odd prime (Conjecture 1.4 there,
quoting Ohtsuki 5.12), via H₃ᴿ = H₃^Q ⊕ ℤ and H₃^Q(R_p) = ℤ_p (Mochizuki's cocycle and universal
coefficients), https://arxiv.org/abs/math/0611803.
-/
public theorem fennRourkeSandersonConjecture_holds : fennRourkeSandersonConjecture
 := by
  intro p hprime hp
  let primeFact : Fact p.Prime := ⟨hprime⟩
  let f : rackH3 p →ₗ[ℤ] ℤ × ZMod p := (homologyAug p).prod (homologyTorsion hp)
  have hi : Function.Injective f := by
    intro x y hxy
    have h : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (homology_detect hp (x - y)
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    let u := (boundaries p).mkQ (constantCycle (0 : ZMod p))
    let v := (boundaries p).mkQ (consecutiveCycle p)
    have hu : homologyAug p u = 1 := augmentation_gen ![(0 : ZMod p), 0, 0]
    have hu' : homologyTorsion hp u = 0 := torsionEvaluation_constant
    have hv : homologyTorsion hp v ≠ 0 := torsionEvaluation_consecutive hp
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (b / homologyTorsion hp v)
    refine ⟨(a - k * homologyAug p v) • u + k • v, Prod.ext ?_ ?_⟩
    · change homologyAug p ((a - k * homologyAug p v) • u + k • v) = a
      simp [map_add, map_smul, hu]
    · change homologyTorsion hp ((a - k * homologyAug p v) • u + k • v) = b
      rw [map_add, map_smul, map_smul, hu', smul_zero, zero_add, zsmul_eq_mul, hk,
        div_mul_cancel₀ _ hv]
  exact ⟨AddEquiv.ofBijective f.toAddMonoidHom ⟨hi, hs⟩⟩

end MathlibExt.Topology.DihedralQuandleRackHomologyAMR103Problem0108Wanted
