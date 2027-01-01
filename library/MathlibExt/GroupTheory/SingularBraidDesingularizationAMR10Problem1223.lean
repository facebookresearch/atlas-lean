/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.PresentedMonoid.Basic
public import MathlibExt.GroupTheory.ArtinGroup
public import MathlibExt.GroupTheory.BraidGroupShared
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Group

/-!
# Birman's conjecture on singular braid monoids

For every `n`, the desingularization map from the singular braid monoid `SBₙ` to the integral group
ring `ℤ[Bₙ]` of the braid group is injective. It is the monoid homomorphism that fixes the braid
generators and their inverses and sends each singular generator `τᵢ` to `σᵢ - σᵢ⁻¹`.

The main result is `desingularizationInjective_holds`. `SBGen`, `singularBraidRels` and
`SingularBraidMonoid` are the generators, the relations and the monoid.
-/

namespace MathlibExt.GroupTheory.SingularBraidDesingularizationAMR10Problem1223Wanted

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

@[expose] public section

/-!
Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q 12.23 (Birman's
conjecture), https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf. UnsolvedMath record
UM-01101223 (`AMR-010-1223`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`Bₙ` is the Artin group (MathlibExt `CoxeterMatrix.ArtinGroup`) of the Coxeter matrix of type
`A_{n-1}`: the group on `σ₁, …, σ_{n-1}` (indexed by `Fin (n - 1)`) with Artin's relations, as in
Paris's paper. `SBₙ` is the presented monoid with Birman's relations, transcribed from Paris's
paper. Instead of constructing `Φ`, the target asserts that a monoid homomorphism `Φ` with the
prescribed values (`Φ(σᵢ⁻¹) = σᵢ⁻¹` included) exists and is injective. A monoid homomorphism out of
`SBₙ` is determined by its values on the generators, so this `Φ` is the desingularization map.
-/

/-- Generators of the singular braid monoid: `σᵢ`, `σᵢ⁻¹` and the singular generators `τᵢ`. -/
inductive SBGen (m : ℕ) : Type
  | sig (i : Fin m)
  | sigInv (i : Fin m)
  | tau (i : Fin m)

/-- Birman's monoid relations for `SB_n` (with `m = n - 1`): `σᵢ σᵢ⁻¹ = σᵢ⁻¹ σᵢ = 1`,
`σᵢ τᵢ = τᵢ σᵢ`; `σᵢ σⱼ = σⱼ σᵢ`, `σᵢ τⱼ = τⱼ σᵢ`, `τᵢ τⱼ = τⱼ τᵢ` for `|i - j| > 1`;
`σᵢ σⱼ σᵢ = σⱼ σᵢ σⱼ`, `σᵢ σⱼ τᵢ = τⱼ σᵢ σⱼ` for `|i - j| = 1`. -/
def singularBraidRels (m : ℕ) (u v : FreeMonoid (SBGen m)) : Prop :=
  (∃ i : Fin m,
      (u = FreeMonoid.of (.sig i) * FreeMonoid.of (.sigInv i) ∧ v = 1) ∨
      (u = FreeMonoid.of (.sigInv i) * FreeMonoid.of (.sig i) ∧ v = 1) ∨
      (u = FreeMonoid.of (.sig i) * FreeMonoid.of (.tau i) ∧
        v = FreeMonoid.of (.tau i) * FreeMonoid.of (.sig i))) ∨
  (∃ i j : Fin m, ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) ∧
      ((u = FreeMonoid.of (.sig i) * FreeMonoid.of (.sig j) ∧
          v = FreeMonoid.of (.sig j) * FreeMonoid.of (.sig i)) ∨
        (u = FreeMonoid.of (.sig i) * FreeMonoid.of (.tau j) ∧
          v = FreeMonoid.of (.tau j) * FreeMonoid.of (.sig i)) ∨
        (u = FreeMonoid.of (.tau i) * FreeMonoid.of (.tau j) ∧
          v = FreeMonoid.of (.tau j) * FreeMonoid.of (.tau i)))) ∨
  (∃ i j : Fin m, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧
      ((u = FreeMonoid.of (.sig i) * FreeMonoid.of (.sig j) * FreeMonoid.of (.sig i) ∧
          v = FreeMonoid.of (.sig j) * FreeMonoid.of (.sig i) * FreeMonoid.of (.sig j)) ∨
        (u = FreeMonoid.of (.sig i) * FreeMonoid.of (.sig j) * FreeMonoid.of (.tau i) ∧
          v = FreeMonoid.of (.tau j) * FreeMonoid.of (.sig i) * FreeMonoid.of (.sig j))))

/-- The singular braid monoid `SB_n`. -/
abbrev SingularBraidMonoid (n : ℕ) : Type :=
  PresentedMonoid (singularBraidRels (n - 1))

/-- Birman's conjecture (Bestvina Q 12.23): the desingularization map `Φ : SB_n → ℤ[B_n]`, the
monoid homomorphism with `Φ(σᵢ^{±1}) = σᵢ^{±1}` and `Φ(τᵢ) = σᵢ - σᵢ⁻¹`, exists and is injective.
A monoid homomorphism is determined by its values on generators, so these values pin down `Φ`. -/
def desingularizationInjective : Prop :=
  ∀ n : ℕ,
    let σ : Fin (n - 1) → MonoidAlgebra ℤ (BraidGroup n) := fun i =>
      MonoidAlgebra.of ℤ (BraidGroup n) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A (n - 1)) i)
    let σInv : Fin (n - 1) → MonoidAlgebra ℤ (BraidGroup n) := fun i =>
      MonoidAlgebra.of ℤ (BraidGroup n) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A (n - 1)) i)⁻¹
    ∃ Φ : SingularBraidMonoid n →* MonoidAlgebra ℤ (BraidGroup n),
      (∀ i, Φ (PresentedMonoid.of _ (.sig i)) = σ i) ∧
      (∀ i, Φ (PresentedMonoid.of _ (.sigInv i)) = σInv i) ∧
      (∀ i, Φ (PresentedMonoid.of _ (.tau i)) = σ i - σInv i) ∧
      Function.Injective Φ

end

noncomputable section

/-! ## Differences `u - 1` in an integral group ring -/

section GroupRing

variable {G : Type*} [Group G]

/-- The difference `u - 1` in the integral group ring. -/
private def aug (u : G) : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G u - 1

private theorem coeff_aug_mul (u : G) (a : MonoidAlgebra ℤ G) (g : G) :
    (aug u * a).coeff g = a.coeff (u⁻¹ * g) - a.coeff g := by
  rw [aug, sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.of_apply]
  simp

private theorem eq_zero_of_invariant {O : Type*} {A : O →₀ ℤ} {U : O → O}
    (hA : ∀ o, A (U o) = A o) (inj : ∀ o, Function.Injective fun n : ℕ => U^[n] o) : A = 0 := by
  have many (n : ℕ) (o : O) : A (U^[n] o) = A o := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hA, ih]
  ext o
  by_contra ho
  refine Set.infinite_of_injective_forall_mem (inj o) (s := ((A.support : Finset O) : Set O))
    (fun n => ?_) (Finset.finite_toSet _)
  rw [Finset.mem_coe, Finsupp.mem_support_iff, many]
  exact ho

private theorem iterate_mul_left (u : G) (n : ℕ) (g : G) : (u * ·)^[n] g = u ^ n * g := by
  rw [mul_left_iterate]

private theorem aug_mul_eq_zero {u : G} (hu : ∀ n : ℤ, u ^ n = 1 → n = 0)
    {a : MonoidAlgebra ℤ G} (h : aug u * a = 0) : a = 0 := by
  have : a.coeff = 0 := by
    refine eq_zero_of_invariant (U := (u * ·)) (fun g => ?_) (fun g n k hnk => ?_)
    · have := congrArg (fun b : MonoidAlgebra ℤ G => b.coeff (u * g)) h
      simp only [coeff_aug_mul, inv_mul_cancel_left] at this
      exact (sub_eq_zero.mp this).symm
    · simp only [iterate_mul_left] at hnk
      have := hu ((n : ℤ) - k) (by
        rw [zpow_sub, zpow_natCast, zpow_natCast, mul_right_cancel hnk, mul_inv_cancel])
      omega
  exact MonoidAlgebra.ext (by simpa using this)

private theorem aug_dvd_of_commute {u v : G} (huv : Commute u v)
    (h : ∀ k l : ℤ, u ^ k = v ^ l → k = 0) {a b : MonoidAlgebra ℤ G}
    (hab : aug u * a = aug v * b) : ∃ c, a = aug v * c := by
  classical
  let O := Quotient (QuotientGroup.rightRel (Subgroup.zpowers v))
  let p : G → O := Quotient.mk _
  have hp {g g' : G} : p g = p g' ↔ ∃ l : ℤ, v ^ l = g' * g⁻¹ := by
    rw [show p g = p g' ↔ _ from Quotient.eq, QuotientGroup.rightRel_apply,
      Subgroup.mem_zpowers_iff]
  let U : O → O := Quotient.map (u * ·) (by
    intro g g' hg
    change (QuotientGroup.rightRel (Subgroup.zpowers v)) _ _ at hg
    change (QuotientGroup.rightRel (Subgroup.zpowers v)) _ _
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_zpowers_iff] at hg ⊢
    obtain ⟨l, hl⟩ := hg
    refine ⟨l, ?_⟩
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g', ← hl, ← mul_assoc,
      (huv.zpow_right l).eq, mul_inv_cancel_right])
  have hU (g : G) : U (p g) = p (u * g) := rfl
  -- sums of coefficients over the orbits of `v`
  let A : O →₀ ℤ := Finsupp.mapDomain p a.coeff
  have move (w : G) (e : MonoidAlgebra ℤ G) : (aug w * e).coeff =
      Finsupp.mapDomain (w * ·) e.coeff - e.coeff := by
    ext g
    rw [coeff_aug_mul, Finsupp.sub_apply]
    congr 1
    conv_rhs => rw [← mul_inv_cancel_left w g]
    exact (Finsupp.mapDomain_apply_of_injective (mul_right_injective w) _ _).symm
  have hA : Finsupp.mapDomain U A = A := by
    have h1 := congrArg (fun e : MonoidAlgebra ℤ G => Finsupp.mapDomain.addMonoidHom p e.coeff) hab
    simp only [move, map_sub] at h1
    simp only [Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp] at h1
    have h2 : (p ∘ fun g => v * g) = p := funext fun g => hp.mpr ⟨-1, by
      rw [mul_inv_rev, mul_inv_cancel_left, zpow_neg_one]⟩
    have h3 : (p ∘ fun g => u * g) = U ∘ p := rfl
    rw [h2, sub_self, h3, Finsupp.mapDomain_comp] at h1
    exact sub_eq_zero.mp h1
  have hUi : Function.Injective U := by
    rintro ⟨g⟩ ⟨g'⟩ hg
    obtain ⟨l, hl⟩ := hp.mp (hg : p (u * g) = p (u * g'))
    refine hp.mpr ⟨l, ?_⟩
    have : v ^ l = u⁻¹ * v ^ l * u := by
      rw [mul_assoc, ← (huv.zpow_right l).eq, inv_mul_cancel_left]
    rw [this, hl]
    group
  have hA0 : A = 0 := by
    refine eq_zero_of_invariant (U := U) (fun o => ?_) ?_
    · conv_lhs => rw [← hA]
      exact Finsupp.mapDomain_apply_of_injective hUi A o
    · rintro ⟨g⟩ n k hnk
      have it (n : ℕ) : U^[n] (p g) = p (u ^ n * g) := by
        induction n with
        | zero => rw [pow_zero, one_mul]; rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, hU, pow_succ', mul_assoc]
      obtain ⟨l, hl⟩ := hp.mp ((it n).symm.trans (hnk.trans (it k)))
      have := h ((k : ℤ) - n) l (by
        rw [hl, zpow_sub, zpow_natCast, zpow_natCast]
        group)
      omega
  -- lift through the quotient by the multiples of `aug v`
  let q := QuotientAddGroup.mk' (AddMonoidHom.mulLeft (aug v)).range
  let f : G → MonoidAlgebra ℤ G ⧸ (AddMonoidHom.mulLeft (aug v)).range :=
    fun g => q (MonoidAlgebra.single g 1)
  have hf : ∀ w ∈ Subgroup.zpowers v, ∀ g, f (w * g) = f g := by
    let K : Subgroup G :=
      { carrier := {w | ∀ g, f (w * g) = f g}
        one_mem' := fun g => by rw [one_mul]
        mul_mem' := fun {w w'} hw hw' g => by rw [mul_assoc, hw, hw']
        inv_mem' := fun {w} hw g => by rw [← hw, mul_inv_cancel_left] }
    have : Subgroup.zpowers v ≤ K := (Subgroup.zpowers_le).mpr fun g => by
      refine (sub_eq_zero.mp ?_)
      rw [← map_sub]
      refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨MonoidAlgebra.single g 1, ?_⟩
      change aug v * _ = _
      rw [aug, sub_mul, one_mul, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
    exact this
  let f' : O → MonoidAlgebra ℤ G ⧸ (AddMonoidHom.mulLeft (aug v)).range :=
    Quotient.lift f (by
      intro g g' hg
      change (QuotientGroup.rightRel (Subgroup.zpowers v)) _ _ at hg
      rw [QuotientGroup.rightRel_apply] at hg
      rw [← hf _ hg g, inv_mul_cancel_right])
  let L : (O →₀ ℤ) →+ MonoidAlgebra ℤ G ⧸ (AddMonoidHom.mulLeft (aug v)).range :=
    Finsupp.liftAddHom fun o => zmultiplesHom _ (f' o)
  have hL : q = (L.comp (Finsupp.mapDomain.addMonoidHom p)).comp
      (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom := by
    refine MonoidAlgebra.addMonoidHom_ext fun g n => ?_
    simp only [AddMonoidHom.comp_apply]
    change q _ = L (Finsupp.mapDomain p (Finsupp.single g n))
    rw [Finsupp.mapDomain_single]
    simp only [L, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
    change _ = n • q _
    rw [← map_zsmul]
    simp
  have : q a = 0 := by
    rw [hL]
    change L A = 0
    rw [hA0, map_zero]
  obtain ⟨e, he⟩ := (QuotientAddGroup.eq_zero_iff _).mp this
  exact ⟨e, he.symm⟩

private theorem aug_free_basis {a b : MonoidAlgebra ℤ (FreeGroup Bool)}
    (hab : aug (FreeGroup.of true) * a = aug (FreeGroup.of false) * b) : a = 0 := by
  let o : FreeGroup Bool →* MonoidAlgebra ℤ (FreeGroup Bool) := MonoidAlgebra.of ℤ _
  let T : Bool → (Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℤ (FreeGroup Bool)))ˣ := fun t =>
    { val := !![1, if t then 1 else 0; 0, o (FreeGroup.of t)]
      inv := !![1, if t then -o (FreeGroup.of t)⁻¹ else 0; 0, o (FreeGroup.of t)⁻¹]
      val_inv := by
        have : o (FreeGroup.of t) * o (FreeGroup.of t)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        cases t <;> simp [Matrix.one_fin_two, this]
      inv_val := by
        have : o (FreeGroup.of t)⁻¹ * o (FreeGroup.of t) = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        cases t <;> simp [Matrix.one_fin_two, this] }
  let θ : MonoidAlgebra ℤ (FreeGroup Bool) →ₐ[ℤ]
      Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℤ (FreeGroup Bool)) :=
    MonoidAlgebra.lift ℤ _ _ ((Units.coeHom _).comp (FreeGroup.lift T))
  have hθ (g : FreeGroup Bool) : θ (o g) = (FreeGroup.lift T g).val := MonoidAlgebra.lift_of _ _
  have low (g : FreeGroup Bool) : θ (o g) 1 0 = 0 ∧ θ (o g) 1 1 = o g := by
    induction g using FreeGroup.induction_on with
    | one => rw [map_one, map_one]; simp
    | of t => rw [hθ, FreeGroup.lift_apply_of]; simp [T]
    | inv_of t _ => rw [hθ, map_inv, FreeGroup.lift_apply_of]; simp [T]
    | mul g g' h h' =>
      simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, h'.1, h'.2]
      simp
  have diag (c : MonoidAlgebra ℤ (FreeGroup Bool)) : θ c 1 1 = c := by
    induction c using MonoidAlgebra.induction_on with
    | of g => exact (low g).2
    | add c d hc hd => rw [map_add, Matrix.add_apply, hc, hd]
    | smul r c hc => rw [map_zsmul, Matrix.smul_apply, hc]
  have top (t : Bool) (c : MonoidAlgebra ℤ (FreeGroup Bool)) :
      θ (aug (FreeGroup.of t) * c) 0 1 = if t then c else 0 := by
    have : θ (aug (FreeGroup.of t)) = (T t).val - 1 := by
      rw [aug, map_sub, map_one]
      change θ (o _) - 1 = _
      rw [hθ, FreeGroup.lift_apply_of]
    rw [map_mul, this, Matrix.mul_apply, Fin.sum_univ_two, diag]
    cases t <;> simp [T]
  have := congrArg (fun c => θ c 0 1) hab
  simpa only [top, ite_true, Bool.false_eq_true, ite_false] using this

private theorem aug_free {u v : G}
    (h : Function.Injective (FreeGroup.lift (fun t : Bool => if t then u else v)))
    {a b : MonoidAlgebra ℤ G} (hab : aug u * a = aug v * b) : a = 0 := by
  let F : FreeGroup Bool →* G := FreeGroup.lift (fun t : Bool => if t then u else v)
  have hF (g : G) : Function.Injective fun w => F w * g := fun w w' hw => h (mul_right_cancel hw)
  let cut (g : G) (c : MonoidAlgebra ℤ G) : MonoidAlgebra ℤ (FreeGroup Bool) :=
    .ofCoeff (c.coeff.comapDomain (fun w => F w * g) (hF g).injOn)
  have hcut (g : G) (c : MonoidAlgebra ℤ G) (w : FreeGroup Bool) :
      (cut g c).coeff w = c.coeff (F w * g) := rfl
  have hmul (g : G) (t : Bool) (c : MonoidAlgebra ℤ G) :
      cut g (aug (F (FreeGroup.of t)) * c) = aug (FreeGroup.of t) * cut g c := by
    refine MonoidAlgebra.ext (Finsupp.ext fun w => ?_)
    rw [hcut, coeff_aug_mul, coeff_aug_mul, hcut, hcut, map_mul F, map_inv F, mul_assoc]
  have hu : F (FreeGroup.of true) = u := FreeGroup.lift_apply_of
  have hv : F (FreeGroup.of false) = v := FreeGroup.lift_apply_of
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have := aug_free_basis (a := cut g a) (b := cut g b)
    (by rw [← hmul, ← hmul, hu, hv, hab])
  have := congrArg (fun c => c.coeff 1) this
  simp only [hcut, map_one F, one_mul] at this
  exact this

private theorem aug_commute {u v : G} (h : Commute u v) : Commute (aug u) (aug v) :=
  ((h.map (MonoidAlgebra.of ℤ G)).sub_left (.one_left _)).sub_right (.one_right _)

private theorem of_ne_aug_mul (g u : G) (c : MonoidAlgebra ℤ G) :
    MonoidAlgebra.of ℤ G g ≠ aug u * c := by
  intro hc
  let e : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ G 1
  have he (g : G) : e (MonoidAlgebra.of ℤ G g) = 1 := MonoidAlgebra.lift_of _ _
  have := congrArg e hc
  rw [map_mul, aug, map_sub, map_one, he, he, sub_self, zero_mul] at this
  exact one_ne_zero this

private theorem prod_aug_mul_eq_zero (L : List G) (hL : ∀ u ∈ L, ∀ n : ℤ, u ^ n = 1 → n = 0)
    {c : MonoidAlgebra ℤ G} (h : (L.map aug).prod * c = 0) : c = 0 := by
  induction L with
  | nil => simpa using h
  | cons u L ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc] at h
    exact ih (fun v hv => hL v (List.mem_cons_of_mem _ hv))
      (aug_mul_eq_zero (hL u List.mem_cons_self) h)

/-- Either `a = b`, or `a` and `b` commute and no nontrivial power of the image of `a` is a power of
the image of `b`, or the images of `a` and `b` freely generate a free group. -/
private def Trichotomy {N : Type*} [Monoid N] (r : N →* G) (a b : N) : Prop :=
  a = b ∨ (Commute a b ∧ ∀ k l : ℤ, r a ^ k = r b ^ l → k = 0) ∨
    Function.Injective (FreeGroup.lift (fun t : Bool => if t then r a else r b))

private theorem aug_factor {N : Type*} [Monoid N] (r : N →* G) (D : Set N)
    (h0 : ∀ a ∈ D, ∀ n : ℤ, r a ^ n = 1 → n = 0) (h : ∀ a ∈ D, ∀ b ∈ D, Trichotomy r a b)
    {a : N} (ha : a ∈ D) (g : G) (Y : List N) (hY : ∀ b ∈ Y, b ∈ D) (c : MonoidAlgebra ℤ G)
    (hc : ((Y.map r).map aug).prod * MonoidAlgebra.of ℤ G g = aug (r a) * c) :
    ∃ Y' : List N, (∀ b ∈ Y', b ∈ D) ∧ Y.prod = a * Y'.prod ∧
      ((Y.map r).map aug).prod = aug (r a) * ((Y'.map r).map aug).prod := by
  induction Y generalizing c with
  | nil => exact (of_ne_aug_mul g (r a) c (by simpa using hc)).elim
  | cons b Y ih =>
    have hb := hY b List.mem_cons_self
    have hY' : ∀ d ∈ Y, d ∈ D := fun d hd => hY d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.prod_cons, mul_assoc] at hc ⊢
    rcases h a ha b hb with rfl | ⟨hab, hind⟩ | hfree
    · exact ⟨Y, hY', rfl, rfl⟩
    · obtain ⟨d, hd⟩ := aug_dvd_of_commute (hab.map r).symm (fun k l hkl => h0 b hb k (by
        rw [hkl, hind l k hkl.symm, zpow_zero])) hc
      obtain ⟨Y', h1, h2, h3⟩ := ih hY' d hd
      refine ⟨b :: Y', List.forall_mem_cons.mpr ⟨hb, h1⟩, ?_, ?_⟩
      · rw [List.prod_cons, h2, ← mul_assoc, ← mul_assoc, hab.eq]
      · simp only [List.map_cons, List.prod_cons]
        rw [h3, ← mul_assoc, ← mul_assoc, (aug_commute (hab.map r)).eq]
    · rw [aug_free hfree hc.symm, mul_zero] at hc
      have := prod_aug_mul_eq_zero (Y.map r) (by
        intro u hu
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
        exact h0 d (hY' d hd)) (aug_mul_eq_zero (h0 b hb) hc)
      exact (((Group.isUnit g).map (MonoidAlgebra.of ℤ G)).ne_zero this).elim

private theorem prod_eq_of_trichotomy {N : Type*} [Monoid N] (i : G →* N) (r : N →* G) (D : Set N)
    (h0 : ∀ a ∈ D, ∀ n : ℤ, r a ^ n = 1 → n = 0) (h : ∀ a ∈ D, ∀ b ∈ D, Trichotomy r a b)
    (X Y : List N) (hX : ∀ a ∈ X, a ∈ D) (hY : ∀ a ∈ Y, a ∈ D) (g g' : G)
    (e : ((X.map r).map aug).prod * MonoidAlgebra.of ℤ G g =
      ((Y.map r).map aug).prod * MonoidAlgebra.of ℤ G g') :
    X.prod * i g = Y.prod * i g' := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil =>
      have : g = g' := MonoidAlgebra.of_injective (R := ℤ) (by simpa using e)
      rw [this]
    | cons b Y =>
      simp only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons,
        mul_assoc] at e
      exact (of_ne_aug_mul _ _ _ e).elim
  | cons a X ih =>
    have ha := hX a List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, mul_assoc] at e ⊢
    obtain ⟨Y', h1, h2, h3⟩ := aug_factor r D h0 h ha g' Y hY _ e.symm
    rw [h2, mul_assoc]
    congr 1
    refine ih Y' (fun d hd => hX d (List.mem_cons_of_mem _ hd)) h1 ?_
    rw [h3, mul_assoc, ← sub_eq_zero, ← mul_sub] at e
    exact sub_eq_zero.mp (aug_mul_eq_zero (h0 a ha) e)

end GroupRing

/-! ## Free pairs of permutations -/

section FreePairs

private theorem free_transport {G : Type*} [Group G] {Ω Ω' : Type*} (P : G →* Equiv.Perm Ω)
    (e : Ω' → Ω) (he : Function.Injective e) {u v : G} {u' v' : Equiv.Perm Ω'}
    (hu : ∀ x, P u (e x) = e (u' x)) (hv : ∀ x, P v (e x) = e (v' x))
    (h : Function.Injective (FreeGroup.lift (fun t : Bool => if t then u' else v'))) :
    Function.Injective (FreeGroup.lift (fun t : Bool => if t then u else v)) := by
  have key (w : FreeGroup Bool) : ∀ x, P (FreeGroup.lift (fun t : Bool => if t then u else v) w)
      (e x) = e (FreeGroup.lift (fun t : Bool => if t then u' else v') w x) := by
    induction w using FreeGroup.induction_on with
    | one => intro x; simp only [map_one, Equiv.Perm.one_apply]
    | of t => intro x; cases t <;> simp only [FreeGroup.lift_apply_of] <;> [exact hv x; exact hu x]
    | inv_of t ih =>
      intro x
      rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih, ← Equiv.Perm.mul_apply,
        mul_inv_cancel, Equiv.Perm.one_apply]
    | mul w w' ih ih' =>
      intro x
      simp only [map_mul, Equiv.Perm.mul_apply, ih', ih]
  refine (injective_iff_map_eq_one _).mpr fun w hw => ?_
  refine (injective_iff_map_eq_one _).mp h w (Equiv.ext fun x => he ?_)
  rw [← key, hw, map_one]
  rfl

private theorem free_of_pingpong {Ω : Type*} {u v : Equiv.Perm Ω} (U : Set Ω) (hne : U.Nonempty)
    (hne' : Uᶜ.Nonempty) (hu : ∀ n : ℤ, n ≠ 0 → ∀ x ∉ U, (u ^ n) x ∈ U)
    (hv : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ U, (v ^ n) x ∉ U) :
    Function.Injective (FreeGroup.lift (fun t : Bool => if t then u else v)) := by
  let a : Bool → Equiv.Perm Ω := fun t => if t then u else v
  let f : ∀ _ : Bool, FreeGroup Unit →* Equiv.Perm Ω := fun t => FreeGroup.lift fun _ => a t
  have hf : FreeGroup.lift a =
      (Monoid.CoprodI.lift f).comp (freeGroupEquivCoprodI (ι := Bool)).toMonoidHom := by
    ext t : 1
    simp [f]
  change Function.Injective (FreeGroup.lift a)
  rw [hf, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective _)
  refine Monoid.CoprodI.lift_injective_of_ping_pong f (.inr ⟨true, ?_⟩)
    (fun t => if t then U else Uᶜ) ?_ ?_ ?_
  · rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
  · rintro (_ | _)
    exacts [hne', hne]
  · rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  · intro s t hst
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr fun n hn => ?_
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn (by simp [FreeGroup.freeGroupUnitEquivInt])
    have hfn : f s (FreeGroup.freeGroupUnitEquivInt.symm n) = a s ^ n := by
      change FreeGroup.lift (fun _ => a s) (FreeGroup.of () ^ n) = _
      rw [map_zpow, FreeGroup.lift_apply_of]
    rw [hfn]
    rintro _ ⟨y, hy, rfl⟩
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact hv n hn0 y hy
    · exact hu n hn0 y hy
    · exact (hst rfl).elim

/-! ### Words with letters in a set -/

/-- The words whose letters all satisfy `p`. -/
private def letters (p : ℕ → Bool) : Subgroup (FreeGroup ℕ) :=
  Subgroup.closure (FreeGroup.of '' {k | p k})

/-- The longest initial piece of the reduced word of `g` whose letters all satisfy `p`. -/
private def pre (p : ℕ → Bool) (g : FreeGroup ℕ) : List (ℕ × Bool) :=
  g.toWord.takeWhile fun a => p a.1

private theorem mem_letters {p : ℕ → Bool} {g : FreeGroup ℕ} :
    g ∈ letters p ↔ ∀ a ∈ g.toWord, p a.1 := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      intro a ha
      rw [FreeGroup.toWord_of, List.mem_singleton] at ha
      rw [ha]
      exact hk
    | one => intro a ha; simp at ha
    | mul x y _ _ hx hy =>
      intro a ha
      rcases List.mem_append.mp ((FreeGroup.toWord_mul_sublist x y).subset ha) with h | h
      exacts [hx a h, hy a h]
    | inv x _ hx =>
      intro a ha
      rw [FreeGroup.toWord_inv, FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hx b hb
  · intro h
    rw [← FreeGroup.mk_toWord (x := g)]
    generalize g.toWord = L at h
    induction L with
    | nil => exact one_mem _
    | cons a L ih =>
      have : FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L := by
        rw [FreeGroup.mul_mk]; rfl
      rw [this]
      refine mul_mem ?_ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha : FreeGroup.of a.1 ∈ letters p :=
        Subgroup.subset_closure ⟨a.1, h a List.mem_cons_self, rfl⟩
      obtain ⟨k, _ | _⟩ := a
      · exact inv_mem ha
      · exact ha

private theorem toWord_mul_of_ne {g h : FreeGroup ℕ}
    (H : ∀ a ∈ g.toWord.getLast?, ∀ b ∈ h.toWord.head?, a.1 ≠ b.1) :
    (g * h).toWord = g.toWord ++ h.toWord := by
  rw [FreeGroup.toWord_mul]
  refine FreeGroup.IsReduced.reduce_eq (List.isChain_append.mpr
    ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun a ha b hb hab => ?_⟩)
  exact (H a ha b hb hab).elim

private theorem toWord_mk_of_infix {g : FreeGroup ℕ} {L : List (ℕ × Bool)}
    (h : L <:+: g.toWord) : (FreeGroup.mk L).toWord = L := by
  rw [FreeGroup.toWord_mk]
  exact (FreeGroup.isReduced_toWord.infix h).reduce_eq

private theorem pre_split (p : ℕ → Bool) (g : FreeGroup ℕ) :
    ∃ q ∈ letters p, ∃ t : FreeGroup ℕ, g = q * t ∧ q.toWord = pre p g ∧
      g.toWord = q.toWord ++ t.toWord ∧ ∀ a ∈ t.toWord.head?, ¬ p a.1 := by
  have h : pre p g ++ g.toWord.dropWhile (fun a => p a.1) = g.toWord :=
    List.takeWhile_append_dropWhile
  have h1 : (FreeGroup.mk (pre p g)).toWord = pre p g :=
    toWord_mk_of_infix (List.takeWhile_prefix _).isInfix
  have h2 : (FreeGroup.mk (g.toWord.dropWhile fun a => p a.1)).toWord =
      g.toWord.dropWhile fun a => p a.1 := toWord_mk_of_infix (List.dropWhile_suffix _).isInfix
  refine ⟨FreeGroup.mk (pre p g), mem_letters.mpr fun a ha => ?_,
    FreeGroup.mk (g.toWord.dropWhile fun a => p a.1), ?_, h1, ?_, fun a ha => ?_⟩
  · rw [h1] at ha
    exact List.all_eq_true.mp List.all_takeWhile a ha
  · rw [FreeGroup.mul_mk, h, FreeGroup.mk_toWord]
  · rw [h1, h2, h]
  · rw [h2] at ha
    have := List.head?_dropWhile_not (fun a : ℕ × Bool => p a.1) g.toWord
    rw [Option.mem_def.mp ha] at this
    simpa using this

private theorem pre_append {p : ℕ → Bool} {L L' : List (ℕ × Bool)} (h : ∀ a ∈ L, p a.1)
    (h' : ∀ a ∈ L'.head?, ¬ p a.1) : (L ++ L').takeWhile (fun a => p a.1) = L := by
  rw [List.takeWhile_append_of_pos h]
  cases L' with
  | nil => rw [List.takeWhile_nil, List.append_nil]
  | cons b L' =>
    have : (b :: L').takeWhile (fun a : ℕ × Bool => p a.1) = [] :=
      List.takeWhile_cons_of_neg (h' b rfl)
    rw [this, List.append_nil]

private theorem pre_mul {p : ℕ → Bool} {r : FreeGroup ℕ} (hr : r ∈ letters p) (g : FreeGroup ℕ) :
    pre p (r * g) = (r * FreeGroup.mk (pre p g)).toWord := by
  obtain ⟨q, hq, t, hg, h1, h2, h3⟩ := pre_split p g
  have hrq := mem_letters.mp (mul_mem hr hq)
  rw [← h1, FreeGroup.mk_toWord, hg, ← mul_assoc, pre, toWord_mul_of_ne, pre_append hrq h3]
  intro a ha b hb hab
  exact h3 b hb (hab ▸ hrq a (List.mem_of_getLast? ha))

private theorem pre_eq_nil_iff {p : ℕ → Bool} {g : FreeGroup ℕ} :
    pre p g = [] ↔ ∀ a ∈ g.toWord.head?, ¬ p a.1 := by
  rw [pre]
  cases g.toWord with
  | nil => simp
  | cons a L => simp [List.takeWhile_cons]

private theorem pre_not_ne_nil {p : ℕ → Bool} {g : FreeGroup ℕ} (hg : g ≠ 1)
    (h : pre p g = []) : pre (fun k => !p k) g ≠ [] := by
  rw [← FreeGroup.toWord_eq_nil_iff.ne] at hg
  obtain ⟨a, L, hL⟩ := List.exists_cons_of_ne_nil hg
  rw [Ne, pre_eq_nil_iff] at *
  rw [hL] at h ⊢
  simpa using h

private theorem pre_eq_nil_of_not {p : ℕ → Bool} {g : FreeGroup ℕ}
    (h : pre (fun k => !p k) g ≠ []) : pre p g = [] := by
  rw [pre_eq_nil_iff]
  intro a ha hp
  refine h (pre_eq_nil_iff.mpr fun b hb => ?_)
  rw [Option.mem_unique hb ha]
  simp [hp]

private theorem pre_not_of_mem {p : ℕ → Bool} {g : FreeGroup ℕ} (h : g ∈ letters p) :
    pre (fun k => !p k) g = [] :=
  pre_eq_nil_iff.mpr fun a ha => by simp [mem_letters.mp h a (List.mem_of_head? ha)]

/-- An injective endomorphism that preserves the words with letters in `p` and the words with
letters outside `p` keeps the kind of the first letter, also after right multiplication by `s`. -/
private theorem first_kind {p : ℕ → Bool} {θ : FreeGroup ℕ →* FreeGroup ℕ}
    (hθ : Function.Injective θ) (h1 : ∀ r ∈ letters p, θ r ∈ letters p)
    (h2 : ∀ r ∈ letters (fun k => !p k), θ r ∈ letters (fun k => !p k)) {s : FreeGroup ℕ}
    (hs : s ∈ letters p) (n : ℕ) : ∀ h : FreeGroup ℕ, h.toWord.length ≤ n →
      (pre (fun k => !p k) h = [] ↔ pre (fun k => !p k) (θ h * s) = []) := by
  have ne1 {r : FreeGroup ℕ} (hr : r ≠ 1) : (θ r).toWord ≠ [] := fun h =>
    hr (hθ (by rw [map_one]; exact FreeGroup.toWord_eq_nil_iff.mp h))
  induction n with
  | zero =>
    intro h hn
    have : h = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp (Nat.le_zero.mp hn))
    rw [this, map_one, one_mul]
    simp only [pre_not_of_mem hs, pre_not_of_mem (one_mem (letters p))]
  | succ n ih =>
    intro h hn
    by_cases hh : pre (fun k => !p k) h = []
    · refine iff_of_true hh ?_
      by_cases h0 : h = 1
      · rw [h0, map_one, one_mul]
        exact pre_not_of_mem hs
      obtain ⟨q, hq, t, hqt, e1, e2, e3⟩ := pre_split p h
      have hq0 : q.toWord ≠ [] := by
        have := pre_not_ne_nil h0 hh
        simpa only [Bool.not_not, e1] using this
      by_cases ht : t = 1
      · rw [hqt, ht, mul_one]
        exact pre_not_of_mem (mul_mem (h1 q hq) hs)
      have ht' := (ih t (by
        have := congrArg List.length e2
        have := List.length_pos_iff.mpr hq0
        rw [List.length_append] at *
        omega)).not.mp (pre_not_ne_nil ht (pre_eq_nil_iff.mpr e3))
      refine pre_eq_nil_of_not ?_
      simp only [Bool.not_not]
      rw [hqt, map_mul, mul_assoc]
      change pre p _ ≠ []
      rw [pre_mul (h1 q hq), pre_eq_nil_of_not ht', ← FreeGroup.one_eq_mk, mul_one]
      exact ne1 fun hq1 => hq0 (FreeGroup.toWord_eq_nil_iff.mpr hq1)
    · refine iff_of_false hh ?_
      obtain ⟨q, hq, t, hqt, e1, e2, e3⟩ := pre_split (fun k => !p k) h
      rw [← e1] at hh
      have ht' := (ih t (by
        have := congrArg List.length e2
        have := List.length_pos_iff.mpr hh
        rw [List.length_append] at *
        omega)).mp (pre_eq_nil_iff.mpr e3)
      rw [hqt, map_mul, mul_assoc, pre_mul (h2 q hq), ht', ← FreeGroup.one_eq_mk, mul_one]
      exact ne1 fun hq1 => hh (FreeGroup.toWord_eq_nil_iff.mpr hq1)

/-! ### Two ping-pong tables on a free group -/

/-- The letter `j` alone. -/
private abbrev only (j : ℕ) : ℕ → Bool := fun k => decide (k = j)

private theorem mem_letters_only {j : ℕ} {g : FreeGroup ℕ} (h : g ∈ letters (only j)) :
    ∃ n : ℤ, g = FreeGroup.of j ^ n := by
  have : (FreeGroup.of '' {k | only j k} : Set (FreeGroup ℕ)) = {FreeGroup.of j} := by
    ext x
    simp [eq_comm]
  rw [letters, this, Subgroup.mem_closure_singleton] at h
  exact ⟨h.choose, h.choose_spec.symm⟩

private theorem zpow_of_ne_one (j : ℕ) {n : ℤ} (hn : n ≠ 0) : (FreeGroup.of j) ^ n ≠ 1 := by
  intro h
  have := congrArg FreeGroup.norm h
  rw [FreeGroup.norm_of_zpow, FreeGroup.norm_one] at this
  omega

private theorem zpow_mem_only (j : ℕ) (n : ℤ) : FreeGroup.of j ^ n ∈ letters (only j) :=
  have : FreeGroup.of j ∈ letters (only j) := Subgroup.subset_closure ⟨j, by simp, rfl⟩
  zpow_mem this n

/-- Some product of `w` with a power of `j` does not end with `j`. -/
private theorem exists_not_ending (w : FreeGroup ℕ) (j : ℕ) :
    ∃ n : ℤ, ∀ a ∈ (w * FreeGroup.of j ^ n).toWord.getLast?, a.1 ≠ j := by
  obtain ⟨q, hq, t, hqt, -, -, h3⟩ := pre_split (only j) w⁻¹
  obtain ⟨n, rfl⟩ := mem_letters_only hq
  refine ⟨n, fun a ha => ?_⟩
  have : w * FreeGroup.of j ^ n = t⁻¹ := by
    rw [← inv_inv w, hqt]
    group
  rw [this, FreeGroup.toWord_inv, FreeGroup.invRev, List.getLast?_reverse, List.head?_map,
    Option.mem_def, Option.map_eq_some_iff] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  simpa using h3 b hb

/-- If `w` does not end with `j` and `h` starts with `j`, then `w * h` and `w` have the same initial
piece with letters in `p`, unless `j` and all letters of `w` satisfy `p`. -/
private theorem pre_mul_right {p : ℕ → Bool} {w h : FreeGroup ℕ} {j : ℕ}
    (hw : ∀ a ∈ w.toWord.getLast?, a.1 ≠ j) (hh : pre (only j) h ≠ [])
    (H : ¬ (w ∈ letters p ∧ p j)) :
    pre p (w * h) = pre p w ∧ w * h ∉ letters p := by
  have hj : ∃ b L, h.toWord = (j, b) :: L := by
    rw [Ne, pre_eq_nil_iff] at hh
    cases e : h.toWord with
    | nil => simp [e] at hh
    | cons a L =>
      obtain ⟨k, b⟩ := a
      simp only [e, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
        decide_eq_true_eq, not_not] at hh
      exact ⟨b, L, by rw [hh]⟩
  obtain ⟨b, L, hL⟩ := hj
  have hwh : (w * h).toWord = w.toWord ++ h.toWord := toWord_mul_of_ne fun a ha c hc => by
    rw [hL, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    rw [← hc]
    exact hw a ha
  constructor
  · rw [pre, pre, hwh]
    by_cases hp : w ∈ letters p
    · have hpj : ¬ p j := fun hpj => H ⟨hp, hpj⟩
      rw [pre_append (mem_letters.mp hp) (by rw [hL]; simpa using hpj),
        List.takeWhile_eq_self_iff.mpr (mem_letters.mp hp)]
    · rw [mem_letters] at hp
      rw [List.takeWhile_append, ite_eq_right]
      intro hlen
      refine hp fun a ha => ?_
      rw [← (List.takeWhile_prefix _).eq_of_length hlen] at ha
      exact List.all_eq_true.mp List.all_takeWhile a ha
  · intro hp
    rw [mem_letters, hwh] at hp
    refine H ⟨mem_letters.mpr fun a ha => hp a (List.mem_append_left _ ha), ?_⟩
    exact hp (j, b) (List.mem_append_right _ (by rw [hL]; exact List.mem_cons_self))

/-- If the nontrivial powers of `v` change the initial pieces with letters in `p`, then `v` and left
multiplication by a conjugate of the letter `j` freely generate a free group. -/
private theorem free_left_of_pre {p : ℕ → Bool} {w : FreeGroup ℕ} {j : ℕ}
    (hw : ∀ a ∈ w.toWord.getLast?, a.1 ≠ j) (H : ¬ (w ∈ letters p ∧ p j))
    {v : Equiv.Perm (FreeGroup ℕ)}
    (hv : ∀ n : ℤ, n ≠ 0 → ∀ g, g ∉ letters p → pre p ((v ^ n) g) ≠ pre p g) :
    Function.Injective (FreeGroup.lift (fun t : Bool =>
      if t then Equiv.mulLeft (w * FreeGroup.of j * w⁻¹) else v)) := by
  refine free_of_pingpong {g | pre (only j) (w⁻¹ * g) ≠ []} ⟨w * FreeGroup.of j, ?_⟩ ⟨w, ?_⟩ ?_ ?_
  · rw [Set.mem_ofPred_eq, inv_mul_cancel_left]
    simp [pre]
  · simp [pre]
  · intro n hn g hg
    simp only [Set.mem_ofPred_eq, not_not] at hg
    have : w⁻¹ * (Equiv.mulLeft (w * FreeGroup.of j * w⁻¹) ^ n) g =
        FreeGroup.of j ^ n * (w⁻¹ * g) := by
      rw [Equiv.zpow_mulLeft, conj_zpow, Equiv.coe_mulLeft]
      group
    rw [Set.mem_ofPred_eq, this, pre_mul (zpow_mem_only j n), hg, ← FreeGroup.one_eq_mk, mul_one]
    exact fun h => zpow_of_ne_one j hn (FreeGroup.toWord_eq_nil_iff.mp h)
  · intro n hn g hg hg'
    have h1 := pre_mul_right hw hg H
    have h2 := pre_mul_right hw hg' H
    rw [mul_inv_cancel_left] at h1 h2
    exact hv n hn g h1.2 (h2.1.trans h1.1.symm)

private theorem eq_one_of_pre_eq {p : ℕ → Bool} {g : FreeGroup ℕ} {r : FreeGroup ℕ}
    (h : pre p g = (r * FreeGroup.mk (pre p g)).toWord) : r = 1 := by
  have := congrArg FreeGroup.mk h
  rw [FreeGroup.mk_toWord] at this
  exact (mul_eq_right.mp this.symm)

private theorem free_left_left (w : FreeGroup ℕ) (j i : ℕ) :
    (j = i ∧ ∃ n : ℤ, w = FreeGroup.of i ^ n) ∨
      Function.Injective (FreeGroup.lift (fun t : Bool =>
        if t then Equiv.mulLeft (w * FreeGroup.of j * w⁻¹)
        else Equiv.mulLeft (FreeGroup.of i))) := by
  obtain ⟨n, hn⟩ := exists_not_ending w j
  have hwn : w * FreeGroup.of j * w⁻¹ =
      (w * FreeGroup.of j ^ n) * FreeGroup.of j * (w * FreeGroup.of j ^ n)⁻¹ := by group
  by_cases H : w * FreeGroup.of j ^ n ∈ letters (only i) ∧ only i j
  · obtain ⟨h1, h2⟩ := H
    obtain rfl : j = i := by simpa using h2
    obtain ⟨k, hk⟩ := mem_letters_only h1
    exact .inl ⟨rfl, k - n, by rw [zpow_sub, ← hk, mul_inv_cancel_right]⟩
  · refine .inr ?_
    rw [hwn]
    refine free_left_of_pre hn H fun k hk g _ h => zpow_of_ne_one i hk ?_
    rw [Equiv.zpow_mulLeft, Equiv.coe_mulLeft, pre_mul (zpow_mem_only i k)] at h
    exact eq_one_of_pre_eq h.symm

/-- The endomorphism that conjugates the letter `0` by a power of the letter `1`. -/
private def twistFun (n : ℤ) : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun k =>
  if k = 0 then FreeGroup.of 1 ^ (-n) * FreeGroup.of 0 * FreeGroup.of 1 ^ n else FreeGroup.of k

private theorem twistFun_zero (n : ℤ) : twistFun n (FreeGroup.of 0) =
    FreeGroup.of 1 ^ (-n) * FreeGroup.of 0 * FreeGroup.of 1 ^ n := by
  rw [twistFun, FreeGroup.lift_apply_of, ite_eq_left rfl]

private theorem twistFun_of (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    twistFun n (FreeGroup.of k) = FreeGroup.of k := by
  rw [twistFun, FreeGroup.lift_apply_of, ite_eq_right hk]

private theorem twistFun_comp (n k : ℤ) (g : FreeGroup ℕ) :
    twistFun n (twistFun k g) = twistFun (n + k) g := by
  rw [← MonoidHom.comp_apply]
  congr 1
  ext i : 1
  rw [MonoidHom.comp_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [twistFun_zero, map_mul, map_zpow, twistFun_of n one_ne_zero]
    group
  · rw [twistFun_of k hi, twistFun_of n hi, twistFun_of _ hi]

private theorem twistFun_zero_apply (g : FreeGroup ℕ) : twistFun 0 g = g := by
  have : twistFun 0 = MonoidHom.id _ := by
    ext i : 1
    by_cases hi : i = 0
    · subst hi
      simp [twistFun_zero]
    · rw [twistFun_of 0 hi, MonoidHom.id_apply]
  rw [this, MonoidHom.id_apply]

/-- The automorphism that conjugates the letter `0` by the inverse of the letter `1`. -/
private def twist : Equiv.Perm (FreeGroup ℕ) where
  toFun := twistFun 1
  invFun := twistFun (-1)
  left_inv g := by rw [twistFun_comp]; exact twistFun_zero_apply g
  right_inv g := by rw [twistFun_comp]; exact twistFun_zero_apply g

private theorem twist_zpow (n : ℤ) (g : FreeGroup ℕ) : (twist ^ n) g = twistFun n g := by
  induction n using Int.induction_on generalizing g with
  | zero => rw [zpow_zero, twistFun_zero_apply, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, ← twistFun_comp]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, sub_eq_add_neg, ← twistFun_comp]
    rfl

/-- All letters except `0`. -/
private abbrev pos : ℕ → Bool := fun k => !decide (k = 0)

private theorem twistFun_pos (n : ℤ) {r : FreeGroup ℕ} (hr : r ∈ letters pos) :
    twistFun n r = r := by
  have : letters pos ≤ (twistFun n).eqLocus (MonoidHom.id _) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    exact twistFun_of n (by simpa using hk)
  exact this hr

private theorem one_zpow_mem (n : ℤ) : FreeGroup.of 1 ^ n ∈ letters pos :=
  have : FreeGroup.of 1 ∈ letters pos := Subgroup.subset_closure ⟨1, by simp, rfl⟩
  zpow_mem this n

private theorem pre_twist (n : ℤ) {g : FreeGroup ℕ} (hg : g ∉ letters pos) :
    pre pos (twistFun n g) = (FreeGroup.mk (pre pos g) * FreeGroup.of 1 ^ (-n)).toWord := by
  obtain ⟨q, hq, t, hqt, e1, e2, e3⟩ := pre_split pos g
  have ht : t ≠ 1 := by
    rintro rfl
    exact hg (by rwa [hqt, mul_one])
  let θ : FreeGroup ℕ →* FreeGroup ℕ :=
    (MulAut.conj (FreeGroup.of 1 ^ n)).toMonoidHom.comp (twistFun n)
  have hθ (h : FreeGroup ℕ) : θ h = FreeGroup.of 1 ^ n * twistFun n h * (FreeGroup.of 1 ^ n)⁻¹ :=
    rfl
  have hinj : Function.Injective θ := (MulAut.conj _).injective.comp fun a b hab => by
    simpa only [← twist_zpow, EmbeddingLike.apply_eq_iff_eq] using hab
  have h1 : ∀ r ∈ letters pos, θ r ∈ letters pos := fun r hr => by
    rw [hθ, twistFun_pos n hr]
    exact mul_mem (mul_mem (one_zpow_mem n) hr) (inv_mem (one_zpow_mem n))
  have h2 : ∀ r ∈ letters (fun k => !pos k), θ r ∈ letters (fun k => !pos k) := fun r hr => by
    have h0 : (fun k => !pos k) = only 0 := funext fun k => by simp
    rw [h0] at hr ⊢
    obtain ⟨m, rfl⟩ := mem_letters_only hr
    have : θ (FreeGroup.of 0) = FreeGroup.of 0 := by rw [hθ, twistFun_zero]; group
    rw [map_zpow, this]
    exact zpow_mem_only 0 m
  have key := (first_kind hinj h1 h2 (one_zpow_mem n) _ t le_rfl).not.mp
    (pre_not_ne_nil ht (pre_eq_nil_iff.mpr e3))
  have hg' : twistFun n g = (q * FreeGroup.of 1 ^ (-n)) * (θ t * FreeGroup.of 1 ^ n) := by
    rw [hqt, map_mul, twistFun_pos n hq, hθ]
    group
  rw [hg', pre_mul (mul_mem hq (one_zpow_mem _)), pre_eq_nil_of_not key, ← FreeGroup.one_eq_mk,
    mul_one, ← e1, FreeGroup.mk_toWord]

private theorem free_left_twist (w : FreeGroup ℕ) (j : ℕ) :
    (j ≠ 0 ∧ ∃ n : ℤ, w * FreeGroup.of j ^ n ∈ letters pos) ∨
      Function.Injective (FreeGroup.lift (fun t : Bool =>
        if t then Equiv.mulLeft (w * FreeGroup.of j * w⁻¹) else twist)) := by
  obtain ⟨n, hn⟩ := exists_not_ending w j
  have hwn : w * FreeGroup.of j * w⁻¹ =
      (w * FreeGroup.of j ^ n) * FreeGroup.of j * (w * FreeGroup.of j ^ n)⁻¹ := by group
  by_cases H : w * FreeGroup.of j ^ n ∈ letters pos ∧ pos j
  · exact .inl ⟨by simpa using H.2, n, H.1⟩
  · refine .inr ?_
    rw [hwn]
    refine free_left_of_pre hn H fun k hk g hg h => zpow_of_ne_one 1 (neg_ne_zero.mpr hk) ?_
    rw [twist_zpow, pre_twist k hg] at h
    have := congrArg FreeGroup.mk h
    rw [FreeGroup.mk_toWord] at this
    exact mul_eq_left.mp this

end FreePairs

/-! ## Generators and relations -/

section Braids

variable (m : ℕ)

/-- The braid group on `m + 1` strands. -/
private abbrev Br : Type := (CoxeterMatrix.A m).ArtinGroup

/-- The singular braid monoid on `m + 1` strands. -/
private abbrev SBr : Type := PresentedMonoid (singularBraidRels m)

/-- The braid generators, continued by `1` outside the range. -/
private def s (i : ℕ) : Br m :=
  if h : i < m then CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) ⟨i, h⟩ else 1

variable {m}

private theorem s_of_lt {i : ℕ} (h : i < m) :
    s m i = CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) ⟨i, h⟩ := dite_eq_left h

private theorem s_of_ge {i : ℕ} (h : m ≤ i) : s m i = 1 := dite_eq_right (not_lt.mpr h)

private theorem A_adj {i j : Fin m} (h : (i : ℕ) + 1 = j) : CoxeterMatrix.A m i j = 3 := by
  have : i ≠ j := by rintro rfl; omega
  change (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 3
  simp [this, h]

private theorem A_far {i j : Fin m} (h : (i : ℕ) + 2 ≤ j) : CoxeterMatrix.A m i j = 2 := by
  have : i ≠ j := by rintro rfl; omega
  change (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 2
  rw [ite_eq_right this, ite_eq_right (by omega)]

private theorem s_braid {i : ℕ} (h : i + 1 < m) :
    s m i * s m (i + 1) * s m i = s m (i + 1) * s m i * s m (i + 1) := by
  have e := CoxeterMatrix.ArtinGroup.braid_relation (CoxeterMatrix.A m)
    (i := ⟨i, by omega⟩) (j := ⟨i + 1, h⟩) (by simp) (by rw [A_adj rfl]; decide)
  rw [A_adj rfl] at e
  rw [s_of_lt h, s_of_lt (by omega : i < m)]
  simpa [mul_assoc] using e

private theorem s_comm {i j : ℕ} (h : i + 2 ≤ j) : Commute (s m i) (s m j) := by
  by_cases hj : j < m
  · have hi : i < m := by omega
    have e := CoxeterMatrix.ArtinGroup.braid_relation (CoxeterMatrix.A m)
      (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simp; omega) (by rw [A_far h]; decide)
    rw [A_far h] at e
    rw [s_of_lt hj, s_of_lt hi, commute_iff_eq]
    simpa using e
  · rw [s_of_ge (not_lt.mp hj)]
    exact Commute.one_right _

private theorem s_far {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j) : Commute (s m i) (s m j) := by
  rcases h with h | h | rfl
  exacts [s_comm h, (s_comm h).symm, .refl _]

/-- Homomorphisms out of the braid group. -/
private def liftBr {G : Type*} [Group G] (f : ℕ → G)
    (adj : ∀ i, i + 1 < m → f i * f (i + 1) * f i = f (i + 1) * f i * f (i + 1))
    (far : ∀ i j, i + 2 ≤ j → j < m → f i * f j = f j * f i) : Br m →* G :=
  PresentedGroup.toGroup (f := fun i : Fin m => f i) (by
    rintro _ ⟨i, j, hij, -, rfl⟩
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [CoxeterMatrix.artinRelation, map_mul, map_inv, mul_inv_eq_one,
      CoxeterMatrix.map_alternatingWord, CoxeterMatrix.map_alternatingWord,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    have key : ∀ a b : Fin m, (a : ℕ) < b →
        CoxeterMatrix.alternatingWord (f a) (f b) (CoxeterMatrix.A m a b) =
          CoxeterMatrix.alternatingWord (f b) (f a) (CoxeterMatrix.A m a b) := by
      intro a b hab
      by_cases h : (a : ℕ) + 1 = b
      · rw [A_adj h, ← h]
        simpa [mul_assoc] using adj a (by omega)
      · rw [A_far (by omega)]
        simpa using far a b (by omega) b.2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h
    · rw [(CoxeterMatrix.A m).symmetric i j]
      exact (key j i h).symm)

private theorem liftBr_s {G : Type*} [Group G] (f : ℕ → G)
    (adj : ∀ i, i + 1 < m → f i * f (i + 1) * f i = f (i + 1) * f i * f (i + 1))
    (far : ∀ i j, i + 2 ≤ j → j < m → f i * f j = f j * f i) {i : ℕ} (h : i < m) :
    liftBr f adj far (s m i) = f i := by
  rw [s_of_lt h]
  exact PresentedGroup.toGroup.of _

private theorem closure_s : Subgroup.closure (s m '' {i | i < m}) = ⊤ := by
  have : s m '' {i | i < m} =
      Set.range (PresentedGroup.of (rels := (CoxeterMatrix.A m).artinRelationsSet)) := by
    ext g
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, (s_of_lt hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, s_of_lt i.2⟩
  rw [this]
  exact PresentedGroup.closure_range_of _

/-! ## The braid group inside the singular braid monoid -/

/-- A generator of the singular braid monoid. -/
private def gen (a : SBGen m) : SBr m := PresentedMonoid.of _ a

private theorem gen_rel {u v : FreeMonoid (SBGen m)} (h : singularBraidRels m u v) :
    PresentedMonoid.mk (singularBraidRels m) u = PresentedMonoid.mk (singularBraidRels m) v :=
  PresentedMonoid.mk_eq_mk_of_rel h

/-- A braid generator as a unit of the singular braid monoid. -/
private def sigUnit (i : Fin m) : (SBr m)ˣ where
  val := gen (.sig i)
  inv := gen (.sigInv i)
  val_inv := gen_rel (.inl ⟨i, .inl ⟨rfl, rfl⟩⟩)
  inv_val := gen_rel (.inl ⟨i, .inr (.inl ⟨rfl, rfl⟩)⟩)

/-- The homomorphism from the braid group to the units of the singular braid monoid. -/
private def inclUnit : Br m →* (SBr m)ˣ :=
  liftBr (fun i => if h : i < m then sigUnit ⟨i, h⟩ else 1)
    (fun i hi => by
      rw [dite_eq_left hi, dite_eq_left (by omega : i < m)]
      exact Units.ext
        (gen_rel (.inr (.inr ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, .inl rfl, .inl ⟨rfl, rfl⟩⟩))))
    (fun i j hij hj => by
      rw [dite_eq_left hj, dite_eq_left (by omega : i < m)]
      exact Units.ext (gen_rel (.inr (.inl ⟨⟨i, by omega⟩, ⟨j, hj⟩, .inl hij, .inl ⟨rfl, rfl⟩⟩))))

/-- The homomorphism from the braid group to the singular braid monoid. -/
private def incl : Br m →* SBr m := (Units.coeHom _).comp inclUnit

private theorem incl_s {i : ℕ} (h : i < m) : incl (s m i) = gen (.sig ⟨i, h⟩) := by
  change ((inclUnit (s m i) : (SBr m)ˣ) : SBr m) = _
  rw [inclUnit, liftBr_s _ _ _ h, dite_eq_left h]
  rfl

private theorem incl_s_inv {i : ℕ} (h : i < m) : incl (s m i)⁻¹ = gen (.sigInv ⟨i, h⟩) := by
  change ((inclUnit (s m i)⁻¹ : (SBr m)ˣ) : SBr m) = _
  rw [map_inv, inclUnit, liftBr_s _ _ _ h, dite_eq_left h]
  rfl

private theorem incl_mul_inv (g : Br m) : incl g * incl g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

private theorem incl_inv_mul (g : Br m) : incl g⁻¹ * incl g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-! ## Doubled generators and their conjugates -/

/-- The homomorphism from the singular braid monoid to the braid group that turns each singular
generator into the braid generator with the same index. -/
private def ret : SBr m →* Br m := PresentedMonoid.lift
  (fun a => match a with
    | .sig i => s m i
    | .sigInv i => (s m i)⁻¹
    | .tau i => s m i)
  (by
    rintro u v (⟨i, h⟩ | ⟨i, j, hij, h⟩ | ⟨i, j, hij, h⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have : Commute (s m i) (s m j) := s_far (by omega)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using this.eq
    · have : s m i * s m j * s m i = s m j * s m i * s m j := by
        rcases hij with h | h
        · rw [← h]; exact s_braid (h ▸ j.2)
        · rw [← h]; exact (s_braid (h ▸ i.2)).symm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using this)

private theorem ret_incl (g : Br m) : ret (incl g) = g := by
  have : (ret (m := m)).comp incl = MonoidHom.id _ := by
    refine MonoidHom.eq_of_eqOn_dense closure_s ?_
    rintro _ ⟨i, hi, rfl⟩
    change ret (incl (s m i)) = s m i
    rw [incl_s hi]
    exact PresentedMonoid.lift_of _ _
  exact DFunLike.congr_fun this g

/-- The singular generators, continued by `1` outside the range. -/
private def sing (i : ℕ) : SBr m := if h : i < m then gen (.tau ⟨i, h⟩) else 1

/-- The product of a braid generator and the singular generator with the same index. -/
private def dbl (i : ℕ) : SBr m := incl (s m i) * sing i

private theorem ret_dbl (i : ℕ) : ret (dbl (m := m) i) = s m i ^ 2 := by
  have : ret (sing (m := m) i) = s m i := by
    rw [sing]
    split_ifs with h
    · exact PresentedMonoid.lift_of _ _
    · rw [map_one, s_of_ge (not_lt.mp h)]
  rw [dbl, map_mul, ret_incl, this, pow_two]

private theorem s_sing {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j) :
    Commute (incl (s m i)) (sing j) := by
  rw [sing]
  split_ifs with hj
  · by_cases hi : i < m
    · rw [incl_s hi]
      rcases h with h | h | rfl
      · exact gen_rel (.inr (.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, .inl h, .inr (.inl ⟨rfl, rfl⟩)⟩))
      · exact gen_rel (.inr (.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, .inr h, .inr (.inl ⟨rfl, rfl⟩)⟩))
      · exact gen_rel (.inl ⟨⟨i, hi⟩, .inr (.inr ⟨rfl, rfl⟩)⟩)
    · rw [s_of_ge (not_lt.mp hi), map_one]
      exact .one_left _
  · exact .one_right _

private theorem sing_comm {i j : ℕ} (h : i + 2 ≤ j) : Commute (sing (m := m) i) (sing j) := by
  by_cases hj : j < m
  · rw [sing, sing, dite_eq_left hj, dite_eq_left (by omega : i < m)]
    exact gen_rel (.inr (.inl ⟨⟨i, by omega⟩, ⟨j, hj⟩, .inl h, .inr (.inr ⟨rfl, rfl⟩)⟩))
  · rw [sing, sing, dite_eq_right hj]
    exact .one_right _

private theorem s_s_sing {i j : ℕ} (hi : i < m) (hj : j < m) (h : i + 1 = j ∨ j + 1 = i) :
    incl (s m i) * incl (s m j) * sing i = sing j * incl (s m i) * incl (s m j) := by
  rw [sing, sing, dite_eq_left hi, dite_eq_left hj, incl_s hi, incl_s hj]
  exact gen_rel (.inr (.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, h, .inr ⟨rfl, rfl⟩⟩))

/-- Conjugation of singular braids by braids. -/
private def cj (g : Br m) (a : SBr m) : SBr m := incl g * a * incl g⁻¹

private theorem cj_eq {g : Br m} {a b : SBr m} (h : incl g * a = b * incl g) : cj g a = b := by
  rw [cj, h, mul_assoc, incl_mul_inv, mul_one]

private theorem cj_one (a : SBr m) : cj 1 a = a := by
  rw [cj, inv_one, map_one, one_mul, mul_one]

private theorem cj_mul (g h : Br m) (a : SBr m) : cj (g * h) a = cj g (cj h a) := by
  simp only [cj, mul_inv_rev, map_mul, mul_assoc]

private theorem cj_inv_cj (g : Br m) (a : SBr m) : cj g⁻¹ (cj g a) = a := by
  rw [← cj_mul, inv_mul_cancel, cj_one]

private theorem cj_cj_inv (g : Br m) (a : SBr m) : cj g (cj g⁻¹ a) = a := by
  rw [← cj_mul, mul_inv_cancel, cj_one]

private theorem cj_map_mul (g : Br m) (a b : SBr m) : cj g (a * b) = cj g a * cj g b := by
  calc cj g (a * b) = incl g * a * (incl g⁻¹ * incl g) * b * incl g⁻¹ := by
        rw [incl_inv_mul, mul_one, mul_assoc (incl g), cj]
    _ = cj g a * cj g b := by simp only [cj, mul_assoc]

private theorem ret_cj (g : Br m) (a : SBr m) : ret (cj g a) = g * ret a * g⁻¹ := by
  rw [cj, map_mul, map_mul, ret_incl, ret_incl]

private theorem cj_far {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j) :
    cj (s m i) (dbl j) = dbl j :=
  cj_eq (((s_far h).map incl).mul_right (s_sing h)).eq

private theorem dbl_comm {i j : ℕ} (h : i + 2 ≤ j) : Commute (dbl (m := m) i) (dbl j) :=
  (((s_comm h).map incl).mul_right (s_sing (.inl h))).mul_left
    ((s_sing (.inr (.inl h))).symm.mul_right (sing_comm h))

private theorem cj_adj {i j : ℕ} (hi : i < m) (hj : j < m) (h : i + 1 = j ∨ j + 1 = i) :
    cj (s m i * s m j) (dbl i) = dbl j := by
  have hb : s m i * s m j * s m i = s m j * s m i * s m j := by
    rcases h with rfl | rfl
    exacts [s_braid hj, (s_braid hi).symm]
  refine cj_eq ?_
  rw [dbl, dbl, (s_sing (.inr (.inr rfl))).eq, (s_sing (.inr (.inr rfl))).eq, map_mul,
    ← mul_assoc, s_s_sing hi hj h, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc, hb]
  simp only [map_mul, mul_assoc]

/-! ## Combing: winding around the last strand -/

variable (m) in
/-- The braid that takes the last strand from the place `k` to the last place. -/
private def c (k : ℕ) : Br m := ((List.range' k (m - k)).map (s m)).reverse.prod

private theorem c_of_ge {k : ℕ} (h : m ≤ k) : c m k = 1 := by
  rw [c, Nat.sub_eq_zero_of_le h]
  rfl

private theorem c_eq (k : ℕ) : c m k = c m (k + 1) * s m k := by
  by_cases h : k < m
  · rw [c, c, show m - k = (m - (k + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      List.reverse_cons, List.prod_append, List.prod_singleton]
  · rw [c_of_ge (by omega), c_of_ge (by omega), s_of_ge (by omega), one_mul]

/-- Induction towards the last strand. -/
private theorem descend {P : ℕ → Prop} (top : ∀ k, m ≤ k → P k) (step : ∀ k < m, P (k + 1) → P k)
    (k : ℕ) : P k := by
  induction h : m - k generalizing k with
  | zero => exact top k (by omega)
  | succ d ih => exact step k (by omega) (ih (k + 1) (by omega))

private theorem s_c_low {i : ℕ} : ∀ k, i + 1 < k → Commute (s m i) (c m k) :=
  descend (fun k hk _ => by rw [c_of_ge hk]; exact .one_right _) fun k _ ih h => by
    rw [c_eq]
    exact (ih (by omega)).mul_right (s_comm (by omega))

private theorem c_s_high {i : ℕ} (hi : i + 1 < m) :
    ∀ k, k ≤ i → c m k * s m (i + 1) = s m i * c m k :=
  descend (m := m) (P := fun k => k ≤ i → c m k * s m (i + 1) = s m i * c m k)
    (fun k hk h => by omega) fun k _ ih h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [c_eq, mul_assoc, (s_comm (show k + 2 ≤ i + 1 by omega)).eq, ← mul_assoc, ih h, mul_assoc]
    · calc c m k * s m (k + 1) = c m (k + 1 + 1) * (s m (k + 1) * s m k * s m (k + 1)) := by
            rw [c_eq k, c_eq (k + 1)]; simp only [mul_assoc]
        _ = c m (k + 1 + 1) * s m k * s m (k + 1) * s m k := by
            rw [← s_braid hi]; simp only [mul_assoc]
        _ = s m k * c m k := by
            rw [← (s_c_low (k + 1 + 1) (by omega)).eq, c_eq k, c_eq (k + 1)]
            simp only [mul_assoc]

private theorem cj_c {k : ℕ} : ∀ i, k + 2 ≤ i → cj (c m i) (dbl k) = dbl k :=
  descend (fun i hi _ => by rw [c_of_ge hi, cj_one]) fun i _ ih h => by
    rw [c_eq, cj_mul, cj_far (by omega), ih (by omega)]

variable (m) in
/-- The strand `k` winding once around the last strand. -/
private def x (k : ℕ) : Br m := c m (k + 1) * s m k ^ 2 * (c m (k + 1))⁻¹

variable (m) in
/-- The singular version of `x`. -/
private def xi (k : ℕ) : SBr m := cj (c m (k + 1)) (dbl k)

private theorem ret_xi (k : ℕ) : ret (xi m k) = x m k := by
  rw [xi, ret_cj, ret_dbl, x]

private theorem cj_s_xi {i k : ℕ} (hi : i + 1 < m) (h : k ≠ i) (h' : k ≠ i + 1) :
    cj (s m i) (xi m k) = xi m k := by
  rw [xi, ← cj_mul]
  rcases Nat.lt_or_ge k i with hk | hk
  · rw [← c_s_high hi (k + 1) hk, cj_mul, cj_far (by omega)]
  · rw [(s_c_low (k + 1) (by omega)).eq, cj_mul, cj_far (by omega)]

private theorem cj_s_xi_self {i : ℕ} (hi : i + 1 < m) : cj (s m i) (xi m i) = xi m (i + 1) := by
  rw [xi, ← cj_mul, c_eq, ← mul_assoc, (s_c_low (i + 1 + 1) (by omega)).eq, mul_assoc, cj_mul,
    cj_adj (by omega) hi (.inl rfl), xi]

private theorem cj_s_xi_succ {i : ℕ} (hi : i + 1 < m) :
    cj (s m i) (xi m (i + 1)) = cj (x m (i + 1))⁻¹ (xi m i) := by
  have h : cj (s m i) (dbl (i + 1)) = cj (s m (i + 1))⁻¹ (dbl i) := by
    rw [← cj_adj hi (by omega) (.inr rfl), cj_mul, cj_inv_cj]
  rw [xi, ← cj_mul, (s_c_low (i + 1 + 1) (by omega)).eq, cj_mul, h, ← cj_mul, xi, ← cj_mul,
    c_eq (i + 1), x]
  congr 1
  group

variable (m) in
/-- Words in the windings `x`. -/
private def X : FreeGroup ℕ →* Br m := FreeGroup.lift (x m)

private theorem X_of (k : ℕ) : X m (FreeGroup.of k) = x m k := FreeGroup.lift_apply_of

variable (m) in
/-- The words whose letters are smaller than `m`. -/
private def good : Subgroup (FreeGroup ℕ) := Subgroup.closure (FreeGroup.of '' {k : ℕ | k < m})

private theorem of_good {k : ℕ} (hk : k < m) : FreeGroup.of k ∈ good m :=
  Subgroup.subset_closure ⟨k, hk, rfl⟩

variable (m) in
/-- The braids in which only the last strand moves. -/
private def wind : Subgroup (Br m) := (good m).map (X m)

private theorem x_wind {k : ℕ} (hk : k < m) : x m k ∈ wind m :=
  ⟨FreeGroup.of k, of_good hk, X_of k⟩

variable (m) in
/-- The braids that leave the last strand alone. -/
private def low : Subgroup (Br m) := Subgroup.closure (s m '' {i : ℕ | i + 1 < m})

private theorem s_low {i : ℕ} (hi : i + 1 < m) : s m i ∈ low m :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

private theorem s_x {i k : ℕ} (hi : i + 1 < m) (h : k ≠ i) (h' : k ≠ i + 1) :
    s m i * x m k * (s m i)⁻¹ = x m k := by
  rw [← ret_xi, ← ret_cj, cj_s_xi hi h h']

private theorem s_x_self {i : ℕ} (hi : i + 1 < m) :
    s m i * x m i * (s m i)⁻¹ = x m (i + 1) := by
  rw [← ret_xi, ← ret_cj, cj_s_xi_self hi, ret_xi]

private theorem s_x_succ {i : ℕ} (hi : i + 1 < m) :
    s m i * x m (i + 1) * (s m i)⁻¹ = (x m (i + 1))⁻¹ * x m i * x m (i + 1) := by
  rw [← ret_xi (i + 1), ← ret_cj, cj_s_xi_succ hi, ret_cj, ret_xi, ret_xi, inv_inv]

private theorem s_inv_x_succ {i : ℕ} (hi : i + 1 < m) :
    (s m i)⁻¹ * x m (i + 1) * s m i = x m i := by
  rw [← s_x_self hi]
  group

private theorem s_inv_x_self {i : ℕ} (hi : i + 1 < m) :
    (s m i)⁻¹ * x m i * s m i = x m i * x m (i + 1) * (x m i)⁻¹ := by
  have h : x m i = x m (i + 1) * (s m i * x m (i + 1) * (s m i)⁻¹) * (x m (i + 1))⁻¹ := by
    rw [s_x_succ hi]
    group
  have h' := s_inv_x_succ hi
  calc (s m i)⁻¹ * x m i * s m i = ((s m i)⁻¹ * x m (i + 1) * s m i) * x m (i + 1) *
        ((s m i)⁻¹ * x m (i + 1) * s m i)⁻¹ := by
        conv_lhs => rw [h]
        group
    _ = _ := by rw [h']

private theorem conj_wind {g : Br m} (h : ∀ k < m, g * x m k * g⁻¹ ∈ wind m) {y : Br m}
    (hy : y ∈ wind m) : g * y * g⁻¹ ∈ wind m := by
  have : good m ≤ (wind m).comap ((MulAut.conj g).toMonoidHom.comp (X m)) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    change g * X m (FreeGroup.of k) * g⁻¹ ∈ wind m
    rw [X_of]
    exact h k hk
  obtain ⟨w, hw, rfl⟩ := hy
  exact this hw

private theorem s_wind {i : ℕ} (hi : i + 1 < m) {y : Br m} (hy : y ∈ wind m) :
    s m i * y * (s m i)⁻¹ ∈ wind m := by
  refine conj_wind (fun k hk => ?_) hy
  by_cases h : k = i
  · rw [h, s_x_self hi]
    exact x_wind hi
  by_cases h' : k = i + 1
  · rw [h', s_x_succ hi]
    exact mul_mem (mul_mem (inv_mem (x_wind hi)) (x_wind (by omega))) (x_wind hi)
  · rw [s_x hi h h']
    exact x_wind hk

private theorem s_inv_wind {i : ℕ} (hi : i + 1 < m) {y : Br m} (hy : y ∈ wind m) :
    (s m i)⁻¹ * y * s m i ∈ wind m := by
  have := conj_wind (g := (s m i)⁻¹) (fun k hk => ?_) hy
  · rwa [inv_inv] at this
  rw [inv_inv]
  by_cases h : k = i
  · rw [h, s_inv_x_self hi]
    exact mul_mem (mul_mem (x_wind (by omega)) (x_wind hi)) (inv_mem (x_wind (by omega)))
  by_cases h' : k = i + 1
  · rw [h', s_inv_x_succ hi]
    exact x_wind (by omega)
  · have : (s m i)⁻¹ * x m k * s m i = x m k := by
      conv_lhs => rw [← s_x hi h h']
      group
    rw [this]
    exact x_wind hk

/-- A braid that leaves the last strand alone conjugates each `xi` to a conjugate of some `xi` by a
braid in which only the last strand moves. -/
private theorem cj_low {h : Br m} (hh : h ∈ low m) :
    ∀ k < m, ∃ y ∈ wind m, ∃ j < m, cj h (xi m k) = cj y (xi m j) := by
  induction hh using Subgroup.closure_induction_left with
  | one => exact fun k hk => ⟨1, one_mem _, k, hk, rfl⟩
  | mul_left g hg h _ ih =>
    obtain ⟨i, hi, rfl⟩ := hg
    intro k hk
    obtain ⟨y, hy, j, hj, e⟩ := ih k hk
    have step : ∃ y' ∈ wind m, ∃ j' < m, cj (s m i) (xi m j) = cj y' (xi m j') := by
      by_cases h : j = i
      · exact ⟨1, one_mem _, i + 1, hi, by rw [h, cj_s_xi_self hi, cj_one]⟩
      by_cases h' : j = i + 1
      · exact ⟨_, inv_mem (x_wind hi), i, by omega, by rw [h', cj_s_xi_succ hi]⟩
      · exact ⟨1, one_mem _, j, hj, by rw [cj_s_xi hi h h', cj_one]⟩
    obtain ⟨y', hy', j', hj', e'⟩ := step
    refine ⟨_, mul_mem (s_wind hi hy) hy', j', hj', ?_⟩
    rw [cj_mul, e, cj_mul, ← e', ← cj_mul, ← cj_mul]
    congr 1
    group
  | inv_mul_cancel g hg h _ ih =>
    obtain ⟨i, hi, rfl⟩ := hg
    intro k hk
    obtain ⟨y, hy, j, hj, e⟩ := ih k hk
    have step : ∃ y' ∈ wind m, ∃ j' < m, cj (s m i)⁻¹ (xi m j) = cj y' (xi m j') := by
      by_cases h : j = i
      · refine ⟨_, x_wind (by omega : i < m), i + 1, hi, ?_⟩
        rw [h, ← s_inv_x_succ hi, cj_mul, cj_mul, cj_s_xi_succ hi, cj_cj_inv]
      by_cases h' : j = i + 1
      · exact ⟨1, one_mem _, i, by omega, by rw [h', ← cj_s_xi_self hi, cj_inv_cj, cj_one]⟩
      · exact ⟨1, one_mem _, j, hj, by
          conv_lhs => rw [← cj_s_xi hi h h']
          rw [cj_inv_cj, cj_one]⟩
    obtain ⟨y', hy', j', hj', e'⟩ := step
    refine ⟨_, mul_mem (s_inv_wind hi hy) hy', j', hj', ?_⟩
    rw [cj_mul, e, cj_mul, ← e', ← cj_mul, ← cj_mul]
    congr 1
    group

/-- Every braid is the product of a standard braid that takes the last strand to its place, a
winding of the last strand, and a braid that leaves the last strand alone. -/
private theorem coset (g : Br m) :
    ∃ k ≤ m, ∃ y ∈ wind m, ∃ h ∈ low m, c m k * g = y * h := by
  have hg : g ∈ Subgroup.closure (s m '' {i | i < m}) := by rw [closure_s]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨m, le_rfl, 1, one_mem _, 1, one_mem _, by rw [c_of_ge le_rfl]⟩
  | mul_left a ha g _ ih =>
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨k, hk, y, hy, h, hh, e⟩ := ih
    -- a generator that `c` moves to a braid that leaves the last strand alone
    have move {j : ℕ} (hj : j + 1 < m) (hc : c m k * s m i = s m j * c m k) :
        ∃ k ≤ m, ∃ y ∈ wind m, ∃ h ∈ low m, c m k * (s m i * g) = y * h := by
      refine ⟨k, hk, _, s_wind hj hy, _, mul_mem (s_low hj) hh, ?_⟩
      rw [← mul_assoc, hc, mul_assoc, e]
      group
    rcases Nat.lt_or_ge (i + 1) k with h1 | h1
    · exact move (by omega) (s_c_low k h1).eq.symm
    rcases Nat.lt_or_ge k i with h2 | h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact move (by omega) (c_s_high hi k (by omega))
    obtain rfl | rfl : k = i ∨ k = i + 1 := by omega
    · exact ⟨k + 1, hi, y, hy, h, hh, by rw [← mul_assoc, ← c_eq, e]⟩
    · refine ⟨i, by omega, _, mul_mem (x_wind hi) hy, h, hh, ?_⟩
      rw [mul_assoc, ← e, x, c_eq i, pow_two]
      group
  | inv_mul_cancel a ha g _ ih =>
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨k, hk, y, hy, h, hh, e⟩ := ih
    have move {j : ℕ} (hj : j + 1 < m) (hc : c m k * s m i = s m j * c m k) :
        ∃ k ≤ m, ∃ y ∈ wind m, ∃ h ∈ low m, c m k * ((s m i)⁻¹ * g) = y * h := by
      refine ⟨k, hk, _, s_inv_wind hj hy, _, mul_mem (inv_mem (s_low hj)) hh, ?_⟩
      have : c m k * (s m i)⁻¹ = (s m j)⁻¹ * c m k := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, hc, inv_mul_cancel_left]
      rw [← mul_assoc, this, mul_assoc, e]
      group
    rcases Nat.lt_or_ge (i + 1) k with h1 | h1
    · exact move (by omega) (s_c_low k h1).eq.symm
    rcases Nat.lt_or_ge k i with h2 | h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact move (by omega) (c_s_high hi k (by omega))
    obtain rfl | rfl : k = i ∨ k = i + 1 := by omega
    · refine ⟨k + 1, hi, _, mul_mem (inv_mem (x_wind hi)) hy, h, hh, ?_⟩
      rw [mul_assoc, ← e, x, c_eq k, pow_two]
      group
    · exact ⟨i, by omega, y, hy, h, hh, by rw [← mul_assoc, c_eq i, mul_inv_cancel_right, e]⟩

/-! ## An action that detects the windings of the last strand -/

/-- The action of a braid generator on the windings of the last strand. -/
private def fwd (i : ℕ) : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun k =>
  if k = i then FreeGroup.of (i + 1)
  else if k = i + 1 then (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1)
  else FreeGroup.of k

/-- The inverse of `fwd`. -/
private def bwd (i : ℕ) : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun k =>
  if k = i then FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹
  else if k = i + 1 then FreeGroup.of i
  else FreeGroup.of k

private theorem fwd_self (i : ℕ) : fwd i (FreeGroup.of i) = FreeGroup.of (i + 1) := by
  simp [fwd]

private theorem fwd_succ (i : ℕ) : fwd i (FreeGroup.of (i + 1)) =
    (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) := by
  simp [fwd]

private theorem fwd_of {i k : ℕ} (h : k ≠ i) (h' : k ≠ i + 1) :
    fwd i (FreeGroup.of k) = FreeGroup.of k := by
  simp [fwd, h, h']

private theorem bwd_self (i : ℕ) : bwd i (FreeGroup.of i) =
    FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ := by
  simp [bwd]

private theorem bwd_succ (i : ℕ) : bwd i (FreeGroup.of (i + 1)) = FreeGroup.of i := by
  simp [bwd]

private theorem bwd_of {i k : ℕ} (h : k ≠ i) (h' : k ≠ i + 1) :
    bwd i (FreeGroup.of k) = FreeGroup.of k := by
  simp [bwd, h, h']

private theorem hom_eq {φ ψ : FreeGroup ℕ →* FreeGroup ℕ}
    (h : ∀ k, φ (FreeGroup.of k) = ψ (FreeGroup.of k)) (f : FreeGroup ℕ) : φ f = ψ f :=
  DFunLike.congr_fun (FreeGroup.ext_hom _ _ h) f

private theorem bwd_fwd (i : ℕ) (f : FreeGroup ℕ) : bwd i (fwd i f) = f := by
  refine hom_eq (φ := (bwd i).comp (fwd i)) (ψ := MonoidHom.id _) (fun k => ?_) f
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases h : k = i
  · rw [h, fwd_self, bwd_succ]
  by_cases h' : k = i + 1
  · rw [h', fwd_succ, map_mul, map_mul, map_inv, bwd_succ, bwd_self]
    group
  · rw [fwd_of h h', bwd_of h h']

private theorem fwd_bwd (i : ℕ) (f : FreeGroup ℕ) : fwd i (bwd i f) = f := by
  refine hom_eq (φ := (fwd i).comp (bwd i)) (ψ := MonoidHom.id _) (fun k => ?_) f
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases h : k = i
  · rw [h, bwd_self, map_mul, map_mul, map_inv, fwd_succ, fwd_self]
    group
  by_cases h' : k = i + 1
  · rw [h', bwd_succ, fwd_self]
  · rw [bwd_of h h', fwd_of h h']

private theorem fwd_far {i j : ℕ} (hij : i + 2 ≤ j) (f : FreeGroup ℕ) :
    fwd i (fwd j f) = fwd j (fwd i f) := by
  refine hom_eq (φ := (fwd i).comp (fwd j)) (ψ := (fwd j).comp (fwd i)) (fun k => ?_) f
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  by_cases h1 : k = i
  · rw [h1, fwd_of (by omega) (by omega), fwd_self, fwd_of (by omega) (by omega)]
  by_cases h2 : k = i + 1
  · rw [h2, fwd_of (by omega) (by omega), fwd_succ, map_mul, map_mul, map_inv,
      fwd_of (by omega) (by omega), fwd_of (by omega) (by omega)]
  by_cases h3 : k = j
  · rw [h3, fwd_of (i := i) (by omega) (by omega), fwd_self, fwd_of (by omega) (by omega)]
  by_cases h4 : k = j + 1
  · rw [h4, fwd_of (i := i) (by omega) (by omega), fwd_succ, map_mul, map_mul, map_inv,
      fwd_of (by omega) (by omega), fwd_of (by omega) (by omega)]
  · rw [fwd_of h3 h4, fwd_of h1 h2, fwd_of h3 h4]

private theorem fwd_adj (i : ℕ) (f : FreeGroup ℕ) :
    fwd i (fwd (i + 1) (fwd i f)) = fwd (i + 1) (fwd i (fwd (i + 1) f)) := by
  refine hom_eq (φ := ((fwd i).comp (fwd (i + 1))).comp (fwd i))
    (ψ := ((fwd (i + 1)).comp (fwd i)).comp (fwd (i + 1))) (fun k => ?_) f
  simp only [MonoidHom.comp_apply]
  have e1 := fwd_self i
  have e2 := fwd_succ i
  have e3 : fwd i (FreeGroup.of (i + 1 + 1)) = FreeGroup.of (i + 1 + 1) :=
    fwd_of (by omega) (by omega)
  have e4 := fwd_self (i + 1)
  have e5 := fwd_succ (i + 1)
  have e6 : fwd (i + 1) (FreeGroup.of i) = FreeGroup.of i := fwd_of (by omega) (by omega)
  by_cases h1 : k = i
  · subst h1
    simp only [e1, e3, e4, e6]
  by_cases h2 : k = i + 1
  · subst h2
    simp only [e1, e2, e3, e4, e5, e6, map_mul, map_inv]
  by_cases h3 : k = i + 1 + 1
  · subst h3
    simp only [e2, e3, e4, e5, e6, map_mul, map_inv]
    group
  · rw [fwd_of h1 h2, fwd_of h2 h3, fwd_of h1 h2, fwd_of h2 h3]

/-- The action of a braid generator: the first entry is the place of the last strand. -/
private def move (i : ℕ) : Equiv.Perm (ℕ × FreeGroup ℕ) where
  toFun a :=
    if i + 1 < a.1 then (a.1, fwd i a.2)
    else if a.1 = i + 1 then (i, FreeGroup.of i * a.2)
    else if a.1 = i then (i + 1, a.2)
    else (a.1, fwd (i - 1) a.2)
  invFun a :=
    if i + 1 < a.1 then (a.1, bwd i a.2)
    else if a.1 = i + 1 then (i, a.2)
    else if a.1 = i then (i + 1, (FreeGroup.of i)⁻¹ * a.2)
    else (a.1, bwd (i - 1) a.2)
  left_inv := by
    rintro ⟨k, f⟩
    rcases lt_trichotomy (i + 1) k with h | h | h
    · simp [h, bwd_fwd]
    · simp [← h]
    · by_cases h' : k = i
      · simp [h']
      · simp [show ¬ i + 1 < k by omega, show k ≠ i + 1 by omega, h', bwd_fwd]
  right_inv := by
    rintro ⟨k, f⟩
    rcases lt_trichotomy (i + 1) k with h | h | h
    · simp [h, fwd_bwd]
    · simp [← h]
    · by_cases h' : k = i
      · simp [h']
      · simp [show ¬ i + 1 < k by omega, show k ≠ i + 1 by omega, h', fwd_bwd]

private theorem move_gt {i k : ℕ} (h : i + 1 < k) (f : FreeGroup ℕ) :
    move i (k, f) = (k, fwd i f) := ite_eq_left h

private theorem move_succ (i : ℕ) (f : FreeGroup ℕ) :
    move i (i + 1, f) = (i, FreeGroup.of i * f) := by
  simp [move]

private theorem move_self (i : ℕ) (f : FreeGroup ℕ) : move i (i, f) = (i + 1, f) := by
  simp [move]

private theorem move_lt {i k : ℕ} (h : k ≤ i) (f : FreeGroup ℕ) :
    move (i + 1) (k, f) = (k, fwd i f) := by
  simp [move, show ¬ i + 1 + 1 < k by omega, show k ≠ i + 1 + 1 by omega,
    show k ≠ i + 1 by omega]

private theorem move_adj (i : ℕ) :
    move i * move (i + 1) * move i = move (i + 1) * move i * move (i + 1) := by
  refine Equiv.ext ?_
  rintro ⟨k, f⟩
  simp only [Equiv.Perm.mul_apply]
  rcases Nat.lt_or_ge k i with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [move_lt (show k ≤ j by omega), move_lt (show k ≤ j + 1 by omega), fwd_adj]
  have g := move_gt (show i + 1 < i + 1 + 1 by omega)
  have l := move_lt (le_refl i)
  obtain rfl | rfl | rfl | h : k = i ∨ k = i + 1 ∨ k = i + 1 + 1 ∨ i + 1 + 1 < k := by omega
  · simp only [move_self, g, l]
  · simp only [move_self, move_succ, g, l, map_mul, fwd_self]
  · simp only [move_succ, g, l, map_mul, fwd_self, fwd_succ]
    congr 1
    group
  · simp only [move_gt h, move_gt (show i + 1 < k by omega), fwd_adj]

private theorem move_far {i j : ℕ} (hij : i + 2 ≤ j) : move i * move j = move j * move i := by
  refine Equiv.ext ?_
  rintro ⟨k, f⟩
  simp only [Equiv.Perm.mul_apply]
  obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  rcases Nat.lt_or_ge k i with h | h
  · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    simp only [move_lt (show k ≤ i by omega), move_lt (show k ≤ j by omega),
      fwd_far (show i + 2 ≤ j by omega)]
  obtain rfl | rfl | h : k = i ∨ k = i + 1 ∨ i + 1 < k := by omega
  · rw [move_lt (by omega), move_self, move_self, move_lt (by omega)]
  · rw [move_lt (by omega), move_succ, move_succ, move_lt (by omega), map_mul,
      fwd_of (by omega) (by omega)]
  rcases Nat.lt_or_ge k (j + 1) with h' | h'
  · simp only [move_lt (show k ≤ j by omega), move_gt h, fwd_far (show i + 2 ≤ j by omega)]
  obtain rfl | rfl | h' : k = j + 1 ∨ k = j + 1 + 1 ∨ j + 1 + 1 < k := by omega
  · simp only [move_self, move_gt h, move_gt (show i + 1 < j + 1 + 1 by omega)]
  · simp only [move_succ, move_gt h, move_gt (show i + 1 < j + 1 by omega), map_mul,
      fwd_of (show j + 1 ≠ i by omega) (show j + 1 ≠ i + 1 by omega)]
  · simp only [move_gt h, move_gt h', fwd_far hij]

variable (m) in
/-- The action of the braid group on pairs of a place and a word in the windings. -/
private def act : Br m →* Equiv.Perm (ℕ × FreeGroup ℕ) :=
  liftBr move (fun i _ => move_adj i) (fun _ _ h _ => move_far h)

private theorem act_s {i : ℕ} (hi : i < m) : act m (s m i) = move i := liftBr_s _ _ _ hi

private theorem act_c : ∀ k ≤ m, ∀ f, act m (c m k) (k, f) = (m, f) :=
  descend (P := fun k => k ≤ m → ∀ f, act m (c m k) (k, f) = (m, f))
    (fun k hk h f => by
      obtain rfl := le_antisymm h hk
      rw [c_of_ge le_rfl, map_one, Equiv.Perm.one_apply])
    fun k hk ih _ f => by
      rw [c_eq, map_mul, Equiv.Perm.mul_apply, act_s hk, move_self, ih hk]

private theorem act_x {k : ℕ} (hk : k < m) (f : FreeGroup ℕ) :
    act m (x m k) (m, f) = (m, FreeGroup.of k * f) := by
  have h : (act m (c m (k + 1)))⁻¹ (m, f) = (k + 1, f) := by
    rw [Equiv.Perm.inv_eq_iff_eq, act_c _ hk]
  rw [x, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, h, Equiv.Perm.mul_apply, pow_two,
    map_mul, Equiv.Perm.mul_apply, act_s hk, move_succ, move_self, act_c _ hk]

private theorem act_X {w : FreeGroup ℕ} (hw : w ∈ good m) :
    ∀ f, act m (X m w) (m, f) = (m, w * f) := by
  induction hw using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨k, hk, rfl⟩ := h
    intro f
    rw [X_of, act_x hk]
  | one => intro f; rw [map_one, map_one, one_mul, Equiv.Perm.one_apply]
  | mul v w _ _ hv hw =>
    intro f
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hw, hv, mul_assoc]
  | inv v _ hv =>
    intro f
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hv, mul_inv_cancel_left]

/-! ## Two conjugates of doubled generators -/

/-- The change of basis that puts the winding around the first two strands together in place of
the winding around the second strand. -/
private def shear : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun k =>
  if k = 1 then FreeGroup.of 0 * FreeGroup.of 1 else FreeGroup.of k

/-- The inverse of `shear`. -/
private def unshear : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun k =>
  if k = 1 then (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 else FreeGroup.of k

private theorem shear_one : shear (FreeGroup.of 1) = FreeGroup.of 0 * FreeGroup.of 1 := by
  simp [shear]

private theorem shear_of {k : ℕ} (h : k ≠ 1) : shear (FreeGroup.of k) = FreeGroup.of k := by
  simp [shear, h]

private theorem unshear_of {k : ℕ} (h : k ≠ 1) : unshear (FreeGroup.of k) = FreeGroup.of k := by
  simp [unshear, h]

private theorem shear_unshear (f : FreeGroup ℕ) : shear (unshear f) = f := by
  refine hom_eq (φ := shear.comp unshear) (ψ := MonoidHom.id _) (fun k => ?_) f
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases h : k = 1
  · subst h
    have : unshear (FreeGroup.of 1) = (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 := by simp [unshear]
    rw [this, map_mul, map_inv, shear_of zero_ne_one, shear_one, inv_mul_cancel_left]
  · rw [unshear_of h, shear_of h]

private theorem unshear_shear (f : FreeGroup ℕ) : unshear (shear f) = f := by
  refine hom_eq (φ := unshear.comp shear) (ψ := MonoidHom.id _) (fun k => ?_) f
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases h : k = 1
  · subst h
    have : unshear (FreeGroup.of 1) = (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 := by simp [unshear]
    rw [shear_one, map_mul, this, unshear_of zero_ne_one, mul_inv_cancel_left]
  · rw [shear_of h, unshear_of h]

private theorem act_twist (hm : 2 ≤ m) (f : FreeGroup ℕ) :
    act m (s m 0 ^ 2) (m, shear f) = (m, shear (twist f)) := by
  have h0 : 0 < m := by omega
  rw [pow_two, map_mul, Equiv.Perm.mul_apply, act_s h0]
  simp only [move_gt (show 0 + 1 < m by omega)]
  congr 1
  refine hom_eq (φ := ((fwd 0).comp (fwd 0)).comp shear) (ψ := shear.comp (twistFun 1))
    (fun k => ?_) f
  simp only [MonoidHom.comp_apply]
  have e1 : fwd 0 (FreeGroup.of 0) = FreeGroup.of 1 := fwd_self 0
  have e2 : fwd 0 (FreeGroup.of 1) = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 :=
    fwd_succ 0
  by_cases h : k = 0
  · subst h
    rw [shear_of zero_ne_one, twistFun_zero, e1, e2]
    simp only [map_mul, map_zpow, shear_one, shear_of zero_ne_one]
    group
  by_cases h' : k = 1
  · subst h'
    rw [twistFun_of 1 one_ne_zero, shear_one]
    simp only [map_mul, map_inv, e1, e2]
    group
  · rw [twistFun_of 1 h, shear_of h', fwd_of h h', fwd_of h h']

private theorem act_twist_zpow (hm : 2 ≤ m) (n : ℤ) (f : FreeGroup ℕ) :
    act m ((s m 0 ^ 2) ^ n) (m, shear f) = (m, shear (twistFun n f)) := by
  induction n using Int.induction_on generalizing f with
  | zero => rw [zpow_zero, map_one, twistFun_zero_apply, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [zpow_add_one, map_mul, Equiv.Perm.mul_apply, act_twist hm, ih, ← twistFun_comp]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, map_mul, map_inv, Equiv.Perm.mul_apply,
      show (act m (s m 0 ^ 2))⁻¹ (m, shear f) = (m, shear (twistFun (-1) f)) from ?_, ih,
      twistFun_comp, sub_eq_add_neg]
    rw [Equiv.Perm.inv_eq_iff_eq, act_twist hm]
    change _ = (m, shear (twistFun 1 _))
    rw [twistFun_comp, show (1 : ℤ) + -1 = 0 from rfl, twistFun_zero_apply]

/-- The windings of the last strand around the first two strands together, and around each of the
others, commute with the first doubled generator. -/
private theorem cj_shear (hm : 2 ≤ m) {f : FreeGroup ℕ} (hf : f ∈ letters pos) :
    cj (X m (shear f)) (dbl 0) = dbl 0 := by
  induction hf using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨k, hk, rfl⟩ := h
    have hk0 : k ≠ 0 := by simpa using hk
    have c2 : cj (c m 2) (dbl 0) = dbl 0 := cj_c 2 le_rfl
    by_cases h1 : k = 1
    · subst h1
      have : X m (shear (FreeGroup.of 1)) =
          c m 2 * ((s m 1 * s m 0) * (s m 0 * s m 1)) * (c m 2)⁻¹ := by
        rw [shear_one, map_mul, X_of, X_of, x, x, c_eq (0 + 1), pow_two, pow_two]
        group
      rw [this, cj_mul, cj_mul, cj_mul, show cj (c m 2)⁻¹ (dbl 0) = dbl 0 by
        conv_lhs => rw [← c2]
        rw [cj_inv_cj], cj_adj (by omega) (by omega) (.inl rfl),
        cj_adj (by omega) (by omega) (.inr rfl), c2]
    · have c3 : cj (c m (k + 1)) (dbl 0) = dbl 0 := cj_c (k + 1) (by omega)
      rw [shear_of h1, X_of, x, cj_mul, cj_mul, show cj (c m (k + 1))⁻¹ (dbl 0) = dbl 0 by
        conv_lhs => rw [← c3]
        rw [cj_inv_cj], pow_two, cj_mul, cj_far (by omega), cj_far (by omega), c3]
  | one => rw [map_one, map_one, cj_one]
  | mul f g _ _ hf hg => rw [map_mul, map_mul, cj_mul, hg, hf]
  | inv f _ hf =>
    conv_lhs => rw [← hf]
    rw [map_inv, map_inv, cj_inv_cj]

private theorem cj_x_xi (k : ℕ) : cj (x m k) (xi m k) = xi m k := by
  rw [x, xi, cj_mul, cj_inv_cj, cj_mul, pow_two, cj_mul, cj_far (by omega), cj_far (by omega)]

private theorem cj_zpow_xi (k : ℕ) (n : ℤ) : cj (x m k ^ n) (xi m k) = xi m k := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, cj_one]
  | succ n ih => rw [zpow_add_one, cj_mul, cj_x_xi, ih]
  | pred n ih =>
    rw [zpow_sub_one, cj_mul]
    conv_lhs => rw [← cj_x_xi, cj_inv_cj]
    exact ih

variable (m) in
/-- The conjugates of the doubled generators. -/
private def doubles : Set (SBr m) := {a | ∃ g : Br m, ∃ i < m, a = cj g (dbl i)}

private theorem doubles_order {a : SBr m} (ha : a ∈ doubles m) (n : ℤ) (h : ret a ^ n = 1) :
    n = 0 := by
  obtain ⟨g, i, hi, rfl⟩ := ha
  let e : Br m →* Multiplicative ℤ :=
    liftBr (fun _ => .ofAdd 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have he : e (s m i) = .ofAdd 1 := liftBr_s _ _ _ hi
  have := congrArg (fun g => (e g).toAdd) h
  simpa [ret_cj, ret_dbl, he] using this

private theorem trichotomy_cj (g : Br m) {a b : SBr m} (h : Trichotomy ret (cj g a) (cj g b)) :
    Trichotomy ret a b := by
  have inj {a b : SBr m} (h : cj g a = cj g b) : a = b := by
    rw [← cj_inv_cj g a, h, cj_inv_cj]
  rcases h with h | ⟨h, h'⟩ | h
  · exact .inl (inj h)
  · refine .inr (.inl ⟨inj ?_, fun k l hkl => h' k l ?_⟩)
    · rw [cj_map_mul, cj_map_mul, h.eq]
    · rw [ret_cj, ret_cj, conj_zpow, conj_zpow, hkl]
  · refine .inr (.inr ?_)
    have : FreeGroup.lift (fun t : Bool => if t then ret (cj g a) else ret (cj g b)) =
        (MulAut.conj g).toMonoidHom.comp
          (FreeGroup.lift (fun t : Bool => if t then ret a else ret b)) := by
      ext t : 1
      cases t <;> simp [ret_cj]
    rw [this] at h
    exact fun w w' hw => h (congrArg (MulAut.conj g) hw)

private theorem ret_cj_X (w : FreeGroup ℕ) (j : ℕ) :
    ret (cj (X m w) (xi m j)) = X m (w * FreeGroup.of j * w⁻¹) := by
  rw [ret_cj, ret_xi, map_mul, map_mul, map_inv, X_of]

private theorem trichotomy_wind (hm : 0 < m) {w : FreeGroup ℕ} (hw : w ∈ good m) {j : ℕ}
    (hj : j < m) : Trichotomy ret (cj (X m w) (xi m j)) (xi m 0) := by
  rcases free_left_left w j 0 with ⟨rfl, n, rfl⟩ | h
  · refine .inl ?_
    rw [map_zpow, X_of, cj_zpow_xi]
  · refine .inr (.inr (free_transport (act m) (fun f => (m, f)) (Prod.mk_right_injective m)
      ?_ ?_ h))
    · intro f
      rw [ret_cj_X, act_X (mul_mem (mul_mem hw (of_good hj)) (inv_mem hw)), Equiv.coe_mulLeft]
    · intro f
      rw [ret_xi, act_x hm, Equiv.coe_mulLeft]

private theorem trichotomy_low (hm : 2 ≤ m) {w : FreeGroup ℕ} (hw : w ∈ good m) {j : ℕ}
    (hj : j < m) (hj1 : j ≠ 1) : Trichotomy ret (cj (X m w) (xi m j)) (dbl 0) := by
  have hwj : w * FreeGroup.of j * w⁻¹ ∈ good m := mul_mem (mul_mem hw (of_good hj)) (inv_mem hw)
  have hsh : w * FreeGroup.of j * w⁻¹ =
      shear (unshear w * FreeGroup.of j * (unshear w)⁻¹) := by
    rw [map_mul, map_mul, map_inv, shear_unshear, shear_of hj1]
  rcases free_left_twist (unshear w) j with ⟨hj0, n, hn⟩ | h
  · refine .inr (.inl ⟨?_, fun k l hkl => ?_⟩)
    · have e1 : cj (X m w) (xi m j) =
          cj (X m (shear (unshear w * FreeGroup.of j ^ n))) (xi m j) := by
        rw [map_mul, shear_unshear, map_zpow, shear_of hj1, map_mul, map_zpow, X_of, cj_mul,
          cj_zpow_xi]
      have e2 : Commute (xi m j) (dbl 0) := by
        have := (dbl_comm (m := m) (show 0 + 2 ≤ j by omega)).symm
        rw [← cj_c (m := m) (k := 0) (j + 1) (by omega), xi, commute_iff_eq, ← cj_map_mul,
          ← cj_map_mul, this.eq]
      rw [e1, ← cj_shear hm hn, commute_iff_eq, ← cj_map_mul, ← cj_map_mul, e2.eq]
    · have := congrArg (fun g => act m g (m, shear 1)) hkl
      simp only [ret_cj_X, ret_dbl, ← map_zpow (X m), act_twist_zpow hm,
        act_X (zpow_mem hwj k)] at this
      rw [map_one, map_one, map_one, Prod.mk.injEq, mul_one, conj_zpow, mul_inv_eq_one,
        mul_eq_left] at this
      by_contra hk
      exact zpow_of_ne_one j hk this.2
  · refine .inr (.inr (free_transport (act m) (fun f => (m, shear f)) ?_ ?_ ?_ h))
    · intro f g hfg
      rw [← unshear_shear f, (Prod.mk.inj hfg).2, unshear_shear]
    · intro f
      rw [ret_cj_X, act_X hwj, hsh, ← map_mul, Equiv.coe_mulLeft]
    · intro f
      rw [ret_dbl, act_twist hm]

private theorem cj_dbl_zero : ∀ i < m, ∃ g : Br m, dbl i = cj g (dbl 0) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨1, (cj_one _).symm⟩
  | succ i ih =>
    intro hi
    obtain ⟨g, hg⟩ := ih (by omega)
    exact ⟨_, by rw [← cj_adj (by omega) hi (.inl rfl), hg, ← cj_mul]⟩

private theorem doubles_trichotomy {a b : SBr m} (ha : a ∈ doubles m) (hb : b ∈ doubles m) :
    Trichotomy ret a b := by
  obtain ⟨g₁, i, hi, rfl⟩ := ha
  obtain ⟨g₂, j, hj, rfl⟩ := hb
  obtain ⟨p, hp⟩ := cj_dbl_zero (m := m) i hi
  obtain ⟨q, hq⟩ := cj_dbl_zero (m := m) (m - 1) (by omega)
  obtain ⟨r, hr⟩ := cj_dbl_zero (m := m) j hj
  have hm : 0 < m := by omega
  have top : xi m (m - 1) = dbl (m - 1) := by
    rw [xi, c_of_ge (by omega), cj_one]
  -- move the second element to the first strands and the first element to the last strands
  obtain ⟨k, hk, y, hy, h, hh, e⟩ := coset ((g₂ * r)⁻¹ * (g₁ * p * q⁻¹))
  obtain ⟨y', hy', l, hl, e'⟩ := cj_low hh (m - 1) (by omega)
  refine trichotomy_cj (c m k * (g₂ * r)⁻¹) ?_
  have ea : cj (c m k * (g₂ * r)⁻¹) (cj g₁ (dbl i)) = cj (y * y') (xi m l) := by
    have h0 : dbl 0 = cj q⁻¹ (xi m (m - 1)) := by rw [top, hq, cj_inv_cj]
    rw [hp, h0, ← cj_mul, ← cj_mul, ← cj_mul, cj_mul y, ← e', ← cj_mul, ← e]
    congr 1
    group
  have eb : cj (c m k * (g₂ * r)⁻¹) (cj g₂ (dbl j)) = cj (c m k) (dbl 0) := by
    rw [hr, ← cj_mul, ← cj_mul]
    congr 1
    group
  rw [ea, eb]
  obtain ⟨w, hw, hwy⟩ := mul_mem hy hy'
  rw [← hwy]
  have c1 : cj (c m 1) (dbl 0) = xi m 0 := rfl
  obtain rfl | rfl | hk2 : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · rw [c_eq, cj_mul, cj_far (by omega), c1]
    exact trichotomy_wind hm hw hl
  · rw [c1]
    exact trichotomy_wind hm hw hl
  rw [cj_c k hk2]
  have hm2 : 2 ≤ m := by omega
  by_cases hl1 : l = 1
  · subst hl1
    refine trichotomy_cj (s m 0)⁻¹ ?_
    obtain ⟨w', hw', hw''⟩ :=
      s_inv_wind (show 0 + 1 < m by omega) (Subgroup.mem_map_of_mem (X m) hw)
    have : cj (s m 0)⁻¹ (cj (X m w) (xi m 1)) = cj (X m w') (xi m 0) := by
      rw [hw'', ← cj_s_xi_self (show 0 + 1 < m by omega), ← cj_mul, ← cj_mul]
    have h0 : cj (s m 0)⁻¹ (dbl 0) = dbl 0 := by
      conv_lhs => rw [← cj_far (m := m) (i := 0) (j := 0) (by omega)]
      rw [cj_inv_cj]
    rw [this, h0]
    exact trichotomy_low hm2 hw' (by omega) zero_ne_one
  · exact trichotomy_low hm2 hw hl hl1

/-! ## The desingularization map -/

private theorem cj_doubles (g : Br m) {a : SBr m} (ha : a ∈ doubles m) : cj g a ∈ doubles m := by
  obtain ⟨h, i, hi, rfl⟩ := ha
  exact ⟨g * h, i, hi, (cj_mul g h _).symm⟩

private theorem incl_mul_prod (g : Br m) (L : List (SBr m)) :
    incl g * L.prod = (L.map (cj g)).prod * incl g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ← ih, cj, mul_assoc, mul_assoc,
      ← mul_assoc (incl g⁻¹), incl_inv_mul, one_mul]

/-- Every singular braid is a product of conjugates of doubled generators and a braid. -/
private theorem exists_doubles (a : SBr m) :
    ∃ L : List (SBr m), (∀ b ∈ L, b ∈ doubles m) ∧ ∃ g : Br m, a = L.prod * incl g := by
  have ha : a ∈ Submonoid.closure (Set.range (PresentedMonoid.of (singularBraidRels m))) := by
    rw [PresentedMonoid.closure_range_of]; trivial
  induction ha using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩, rfl⟩ := h
    · exact ⟨[], by simp, s m i, by rw [incl_s hi, List.prod_nil, one_mul, gen]⟩
    · exact ⟨[], by simp, (s m i)⁻¹, by rw [incl_s_inv hi, List.prod_nil, one_mul, gen]⟩
    · refine ⟨[dbl i], ?_, (s m i)⁻¹, ?_⟩
      · simpa using ⟨1, i, hi, (cj_one _).symm⟩
      · rw [List.prod_singleton, dbl, (s_sing (.inr (.inr rfl))).eq, mul_assoc, incl_mul_inv,
          mul_one, sing, dite_eq_left hi, gen]
  | one => exact ⟨[], by simp, 1, by simp⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨L, hL, g, rfl⟩ := iha
    obtain ⟨L', hL', g', rfl⟩ := ihb
    refine ⟨L ++ L'.map (cj g), ?_, g * g', ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hL d hd
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
        exact cj_doubles g (hL' d' hd')
    · rw [List.prod_append, map_mul, mul_assoc, ← mul_assoc (incl g), incl_mul_prod]
      simp only [mul_assoc]

variable (m) in
/-- The desingularization map. -/
private def desing : SBr m →* MonoidAlgebra ℤ (Br m) := PresentedMonoid.lift
  (fun a => match a with
    | .sig i => MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i)
    | .sigInv i => MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i)⁻¹
    | .tau i => MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i) -
        MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i)⁻¹)
  (by
    have hs (i : Fin m) : CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i = s m i :=
      (s_of_lt i.2).symm
    simp only [hs]
    rintro u v (⟨i, h⟩ | ⟨i, j, hij, h⟩ | ⟨i, j, hij, h⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [map_mul, map_one, FreeMonoid.lift_eval_of]
        rw [← map_mul, mul_inv_cancel, map_one]
      · simp only [map_mul, map_one, FreeMonoid.lift_eval_of]
        rw [← map_mul, inv_mul_cancel, map_one]
      · simp only [map_mul (FreeMonoid.lift _), FreeMonoid.lift_eval_of]
        simp only [mul_sub, sub_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel]
    · have h1 : Commute (s m i) (s m j) := s_far (by omega)
      have h2 := h1.map (MonoidAlgebra.of ℤ (Br m))
      have h3 := h1.inv_right.map (MonoidAlgebra.of ℤ (Br m))
      have h4 := h1.inv_left.map (MonoidAlgebra.of ℤ (Br m))
      have h5 := h1.inv_inv.map (MonoidAlgebra.of ℤ (Br m))
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [map_mul, FreeMonoid.lift_eval_of]
      · exact h2.eq
      · exact (h2.sub_right h3).eq
      · exact ((h2.sub_right h3).sub_left (h4.sub_right h5)).eq
    · have h1 : s m i * s m j * s m i = s m j * s m i * s m j := by
        rcases hij with h | h
        · rw [← h]; exact s_braid (h ▸ j.2)
        · rw [← h]; exact (s_braid (h ▸ i.2)).symm
      have h2 : s m i * s m j * (s m i)⁻¹ = (s m j)⁻¹ * s m i * s m j := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc,
          ← mul_assoc, h1]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [map_mul (FreeMonoid.lift _), FreeMonoid.lift_eval_of]
        simp only [← map_mul, h1]
      · simp only [map_mul (FreeMonoid.lift _), FreeMonoid.lift_eval_of]
        simp only [mul_sub, sub_mul, ← map_mul, h1, h2])

private theorem desing_sig (i : Fin m) : desing m (PresentedMonoid.of _ (.sig i)) =
    MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i) :=
  PresentedMonoid.lift_of _ _

private theorem desing_sigInv (i : Fin m) : desing m (PresentedMonoid.of _ (.sigInv i)) =
    MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i)⁻¹ :=
  PresentedMonoid.lift_of _ _

private theorem desing_tau (i : Fin m) : desing m (PresentedMonoid.of _ (.tau i)) =
    MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i) -
      MonoidAlgebra.of ℤ (Br m) (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i)⁻¹ :=
  PresentedMonoid.lift_of _ _

private theorem desing_incl (g : Br m) : desing m (incl g) = MonoidAlgebra.of ℤ (Br m) g := by
  have : ((desing m).comp incl).toHomUnits = (MonoidAlgebra.of ℤ (Br m)).toHomUnits := by
    refine MonoidHom.eq_of_eqOn_dense closure_s ?_
    rintro _ ⟨i, hi, rfl⟩
    refine Units.ext ?_
    change desing m (incl (s m i)) = MonoidAlgebra.of ℤ (Br m) (s m i)
    rw [incl_s hi, gen, desing_sig, s_of_lt hi]
  exact congrArg Units.val (DFunLike.congr_fun this g)

private theorem desing_doubles {a : SBr m} (ha : a ∈ doubles m) : desing m a = aug (ret a) := by
  obtain ⟨g, i, hi, rfl⟩ := ha
  have h : desing m (dbl i) = aug (s m i ^ 2) := by
    rw [dbl, map_mul, desing_incl, sing, dite_eq_left hi, gen, desing_tau, ← s_of_lt hi, mul_sub,
      ← map_mul, ← map_mul, mul_inv_cancel, map_one, aug, pow_two]
  rw [ret_cj, ret_dbl, cj, map_mul, map_mul, desing_incl, desing_incl, h, aug, aug, mul_sub,
    sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]

private theorem desing_injective : Function.Injective (desing m) := by
  intro a b h
  obtain ⟨L, hL, g, rfl⟩ := exists_doubles a
  obtain ⟨L', hL', g', rfl⟩ := exists_doubles b
  refine prod_eq_of_trichotomy incl ret (doubles m) (fun a ha n hn => doubles_order ha n hn)
    (fun a ha b hb => doubles_trichotomy ha hb) L L' hL hL' g g' ?_
  have key : ∀ M : List (SBr m), (∀ b ∈ M, b ∈ doubles m) →
      desing m M.prod = ((M.map ret).map aug).prod := by
    intro M hM
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a ha => desing_doubles (hM a ha))
  rw [← key L hL, ← key L' hL', ← desing_incl, ← desing_incl, ← map_mul, ← map_mul, h]

end Braids

end

@[expose] public section

/--
Resolved true: Paris proved Birman's conjecture: for every `n` the desingularization map `SBₙ →
ℤ[Bₙ]`, `σᵢ^{±1} ↦ σᵢ^{±1}`, `τᵢ ↦ σᵢ - σᵢ⁻¹`, is injective (so Vassiliev invariants separate
singular braids). Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q
12.23 (Birman's conjecture), https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf;
resolution: L. Paris, The proof of Birman's conjecture on singular braid monoids, Geom. Topol. 8
(2004), 1281-1300, arXiv:math/0306422, Theorem 1.1: "The desingularization map η : SB_n → ℤ[B_n] is
injective", η(σᵢ^{±1}) = σᵢ^{±1}, η(τᵢ) = σᵢ - σᵢ⁻¹, for SB_n with Birman's monoid presentation,
https://arxiv.org/abs/math/0306422.
-/
theorem desingularizationInjective_holds : desingularizationInjective := by
  intro n
  exact ⟨desing (n - 1), desing_sig, desing_sigInv, desing_tau, desing_injective⟩

end

end MathlibExt.GroupTheory.SingularBraidDesingularizationAMR10Problem1223Wanted
