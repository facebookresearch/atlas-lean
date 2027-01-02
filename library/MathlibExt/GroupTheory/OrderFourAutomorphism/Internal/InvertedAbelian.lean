/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Fixed points under an abelian group moved by an automorphism of order four

Let `σ` be an automorphism of a finite abelian group `A` with `σ⁴ = 1`, let `A` act on a finite
abelian group `V` of order coprime to `|A|`, and let `φ` be an additive endomorphism of `V` with
`φ⁴ = 1` and `φ (a • v) = σ a • φ v`. If no nonzero vector is fixed by all the elements `a / σ² a`,
then `|V| = |C_V(φ)| ^ 4` (`card_eq_card_norm_pow_four`). In general the vectors fixed by those
elements form a subgroup of index at most `|C_V(φ)| ^ 4`
(`card_le_card_mul_card_fixedPoints_pow_four`). The case of nontrivial `A` of odd order with `σ²`
acting by inversion gives a Frobenius group with complement of order four. In general either order
may be even, but not both.

For the equality case, suppose that no nonzero vector is fixed by all `a / σ² a`. Over a domain
with enough roots of unity, with `A` and `φ` acting linearly, the character projections decompose
`V`. A character fixed by `σ²` is trivial on all `a / σ² a`, so its projection is zero. Every
orbit of occurring characters thus has length four. Projecting onto one eigenspace from each orbit
gives an idempotent whose four conjugates under `φ` sum to the identity, giving the count. To
obtain the scalars, take `N` to be the exponent of `A`. The ring `ℤ[X] / Φ_N` is free of positive
finite rank `r` over `ℤ`, so it acts on `V ^ r`; the count there gives the one for `V`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvertedAbelian

open Finset

section Idempotent

variable {W : Type*} [AddCommGroup W] (φ : W →+ W)

/-- The norm map `1 + φ + φ² + φ³` of an endomorphism `φ`. -/
def normMap : W →+ W := AddMonoidHom.id W + φ + φ.comp φ + φ.comp (φ.comp φ)

/-- The value of the norm map of `φ` at `v`. -/
theorem normMap_apply (v : W) : normMap φ v = v + φ v + φ (φ v) + φ (φ (φ v)) := rfl

/-- If `φ⁴ = 1`, the norms are fixed points. -/
private theorem map_normMap (hφ : ∀ v, φ (φ (φ (φ v))) = v) (v : W) :
    φ (normMap φ v) = normMap φ v := by
  simp only [normMap_apply, map_add, hφ]
  abel

/-- If the abelian group is finite and `φ⁴ = 1`, there are at most as many norms as fixed points of
`φ`. -/
theorem card_normMap_range_le [Finite W] (hφ : ∀ v, φ (φ (φ (φ v))) = v) :
    Nat.card (normMap φ).range ≤ Nat.card {w : W // φ w = w} :=
  Nat.card_le_card_of_injective (fun w => ⟨w.1, by
    obtain ⟨_, v, rfl⟩ := w
    exact map_normMap φ hφ v⟩) fun _ _ h => Subtype.ext
      (congrArg (fun u : {w : W // φ w = w} => u.1) h)

/-- Let `φ⁴ = 1`, and let `P` be an idempotent endomorphism of `W` whose four conjugates by the
powers of `φ` are orthogonal and add up to the identity. Then `Nat.card W` is the fourth power of
the natural cardinality of the image of the norm map, and every fixed point of `φ` is a norm. -/
theorem count_of_idempotent (hφ : ∀ v, φ (φ (φ (φ v))) = v)
    (P : W →+ W) (hP : ∀ w, P (P w) = P w) (h1 : ∀ w, P (φ (P w)) = 0)
    (h2 : ∀ w, P (φ (φ (P w))) = 0) (h3 : ∀ w, P (φ (φ (φ (P w)))) = 0)
    (hsum : ∀ w, P w + φ (P (φ (φ (φ w)))) + φ (φ (P (φ (φ w)))) + φ (φ (φ (P (φ w)))) = w) :
    Nat.card W = Nat.card (normMap φ).range ^ 4 ∧ ∀ w, φ w = w → w ∈ (normMap φ).range := by
  have hfix : ∀ w, φ w = w → normMap φ (P w) = w := fun w hw => by
    have h := hsum w
    simp only [hw] at h
    exact h
  let e₁ : W ≃ P.range × P.range × P.range × P.range :=
    { toFun := fun w =>
        (⟨P w, w, rfl⟩, ⟨P (φ (φ (φ w))), _, rfl⟩, ⟨P (φ (φ w)), _, rfl⟩, ⟨P (φ w), _, rfl⟩)
      invFun := fun u => u.1 + φ u.2.1 + φ (φ u.2.2.1) + φ (φ (φ u.2.2.2))
      left_inv := hsum
      right_inv := by
        rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, ⟨_, c, rfl⟩, ⟨_, d, rfl⟩⟩
        simp only [map_add, hφ, hP, h1, h2, h3, add_zero, zero_add] }
  let e₂ : (normMap φ).range ≃ P.range :=
    { toFun := fun w => ⟨P w.1, w.1, rfl⟩
      invFun := fun u => ⟨normMap φ u, u, rfl⟩
      left_inv := by
        rintro ⟨_, v, rfl⟩
        exact Subtype.ext (hfix _ (map_normMap φ hφ v))
      right_inv := by
        rintro ⟨_, a, rfl⟩
        exact Subtype.ext (by
          simp only [normMap_apply, map_add, hP, h1, h2, h3, add_zero]) }
  refine ⟨?_, fun w hw => ⟨P w, hfix w hw⟩⟩
  rw [Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_prod, Nat.card_prod, Nat.card_prod]
  ring

end Idempotent

section Transversal

/-- **One element in each orbit of four.** Let `s⁴ = 1`, and let `Y` be an `s`-stable finite set
such that `s²` moves every element of `Y`. Some subset `T` of `Y` contains none of `s x`, `s² x`,
`s³ x` for `x ∈ T`, and the sum over `Y` of any function `f` is the sum over `x ∈ T` of the values
of `f` at `x`, `s x`, `s² x` and `s³ x`. -/
private theorem exists_transversal {X M : Type*} [AddCommMonoid M] (s : X → X)
    (hs : ∀ x, s (s (s (s x))) = x) (Y : Finset X) (hY : ∀ x ∈ Y, s x ∈ Y)
    (h2 : ∀ x ∈ Y, s (s x) ≠ x) :
    ∃ T ⊆ Y, (∀ x ∈ T, ∀ y ∈ T, x ≠ s y ∧ x ≠ s (s y) ∧ x ≠ s (s (s y))) ∧
      ∀ f : X → M, ∑ x ∈ Y, f x = ∑ x ∈ T, (f x + f (s x) + f (s (s x)) + f (s (s (s x)))) := by
  classical
  induction Y using Finset.strongInduction with
  | H Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    have hx1 := hY x hx
    have hx2 := hY _ hx1
    have hx3 := hY _ hx2
    have key : ∀ y ∈ Y, s y ≠ y := fun y hy h => h2 y hy (by rw [h, h])
    have key3 : ∀ y ∈ Y, s (s (s y)) ≠ y := fun y hy h => by
      have h' := congrArg s h
      rw [hs] at h'
      exact key y hy h'.symm
    let Z : Finset X := {x, s x, s (s x), s (s (s x))}
    have hZ : ∀ y, y ∈ Z ↔ y = x ∨ y = s x ∨ y = s (s x) ∨ y = s (s (s x)) := fun y => by
      simp [Z]
    have hZY : Z ⊆ Y := fun y hy => by
      rcases (hZ y).1 hy with rfl | rfl | rfl | rfl <;> assumption
    have hZs : ∀ y, s y ∈ Z → y ∈ Z := fun y hy => by
      have hy' : y = s (s (s (s y))) := (hs y).symm
      rw [hZ]
      rcases (hZ _).1 hy with h | h | h | h
      · right; right; right; rw [hy', h]
      · left; rw [hy', h, hs]
      · right; left; rw [hy', h, hs]
      · right; right; left; rw [hy', h, hs]
    have hlt : Y \ Z ⊂ Y := Finset.sdiff_ssubset hZY ⟨x, (hZ x).2 (Or.inl rfl)⟩
    have hYZ : ∀ y ∈ Y \ Z, s y ∈ Y \ Z := fun y hy => by
      rw [mem_sdiff] at hy ⊢
      exact ⟨hY y hy.1, fun h => hy.2 (hZs y h)⟩
    obtain ⟨T, hTY, hT, hsum⟩ := ih (Y \ Z) hlt hYZ fun y hy => h2 y (mem_sdiff.1 hy).1
    have hxT : x ∉ T := fun h => (mem_sdiff.1 (hTY h)).2 ((hZ x).2 (Or.inl rfl))
    refine ⟨insert x T, insert_subset hx fun y hy => (mem_sdiff.1 (hTY hy)).1, ?_, fun f => ?_⟩
    · intro y hy z hz
      rcases mem_insert.1 hy with rfl | hyT <;> rcases mem_insert.1 hz with rfl | hzT
      · exact ⟨(key _ hx).symm, (h2 _ hx).symm, (key3 _ hx).symm⟩
      · have z1 := hYZ z (hTY hzT)
        have z2 := hYZ _ z1
        have z3 := hYZ _ z2
        exact ⟨fun h => (mem_sdiff.1 z1).2 (h ▸ (hZ y).2 (Or.inl rfl)),
          fun h => (mem_sdiff.1 z2).2 (h ▸ (hZ y).2 (Or.inl rfl)),
          fun h => (mem_sdiff.1 z3).2 (h ▸ (hZ y).2 (Or.inl rfl))⟩
      · have hyZ := (mem_sdiff.1 (hTY hyT)).2
        exact ⟨fun h => hyZ ((hZ y).2 (Or.inr (Or.inl h))),
          fun h => hyZ ((hZ y).2 (Or.inr (Or.inr (Or.inl h)))),
          fun h => hyZ ((hZ y).2 (Or.inr (Or.inr (Or.inr h))))⟩
      · exact hT y hyT z hzT
    · rw [sum_insert hxT, ← hsum f, ← Finset.sum_sdiff hZY, add_comm]
      congr 1
      have d1 : x ∉ ({s x, s (s x), s (s (s x))} : Finset X) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(key _ hx).symm, (h2 _ hx).symm, (key3 _ hx).symm⟩
      have d2 : s x ∉ ({s (s x), s (s (s x))} : Finset X) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(key _ hx1).symm, (h2 _ hx1).symm⟩
      have d3 : s (s x) ∉ ({s (s (s x))} : Finset X) := by
        simp only [mem_singleton]
        exact (key _ hx2).symm
      rw [show Z = insert x (insert (s x) (insert (s (s x)) {s (s (s x))})) from rfl,
        sum_insert d1, sum_insert d2, sum_insert d3, sum_singleton]
      simp only [add_assoc]

end Transversal

section Characters

variable {A R W : Type*} [CommGroup A] [Fintype A] [CommRing R] [AddCommGroup W] [Module R W]
  [DistribMulAction A W]

/-- For a finite abelian group `A` acting on an `R`-module and a character `χ` of `A` with values in
the units of `R`, the map `w ↦ ∑ a, χ(a⁻¹) • a • w`. -/
def charSum (χ : A →* Rˣ) : W →+ W where
  toFun w := ∑ a : A, ((χ a⁻¹ : Rˣ) : R) • a • w
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

/-- For a finite abelian group `A`, the value of `charSum χ` at `w` is `∑ a, χ(a⁻¹) • a • w`. -/
theorem charSum_apply (χ : A →* Rˣ) (w : W) :
    charSum χ w = ∑ a : A, ((χ a⁻¹ : Rˣ) : R) • a • w := rfl

/-- When the action of the finite abelian group `A` commutes with scalars, `charSum χ w` belongs
to the `χ`-eigenspace. -/
theorem smul_charSum [SMulCommClass A R W] (χ : A →* Rˣ) (a : A) (w : W) :
    a • charSum χ w = ((χ a : Rˣ) : R) • charSum χ w := by
  rw [charSum_apply, Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
  have h : ((χ a : Rˣ) : R) * ((χ (a * b)⁻¹ : Rˣ) : R) = ((χ b⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, ← map_mul, mul_inv, mul_inv_cancel_left]
  rw [Equiv.coe_mulLeft, smul_smul (χ a : R), h, smul_comm a, mul_smul]

/-- Over a domain, for a finite abelian group `A` and `w` in the `ψ`-eigenspace, `charSum χ w` is
zero for `χ ≠ ψ` and is `|A|` times `w` for `χ = ψ`. -/
theorem charSum_of_eigen [IsDomain R] {χ ψ : A →* Rˣ} {w : W}
    (hw : ∀ a : A, a • w = ((ψ a : Rˣ) : R) • w) :
    (χ ≠ ψ → charSum χ w = 0) ∧ (χ = ψ → charSum χ w = Nat.card A • w) := by
  have h : charSum χ w = (∑ a : A, ((Units.coeHom R).comp (χ⁻¹ * ψ)) a) • w := by
    rw [charSum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw, smul_smul]
    simp
  refine ⟨fun hne => ?_, fun he => ?_⟩
  · rw [h, sum_hom_units_eq_zero, zero_smul]
    intro h1
    apply hne
    ext a
    have h2 := DFunLike.congr_fun h1 a
    have h3 : (χ a)⁻¹ * ψ a = 1 := Units.ext (by simpa using h2)
    rw [inv_mul_eq_one.mp h3]
  · subst he
    rw [h, ← Nat.cast_smul_eq_nsmul R]
    simp [Nat.card_eq_fintype_card]

/-- Over a domain with enough roots of unity for the exponent of the finite abelian group `A`, the
values `charSum χ w`, for all characters `χ` of `A`, add up to `|A|` times `w`. -/
theorem sum_charSum [IsDomain R] [HasEnoughRootsOfUnity R (Monoid.exponent A)]
    [Fintype (A →* Rˣ)] (w : W) : ∑ χ : A →* Rˣ, charSum χ w = Nat.card A • w := by
  simp only [charSum_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (1 : A)]
  · simp only [inv_one, map_one, Units.val_one, one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · intro a _ ha
    rw [← Finset.sum_smul]
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A R
      (a := a⁻¹) (inv_ne_one.mpr ha)
    let ev : (A →* Rˣ) →* R := (Units.coeHom R).comp (MonoidHom.eval a⁻¹)
    have hev : ev ≠ 1 := fun h => hχ (Units.ext (by simpa [ev] using DFunLike.congr_fun h χ))
    rw [show (∑ χ : A →* Rˣ, ((χ a⁻¹ : Rˣ) : R)) = ∑ χ : A →* Rˣ, ev χ from rfl,
      sum_hom_units_eq_zero ev hev, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Let `A` be a finite abelian group, `σ` an automorphism of `A` and `φ` a linear map with
`φ (a • w) = σ a • φ w`. Then `φ` maps `charSum χ w` to `charSum (χ ∘ σ⁻¹) (φ w)`. -/
theorem map_charSum (σ : A ≃* A) (φ : W →+ W)
    (hc : ∀ (a : A) (w : W), φ (a • w) = σ a • φ w)
    (hR : ∀ (r : R) (w : W), φ (r • w) = r • φ w) (χ : A →* Rˣ) (w : W) :
    φ (charSum χ w) = charSum (χ.comp σ.symm.toMonoidHom) (φ w) := by
  rw [charSum_apply, charSum_apply, map_sum]
  refine Fintype.sum_equiv σ.toEquiv _ _ fun a => ?_
  rw [hR, hc]
  simp

omit [Fintype A] in
/-- If `σ⁴ = 1`, composing a character four times with `σ⁻¹` gives the character back. -/
theorem comp_symm_four {σ : A ≃* A} (hσ : ∀ a, σ (σ (σ (σ a))) = a) (χ : A →* Rˣ) :
    (((χ.comp σ.symm.toMonoidHom).comp σ.symm.toMonoidHom).comp σ.symm.toMonoidHom).comp
      σ.symm.toMonoidHom = χ := MonoidHom.ext fun a => by
  refine congrArg χ (?_ : σ.symm (σ.symm (σ.symm (σ.symm a))) = a)
  rw [MulEquiv.symm_apply_eq, MulEquiv.symm_apply_eq, MulEquiv.symm_apply_eq,
    MulEquiv.symm_apply_eq, hσ]

omit [Fintype A] in
/-- **Counting norms.** Let a finite abelian group `A` act linearly over a domain with enough
roots for its exponent, with `m` inverse to `|A|` on `W`. Suppose `σ⁴ = φ⁴ = 1`, `φ` is linear and
compatible with `σ`, and only zero is fixed by every `a / σ² a`. Then `Nat.card W` is the fourth
power of the natural cardinality of the norm image, and every fixed vector is a norm. -/
private theorem count_of_roots [Finite A] [SMulCommClass A R W] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent A)] (m : ℤ)
    (hm : ∀ w : W, m • Nat.card A • w = w) (σ : A ≃* A) (hσ : ∀ a, σ (σ (σ (σ a))) = a)
    (hfix : ∀ w : W, (∀ a : A, (a / σ (σ a)) • w = w) → w = 0) (φ : W →+ W)
    (hφ : ∀ w, φ (φ (φ (φ w))) = w) (hc : ∀ (a : A) (w : W), φ (a • w) = σ a • φ w)
    (hR : ∀ (r : R) (w : W), φ (r • w) = r • φ w) :
    Nat.card W = Nat.card (normMap φ).range ^ 4 ∧ ∀ w, φ w = w → w ∈ (normMap φ).range := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (A →* Rˣ)
  let s : (A →* Rˣ) → (A →* Rˣ) := fun χ => χ.comp σ.symm.toMonoidHom
  have hs : ∀ χ, s (s (s (s χ))) = χ := comp_symm_four hσ
  let Y : Finset (A →* Rˣ) := univ.filter fun χ => s (s χ) ≠ χ
  have hY1 : ∀ χ, χ ∈ Y ↔ s (s χ) ≠ χ := fun χ => by simp [Y]
  have hY : ∀ χ ∈ Y, s χ ∈ Y := fun χ hχ => by
    rw [hY1] at hχ ⊢
    intro h
    have h' := congrArg (fun ψ => s (s (s ψ))) h
    simp only [hs] at h'
    exact hχ h'
  have h2 : ∀ χ ∈ Y, s (s χ) ≠ χ := fun χ => (hY1 χ).1
  obtain ⟨T, -, hT, hsumT⟩ := exists_transversal (M := W) s hs Y hY h2
  -- the action of `φ` and orthogonality
  have hmap : ∀ (χ : A →* Rˣ) (w : W), φ (charSum χ w) = charSum (s χ) (φ w) :=
    map_charSum σ φ hc hR
  have horth : ∀ (χ ψ : A →* Rˣ) (w : W), χ ≠ ψ → charSum χ (charSum ψ w) = 0 :=
    fun χ ψ w h => (charSum_of_eigen fun a => smul_charSum ψ a w).1 h
  have hself : ∀ (χ : A →* Rˣ) (w : W),
      charSum χ (charSum χ w) = Nat.card A • charSum χ w :=
    fun χ w => (charSum_of_eigen fun a => smul_charSum χ a w).2 rfl
  have hone : ∀ (χ : A →* Rˣ) (w : W), χ ∉ Y → charSum χ w = 0 := fun χ w hχ => by
    rw [hY1, not_not] at hχ
    refine hfix _ fun a => ?_
    have h : χ a = χ (σ (σ a)) := by
      have h' := DFunLike.congr_fun hχ (σ (σ a))
      change χ (σ.symm (σ.symm (σ (σ a)))) = _ at h'
      rwa [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at h'
    rw [smul_charSum, map_div, ← h, div_self', Units.val_one, one_smul]
  let P : W →+ W :=
    { toFun := fun w => m • ∑ χ ∈ T, charSum χ w
      map_zero' := by simp
      map_add' := fun x y => by simp [Finset.sum_add_distrib, smul_add] }
  have hPdef : ∀ w, P w = m • ∑ χ ∈ T, charSum χ w := fun w => rfl
  have hzero : ∀ g : (A →* Rˣ) → (A →* Rˣ), (∀ χ ∈ T, ∀ ψ ∈ T, χ ≠ g ψ) → ∀ w : W,
      m • ∑ χ ∈ T, charSum χ (m • ∑ ψ ∈ T, charSum (g ψ) w) = 0 := fun g hg w => by
    rw [Finset.sum_eq_zero, smul_zero]
    intro χ hχ
    rw [map_zsmul, map_sum, Finset.sum_eq_zero, smul_zero]
    exact fun ψ hψ => horth _ _ _ (hg χ hχ ψ hψ)
  refine count_of_idempotent φ hφ P (fun w => ?_) (fun w => ?_)
    (fun w => ?_) (fun w => ?_) fun w => ?_
  · rw [hPdef (P w), hPdef w]
    congr 1
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [map_zsmul, map_sum, Finset.sum_eq_single χ (fun ψ _ hne => horth _ _ _ hne.symm)
      (fun h => absurd hχ h), hself, hm]
  · rw [hPdef (φ (P w)), hPdef w, map_zsmul, map_sum]
    simp only [hmap]
    exact hzero s (fun χ hχ ψ hψ => (hT χ hχ ψ hψ).1) _
  · rw [hPdef (φ (φ (P w))), hPdef w, map_zsmul, map_sum, map_zsmul, map_sum]
    simp only [hmap]
    exact hzero (fun ψ => s (s ψ)) (fun χ hχ ψ hψ => (hT χ hχ ψ hψ).2.1) _
  · rw [hPdef (φ (φ (φ (P w)))), hPdef w, map_zsmul, map_sum, map_zsmul, map_sum, map_zsmul,
      map_sum]
    simp only [hmap]
    exact hzero (fun ψ => s (s (s ψ))) (fun χ hχ ψ hψ => (hT χ hχ ψ hψ).2.2) _
  · simp only [hPdef, map_zsmul, map_sum, hmap, hφ]
    rw [← smul_add, ← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← hsumT fun χ => charSum χ w]
    rw [Finset.sum_subset (Finset.subset_univ Y) fun χ _ hχ => hone χ w hχ, sum_charSum, hm]

end Characters

section Extension

/-- For `N ≠ 0`, if `ℤ[X] / Φ_N` is a domain, it has enough `N`-th roots of unity. -/
private theorem hasEnoughRootsOfUnity_adjoinRoot (N : ℕ) [NeZero N]
    [IsDomain (AdjoinRoot (Polynomial.cyclotomic N ℤ))] :
    HasEnoughRootsOfUnity (AdjoinRoot (Polynomial.cyclotomic N ℤ)) N := by
  have hdeg : (Polynomial.cyclotomic N ℤ).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have : NeZero ((N : ℕ) : AdjoinRoot (Polynomial.cyclotomic N ℤ)) := ⟨fun h => by
    have h' : AdjoinRoot.of (Polynomial.cyclotomic N ℤ) (N : ℤ) =
        AdjoinRoot.of (Polynomial.cyclotomic N ℤ) 0 := by simpa using h
    exact NeZero.ne N (by exact_mod_cast AdjoinRoot.of.injective_of_degree_ne_zero hdeg h')⟩
  refine ⟨⟨AdjoinRoot.root _, Polynomial.isRoot_cyclotomic_iff.mp ?_⟩, inferInstance⟩
  have h := AdjoinRoot.isRoot_root (Polynomial.cyclotomic N ℤ)
  rwa [Polynomial.map_cyclotomic] at h

variable {A V : Type*} [CommGroup A] [Finite A] [AddCommGroup V] [DistribMulAction A V]

omit [DistribMulAction A V] in
/-- **Extension of scalars.** For `n ≠ 0`, some domain `R` with enough `n`-th roots of unity acts
on a positive finite power of the abelian group `V`, with endomorphisms of `V` acting
componentwise by `R`-linear maps. -/
theorem exists_scalar_extension (V : Type*) [AddCommGroup V] (n : ℕ) [NeZero n] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : HasEnoughRootsOfUnity R n) (k : ℕ)
      (_ : NeZero k) (_ : Module R (Fin k → V)), ∀ (φ : V →+ V) (r : R) (w : Fin k → V),
        φ.compLeft (Fin k) (r • w) = r • φ.compLeft (Fin k) w := by
  classical
  have hpos : 0 < n := NeZero.pos n
  have hdom : IsDomain (AdjoinRoot (Polynomial.cyclotomic n ℤ)) :=
    AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible hpos).prime
  let k := (Polynomial.cyclotomic n ℤ).natDegree
  have hk : NeZero k := ⟨by
    change (Polynomial.cyclotomic n ℤ).natDegree ≠ 0
    rw [Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hpos).ne'⟩
  let b : Module.Basis (Fin k) ℤ (AdjoinRoot (Polynomial.cyclotomic n ℤ)) :=
    AdjoinRoot.powerBasisAux' (Polynomial.cyclotomic.monic n ℤ)
  let _ : Module (Matrix (Fin k) (Fin k) ℤ) (Fin k → V) := Matrix.Module.matrixModule
  let hM : Module (AdjoinRoot (Polynomial.cyclotomic n ℤ)) (Fin k → V) :=
    Module.compHom (Fin k → V) (Algebra.leftMulMatrix b).toRingHom
  have hsmul : ∀ (r : AdjoinRoot (Polynomial.cyclotomic n ℤ)) (w : Fin k → V) (i : Fin k),
      (r • w) i = ∑ j, Algebra.leftMulMatrix b r i j • w j := fun r w i => rfl
  refine ⟨_, inferInstance, hdom, hasEnoughRootsOfUnity_adjoinRoot n, k, hk, hM, fun φ r w =>
    funext fun i => ?_⟩
  change φ ((r • w) i) = (r • φ.compLeft (Fin k) w) i
  rw [hsmul, hsmul, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul φ _ _

omit [DistribMulAction A V] in
/-- The number of norms of `φ` acting componentwise on `Fin k → V` is the `k`-th power of the number
of norms of `φ` on `V`, as natural numbers. -/
theorem card_range_normMap_compLeft (φ : V →+ V) (k : ℕ) :
    Nat.card (normMap (φ.compLeft (Fin k))).range = Nat.card (normMap φ).range ^ k := by
  have hnorm : ∀ (w : Fin k → V) (i : Fin k),
      normMap (φ.compLeft (Fin k)) w i = normMap φ (w i) := fun w i => rfl
  let e : (normMap (φ.compLeft (Fin k))).range ≃ (Fin k → (normMap φ).range) :=
    { toFun := fun w i => ⟨w.1 i, by
        obtain ⟨_, z, rfl⟩ := w
        exact ⟨z i, (hnorm z i).symm⟩⟩
      invFun := fun g => ⟨fun i => (g i).1, by
        choose z hz using fun i => (g i).2
        exact ⟨z, funext fun i => (hnorm z i).trans (hz i)⟩⟩
      left_inv := fun w => rfl
      right_inv := fun g => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- **Norms under an abelian group moved by an automorphism of order four.** Let a finite abelian
group `A` act on an abelian group `V` with `|A|` coprime to `Nat.card V`, compatibly with an
automorphism `σ` of `A` and an endomorphism `φ` of `V`, where `σ⁴ = 1` and `φ⁴ = 1`. If no nonzero
vector is fixed by all the elements `a / σ² a`, then `Nat.card V` is the fourth power of the number
of norms `v + φ v + φ² v + φ³ v`, as a natural number, and every fixed point of `φ` is a norm. -/
private theorem card_eq_card_norm_pow_four (hcop : (Nat.card A).Coprime (Nat.card V))
    (σ : A ≃* A) (hσ : ∀ a, σ (σ (σ (σ a))) = a)
    (hfix : ∀ v : V, (∀ a : A, (a / σ (σ a)) • v = v) → v = 0) (φ : V →+ V)
    (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (a : A) (v : V), φ (a • v) = σ a • φ v) :
    Nat.card V = Nat.card (normMap φ).range ^ 4 ∧ ∀ v, φ v = v → v ∈ (normMap φ).range := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨R, _, _, _, k, hk, _, hR⟩ := exists_scalar_extension V (Monoid.exponent A)
  have : SMulCommClass A R (Fin k → V) :=
    ⟨fun a r w => hR (DistribSMul.toAddMonoidHom V a) r w⟩
  obtain ⟨h, h'⟩ := count_of_roots (R := R) (W := Fin k → V)
    ((Nat.card V).gcdB (Nat.card A))
    (fun w => funext fun i => (nsmulCoprime hcop.symm).symm_apply_apply (w i)) σ hσ
    (fun w hw => funext fun i => hfix _ fun a => congrFun (hw a) i) (φ.compLeft (Fin k))
    (fun w => funext fun i => hφ (w i)) (fun a w => funext fun i => hc a (w i)) (hR φ)
  rw [card_range_normMap_compLeft, Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm, pow_mul] at h
  refine ⟨Nat.pow_left_injective hk.ne h, fun v hv => ?_⟩
  obtain ⟨z, hz⟩ := h' (fun _ => v) (funext fun _ => hv)
  exact ⟨z 0, congrFun hz 0⟩

/-- **The vectors fixed by the displacements have small index,** in terms of norms. Let a finite
abelian group `A` act on a finite abelian group `V` of coprime order, compatibly with an
automorphism `σ` of `A` and an endomorphism `φ` of `V`, where `σ⁴ = 1` and `φ⁴ = 1`. The vectors
fixed by all the elements `a / σ² a` have index in `V` at most the fourth power of the number of
norms `v + φ v + φ² v + φ³ v`. -/
theorem card_le_card_mul_card_norm_pow_four [Finite V]
    (hcop : (Nat.card A).Coprime (Nat.card V)) (σ : A ≃* A) (hσ : ∀ a, σ (σ (σ (σ a))) = a)
    (φ : V →+ V) (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (a : A) (v : V), φ (a • v) = σ a • φ v) :
    Nat.card V ≤ Nat.card {v : V // ∀ a : A, (a / σ (σ a)) • v = v} *
      Nat.card (normMap φ).range ^ 4 := by
  have := Fintype.ofFinite A
  -- the sum of the translates by the displacements
  let T : V →+ V :=
    { toFun := fun v => ∑ a : A, (a / σ (σ a)) • v
      map_zero' := by simp
      map_add' := fun x y => by simp [Finset.sum_add_distrib] }
  have hT : ∀ v, T v = ∑ a : A, (a / σ (σ a)) • v := fun v => rfl
  have hTfix : ∀ v (b : A), (b / σ (σ b)) • T v = T v := fun v b => by
    rw [hT, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_
    rw [smul_smul, Equiv.coe_mulLeft, map_mul, map_mul, mul_div_mul_comm]
  have hTsmul : ∀ (b : A) v, T (b • v) = b • T v := fun b v => by
    rw [hT, hT, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, smul_smul, mul_comm]
  have hTφ : ∀ v, φ (T v) = T (φ v) := fun v => by
    rw [hT, hT, map_sum]
    exact Fintype.sum_equiv σ.toEquiv _ _ fun a => by simp [hc]
  -- on its kernel the exact count applies
  let _ : DistribMulAction A T.ker :=
    { smul := fun a x => ⟨a • x.1, by rw [AddMonoidHom.mem_ker, hTsmul, x.2, smul_zero]⟩
      one_smul := fun x => Subtype.ext (one_smul A x.1)
      mul_smul := fun a b x => Subtype.ext (mul_smul a b x.1)
      smul_zero := fun a => Subtype.ext (smul_zero a)
      smul_add := fun a x y => Subtype.ext (smul_add a x.1 y.1) }
  let ψ : T.ker →+ T.ker :=
    { toFun := fun x => ⟨φ x.1, by rw [AddMonoidHom.mem_ker, ← hTφ, x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1) }
  have hK := (card_eq_card_norm_pow_four (V := T.ker)
    (Nat.Coprime.coprime_dvd_right (AddSubgroup.card_addSubgroup_dvd_card T.ker) hcop) σ hσ
    (fun x hx => Subtype.ext (by
      have hx' : ∀ a : A, (a / σ (σ a)) • x.1 = x.1 := fun a => congrArg Subtype.val (hx a)
      have h1 : T x.1 = Nat.card A • x.1 := by
        simp only [hT, hx', Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
      have h2 : (Nat.card V).gcdB (Nat.card A) • Nat.card A • x.1 = x.1 :=
        (nsmulCoprime hcop.symm).symm_apply_apply x.1
      rw [← h1, x.2, smul_zero] at h2
      exact h2.symm))
    ψ (fun x => Subtype.ext (hφ x.1)) fun a x => Subtype.ext (hc a x.1)).1
  have hle : Nat.card (normMap ψ).range ≤ Nat.card (normMap φ).range :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1.1, by
      obtain ⟨_, z, rfl⟩ := x
      exact ⟨z.1, rfl⟩⟩) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : (normMap φ).range => t.1) h))
  have hran : Nat.card T.range ≤ Nat.card {v : V // ∀ a : A, (a / σ (σ a)) • v = v} :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1, by
      obtain ⟨_, v, rfl⟩ := x
      exact hTfix v⟩) fun x y h => Subtype.ext
        (congrArg (fun t : {v : V // ∀ a : A, (a / σ (σ a)) • v = v} => t.1) h)
  rw [← AddSubgroup.card_ker_mul_card_range T, mul_comm, hK]
  exact Nat.mul_le_mul hran (Nat.pow_le_pow_left hle 4)

/-- **The vectors fixed by the displacements have small index.** Let a finite abelian group `A` act
on a finite abelian group `V` of coprime order, compatibly with an automorphism `σ` of `A` and an
endomorphism `φ` of `V`, where `σ⁴ = 1` and `φ⁴ = 1`. The vectors fixed by all the elements
`a / σ² a` have index in `V` at most `|C_V(φ)| ^ 4`. -/
theorem card_le_card_mul_card_fixedPoints_pow_four [Finite V]
    (hcop : (Nat.card A).Coprime (Nat.card V)) (σ : A ≃* A) (hσ : ∀ a, σ (σ (σ (σ a))) = a)
    (φ : V →+ V) (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (a : A) (v : V), φ (a • v) = σ a • φ v) :
    Nat.card V ≤ Nat.card {v : V // ∀ a : A, (a / σ (σ a)) • v = v} *
      Nat.card {v : V // φ v = v} ^ 4 := by
  exact (card_le_card_mul_card_norm_pow_four hcop σ hσ φ hφ hc).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_normMap_range_le φ hφ) 4))

end Extension

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvertedAbelian
