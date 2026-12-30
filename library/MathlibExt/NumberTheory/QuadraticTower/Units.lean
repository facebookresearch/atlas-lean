/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.NumberTheory.DirichletSUnitTheorem

/-!
# Square classes and norms of units away from a finite set
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset

section Index

variable {A B : Type*} [CommGroup A] [CommGroup B]

def squares (U : Subgroup A) : Subgroup A := U.map (powMonoidHom 2)

theorem mem_squares {U : Subgroup A} {x : A} : x ∈ squares U ↔ ∃ u ∈ U, u ^ 2 = x := Iff.rfl

theorem sq_mem {U : Subgroup A} {x : A} (h : x ∈ U) : x ^ 2 ∈ squares U := ⟨x, h, rfl⟩

theorem squares_le (U : Subgroup A) : squares U ≤ U := by
  rintro _ ⟨x, hx, rfl⟩
  exact U.pow_mem hx 2

private theorem squareIndexAux (M : Type*) [AddCommGroup M] [Module.Finite ℤ M]
    (h : (nsmulAddMonoidHom (α := M) 2).range.relIndex (AddCommGroup.torsion M) = 2) :
    (nsmulAddMonoidHom (α := M) 2).range.index = 2 ^ (finrank ℤ M + 1) := by
  let T := Submodule.torsion ℤ M
  let f := T.mkQ.toAddMonoidHom
  let P := (nsmulAddMonoidHom (α := M) 2).range
  have hf : Function.Surjective f := T.mkQ_surjective
  have hk : f.ker = AddCommGroup.torsion M := by
    rw [← Submodule.torsion_int]
    ext x
    exact Submodule.Quotient.mk_eq_zero T
  have he : P.map f = (nsmulAddMonoidHom (α := M ⧸ T) 2).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨f x, (map_nsmul f 2 x).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hf z
      exact ⟨_, ⟨x, rfl⟩, map_nsmul f 2 x⟩
  have hr := AddSubgroup.index_range_nsmul (M ⧸ T) 2
  rw [← he, AddSubgroup.index_map, AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.index_top,
    mul_one, hk, finrank_quotient_eq_of_le_torsion (show T ≤ _ from le_rfl)] at hr
  change P.index = _
  rw [← AddSubgroup.relIndex_mul_index (show P ≤ P ⊔ AddCommGroup.torsion M from le_sup_left),
    AddSubgroup.relIndex_sup_left, hr, pow_succ, mul_comm]
  exact congrArg (2 ^ finrank ℤ M * ·) h

private theorem squareIndex (U : Subgroup A) [Group.FG U]
    (h : (powMonoidHom (α := U) 2).range.relIndex (CommGroup.torsion U) = 2) :
    (squares U).relIndex U = 2 ^ (finrank ℤ (Additive U) + 1) := by
  have : Module.Finite ℤ (Additive U) := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp inferInstance)
  rw [squares, Subgroup.relIndex, Subgroup.subgroupOf_map_powMonoidHom_eq_range]
  exact squareIndexAux (Additive U) h

theorem normIndexAux (U : Subgroup A) (V : Subgroup B) (i : A →* B) (N : B →* A)
    (hi : U.map i ≤ V) (hN : V.map N ≤ U) (hiN : ∀ x, N (i x) = x ^ 2)
    (hker : ∀ x ∈ V, N x ∈ squares U → x ∈ squares V ⊔ U.map i)
    (hres : (squares U).relIndex (U ⊓ (squares V).comap i) = 2) :
    2 * (squares V).relIndex V * (V.map N).relIndex U = (squares U).relIndex U ^ 2 := by
  have h₁ : squares U ≤ V.map N := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨i x, hi ⟨x, hx, rfl⟩, hiN x⟩
  have h₂ : squares U ≤ U ⊓ (squares V).comap i := by
    refine le_inf (squares_le U) ?_
    rintro _ ⟨x, hx, rfl⟩
    change i (x ^ 2) ∈ squares V
    rw [map_pow]
    exact sq_mem (hi ⟨x, hx, rfl⟩)
  have h₃ := Subgroup.relIndex_mul_relIndex _ _ _ h₂ inf_le_left
  rw [hres, Subgroup.inf_relIndex_left, Subgroup.relIndex_comap] at h₃
  have he : V ⊓ (squares U).comap N = squares V ⊔ U.map i := by
    refine le_antisymm (fun x hx => hker x hx.1 hx.2) (le_inf (sup_le (squares_le V) hi) ?_)
    apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      change N (x ^ 2) ∈ squares U
      rw [map_pow]
      exact sq_mem (hN ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      change N (i x) ∈ squares U
      rw [hiN]
      exact sq_mem hx
  have h₄ := Subgroup.relIndex_mul_relIndex _ _ _
    (show squares V ≤ squares V ⊔ U.map i from le_sup_left) (sup_le (squares_le V) hi)
  rw [Subgroup.relIndex_sup_left, ← he, Subgroup.inf_relIndex_left,
    Subgroup.relIndex_comap] at h₄
  rw [← h₄, ← mul_assoc, h₃, mul_assoc, Subgroup.relIndex_mul_relIndex _ _ _ h₁ hN, sq]

end Index

abbrev PrimeAt (K : Type*) [Field K] := HeightOneSpectrum (𝓞 K)

variable {K : Type*} [Field K] [NumberField K]

abbrev SU (S : Finset (PrimeAt K)) : Subgroup Kˣ := (S : Set (PrimeAt K)).unit K

theorem mem_SU {S : Finset (PrimeAt K)} {x : Kˣ} : x ∈ SU S ↔
    ∀ v : PrimeAt K, v ∉ S → v.valuation K (x : K) = 1 := Iff.rfl

private theorem dim_SU (S : Finset (PrimeAt K)) [IsTotallyReal K] :
    Group.FG (SU S) ∧ finrank ℤ (Additive (SU S)) + 1 = finrank ℚ K + #S := by
  classical
  let e : PrimeAt K ↪ FinitePlace K := ⟨FinitePlace.mk, Function.LeftInverse.injective
    (g := FinitePlace.maximalIdeal) FinitePlace.maximalIdeal_mk⟩
  let T : Finset (Place K) := Finset.univ.disjSum (S.map e)
  have hT : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ T := by
    intro w
    exact Finset.inl_mem_disjSum.mpr (mem_univ w)
  have he : {v : PrimeAt K | Place.finitePlace (FinitePlace.mk v) ∈ T} = (S : Set (PrimeAt K)) := by
    ext v
    change Sum.inr (e v) ∈ Finset.univ.disjSum (S.map e) ↔ v ∈ S
    simp
  have h := dirichlet_sUnit_theorem T hT
  dsimp only at h
  rw [he] at h
  refine ⟨h.1, ?_⟩
  change finrank ℤ (Additive ((S : Set (PrimeAt K)).unit K)) + 1 = _
  rw [h.2.2.1, show #T = finrank ℚ K + #S by
    change #((univ : Finset (InfinitePlace K)).disjSum (S.map e)) = _
    rw [card_disjSum, card_univ, card_map, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.finrank K, IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]]
  have := finrank_pos (R := ℚ) (M := K)
  omega

theorem sqIndex_SU (S : Finset (PrimeAt K)) [IsTotallyReal K] :
    (squares (SU S)).relIndex (SU S) = 2 ^ (finrank ℚ K + #S) := by
  obtain ⟨hfin, hr⟩ := dim_SU S
  rw [← hr]
  apply squareIndex
  let ψ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal
    (Classical.arbitrary (InfinitePlace K)))
  let m : SU S := ⟨-1, by intro v _; simp⟩
  have hm : m ^ 2 = 1 := by ext; change (-1 : K) ^ 2 = 1; norm_num
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨m,
    (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hm⟩), ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hx' := congrArg (fun t : SU S => ψ (t : Kˣ)) hx
    change ψ (((x : Kˣ) : K) ^ 2) = ψ (-1) at hx'
    rw [map_pow, map_neg, map_one] at hx'
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (hx' ▸ sq_nonneg _)
  · intro x hx
    obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hx)
    have hx' := congrArg (fun t : SU S => ψ (t : Kˣ)) hx
    change ψ (((x : Kˣ) : K) ^ n) = ψ 1 at hx'
    rw [map_pow, map_one] at hx'
    have h := (pow_eq_one_iff_of_nonneg (abs_nonneg (ψ (x : Kˣ))) hn.ne').mp
      (by rw [← abs_pow, hx', abs_one])
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h | h
    · right
      have hx1 : x = 1 := Subtype.ext (_root_.Units.ext (ψ.injective (h.trans (map_one ψ).symm)))
      rw [hx1]; exact one_mem _
    · left
      have hxm : x = m := by
        apply Subtype.ext
        apply _root_.Units.ext
        apply ψ.injective
        change ψ (x : Kˣ) = ψ (-1)
        rw [map_neg, map_one, h]
      rw [hxm, ← sq, hm]; exact one_mem _

end NumberField.QuadraticTower.Internal
