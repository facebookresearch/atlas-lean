/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilColumns

@[expose] public noncomputable section

/-!
# Expansion of sections on an open set of cyclic pencils
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open MvPolynomial Module MathlibExt.RingTheory.Specialisation.Internal

universe u
variable {k K V : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K V]

private theorem limit_or_vanish (ι : Type u) (u z : ι → k) :
    (∃ L : ScalarLimit k ι, L.lim u 1 ∧ L.lim z 1) ∨
    ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ ∀ i, eval ![u i, z i] p = 0 := by
  let g : MvPolynomial (Fin 2) k →ₐ[k] (ι → k) := AlgHom.pi
    (fun i ↦ aeval ![u i, z i])
  let e : MvPolynomial (Fin 2) k →ₐ[k] k := aeval ![1, 1]
  by_cases hg : Function.Injective g
  · left
    obtain ⟨L, hL⟩ := ScalarLimit.exists_of_injective g hg e
    have hg₀ : g (X 0) = u := funext fun i ↦ by change aeval ![u i, z i] (X 0) = _; simp
    have hg₁ : g (X 1) = z := funext fun i ↦ by change aeval ![u i, z i] (X 1) = _; simp
    exact ⟨L, by simpa [hg₀, e] using hL (X 0), by simpa [hg₁, e] using hL (X 1)⟩
  · right
    rw [RingHom.injective_iff_ker_eq_bot] at hg
    obtain ⟨p, hp, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
    refine ⟨p, h0, fun i ↦ ?_⟩
    have he : aeval ![u i, z i] p = 0 := congrFun (show g p = 0 from hp) i
    simpa only [aeval_eq_eval] using he

variable {P D : Submodule k V} [FiniteDimensional k P] [FiniteDimensional k D]
  {b c d e : K} {n : ℕ} {ζ : k}

private theorem vanish_bad (h : Pencil P D b c d e) (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n)
    (s m : ℕ) : ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ ∀ u z : k, z ^ n - 1 ≠ 0 →
      ∀ W : Submodule k (Fin n → V × V), W ≤ ambient D n →
      (∀ v ∈ W, pencilMap ζ u z b c d e v = 0) →
      Set.finrank K (SetLike.coe (W)) = s → finrank k W = m → 0 < s → s < n * finrank K V →
      finrank k P * s ≤ finrank K V * m → eval ![u, z] p = 0 := by
  let Bad := {i : k × k // i.2 ^ n - 1 ≠ 0 ∧
    ∃ W : Submodule k (Fin n → V × V), W ≤ ambient D n ∧
      (∀ v ∈ W, pencilMap ζ i.1 i.2 b c d e v = 0) ∧
      Set.finrank K (SetLike.coe (W)) = s ∧ finrank k W = m ∧
      0 < s ∧ s < n * finrank K V ∧ finrank k P * s ≤ finrank K V * m}
  let u := fun i : Bad ↦ i.val.1
  let z := fun i : Bad ↦ i.val.2
  rcases limit_or_vanish Bad u z with ⟨L, hu, hz⟩ | ⟨p, hp, he⟩
  · choose W hw hW hr hm hs hs' hbad using fun i : Bad ↦ i.property.2
    have : Nonempty Bad := by
      by_contra! hn
      have he : (fun _ : Bad ↦ (1 : k)) = fun _ ↦ 0 := funext fun i ↦ isEmptyElim i
      have h1 := L.const 1
      rw [he] at h1
      exact one_ne_zero (L.unique h1 (L.const 0))
    obtain ⟨i⟩ := this
    exact False.elim (no_bad_pencil h hn hζ hu hz (fun i ↦ i.property.1) W hw hW
      (hs i) (hs' i) hr hm (hbad i))
  · refine ⟨p, hp, fun a b' hb W hw hW hr hm hs hs' hbad ↦ ?_⟩
    exact he ⟨(a, b'), hb, W, hw, hW, hr, hm, hs, hs', hbad⟩

-- Let `k` be algebraically closed, `V` finite-dimensional over `K`, `P` and `D` finite-dimensional
-- over `k` with a `Pencil P D b c d e`, `n > 1` and `ζ` a primitive `n`-th root of unity. There is
-- a nonzero polynomial `p` in two variables such that, whenever `p(u, z) ≠ 0`, every `k`-space `W`
-- of `n`-tuples of pairs of vectors of `D` that is killed by the pencil at `(u, z)` and whose
-- `K`-span has dimension `s` with `0 < s < n · dim_K V` satisfies
-- `dim_K V · dim_k W < dim_k P · s`.
theorem exists_pencil_open (h : Pencil P D b c d e) (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) :
    ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ ∀ u z : k, eval ![u, z] p ≠ 0 →
      ∀ W : Submodule k (Fin n → V × V), (∀ v ∈ W, ∀ i, (v i).1 ∈ D ∧ (v i).2 ∈ D) →
      (∀ v ∈ W, pencilMap ζ u z b c d e v = 0) →
      0 < Set.finrank K (SetLike.coe (W)) → Set.finrank K (SetLike.coe (W)) < n * finrank K V →
      finrank K V * finrank k W < finrank k P * Set.finrank K (SetLike.coe (W)) := by
  classical
  choose p hp he using vanish_bad h hn hζ
  have : FiniteDimensional k (ambient D n) := finite_ambient
  let I := Finset.range (n * finrank K V)
  let J := Finset.range (finrank k (ambient D n) + 1)
  let q := (X 1 ^ n - 1 : MvPolynomial (Fin 2) k)
  have hq : q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ : Fin 2 ↦ (0 : k))) h0
    simp [q, zero_pow (show n ≠ 0 by omega)] at this
  refine ⟨q * ∏ s ∈ I, ∏ m ∈ J, p s m, mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr
    (fun s _ ↦ Finset.prod_ne_zero_iff.mpr (fun m _ ↦ hp s m))), ?_⟩
  intro u z hu W hw hW hs hs'
  have hD : W ≤ ambient D n := fun v hv i _ ↦ hw v hv i
  rw [map_mul, map_prod] at hu
  have hz : z ^ n - 1 ≠ 0 := by simpa [q] using left_ne_zero_of_mul hu
  by_contra! hbad
  have hm : finrank k W ∈ J := Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono hD))
  have hr : Set.finrank K (SetLike.coe (W)) ∈ I := Finset.mem_range.mpr hs'
  apply right_ne_zero_of_mul hu
  apply Finset.prod_eq_zero hr
  rw [map_prod]
  exact Finset.prod_eq_zero hm (he _ _ u z hz W hD hW rfl rfl hs hs' hbad)

end MathlibExt.LinearAlgebra.SectionPencil.Internal
