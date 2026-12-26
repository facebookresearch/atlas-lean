/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bases adapted to a complete flag

A complete flag of a vector space $W$ of finite dimension $n$ over a field $K$ is a chain of
subspaces $0 = V_0 \subseteq V_1 \subseteq \cdots \subseteq V_n = W$ with $\dim V_i = i$,
written here as a monotone family `V : Fin (n + 1) → Submodule K W` with `finrank (V i) = i`.

Choosing a vector of each $V_{i+1}$ outside $V_i$ gives an ordered basis whose first $i$
vectors span $V_i$. In such a basis, the endomorphisms that map every $V_i$ into itself and
induce the identity on every quotient $V_{i+1} / V_i$ are exactly those whose matrix is upper
triangular with all diagonal entries equal to $1$.

## Main results

* `WantedExt.GroupTheory.FlagStabilizersWanted.adaptedBasis_unitriangular`: over
  $\mathbb{F}_p$, a basis adapted to a complete flag exists, and in it the matrices of these
  endomorphisms are exactly the upper unitriangular ones.

## References

* [J. S. Milne, *Group Theory* (Example 5.10, p. 81)][milne2025gt]
-/

public section

namespace WantedExt.GroupTheory.FlagStabilizersWanted

open Module

section Helpers

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Vectors chosen in each step of a complete flag span its terms. -/
private lemma span_image_eq_flag [FiniteDimensional K W] (V : Fin (finrank K W + 1) → Submodule K W)
    (hV : Monotone V) (hdim : ∀ i, finrank K (V i) = i) (v : Fin (finrank K W) → W)
    (hv : ∀ i, v i ∈ V i.succ) (hv' : ∀ i, v i ∉ V i.castSucc) (k : Fin (finrank K W + 1)) :
    Submodule.span K (v '' {j | j.val < k.val}) = V k := by
  induction k using Fin.induction with
  | zero =>
    have hempty : {j : Fin (finrank K W) | j.val < (0 : Fin (finrank K W + 1)).val} = ∅ := by
      ext j
      simp
    rw [hempty, Set.image_empty, Submodule.span_empty, eq_comm, ← Submodule.finrank_eq_zero]
    simpa using hdim 0
  | succ i ih =>
    have hset : {j : Fin (finrank K W) | j.val < i.succ.val} =
        insert i {j | j.val < i.castSucc.val} := by
      ext j
      simp only [Fin.val_succ, Fin.val_castSucc, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Fin.ext_iff]
      omega
    rw [hset, Set.image_insert_eq, Submodule.span_insert, ih]
    have hle : K ∙ v i ⊔ V i.castSucc ≤ V i.succ :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv i))
        (hV (Fin.castSucc_le_succ i))
    have hlt : V i.castSucc < K ∙ v i ⊔ V i.castSucc := by
      refine lt_of_le_of_ne le_sup_right fun h => hv' i ?_
      rw [h]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hrank := Submodule.finrank_lt_finrank_of_lt hlt
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [hdim, Fin.val_succ]
    rw [hdim, Fin.val_castSucc] at hrank
    omega

/-- A complete flag has an adapted basis: its first `i` vectors span the `i`-th term. -/
private lemma exists_basis_flag [FiniteDimensional K W] (V : Fin (finrank K W + 1) → Submodule K W)
    (hV : Monotone V) (hdim : ∀ i, finrank K (V i) = i) :
    ∃ b : Basis (Fin (finrank K W)) K W,
      ∀ i : Fin (finrank K W + 1), V i = Submodule.span K (b '' {j | j.val < i.val}) := by
  have hstep : ∀ i : Fin (finrank K W), V i.castSucc < V i.succ := fun i =>
    Submodule.lt_of_le_of_finrank_lt_finrank (hV (Fin.castSucc_le_succ i)) (by simp [hdim])
  choose v hv hv' using fun i => IsConcreteLE.exists_of_lt (hstep i)
  have hspan := span_image_eq_flag V hV hdim v hv hv'
  have htop : V (Fin.last _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using hdim (Fin.last _))
  have hrange : (⊤ : Submodule K W) ≤ Submodule.span K (Set.range v) := by
    rw [← htop, ← hspan (Fin.last _)]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hrange (by simp), fun i => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank, hspan i]

end Helpers

/-- **The matrices of flag automorphisms acting trivially on successive quotients.** Let $p$ be a
prime and $W$ a finite-dimensional vector space over $\mathbb{F}_p$ of dimension $n$, and let
$0 = V_0 \subseteq V_1 \subseteq \cdots \subseteq V_n = W$ be a complete flag, with
$\dim V_i = i$. Then there is an ordered basis $e_1, \ldots, e_n$ of $W$ such that
$e_1, \ldots, e_i$ span $V_i$ for every $i$. In this basis, a linear endomorphism $f$ of $W$
maps every $V_i$ into itself and induces the identity on every quotient $V_i / V_{i-1}$ exactly
when its matrix is upper triangular with every diagonal entry equal to $1$.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 5, Example 5.10, p. 81, which
constructs such a basis and identifies the matrices in it. -/
theorem adaptedBasis_unitriangular (p : ℕ) [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
    (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) (hV : Monotone V)
    (hdim : ∀ i, finrank (ZMod p) (V i) = i) :
    ∃ b : Basis (Fin (finrank (ZMod p) W)) (ZMod p) W,
      (∀ i : Fin (finrank (ZMod p) W + 1),
        V i = Submodule.span (ZMod p) (b '' {j | j.val < i.val})) ∧
      ∀ f : W →ₗ[ZMod p] W,
        ((∀ i, ∀ v ∈ V i, f v ∈ V i) ∧
          ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ, f v - v ∈ V i.castSucc) ↔
        ((LinearMap.toMatrix b b f).IsUpperTriangular ∧ ∀ i, LinearMap.toMatrix b b f i i = 1) := by
  obtain ⟨b, hb⟩ := exists_basis_flag V hV hdim
  refine ⟨b, hb, fun f => ?_⟩
  have hflag : ∀ k, V k = b.flag k := fun k => by
    rw [hb k, Basis.flag]
    rfl
  have hmem : ∀ (k : Fin (finrank (ZMod p) W + 1)) (x : W),
      x ∈ V k ↔ ∀ j : Fin (finrank (ZMod p) W), k ≤ j.castSucc → b.repr x j = 0 := fun k x => by
    rw [hflag k, Basis.mem_flag_iff_repr_eq_zero]
  have hbasis : ∀ j : Fin (finrank (ZMod p) W), b j ∈ V j.succ := fun j => by
    rw [hflag]
    exact b.self_mem_flag Fin.castSucc_lt_succ
  constructor
  · rintro ⟨hpres, hquot⟩
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [LinearMap.toMatrix_apply]
      have hji' : j.val < i.val := hji
      refine (hmem j.succ (f (b j))).mp (hpres _ _ (hbasis j)) i ?_
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    · rw [LinearMap.toMatrix_apply]
      have h := (hmem i.castSucc _).mp (hquot i (b i) (hbasis i)) i le_rfl
      rwa [map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_eq_same, sub_eq_zero] at h
  · rintro ⟨htri, hdiag⟩
    have hcol : ∀ i j : Fin (finrank (ZMod p) W), j < i → b.repr (f (b j)) i = 0 :=
      fun i j h => by simpa [LinearMap.toMatrix_apply] using htri h
    refine ⟨fun k v hv => ?_, fun i v hv => ?_⟩
    · have hle : V k ≤ (V k).comap f := by
        rw [hb k, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, ← hb k, hmem]
        intro l hl
        refine hcol l j ?_
        rw [Fin.le_def, Fin.val_castSucc] at hl
        rw [Fin.lt_def]
        exact lt_of_lt_of_le hj hl
      exact hle hv
    · have hle : V i.succ ≤ (V i.castSucc).comap (f - LinearMap.id) := by
        rw [hb i.succ, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, hmem]
        intro l hl
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc] at hl
        have hj' : j.val ≤ i.val := by
          have : j.val < i.val + 1 := by simpa [Fin.val_succ] using hj
          omega
        rw [map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_apply]
        rcases eq_or_lt_of_le (le_trans hj' hl) with hjl | hjl
        · have hjl' : j = l := Fin.ext hjl
          subst hjl'
          have hd := hdiag j
          rw [LinearMap.toMatrix_apply] at hd
          simp [hd]
        · have hne : j ≠ l := fun h => (ne_of_lt hjl) (congrArg Fin.val h)
          rw [hcol l j (Fin.lt_def.mpr hjl)]
          simp [hne, Ne.symm hne]
      simpa using hle hv

end WantedExt.GroupTheory.FlagStabilizersWanted
