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

/-- Each step of a complete flag is a strict inclusion. -/
private lemma flag_castSucc_lt_succ (V : Fin (finrank K W + 1) → Submodule K W)
    (hV : Monotone V) (hdim : ∀ i, finrank K (V i) = i) (i : Fin (finrank K W)) :
    V i.castSucc < V i.succ := by
  refine lt_of_le_of_ne (hV (Fin.castSucc_le_succ i)) fun h => ?_
  have h' := congrArg (fun S : Submodule K W => finrank K S) h
  simp only [hdim, Fin.val_castSucc, Fin.val_succ] at h'
  omega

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
  have hstep := flag_castSucc_lt_succ V hV hdim
  choose v hv hv' using fun i => IsConcreteLE.exists_of_lt (hstep i)
  have hspan := span_image_eq_flag V hV hdim v hv hv'
  have htop : V (Fin.last _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using hdim (Fin.last _))
  have hrange : (⊤ : Submodule K W) ≤ Submodule.span K (Set.range v) := by
    rw [← htop, ← hspan (Fin.last _)]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hrange (by simp), fun i => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank, hspan i]

/-- A vector lies in the span of an initial segment of a basis when its coordinates vanish past
that segment. -/
private lemma mem_span_image_iff {n : ℕ} (b : Basis (Fin n) K W) (k : ℕ) (x : W) :
    x ∈ Submodule.span K (b '' {j | j.val < k}) ↔ ∀ j, b.repr x j ≠ 0 → j.val < k := by
  rw [Basis.mem_span_image]
  exact ⟨fun h j hj => h (Finsupp.mem_support_iff.mpr hj),
    fun h j hj => h j (Finsupp.mem_support_iff.mp hj)⟩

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
  have hmem : ∀ (k : Fin (finrank (ZMod p) W + 1)) (x : W),
      x ∈ V k ↔ ∀ j, b.repr x j ≠ 0 → j.val < k.val := fun k x => by
    rw [hb k, mem_span_image_iff]
  have hbasis : ∀ j : Fin (finrank (ZMod p) W), b j ∈ V j.succ := fun j => by
    rw [hmem]
    intro l hl
    rw [Basis.repr_self, Finsupp.single_apply] at hl
    split_ifs at hl with h
    · simp [← h]
    · exact absurd rfl hl
  constructor
  · rintro ⟨hpres, hquot⟩
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [LinearMap.toMatrix_apply]
      by_contra hne
      have h := (hmem j.succ (f (b j))).mp (hpres _ _ (hbasis j)) i hne
      have hji' : j.val < i.val := hji
      rw [Fin.val_succ] at h
      omega
    · rw [LinearMap.toMatrix_apply]
      have h := (hmem i.castSucc _).mp (hquot i (b i) (hbasis i)) i
      rw [map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_eq_same,
        Fin.val_castSucc] at h
      by_contra hne
      exact absurd (h (sub_ne_zero.mpr hne)) (lt_irrefl _)
  · rintro ⟨htri, hdiag⟩
    have hcol : ∀ i j : Fin (finrank (ZMod p) W), b.repr (f (b j)) i ≠ 0 → i ≤ j :=
      fun i j h => by
        by_contra hlt
        exact h (by simpa [LinearMap.toMatrix_apply] using htri (not_le.mp hlt))
    refine ⟨fun k v hv => ?_, fun i v hv => ?_⟩
    · rw [hb k] at hv ⊢
      refine Submodule.span_induction (p := fun v _ => f v ∈ Submodule.span (ZMod p)
        (b '' {j | j.val < k.val})) ?_ (by simp) (fun x y _ _ hx hy => ?_)
        (fun a x _ hx => ?_) hv
      · rintro _ ⟨j, hj, rfl⟩
        rw [mem_span_image_iff]
        intro l hl
        exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (hcol l j hl)) hj
      · rw [map_add]
        exact add_mem hx hy
      · rw [map_smul]
        exact Submodule.smul_mem _ a hx
    · rw [hb i.succ] at hv
      rw [hb i.castSucc]
      refine Submodule.span_induction (p := fun v _ => f v - v ∈ Submodule.span (ZMod p)
        (b '' {j | j.val < i.castSucc.val})) ?_ (by simp) (fun x y _ _ hx hy => ?_)
        (fun a x _ hx => ?_) hv
      · rintro _ ⟨j, hj, rfl⟩
        rw [mem_span_image_iff]
        intro l hl
        rw [map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_apply] at hl
        have hlj : l ≤ j := by
          by_contra hlt
          have hjl : j ≠ l := fun h => hlt (h ▸ le_refl _)
          simp only [hjl, ↓reduceIte, sub_zero] at hl
          exact hlt (hcol l j hl)
        have hne : l ≠ j := by
          rintro rfl
          have hd := hdiag l
          rw [LinearMap.toMatrix_apply] at hd
          simp [hd] at hl
        simp only [Set.mem_ofPred_eq, Fin.val_succ] at hj
        rw [Fin.val_castSucc]
        have := Fin.lt_def.mp (lt_of_le_of_ne hlj hne)
        omega
      · rw [map_add, add_sub_add_comm]
        exact add_mem hx hy
      · rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ a hx

end WantedExt.GroupTheory.FlagStabilizersWanted
