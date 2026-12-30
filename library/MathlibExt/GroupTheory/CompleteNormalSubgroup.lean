/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic.Group

/-!
# Extensions with complete kernel

Let `N` be a normal subgroup of `E` that is complete: its center is trivial and all its
automorphisms are inner. Conjugation by `g ∈ E` acts on `N` as conjugation by some `a ∈ N`, so
`a⁻¹ g` centralizes `N`. Hence `E` is the product of `N` and its centralizer.
-/

open scoped Pointwise

/-- **An extension with complete kernel is a direct product.** Let $N$ be a normal subgroup of a
group $E$. Suppose that $N$ is complete, that is, its center is trivial and every automorphism of
$N$ is inner. Let $C$ be the centralizer of $N$ in $E$. Then $C$ is normal in $E$, $N ∩ C = 1$ and
$N C = E$, and $E$ is the internal direct product of $N$ and $C$: the map $(n, c) ↦ n c$ is an
isomorphism from $N × C$ to $E$. In particular, the extension $1 → N → E → E / N → 1$ splits.

See also J. S. Milne, Group Theory, version 4.01 (2025) (not read; unverified). This formalization
makes no claim of independence or priority. -/
public theorem Subgroup.exists_mulEquiv_prod_centralizer_of_complete {E : Type*} [Group E]
    (N : Subgroup E) [N.Normal] (hZ : Subgroup.center N = ⊥)
    (hinn : ∀ φ : MulAut N, ∃ a : N, φ = MulAut.conj a) :
    (Subgroup.centralizer (N : Set E)).Normal ∧
      N ⊓ Subgroup.centralizer (N : Set E) = ⊥ ∧
      (N : Set E) * (Subgroup.centralizer (N : Set E) : Set E) = Set.univ ∧
      (∃ e : N × Subgroup.centralizer (N : Set E) ≃* E, ∀ x, e x = x.1 * x.2) ∧
      ∃ s : E ⧸ N →* E, (QuotientGroup.mk' N).comp s = .id _ := by
  have h1 : N ⊓ Subgroup.centralizer (N : Set E) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    have h : (⟨x, hx.1⟩ : N) ∈ Subgroup.center N := Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp hx.2 y y.2)
    rw [hZ, Subgroup.mem_bot] at h
    exact congrArg Subtype.val h
  -- Every element `g` acts on `N` as an element `a` of `N`, and `a⁻¹ * g` centralizes `N`.
  have h2 (g : E) : ∃ a : N, (a : E)⁻¹ * g ∈ Subgroup.centralizer (N : Set E) := by
    obtain ⟨a, ha⟩ := hinn (MulAut.conjNormal g)
    refine ⟨a, Subgroup.mem_centralizer_iff.mpr fun n hn => ?_⟩
    have h := congrArg Subtype.val (DFunLike.congr_fun ha ⟨n, hn⟩)
    rw [MulAut.conjNormal_apply] at h
    change g * n * g⁻¹ = a * n * (a : E)⁻¹ at h
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← h]
    group
  let f : N × Subgroup.centralizer (N : Set E) →* E :=
    MonoidHom.noncommCoprod N.subtype (Subgroup.centralizer (N : Set E)).subtype fun n c =>
      Subgroup.mem_centralizer_iff.mp c.2 n n.2
  have hf (x) : f x = x.1 * x.2 := rfl
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).mpr fun x hx => ?_
    rw [hf] at hx
    have h : (x.1 : E) ∈ N ⊓ Subgroup.centralizer (N : Set E) :=
      ⟨x.1.2, by rw [eq_inv_of_mul_eq_one_left hx]; exact Subgroup.inv_mem _ x.2.2⟩
    rw [h1, Subgroup.mem_bot] at h
    rw [h, one_mul] at hx
    exact Prod.ext (Subtype.ext h) (Subtype.ext hx)
  have hsurj : Function.Surjective f := fun g => by
    obtain ⟨a, ha⟩ := h2 g
    exact ⟨(a, ⟨_, ha⟩), by rw [hf, mul_inv_cancel_left]⟩
  let e := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨inferInstance, h1, ?_, ⟨e, hf⟩, ?_⟩
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨x, rfl⟩ := hsurj g
    exact Set.mul_mem_mul x.1.2 x.2.2
  · -- The projection of `E` to the centralizer kills `N`.
    let p : E →* E := (Subgroup.subtype _).comp ((MonoidHom.snd _ _).comp e.symm.toMonoidHom)
    have hp : N ≤ p.ker := fun n hn => by
      have h : e.symm n = (⟨n, hn⟩, 1) := (MulEquiv.symm_apply_eq _).mpr (by
        change n = f _
        rw [hf, OneMemClass.coe_one, mul_one])
      rw [MonoidHom.mem_ker]
      simp [p, h]
    refine ⟨QuotientGroup.lift N p hp, QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun g => ?_)⟩
    obtain ⟨x, rfl⟩ := e.surjective g
    change (((e.symm (e x)).2 : E) : E ⧸ N) = (e x : E ⧸ N)
    rw [e.symm_apply_apply, QuotientGroup.eq]
    change (x.2 : E)⁻¹ * (x.1 * x.2) ∈ N
    rw [← mul_assoc]
    exact Subgroup.Normal.conj_mem' ‹_› _ x.1.2 _
