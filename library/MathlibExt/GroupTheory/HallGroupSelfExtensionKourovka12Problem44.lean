/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Groups isomorphic to every extension of themselves by themselves (Kourovka Notebook Problem 12.44)

We give a positive answer to Problem 12.44 by constructing a nontrivial Hall group as a
countable product of symmetric groups.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Logic.Equiv.Nat
public import MathlibExt.GroupTheory.HallGroup.LargePermutationKernel
public import MathlibExt.GroupTheory.HallGroup.ProductAutomorphisms

@[expose] public section

namespace MathlibExt.GroupTheory.HallGroupSelfExtensionKourovka12Problem44Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.44 (P. Hall;
J. C. Lennox). UnsolvedMath record UM-00700863 (`KOU-12.44`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Extensions follow Göbel and Shelah's Definition 1.1 of a Hall group: every group `H` with a normal
subgroup `N ≅ G` and `H ⧸ N ≅ G` is isomorphic to `G`. If `G` is nontrivial, so is `H ⧸ N`,
which forces `N ≠ H`. Groups are in `Type`, which contains a copy of every extension of a
group in `Type` by itself.
-/

/-- **Hall group.** A group $G$ is a Hall group (in the sense of Göbel and Shelah) when it is
isomorphic to every extension of itself by itself: for every group $H$ and every normal subgroup
$N$ of $H$ with $N \cong G$ and $H/N \cong G$, also $H \cong G$. -/
def IsHallGroup (G : Type) [Group G] : Prop :=
  ∀ (H : Type) [Group H] (N : Subgroup H) [N.Normal],
    Nonempty (N ≃* G) → Nonempty ((H ⧸ N) ≃* G) → Nonempty (H ≃* G)

/-- **Hall's problem on self-extensions (Kourovka Problem 12.44).** There is a nontrivial group $G$
that is a Hall group, that is, isomorphic to every extension of itself by itself: every group $H$
with a normal subgroup $N \cong G$ such that $H/N \cong G$ is isomorphic to $G$. -/
def existsGroupIsoToSelfExtensions : Prop :=
  ∃ (G : Type) (_ : Group G), Nontrivial G ∧ IsHallGroup G

open Equiv Cardinal

-- On the kernel, the transported action is exactly inner conjugation. If every action
-- has a unique implementing element, these elements form a retraction onto the kernel.
private theorem splitExtension {H G : Type} [Group H] [Group G] (N : Subgroup H) [N.Normal]
    (e : N ≃* G) (q : H ⧸ N ≃* G) (ρ : MulAut G →* Perm ℕ)
    (hρ : ∀ g, ρ (MulAut.conj g) = 1) (hi : ∀ α, ρ α = 1 → ∃! g, MulAut.conj g = α)
    (hsmall : ∀ φ : G →* Perm ℕ, ∀ g, φ g = 1) : Nonempty (H ≃* G × G) := by
  let A : H →* MulAut G := (MulAut.congr e).toMonoidHom.comp MulAut.conjNormal
  have ha (n : N) : A n = MulAut.conj (e n) := by
    change MulAut.congr e (MulAut.conjNormal (H := N) n.val) = _
    rw [MulAut.conjNormal_val]
    apply MulEquiv.ext
    intro g
    simp [MulAut.congr_apply, MulAut.conj_apply]
  have hn : N ≤ (ρ.comp A).ker := by
    intro x hx
    change ρ (A (⟨x, hx⟩ : N).val) = 1
    rw [ha, hρ]
  let B := QuotientGroup.lift N (ρ.comp A) hn
  have trivial (x : H) : ρ (A x) = 1 := by
    have h := hsmall (B.comp q.symm.toMonoidHom) (q x)
    change B (q.symm (q x)) = 1 at h
    rw [q.symm_apply_apply] at h
    exact h
  have unique (x : H) := hi (A x) (trivial x)
  choose r hr using fun x => (unique x).exists
  let R : H →* G := MonoidHom.mk' r (by
    intro x y
    apply (unique (x * y)).unique (hr _)
    rw [map_mul, hr, hr, map_mul])
  have hrN (n : N) : R n = e n := (unique n).unique (hr _) (ha n).symm
  -- The kernel of R is the centralizer of N. Pairing R with the quotient map
  -- identifies the extension with the direct product without choosing a section.
  let π := QuotientGroup.mk' N
  suffices h : Function.Bijective (R.prod π) from
    ⟨(MulEquiv.ofBijective _ h).trans ((MulEquiv.refl G).prodCongr q)⟩
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    have hxN : x ∈ N := (QuotientGroup.eq_one_iff x).mp (congrArg Prod.snd hx)
    let n : N := ⟨x, hxN⟩
    have he : e n = 1 := (hrN n).symm.trans (congrArg Prod.fst hx)
    exact congrArg Subtype.val (e.injective (he.trans (map_one e).symm))
  · rintro ⟨g, y⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    let n := e.symm (g * (R x)⁻¹)
    have hπ : π n = 1 := (QuotientGroup.eq_one_iff n.val).mpr n.property
    refine ⟨n.val * x, ?_⟩
    rw [MonoidHom.prod_apply, map_mul, map_mul, hrN, hπ, one_mul]
    simp [n, π]

private noncomputable def interleave (S : Type) [Group S] :
    (ℕ → S) × (ℕ → S) ≃* (ℕ → S) :=
  (MulEquiv.mk' (sumArrowEquivProdArrow ℕ ℕ S) (fun _ _ => rfl)).symm.trans
    (MulEquiv.arrowCongr natSumNatEquivNat (MulEquiv.refl S))

/--
**Existence of Hall groups (Göbel–Shelah; Kourovka Problem 12.44).** There is a nontrivial group
$G$ that is isomorphic to every extension of itself by itself: every group $H$ with a normal
subgroup $N \cong G$ such that $H/N \cong G$ is isomorphic to $G$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.44
(P. Hall; J. C. Lennox); resolution: R. Göbel and S. Shelah, Philip Hall's problem on non-Abelian
splitters, Math. Proc. Cambridge Philos. Soc. 134 (2003), no. 1, 23-31, arXiv:math/0009091,
Definition 1.1 and Corollary 1.5 (L^ω is a Hall group for every rigid group L), with the existence
of rigid groups (Theorem 1.6(iii)) (not read; unverified).
-/
public theorem existsGroupIsoToSelfExtensions_holds : existsGroupIsoToSelfExtensions := by
  let J := Set (Perm ℕ)
  let X := J × ℤ × J
  have hk : #(Perm ℕ) < #J := by rw [show J = Set (Perm ℕ) from rfl, mk_set]; exact cantor _
  have hj := (aleph0_le_mk (Perm ℕ)).trans_lt hk
  refine ⟨ℕ → Perm X, inferInstance, inferInstance, ?_⟩
  rintro H _ N _ ⟨e⟩ ⟨q⟩
  obtain ⟨ρ, hρ, hi⟩ := HallGroup.coordinate_action X
  obtain ⟨u⟩ := splitExtension N e q ρ hρ hi (HallGroup.small_image hj hk)
  exact ⟨u.trans (interleave (Perm X))⟩

end MathlibExt.GroupTheory.HallGroupSelfExtensionKourovka12Problem44Wanted
