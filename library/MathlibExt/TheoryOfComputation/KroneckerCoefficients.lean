/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import MathlibExt.GroupTheory.SchurWeyl
public import MathlibExt.RepresentationTheory.KroneckerCoefficient
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Kronecker coefficients of the symmetric group

This module proves `CharacterTheory.KroneckerCoefficientsWanted.kronecker_coefficients`. Let
`α`, `μ`, `ν` be Young diagrams with `N` cells. The three complex Specht representations of `S_N`
are irreducible. The Kronecker coefficient `g(α, μ, ν)` is the multiplicity of `[ν]` in
`[α] ⊗ [μ]`, and its complex cast is the average of the product of the three characters. For
natural numbers `a`, `b` with `ℓ(α) ≤ a`, `ℓ(μ) ≤ b` and `ℓ(ν) ≤ ab`, the external tensor product
`V_α(ℂ^a) ⊗ V_μ(ℂ^b)` of Schur modules is irreducible for `GL_a × GL_b`. Its multiplicity in the
restriction of `V_ν(ℂ^a ⊗ ℂ^b)` along `(g, h) ↦ g ⊗ h` is `g(α, μ, ν)`. Here
`V_α(V) = Hom_{S_N}([α], V^{⊗N})`.

## Proof outline

* *Specht modules.* The signed sum over the column group sends every tabloid to a multiple of
  the polytabloid. A tabloid whose rows meet each column at most once is a column relabeling of
  the base tabloid, by counting the cells of the first rows column by column. This operator is
  self-adjoint for the tabloid inner product. So a subrepresentation of the Specht module either
  contains the polytabloid or is orthogonal to its orbit (James's submodule theorem).
* *Schur modules.* Maschke's theorem gives intertwining left inverses. On the finite-dimensional
  irreducible Specht module, Schur's lemma makes `r ∘ f` scalar. By Schur–Weyl duality
  (`glAction_range_eq_centralizer_symAction`), every operator on `V^{⊗N}` commuting with `S_N`
  is a linear combination of the `g^{⊗N}`. Thus postcomposition by `f' ∘ r` on `V_α(V)` lies in
  the linear span of the `GL(V)` action and has rank at most one, possibly zero. As `r` varies,
  the maps sending `f` to the scalar of `r ∘ f` give every linear form on `V_α(V)`, which makes
  the external tensor product irreducible.
* *Nonvanishing.* When `ℓ(α) ≤ a`, sending each tabloid to the basis tensor of its row
  assignment gives a nonzero intertwiner from `[α]` to `(ℂ^a)^{⊗N}`.
* *Multiplicity.* The map `(⊗ v_i) ⊗ (⊗ w_i) ↦ ⊗ (v_i ⊗ w_i)` is an isomorphism
  `V^{⊗N} ⊗ W^{⊗N} ≅ (V ⊗ W)^{⊗N}` compatible with both actions. Sending `κ : [ν] → [α] ⊗ [μ]` to
  `f ⊗ h ↦ (f ⊗ h) ∘ κ` is a linear isomorphism onto the `GL(V) × GL(W)` intertwiners, by
  the same Schur–Weyl argument. The bound `ℓ(ν) ≤ ab` is not needed for this.

## References

* P. Bürgisser, C. Ikenmeyer, G. Panova, *No occurrence obstructions in geometric complexity
  theory*, J. Amer. Math. Soc. 32 (2019), 163–193, §1, arXiv:1604.06431.
* C. Ikenmeyer, K. D. Mulmuley, M. Walter, *On vanishing of Kronecker coefficients*,
  Comput. Complexity 26 (2017), 949–992, arXiv:1507.02955.
* C. Ikenmeyer, G. Panova, *Rectangular Kronecker coefficients and plethysms in geometric
  complexity theory*, Adv. Math. 319 (2017), 40–66.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer (1978), §4 (the submodule theorem).
-/

public section

@[expose] public noncomputable section

namespace CharacterTheory.KroneckerCoefficientsWanted

open Representation TabloidSpecht
open MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory
open scoped TensorProduct BigOperators Nat

/-- The Schur module `V_α(V) = Hom_{S_N}([α], V^{⊗N})`. -/
abbrev SchurSpace (V : Type*) [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) :=
  (relabel α eα).IntertwiningMap (symAction ℂ V N)

local instance (V : Type*) [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) : AddCommGroup (SchurSpace V eα) :=
  Module.addCommMonoidToAddCommGroup ℂ

def tensorPowerIntertwiner (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (N : ℕ) (g : (Module.End ℂ V)ˣ) :
    IntertwiningMap (symAction ℂ V N) (symAction ℂ V N) where
  toLinearMap := glAction ℂ V N g
  isIntertwining' p := by
    let : Invertible (N.factorial : ℂ) :=
      invertibleOfNonzero (by exact_mod_cast Nat.factorial_ne_zero N)
    have hg : glAction ℂ V N g ∈
        Subalgebra.centralizer ℂ (Set.range (symAction ℂ V N)) := by
      rw [← glAction_range_eq_centralizer_symAction]
      exact Algebra.subset_adjoin ⟨g, rfl⟩
    rw [Subalgebra.mem_centralizer_iff] at hg
    exact (hg _ ⟨p, rfl⟩).symm

/-- The general linear action on the Schur module, by postcomposition with `g^{⊗N}`. -/
def schurAction (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) :
    Representation ℂ (Module.End ℂ V)ˣ (SchurSpace V eα) where
  toFun g := IntertwiningMap.llcomp _ _ _ (tensorPowerIntertwiner V N g)
  map_one' := by ext f v; simp [IntertwiningMap.llcomp, tensorPowerIntertwiner]
  map_mul' g h := by
    ext f v
    simp [IntertwiningMap.llcomp, tensorPowerIntertwiner, map_mul]

/-- The tensor product homomorphism `GL(V) × GL(W) → GL(V ⊗ W)`. -/
def tensorGL (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    (Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ →* (Module.End ℂ (V ⊗[ℂ] W))ˣ where
  toFun g :=
    { val := TensorProduct.map (g.1 : Module.End ℂ V) (g.2 : Module.End ℂ W)
      inv := TensorProduct.map (↑g.1⁻¹ : Module.End ℂ V) (↑g.2⁻¹ : Module.End ℂ W)
      val_inv := by rw [← TensorProduct.map_mul]; simp
      inv_val := by rw [← TensorProduct.map_mul]; simp }
  map_one' := by apply Units.ext; simp
  map_mul' g h := by apply Units.ext; simp [TensorProduct.map_mul]

/-- The external tensor product `V_α(V) ⊗ V_μ(W)` of the two Schur representations. -/
def schurProduct (V W : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {N : ℕ} {α μ : YoungDiagram} (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ) :
    Representation ℂ ((Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ)
      (SchurSpace V eα ⊗[ℂ] SchurSpace W eμ) :=
  Representation.tprod
    ((schurAction V eα).comp (MonoidHom.fst (Module.End ℂ V)ˣ (Module.End ℂ W)ˣ))
    ((schurAction W eμ).comp (MonoidHom.snd (Module.End ℂ V)ˣ (Module.End ℂ W)ˣ))

/-- Restriction of `V_ν(V ⊗ W)` along the tensor product homomorphism. -/
def schurRestriction (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {N : ℕ} {ν : YoungDiagram} (eν : Fin N ≃ Cell ν) :
    Representation ℂ ((Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ)
      (SchurSpace (V ⊗[ℂ] W) eν) :=
  (schurAction (V ⊗[ℂ] W) eν).comp (tensorGL V W)

/-! ### Irreducibility of the Specht representations -/

section Specht

variable {μ : YoungDiagram}

private theorem tabloidRepresentation_single (q : Equiv.Perm (Cell μ)) (s : Tabloid μ) :
    tabloidRepresentation μ q (EuclideanSpace.single s 1) =
      EuclideanSpace.single (tabloidPerm q s) 1 := by
  ext t
  simp only [tabloidRepresentation_apply, PiLp.single_apply, tabloidPerm_inv,
    Equiv.Perm.inv_eq_iff_eq]

/-- The signed sum over the column group, acting on the tabloid space. -/
private def colAnti (μ : YoungDiagram) : Module.End ℂ (TabloidSpace μ) := by
  classical
  exact ∑ q : diagramColumnGroup μ,
    (((Equiv.Perm.sign (q : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) • tabloidRepresentation μ q

private theorem colAnti_apply (v : TabloidSpace μ) : colAnti μ v = by
    classical
    exact ∑ q : diagramColumnGroup μ,
      (((Equiv.Perm.sign (q : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) •
        tabloidRepresentation μ q v := by
  simp only [colAnti, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem colAnti_base : colAnti μ (EuclideanSpace.single (baseTabloid μ) 1) =
    polytabloid μ := by
  rw [colAnti_apply, polytabloid]
  simp only [tabloidRepresentation_single]

private theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private theorem colAnti_rep (τ : diagramColumnGroup μ) (v : TabloidSpace μ) :
    colAnti μ (tabloidRepresentation μ τ v) =
      (((Equiv.Perm.sign (τ : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) • colAnti μ v := by
  classical
  rw [colAnti_apply, colAnti_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun q => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_apply, Units.val_mul, Int.cast_mul, smul_smul]
  congr 1
  rw [mul_comm, mul_assoc, sign_mul_self, mul_one]

private theorem inner_rep (g : Equiv.Perm (Cell μ)) (v w : TabloidSpace μ) :
    inner ℂ (tabloidRepresentation μ g v) w = inner ℂ v (tabloidRepresentation μ g⁻¹ w) := by
  have h := (tabloidIsometry g).inner_map_map v (tabloidRepresentation μ g⁻¹ w)
  have hw : tabloidIsometry g (tabloidRepresentation μ g⁻¹ w) = w := by
    exact self_inv_apply (tabloidRepresentation μ) g w
  rw [hw] at h
  exact h

private theorem inner_colAnti (v w : TabloidSpace μ) :
    inner ℂ (colAnti μ v) w = inner ℂ v (colAnti μ w) := by
  classical
  rw [colAnti_apply, colAnti_apply, sum_inner, inner_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun q => ?_
  simp only [Equiv.inv_apply, Subgroup.coe_inv, map_inv, inner_smul_left, inner_smul_right,
    inner_rep, Int.units_inv_eq_self, map_intCast]


/-- A tabloid whose rows meet each column at most once is a column relabeling of the base
tabloid: every column meets exactly the rows above its length. -/
private theorem row_lt_colLen (p : Equiv.Perm (Cell μ))
    (hp : ∀ x y : Cell μ, x.val.2 = y.val.2 → (p x).val.1 = (p y).val.1 → x = y)
    (x : Cell μ) : (p x).val.1 < μ.colLen x.val.2 := by
  classical
  by_contra hx'
  have hx := not_lt.mp hx'
  set j := x.val.2 with hj
  set k := μ.colLen j with hk
  let J : Finset ℕ := Finset.univ.image (fun y : Cell μ => y.val.2)
  let col : ℕ → Finset (Cell μ) := fun c => Finset.univ.filter (fun y => y.val.2 = c)
  let A : Finset (Cell μ) := Finset.univ.filter (fun y => (p y).val.1 < k)
  let B : Finset (Cell μ) := Finset.univ.filter (fun y => y.val.1 < k)
  have hAB : A.card = B.card := Finset.card_equiv p (fun y => by simp [A, B])
  have hJ : ∀ y ∈ (Finset.univ : Finset (Cell μ)), y.val.2 ∈ J :=
    fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y)
  have hA : A.card = ∑ c ∈ J, (A.filter (fun y => y.val.2 = c)).card :=
    Finset.card_eq_sum_card_fiberwise fun y _ => hJ y (Finset.mem_univ y)
  have hB : B.card = ∑ c ∈ J, (B.filter (fun y => y.val.2 = c)).card :=
    Finset.card_eq_sum_card_fiberwise fun y _ => hJ y (Finset.mem_univ y)
  have hcol : ∀ c, (col c).card ≤ μ.colLen c := by
    intro c
    have := Finset.card_le_card_of_injOn (s := col c) (t := Finset.range (μ.colLen c))
      (fun y => y.val.1) (fun y hy => by
        simp only [col, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
        have := YoungDiagram.mem_iff_lt_colLen.mp (show (y.val.1, c) ∈ μ from hy ▸ y.property)
        simpa using this)
      (fun y hy z hz hyz => by
        simp only [col, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy hz
        exact Subtype.ext (Prod.ext hyz (hy.trans hz.symm)))
    simpa using this
  have hAk : ∀ c, (A.filter (fun y => y.val.2 = c)).card ≤ k := by
    intro c
    have := Finset.card_le_card_of_injOn (s := A.filter (fun y => y.val.2 = c))
      (t := Finset.range k) (fun y => (p y).val.1) (fun y hy => by
        simp only [A, Finset.filter_filter, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hy
        simpa using hy.1)
      (fun y hy z hz hyz => by
        simp only [A, Finset.filter_filter, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hy hz
        exact hp y z (hy.2.trans hz.2.symm) hyz)
    simpa using this
  have hAcol : ∀ c, A.filter (fun y => y.val.2 = c) ⊆ col c := by
    intro c y hy
    simp only [A, col, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  have hBmin : ∀ c, min k (μ.colLen c) ≤ (B.filter (fun y => y.val.2 = c)).card := by
    intro c
    have := Finset.card_le_card_of_injOn (s := (Finset.range (min k (μ.colLen c))).attach)
      (t := B.filter (fun y => y.val.2 = c))
      (fun i => (⟨(i.val, c), YoungDiagram.mem_iff_lt_colLen.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp i.property) (min_le_right _ _))⟩ : Cell μ))
      (fun i _ => by
        have hi := Finset.mem_range.mp i.property
        simp only [B, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        exact ⟨lt_of_lt_of_le hi (min_le_left _ _), trivial⟩)
      (fun i _ i' _ h => by
        apply Subtype.ext
        simpa using congrArg (fun y : Cell μ => y.val.1) h)
    simpa using this
  have hle : ∀ c ∈ J, (A.filter (fun y => y.val.2 = c)).card ≤
      (B.filter (fun y => y.val.2 = c)).card := fun c _ =>
    (le_min (hAk c) ((Finset.card_le_card (hAcol c)).trans (hcol c))).trans (hBmin c)
  have hlt : (A.filter (fun y => y.val.2 = j)).card < (B.filter (fun y => y.val.2 = j)).card := by
    have hss : A.filter (fun y => y.val.2 = j) ⊂ col j := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hAcol j, fun h => ?_⟩
      have hxc : x ∈ col j := by simp [col, j]
      rw [← h] at hxc
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxc
      exact absurd hxc.1 (not_lt.mpr hx)
    have := (Finset.card_lt_card hss).trans_le (hcol j)
    exact this.trans_le (by simpa [k] using hBmin j)
  have := Finset.sum_lt_sum hle ⟨j, hJ x (Finset.mem_univ x), hlt⟩
  omega


private theorem colAnti_single_mem (t : Tabloid μ) :
    colAnti μ (EuclideanSpace.single t 1) ∈ ℂ ∙ polytabloid μ := by
  obtain ⟨p, hp⟩ := t.property
  by_cases h : ∃ x y : Cell μ, x ≠ y ∧ x.val.2 = y.val.2 ∧ (p x).val.1 = (p y).val.1
  · obtain ⟨x, y, hxy, hcol, hrow⟩ := h
    let τ : diagramColumnGroup μ := ⟨Equiv.swap x y, by
      rw [mem_diagramColumnGroup]
      intro z
      rcases eq_or_ne z x with rfl | hzx
      · rw [Equiv.swap_apply_left]; exact hcol.symm
      rcases eq_or_ne z y with rfl | hzy
      · rw [Equiv.swap_apply_right]; exact hcol
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]⟩
    have hfix : tabloidPerm (τ : Equiv.Perm (Cell μ)) t = t := by
      apply Subtype.ext
      funext z
      have hrow' : rowIndex (p x) = rowIndex (p y) := Fin.ext hrow
      simp only [tabloidPerm_apply, τ, Equiv.swap_inv, hp, Function.comp_apply]
      rcases eq_or_ne z x with rfl | hzx
      · rw [Equiv.swap_apply_left, hrow']
      rcases eq_or_ne z y with rfl | hzy
      · rw [Equiv.swap_apply_right, hrow']
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have h2 := colAnti_rep τ (EuclideanSpace.single t 1)
    rw [tabloidRepresentation_single, hfix] at h2
    simp only [τ, Equiv.Perm.sign_swap hxy, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul] at h2
    have h0 : colAnti μ (EuclideanSpace.single t 1) = 0 := by
      have h3 : (2 : ℂ) • colAnti μ (EuclideanSpace.single t 1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h2]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    rw [h0]
    exact Submodule.zero_mem _
  · have hp' : ∀ x y : Cell μ, x.val.2 = y.val.2 → (p x).val.1 = (p y).val.1 → x = y :=
      fun x y h1 h2 => by_contra fun hne => h ⟨x, y, hne, h1, h2⟩
    let f : Cell μ → Cell μ := fun x =>
      ⟨((p x).val.1, x.val.2), YoungDiagram.mem_iff_lt_colLen.mpr (row_lt_colLen p hp' x)⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 := congrArg (fun z : Cell μ => z.val.1) hxy
      have h2 := congrArg (fun z : Cell μ => z.val.2) hxy
      exact hp' x y h2 h1
    let q : Equiv.Perm (Cell μ) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hq : q⁻¹ ∈ diagramColumnGroup μ := by
      refine inv_mem ((mem_diagramColumnGroup q).mpr fun x => rfl)
    have ht : t = tabloidPerm q⁻¹ (baseTabloid μ) := by
      apply Subtype.ext
      funext x
      simp only [tabloidPerm_apply, inv_inv, baseTabloid, hp, Function.comp_apply]
      exact Fin.ext rfl
    rw [ht, ← tabloidRepresentation_single, colAnti_rep ⟨q⁻¹, hq⟩, colAnti_base]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private theorem colAnti_mem (v : TabloidSpace μ) : colAnti μ v ∈ ℂ ∙ polytabloid μ := by
  classical
  have hv : v = ∑ t, v t • EuclideanSpace.single t 1 := by
    ext s
    simp [Pi.single_apply]
  rw [hv, map_sum]
  exact Submodule.sum_mem _ fun t _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (colAnti_single_mem t)

private theorem eq_one_of_fix (q : diagramColumnGroup μ)
    (hq : tabloidPerm (q : Equiv.Perm (Cell μ)) (baseTabloid μ) = baseTabloid μ) : q = 1 := by
  have key : ∀ x, (q : Equiv.Perm (Cell μ))⁻¹ x = x := by
    intro x
    have h1 := congrArg (fun t : Tabloid μ => (t.val x : ℕ)) hq
    have h2 := (mem_diagramColumnGroup _).mp (q⁻¹).property x
    simp only [tabloidPerm_apply, baseTabloid, rowIndex] at h1
    exact Subtype.ext (Prod.ext h1 h2)
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have := key ((q : Equiv.Perm (Cell μ)) x)
  rw [show (q : Equiv.Perm (Cell μ))⁻¹ ((q : Equiv.Perm (Cell μ)) x) = x from
    (q : Equiv.Perm (Cell μ)).symm_apply_apply x] at this
  exact this.symm

private theorem polytabloid_base : polytabloid μ (baseTabloid μ) = 1 := by
  classical
  rw [polytabloid, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single 1]
  · simp
  · intro q _ hq
    have hne : baseTabloid μ ≠ tabloidPerm (q : Equiv.Perm (Cell μ)) (baseTabloid μ) :=
      fun h => hq (eq_one_of_fix q h.symm)
    simp [hne]
  · simp

private theorem polytabloid_ne_zero : polytabloid μ ≠ 0 := by
  intro h
  have := polytabloid_base (μ := μ)
  rw [h] at this
  simp at this

private theorem polytabloid_mem : polytabloid μ ∈ Specht μ :=
  Submodule.subset_span ⟨1, by simp⟩

private theorem specht_isIrreducible (μ : YoungDiagram) :
    (spechtRepresentation μ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h' := congrArg Subrepresentation.toSubmodule h
    have hmem : (⟨polytabloid μ, polytabloid_mem⟩ : Specht μ) ∈
        (⊤ : Subrepresentation (spechtRepresentation μ)).toSubmodule := Submodule.mem_top
    rw [← h'] at hmem
    have h0 := (Submodule.mem_bot ℂ).mp hmem
    exact polytabloid_ne_zero (congrArg Subtype.val h0)⟩
  eq_bot_or_eq_top U := by
    classical
    by_cases hU : ∃ u ∈ U.toSubmodule, colAnti μ u.val ≠ 0
    · right
      obtain ⟨u, hu, hne⟩ := hU
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (colAnti_mem u.val)
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hne hc.symm
      have hκ : colAnti μ u.val = (∑ q : diagramColumnGroup μ,
          (((Equiv.Perm.sign (q : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) •
            spechtRepresentation μ q u).val := by
        rw [colAnti_apply, Submodule.coe_sum]
        rfl
      have hκU : (∑ q : diagramColumnGroup μ,
          (((Equiv.Perm.sign (q : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) •
            spechtRepresentation μ q u) ∈ U.toSubmodule :=
        Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (U.apply_mem_toSubmodule _ hu)
      have heU : (⟨polytabloid μ, polytabloid_mem⟩ : Specht μ) ∈ U.toSubmodule := by
        have : (⟨polytabloid μ, polytabloid_mem⟩ : Specht μ) = c⁻¹ • (∑ q : diagramColumnGroup μ,
            (((Equiv.Perm.sign (q : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) •
              spechtRepresentation μ q u) := by
          apply Subtype.ext
          rw [Submodule.coe_smul, ← hκ, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ hκU
      apply Subrepresentation.toSubmodule_injective
      change U.toSubmodule = ⊤
      rw [eq_top_iff]
      rintro w -
      have hspan : Submodule.span ℂ (Set.range fun g => tabloidRepresentation μ g (polytabloid μ))
          ≤ U.toSubmodule.map (Specht μ).subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        exact ⟨spechtRepresentation μ g ⟨polytabloid μ, polytabloid_mem⟩,
          U.apply_mem_toSubmodule g heU, rfl⟩
      obtain ⟨w', hw', hww'⟩ := hspan w.property
      rw [show w = w' from Subtype.ext hww'.symm]
      exact hw'
    · left
      push Not at hU
      apply Subrepresentation.toSubmodule_injective
      change U.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]
      intro u hu
      have horth : Submodule.span ℂ
          (Set.range fun g => tabloidRepresentation μ g (polytabloid μ)) ≤ (ℂ ∙ u.val)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hg := hU _ (U.apply_mem_toSubmodule g⁻¹ hu)
        change colAnti μ (tabloidRepresentation μ g⁻¹ u.val) = 0 at hg
        rw [← inv_inv g, ← inner_rep, ← colAnti_base, ← inner_colAnti, hg,
          inner_zero_left]
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (horth u.property)
      exact Subtype.ext (inner_self_eq_zero.mp h0)

/-- Pulling a representation back along a surjective homomorphism preserves irreducibility. -/
private theorem isIrreducible_comp {G H V : Type*} [Monoid G] [Monoid H] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (f : H →* G) (hf : Function.Surjective f)
    [ρ.IsIrreducible] : Representation.IsIrreducible (ρ.comp f) :=
  OrderIso.isSimpleOrder (α := Subrepresentation (ρ.comp f)) (β := Subrepresentation ρ)
    { toFun U := ⟨U.toSubmodule, fun g v hv => by
        obtain ⟨h, rfl⟩ := hf g
        exact U.apply_mem_toSubmodule h hv⟩
      invFun U := ⟨U.toSubmodule, fun h v hv => U.apply_mem_toSubmodule (f h) hv⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

private theorem relabel_isIrreducible (μ : YoungDiagram) {A : Type*} (e : A ≃ Cell μ) :
    (relabel μ e).IsIrreducible := by
  have := specht_isIrreducible μ
  exact isIrreducible_comp _ e.permCongrHom.toMonoidHom e.permCongrHom.surjective

end Specht


/-! ### Finite group representations: Maschke and Schur -/

section General

variable {G P T : Type*} [Group G] [Finite G] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup T] [Module ℂ T] {π : Representation ℂ G P} {τ : Representation ℂ G T}

/-- Maschke: an injective intertwiner has an intertwining left inverse. -/
private theorem exists_leftInverse (f : IntertwiningMap π τ) (hf : Function.Injective f) :
    ∃ r : IntertwiningMap τ π, ∀ v, r (f v) = v := by
  let _ := Fintype.ofFinite G
  obtain ⟨r0, hr0⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr hf)
  let r : T →ₗ[ℂ] P := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g ∘ₗ r0 ∘ₗ τ g⁻¹
  have hr : ∀ h : G, r ∘ₗ τ h = π h ∘ₗ r := by
    intro h
    ext v
    simp only [r, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, map_mul, mul_inv_rev, inv_inv, Module.End.mul_eq_comp,
      LinearMap.comp_apply, self_inv_apply]
  refine ⟨⟨r, hr⟩, fun v => ?_⟩
  have hr0' : ∀ x, r0 (f x) = x := fun x => LinearMap.congr_fun hr0 x
  change r (f v) = v
  simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have : ∀ g : G, π g (r0 (τ g⁻¹ (f v))) = v := fun g => by
    rw [← IntertwiningMap.isIntertwining, hr0', self_inv_apply]
  simp only [this, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast
    Fintype.card_ne_zero), one_smul]

omit [Finite G] in
/-- Schur: every self-intertwiner of an irreducible representation is a scalar. -/
private theorem exists_smul_id [FiniteDimensional ℂ P] [π.IsIrreducible]
    (S : IntertwiningMap π π) : ∃ c : ℂ, ∀ v, S v = c • v := by
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := π)).2 S
  exact ⟨c, fun v => by rw [← hc]; rfl⟩

variable (π τ) in
/-- Pair intertwiners by the normalized trace of `r ∘ f`, namely its trace times the
inverse of the finrank of `P`. When `P` is finite-dimensional and `π` is irreducible,
this is the scalar by which `r ∘ f` acts on `P`. -/
private def pairing : IntertwiningMap τ π →ₗ[ℂ] Module.Dual ℂ (IntertwiningMap π τ) :=
  LinearMap.mk₂ ℂ (fun r f => (Module.finrank ℂ P : ℂ)⁻¹ *
      LinearMap.trace ℂ P (r.toLinearMap ∘ₗ f.toLinearMap))
    (fun r₁ r₂ f => by simp [IntertwiningMap.add_toLinearMap, LinearMap.add_comp, mul_add])
    (fun c r f => by simp [LinearMap.smul_comp, mul_left_comm])
    (fun r f₁ f₂ => by simp [IntertwiningMap.add_toLinearMap, LinearMap.comp_add, mul_add])
    (fun c r f => by simp [LinearMap.comp_smul, mul_left_comm])

omit [Finite G] in
private theorem pairing_spec [FiniteDimensional ℂ P] [π.IsIrreducible]
    (r : IntertwiningMap τ π) (f : IntertwiningMap π τ) (v : P) :
    r (f v) = pairing π τ r f • v := by
  obtain ⟨c, hc⟩ := exists_smul_id (r.comp f)
  have hlin : r.toLinearMap ∘ₗ f.toLinearMap = c • LinearMap.id := by
    ext x
    exact hc x
  have hd : (Module.finrank ℂ P : ℂ) ≠ 0 := by
    exact_mod_cast (finrank_pos_of_isIrreducible π).ne'
  have hp : pairing π τ r f = c := by
    change (Module.finrank ℂ P : ℂ)⁻¹ * LinearMap.trace ℂ P (r.toLinearMap ∘ₗ f.toLinearMap) = c
    rw [hlin, map_smul, LinearMap.trace_id, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hd,
      mul_one]
  rw [hp]
  exact hc v

private theorem pairing_range [FiniteDimensional ℂ P] [FiniteDimensional ℂ T]
    [π.IsIrreducible] : LinearMap.range (pairing π τ) = ⊤ := by
  have hsep : (LinearMap.range (pairing π τ)).dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_dualCoannihilator] at hf
    by_contra hne
    rcases Representation.IsIrreducible.injective_or_eq_zero (ρ := π) (σ := τ) f with hinj | h0
    · obtain ⟨r, hr⟩ := exists_leftInverse f hinj
      have h1 := hf _ ⟨r, rfl⟩
      have : Nontrivial P := Module.nontrivial_of_finrank_pos (finrank_pos_of_isIrreducible π)
      obtain ⟨v, hv⟩ := exists_ne (0 : P)
      have := pairing_spec r f v
      rw [hr, h1, zero_smul] at this
      exact hv this
    · exact hne h0
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (pairing π τ)),
    hsep, Submodule.dualAnnihilator_bot]

end General

/-- A vector of a tensor product of finite-dimensional spaces killed by all products of
linear forms is zero. -/
private theorem tensor_eq_zero {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (u : X ⊗[ℂ] Y) (hu : ∀ (l₁ : Module.Dual ℂ X) (l₂ : Module.Dual ℂ Y),
      TensorProduct.lid ℂ ℂ (TensorProduct.map l₁ l₂ u) = 0) : u = 0 := by
  have key : ∀ (l₁ : Module.Dual ℂ X) (l₂ : Module.Dual ℂ Y) (z : X ⊗[ℂ] Y),
      TensorProduct.dualDistribEquiv ℂ X Y (l₁ ⊗ₜ l₂) z =
        TensorProduct.lid ℂ ℂ (TensorProduct.map l₁ l₂ z) := by
    intro l₁ l₂ z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ u]
  intro Λ
  obtain ⟨w, rfl⟩ := (TensorProduct.dualDistribEquiv ℂ X Y).surjective Λ
  induction w using TensorProduct.inductionOn with
  | tmul l₁ l₂ => rw [key, hu]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-! ### Distributing a tensor power over a tensor product -/

section Distrib

variable (V W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (N : ℕ)

/-- The linear map `(⊗ v_i) ⊗ (⊗ w_i) ↦ ⊗ (v_i ⊗ w_i)`. -/
private def distrib : (⨂[ℂ]^N V) ⊗[ℂ] (⨂[ℂ]^N W) →ₗ[ℂ] ⨂[ℂ]^N (V ⊗[ℂ] W) :=
  TensorProduct.lift (PiTensorProduct.map₂ fun _ => TensorProduct.mk ℂ V W)

private theorem distrib_tprod (v : Fin N → V) (w : Fin N → W) :
    distrib V W N (PiTensorProduct.tprod ℂ v ⊗ₜ PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ fun i => v i ⊗ₜ w i := by
  simp [distrib, PiTensorProduct.map₂_tprod_tprod]

variable {V W N} in
private theorem tensorPower_ext {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {F F' : (⨂[ℂ]^N V) ⊗[ℂ] (⨂[ℂ]^N W) →ₗ[ℂ] Z}
    (h : ∀ v w, F (PiTensorProduct.tprod ℂ v ⊗ₜ PiTensorProduct.tprod ℂ w) =
      F' (PiTensorProduct.tprod ℂ v ⊗ₜ PiTensorProduct.tprod ℂ w)) : F = F' := by
  apply TensorProduct.ext'
  intro x y
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s w =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, h]
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

private theorem distrib_symAction (p : Equiv.Perm (Fin N)) :
    distrib V W N ∘ₗ TensorProduct.map (symAction ℂ V N p) (symAction ℂ W N p) =
      symAction ℂ (V ⊗[ℂ] W) N p ∘ₗ distrib V W N := by
  apply tensorPower_ext
  intro v w
  simp [symAction, distrib_tprod, PiTensorProduct.reindex_tprod]

private theorem distrib_glAction (g : (Module.End ℂ V)ˣ) (h : (Module.End ℂ W)ˣ) :
    distrib V W N ∘ₗ TensorProduct.map (glAction ℂ V N g) (glAction ℂ W N h) =
      glAction ℂ (V ⊗[ℂ] W) N (tensorGL V W (g, h)) ∘ₗ distrib V W N := by
  apply tensorPower_ext
  intro v w
  simp [glAction, distrib_tprod, PiTensorProduct.map_tprod, tensorGL]

private theorem distrib_bijective [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    Function.Bijective (distrib V W N) := by
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  let b₁ := (Basis.piTensorProduct fun _ : Fin N => bV).tensorProduct
    (Basis.piTensorProduct fun _ : Fin N => bW)
  let b₂ := Basis.piTensorProduct fun _ : Fin N => bV.tensorProduct bW
  let e := (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Fin (Module.finrank ℂ V))
    (fun _ => Fin (Module.finrank ℂ W))).symm
  have h : distrib V W N = (b₁.equiv b₂ e).toLinearMap := by
    apply b₁.ext
    rintro ⟨k, l⟩
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    simp [b₁, b₂, e, distrib_tprod, Equiv.arrowProdEquivProdArrow]
  rw [h]
  exact (b₁.equiv b₂ e).bijective

end Distrib


/-! ### A nonzero intertwiner from a Specht representation into a tensor power -/

section Nonvanishing

variable {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) {a : ℕ} (ha : α.colLen 0 ≤ a)

private theorem permCongrHom_apply' {A B : Type*} (e : A ≃ B) (p : Equiv.Perm A) (x : B) :
    e.permCongrHom p x = e (p (e.symm x)) := rfl

/-- The basis tensor of a tabloid: each label is sent to the basis vector of its row. -/
private def tabloidTensor (t : Tabloid α) : ⨂[ℂ]^N (Fin a → ℂ) :=
  PiTensorProduct.tprod ℂ fun i => Pi.single (Fin.castLE ha (t.val (eα i))) (1 : ℂ)

/-- The linear map sending each tabloid to its basis tensor. -/
private def tabloidMap : TabloidSpace α →ₗ[ℂ] ⨂[ℂ]^N (Fin a → ℂ) :=
  ∑ t : Tabloid α, (EuclideanSpace.projₗ t).smulRight (tabloidTensor eα ha t)

private theorem tabloidMap_apply (v : TabloidSpace α) :
    tabloidMap eα ha v = ∑ t, v t • tabloidTensor eα ha t := by
  simp [tabloidMap]

private theorem tabloidMap_rep (p : Equiv.Perm (Fin N)) (v : TabloidSpace α) :
    tabloidMap eα ha (tabloidRepresentation α (eα.permCongrHom p) v) =
      symAction ℂ (Fin a → ℂ) N p (tabloidMap eα ha v) := by
  rw [tabloidMap_apply, tabloidMap_apply, map_sum]
  refine Fintype.sum_equiv (tabloidPerm (eα.permCongrHom p)⁻¹) _ _ fun t => ?_
  rw [tabloidRepresentation_apply, map_smul]
  congr 1
  simp only [tabloidTensor, symAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  rw [tabloidPerm_apply, inv_inv, permCongrHom_apply', Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

/-- The intertwiner from the Specht representation to the tensor power given by tabloids. -/
private def tabloidIntertwiner : SchurSpace (Fin a → ℂ) eα where
  toLinearMap := tabloidMap eα ha ∘ₗ (Specht α).subtype
  isIntertwining' p := by
    ext v
    exact tabloidMap_rep eα ha p v.val

private theorem tabloidIntertwiner_ne_zero : tabloidIntertwiner eα ha ≠ 0 := by
  classical
  intro h
  have h0 : tabloidMap eα ha (polytabloid α) = 0 := by
    have := congrArg (fun f : SchurSpace (Fin a → ℂ) eα => f ⟨polytabloid α, polytabloid_mem⟩) h
    exact this
  let b := Basis.piTensorProduct (fun _ : Fin N => Pi.basisFun ℂ (Fin a))
  let k : Tabloid α → (Fin N → Fin a) := fun t i => Fin.castLE ha (t.val (eα i))
  have hb : ∀ t, tabloidTensor eα ha t = b (k t) := fun t => by
    simp [b, k, tabloidTensor, Basis.piTensorProduct_apply, Pi.basisFun_apply]
  have hk : ∀ t, k t = k (baseTabloid α) → t = baseTabloid α := by
    intro t ht
    apply Subtype.ext
    funext x
    have := congrFun ht (eα.symm x)
    simp only [k, Equiv.apply_symm_apply] at this
    exact Fin.castLE_injective ha this
  have h1 := congrArg (fun x => b.repr x (k (baseTabloid α))) h0
  simp only [tabloidMap_apply, hb, map_sum, map_smul, Module.Basis.repr_self, map_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (baseTabloid α)] at h1
  · simp [polytabloid_base] at h1
  · intro t _ ht
    have hne : k t ≠ k (baseTabloid α) := fun h => ht (hk t h)
    simp [hne]
  · simp

end Nonvanishing

/-! ### The general linear side: postcomposition by commuting operators -/

section SchurSide

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α)

private theorem schurAction_apply (g : (Module.End ℂ V)ˣ) (f : SchurSpace V eα)
    (v : Specht α) : schurAction V eα g f v = glAction ℂ V N g (f v) := rfl

/-- Every operator commuting with the symmetric group is a combination of `g^{⊗N}`. -/
private theorem exists_sum_glAction (E : Module.End ℂ (⨂[ℂ]^N V))
    (hE : ∀ p, E * symAction ℂ V N p = symAction ℂ V N p * E) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → (Module.End ℂ V)ˣ),
      E = ∑ i, c i • glAction ℂ V N (γ i) := by
  let : Invertible (N.factorial : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.factorial_ne_zero N)
  have hmem : E ∈ Subalgebra.centralizer ℂ (Set.range (symAction ℂ V N)) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨p, rfl⟩
    exact (hE p).symm
  rw [← glAction_range_eq_centralizer_symAction] at hmem
  have hspan : E ∈ Submodule.span ℂ (Set.range (glAction ℂ V N)) := by
    have := (Subalgebra.mem_toSubmodule _).mpr hmem
    rwa [Algebra.adjoin_eq_span, MonoidHom.mclosure_range, MonoidHom.coe_mrange] at this
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hspan
  choose γ hγ using fun i => (g i).property
  exact ⟨n, c, γ, by rw [← hg]; simp only [hγ]⟩

/-- An intertwiner followed by an intertwiner back is a combination of `g^{⊗N}`. -/
private theorem exists_sum_glAction_comp (f : SchurSpace V eα)
    (r : IntertwiningMap (symAction ℂ V N) (relabel α eα)) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → (Module.End ℂ V)ˣ),
      f.toLinearMap ∘ₗ r.toLinearMap = ∑ i, c i • glAction ℂ V N (γ i) := by
  refine exists_sum_glAction _ fun p => ?_
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, r.isIntertwining',
    ← LinearMap.comp_assoc, f.isIntertwining', LinearMap.comp_assoc]

private theorem sum_schurAction_apply {n : ℕ} (c : Fin n → ℂ) (γ : Fin n → (Module.End ℂ V)ˣ)
    (f : SchurSpace V eα) (v : Specht α) :
    (∑ i, c i • schurAction V eα (γ i)) f v = (∑ i, c i • glAction ℂ V N (γ i)) (f v) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, IntertwiningMap.sum_apply,
    IntertwiningMap.smul_apply, schurAction_apply]

end SchurSide


/-! ### Irreducibility of the external tensor product -/

section Product

private theorem map_sum_sum {X Y X' Y' : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y']
    [Module ℂ Y'] {n m : ℕ} (c : Fin n → ℂ) (A : Fin n → X →ₗ[ℂ] X') (d : Fin m → ℂ)
    (B : Fin m → Y →ₗ[ℂ] Y') (u : X ⊗[ℂ] Y) :
    TensorProduct.map (∑ i, c i • A i) (∑ j, d j • B j) u =
      ∑ i, ∑ j, (c i * d j) • TensorProduct.map (A i) (B j) u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.sum_apply, LinearMap.smul_apply,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    exact Finset.sum_comm
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]

private theorem map_smulRight {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (l₁ : Module.Dual ℂ X) (l₂ : Module.Dual ℂ Y) (x : X) (y : Y)
    (u : X ⊗[ℂ] Y) :
    TensorProduct.map (l₁.smulRight x) (l₂.smulRight y) u =
      TensorProduct.lid ℂ ℂ (TensorProduct.map l₁ l₂ u) • (x ⊗ₜ y) := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.smulRight_apply, TensorProduct.lid_tmul,
      smul_eq_mul, TensorProduct.smul_tmul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, add_smul]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {N : ℕ} {α μ : YoungDiagram} (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ)

private theorem schurProduct_apply (gh : (Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ) :
    schurProduct V W eα eμ gh =
      TensorProduct.map (schurAction V eα gh.1) (schurAction W eμ gh.2) := rfl

omit [FiniteDimensional ℂ W] in
/-- Postcomposition with `f' ∘ r` lies in the linear span of the `GL(V)` action and has
rank at most one: its image lies in the span of `f'` and may be zero. -/
private theorem rank_one (r : IntertwiningMap (symAction ℂ V N) (relabel α eα))
    (f' : SchurSpace V eα) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → (Module.End ℂ V)ˣ),
      ∑ i, c i • schurAction V eα (γ i) =
        (pairing (relabel α eα) (symAction ℂ V N) r).smulRight f' := by
  have := relabel_isIrreducible α eα
  obtain ⟨n, c, γ, hE⟩ := exists_sum_glAction_comp eα f' r
  refine ⟨n, c, γ, LinearMap.ext fun f => IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  change (∑ i, c i • schurAction V eα (γ i)) f v = _
  rw [sum_schurAction_apply, ← hE, LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap,
    IntertwiningMap.coe_toLinearMap, pairing_spec r f v, map_smul]
  rfl

private theorem tmul_ne_zero' {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {x : X} {y : Y} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨l₁, hl₁⟩ : ∃ l : Module.Dual ℂ X, l x ≠ 0 := by
    by_contra! h
    exact hx ((Module.forall_dual_apply_eq_zero_iff ℂ x).mp h)
  obtain ⟨l₂, hl₂⟩ : ∃ l : Module.Dual ℂ Y, l y ≠ 0 := by
    by_contra! h
    exact hy ((Module.forall_dual_apply_eq_zero_iff ℂ y).mp h)
  intro h
  have := congrArg (fun z => TensorProduct.lid ℂ ℂ (TensorProduct.map l₁ l₂ z)) h
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, map_zero] at this
  exact mul_ne_zero hl₁ hl₂ this

private theorem schurProduct_isIrreducible (f₀ : SchurSpace V eα) (hf₀ : f₀ ≠ 0)
    (h₀ : SchurSpace W eμ) (hh₀ : h₀ ≠ 0) : (schurProduct V W eα eμ).IsIrreducible := by
  have := relabel_isIrreducible α eα
  have := relabel_isIrreducible μ eμ
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => tmul_ne_zero' hf₀ hh₀ ?_⟩,
           eq_bot_or_eq_top := fun U => ?_ }
  · have hmem : f₀ ⊗ₜ h₀ ∈ (⊤ : Subrepresentation (schurProduct V W eα eμ)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  by_cases hU : U.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hU)
  refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
  change U.toSubmodule = ⊤
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨l₁, l₂, hl⟩ : ∃ (l₁ : Module.Dual ℂ (SchurSpace V eα))
      (l₂ : Module.Dual ℂ (SchurSpace W eμ)),
      TensorProduct.lid ℂ ℂ (TensorProduct.map l₁ l₂ u) ≠ 0 := by
    by_contra! h
    exact hu0 (tensor_eq_zero u h)
  obtain ⟨r, rfl⟩ : l₁ ∈ LinearMap.range (pairing (relabel α eα) (symAction ℂ V N)) := by
    rw [pairing_range]
    trivial
  obtain ⟨r', rfl⟩ : l₂ ∈ LinearMap.range (pairing (relabel μ eμ) (symAction ℂ W N)) := by
    rw [pairing_range]
    trivial
  have hall : ∀ f' h', f' ⊗ₜ h' ∈ U.toSubmodule := by
    intro f' h'
    obtain ⟨n, c, γ, hc⟩ := rank_one eα r f'
    obtain ⟨m, d, δ, hd⟩ := rank_one eμ r' h'
    have hmem : ∑ i, ∑ j, (c i * d j) • schurProduct V W eα eμ (γ i, δ j) u ∈ U.toSubmodule :=
      Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (U.apply_mem_toSubmodule _ hu)
    simp only [schurProduct_apply] at hmem
    rw [← map_sum_sum, hc, hd, map_smulRight] at hmem
    have := Submodule.smul_mem _ (TensorProduct.lid ℂ ℂ (TensorProduct.map
      (pairing (relabel α eα) (symAction ℂ V N) r)
      (pairing (relabel μ eμ) (symAction ℂ W N) r') u))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at this
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨f', h', rfl⟩
  exact hall f' h'

end Product


/-! ### The multiplicity in the restricted Schur module -/

section Multiplicity

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {N : ℕ} {α μ ν : YoungDiagram} (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ)
  (eν : Fin N ≃ Cell ν)

variable (V W N) in
/-- The distributing map as an equivalence of symmetric group representations. -/
private def distribEquiv :
    Representation.Equiv (Representation.tprod (symAction ℂ V N) (symAction ℂ W N))
      (symAction ℂ (V ⊗[ℂ] W) N) :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (distrib V W N) (distrib_bijective V W N))
    fun p => LinearMap.ext fun x => LinearMap.congr_fun (distrib_symAction V W N p) x

private theorem distribEquiv_apply (x : (⨂[ℂ]^N V) ⊗[ℂ] (⨂[ℂ]^N W)) :
    distribEquiv V W N x = distrib V W N x := rfl

/-- The bilinear map `(f, h) ↦ distrib ∘ (f ⊗ h) ∘ κ`. -/
private def thetaBil (κ : IntertwiningMap (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ))) :
    SchurSpace V eα →ₗ[ℂ] SchurSpace W eμ →ₗ[ℂ] SchurSpace (V ⊗[ℂ] W) eν :=
  LinearMap.mk₂ ℂ (fun f h => (distribEquiv V W N).toIntertwiningMap.comp ((f.tensor h).comp κ))
    (fun f₁ f₂ h => IntertwiningMap.ext (LinearMap.ext fun v => by
      simp))
    (fun c f h => IntertwiningMap.ext (LinearMap.ext fun v => by
      simp))
    (fun f h₁ h₂ => IntertwiningMap.ext (LinearMap.ext fun v => by
      simp))
    (fun c f h => IntertwiningMap.ext (LinearMap.ext fun v => by
      simp))

private theorem thetaBil_apply
    (κ : IntertwiningMap (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)))
    (f : SchurSpace V eα) (h : SchurSpace W eμ) (v : Specht ν) :
    thetaBil eα eμ eν κ f h v =
      distrib V W N (TensorProduct.map f.toLinearMap h.toLinearMap (κ v)) := by
  simp only [thetaBil, LinearMap.mk₂_apply]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem distrib_glAction_apply (g : (Module.End ℂ V)ˣ) (h : (Module.End ℂ W)ˣ)
    (z : (⨂[ℂ]^N V) ⊗[ℂ] (⨂[ℂ]^N W)) :
    distrib V W N (TensorProduct.map (glAction ℂ V N g) (glAction ℂ W N h) z) =
      glAction ℂ (V ⊗[ℂ] W) N (tensorGL V W (g, h)) (distrib V W N z) :=
  LinearMap.congr_fun (distrib_glAction V W N g h) z

/-- The comparison map from symmetric group intertwiners to general linear intertwiners. -/
private def theta :
    IntertwiningMap (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)) →ₗ[ℂ]
      IntertwiningMap (schurProduct V W eα eμ) (schurRestriction V W eν) where
  toFun κ :=
    { toLinearMap := TensorProduct.lift (thetaBil eα eμ eν κ)
      isIntertwining' := fun gh => by
        obtain ⟨g, h⟩ := gh
        refine TensorProduct.ext' fun f h' => IntertwiningMap.ext (LinearMap.ext fun v => ?_)
        change thetaBil eα eμ eν κ (schurAction V eα g f) (schurAction W eμ h h') v =
          glAction ℂ (V ⊗[ℂ] W) N (tensorGL V W (g, h)) (thetaBil eα eμ eν κ f h' v)
        rw [thetaBil_apply, thetaBil_apply, ← distrib_glAction_apply]
        congr 1
        rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
        rfl }
  map_add' κ₁ κ₂ := IntertwiningMap.ext (TensorProduct.ext' fun f h =>
    IntertwiningMap.ext (LinearMap.ext fun v => by
      change thetaBil eα eμ eν (κ₁ + κ₂) f h v =
        thetaBil eα eμ eν κ₁ f h v + thetaBil eα eμ eν κ₂ f h v
      simp only [thetaBil_apply]
      rw [← map_add, ← map_add]
      rfl))
  map_smul' c κ := IntertwiningMap.ext (TensorProduct.ext' fun f h =>
    IntertwiningMap.ext (LinearMap.ext fun v => by
      change thetaBil eα eμ eν (c • κ) f h v = c • thetaBil eα eμ eν κ f h v
      simp only [thetaBil_apply]
      rw [← map_smul, ← map_smul]
      rfl))

private theorem theta_apply
    (κ : IntertwiningMap (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)))
    (f : SchurSpace V eα) (h : SchurSpace W eμ) (v : Specht ν) :
    theta eα eμ eν κ (f ⊗ₜ h) v =
      distrib V W N (TensorProduct.map f.toLinearMap h.toLinearMap (κ v)) := by
  change TensorProduct.lift (thetaBil eα eμ eν κ) (f ⊗ₜ h) v = _
  rw [TensorProduct.lift.tmul, thetaBil_apply]

private theorem theta_bijective (f₀ : SchurSpace V eα) (hf₀ : f₀ ≠ 0)
    (h₀ : SchurSpace W eμ) (hh₀ : h₀ ≠ 0) :
    Function.Bijective (theta (V := V) (W := W) eα eμ eν) := by
  have := relabel_isIrreducible α eα
  have := relabel_isIrreducible μ eμ
  obtain ⟨rα, hrα⟩ := exists_leftInverse f₀
    ((Representation.IsIrreducible.injective_or_eq_zero f₀).resolve_right hf₀)
  obtain ⟨rμ, hrμ⟩ := exists_leftInverse h₀
    ((Representation.IsIrreducible.injective_or_eq_zero h₀).resolve_right hh₀)
  have hleft : ∀ z, TensorProduct.map rα.toLinearMap rμ.toLinearMap
      (TensorProduct.map f₀.toLinearMap h₀.toLinearMap z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [hrα, hrμ]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun κ₁ κ₂ hκ => IntertwiningMap.ext (LinearMap.ext fun v => ?_), fun Ψ => ?_⟩
  · have h1 := congrArg (fun Ψ => Ψ (f₀ ⊗ₜ h₀) v) hκ
    simp only [theta_apply] at h1
    have h2 := (distrib_bijective V W N).1 h1
    change κ₁ v = κ₂ v
    rw [← hleft (κ₁ v), h2, hleft]
  · let y : SchurSpace (V ⊗[ℂ] W) eν := Ψ (f₀ ⊗ₜ h₀)
    refine ⟨(rα.tensor rμ).comp ((distribEquiv V W N).symm.toIntertwiningMap.comp y),
      IntertwiningMap.ext (TensorProduct.ext' fun f h =>
        IntertwiningMap.ext (LinearMap.ext fun v => ?_))⟩
    obtain ⟨n, c, γ, hc⟩ := exists_sum_glAction_comp eα f rα
    obtain ⟨m, d, δ, hd⟩ := exists_sum_glAction_comp eμ h rμ
    have hf : (∑ i, c i • schurAction V eα (γ i)) f₀ = f :=
      IntertwiningMap.ext (LinearMap.ext fun w => by
        change (∑ i, c i • schurAction V eα (γ i)) f₀ w = f w
        rw [sum_schurAction_apply, ← hc, LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap,
          IntertwiningMap.coe_toLinearMap, hrα])
    have hh : (∑ j, d j • schurAction W eμ (δ j)) h₀ = h :=
      IntertwiningMap.ext (LinearMap.ext fun w => by
        change (∑ j, d j • schurAction W eμ (δ j)) h₀ w = h w
        rw [sum_schurAction_apply, ← hd, LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap,
          IntertwiningMap.coe_toLinearMap, hrμ])
    have hΨ : Ψ (f ⊗ₜ h) = ∑ i, ∑ j, (c i * d j) • schurRestriction V W eν (γ i, δ j) y := by
      rw [← hf, ← hh, ← TensorProduct.map_tmul, map_sum_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      congr 1
      exact IntertwiningMap.isIntertwining _ _ Ψ (γ i, δ j) (f₀ ⊗ₜ h₀)
    have hy : ∀ x, distrib V W N ((distribEquiv V W N).symm x) = x := fun x =>
      (distribEquiv V W N).apply_symm_apply x
    change theta eα eμ eν _ (f ⊗ₜ h) v = Ψ (f ⊗ₜ h) v
    rw [theta_apply, hΨ]
    change distrib V W N (TensorProduct.map f.toLinearMap h.toLinearMap
      (TensorProduct.map rα.toLinearMap rμ.toLinearMap ((distribEquiv V W N).symm (y v)))) = _
    rw [← LinearMap.comp_apply (TensorProduct.map f.toLinearMap h.toLinearMap),
      ← TensorProduct.map_comp, hc, hd, map_sum_sum, map_sum, IntertwiningMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, IntertwiningMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, IntertwiningMap.smul_apply, distrib_glAction_apply, hy]
    rfl

end Multiplicity

/-- **Kronecker coefficients of the symmetric group.** For partitions `α`, `μ`, `ν` of `N`,
`g(α, μ, ν)` is the multiplicity of the irreducible Specht representation `[ν]` in `[α] ⊗ [μ]`, and
its complex cast is the average of the product of the three characters. The three complex Specht
representations are irreducible. Let ℓ count rows. For natural numbers a,b with ℓ(α) ≤ a, ℓ(μ) ≤ b
and ℓ(ν) ≤ ab, the external tensor product V_α(ℂ^a) ⊗ V_μ(ℂ^b) is irreducible for GL_a × GL_b, and
its multiplicity in the restriction of V_ν(ℂ^a ⊗ ℂ^b) along (g,h) ↦ g ⊗ h is g(α,μ,ν). The height
bounds express the standard indexing condition for irreducible polynomial `GL_r` representations;
height is `colLen 0`. The labeling equivalences express that all three partitions have size `N`.

Sources: P. Bürgisser, C. Ikenmeyer, G. Panova, *No occurrence obstructions in geometric
complexity theory*, J. Amer. Math. Soc. 32 (2019), 163–193, §1, arXiv:1604.06431;
C. Ikenmeyer, K. D. Mulmuley, M. Walter, *On vanishing of Kronecker coefficients*,
Comput. Complexity 26 (2017), 949–992, arXiv:1507.02955;
C. Ikenmeyer, G. Panova, *Rectangular Kronecker coefficients and plethysms in geometric
complexity theory*, Adv. Math. 319 (2017), 40–66. -/
public theorem kronecker_coefficients {N : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ) (eν : Fin N ≃ Cell ν) :
    (relabel α eα).IsIrreducible ∧ (relabel μ eμ).IsIrreducible ∧
    ∃ hν : (relabel ν eν).IsIrreducible,
      letI := hν
      kroneckerCoefficient eα eμ eν =
        irrepMultiplicity (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)) ∧
      ((kroneckerCoefficient eα eμ eν : ℂ) =
        ((N ! : ℕ) : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin N),
          (relabel α eα).character p * (relabel μ eμ).character p *
            (relabel ν eν).character p) ∧
      ∀ (a b : ℕ), α.colLen 0 ≤ a → μ.colLen 0 ≤ b → ν.colLen 0 ≤ a * b →
        ∃ hαμ : (schurProduct (Fin a → ℂ) (Fin b → ℂ) eα eμ).IsIrreducible,
          letI := hαμ
          kroneckerCoefficient eα eμ eν =
            irrepMultiplicity (schurProduct (Fin a → ℂ) (Fin b → ℂ) eα eμ)
              (schurRestriction (Fin a → ℂ) (Fin b → ℂ) eν)
    := by
  refine ⟨relabel_isIrreducible α eα, relabel_isIrreducible μ eμ, relabel_isIrreducible ν eν,
    rfl, kroneckerCoefficient_eq_character_sum eα eμ eν, fun a b ha hb _ => ?_⟩
  have hf₀ := tabloidIntertwiner_ne_zero eα ha
  have hh₀ := tabloidIntertwiner_ne_zero eμ hb
  refine ⟨schurProduct_isIrreducible eα eμ _ hf₀ _ hh₀, ?_⟩
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective (theta eα eμ eν) (theta_bijective eα eμ eν _ hf₀ _ hh₀))

end CharacterTheory.KroneckerCoefficientsWanted

end
