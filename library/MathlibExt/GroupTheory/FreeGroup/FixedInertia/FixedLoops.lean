/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.TwistedFlags
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
import MathlibExt.LinearAlgebra.DualMapExact
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Projection
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Additive characters on fixed loops

For a free basis and an automorphism killed by a prime, take coefficients in
the corresponding prime field. Assume that every boundary supported on edge
orbits individually fixed by rotation is zero.
Differences of a character on diagonal edges then extend to a linear functional
annihilating all boundaries. The exactness result `LinearMap.exact_dualMap_of_exact`
gives a potential upstairs. Translating that potential extends the character to
the ambient group.
-/

noncomputable section

namespace FreeGroup.FixedInertia.Twist

variable {G J : Type} [Group G] {p : ℕ} (A : Twist J G p) [Fact p.Prime]

private theorem functional (hw : ∀ x, (∀ i, A.rotation 1 i ≠ i → A.d 1 x i = 0) → A.d 1 x = 0)
    (w : A.Orbits 1 → ZMod p) :
    ∃ L : (A.Orbits 1 →₀ ZMod p) →ₗ[ZMod p] ZMod p,
      (∀ x, L (A.d 1 x) = 0) ∧ ∀ i, A.rotation 1 i = i → L (Finsupp.single i 1) = w i := by
  let U := Finsupp.supported (ZMod p) (ZMod p) {i | A.rotation 1 i = i}
  have hd : Disjoint (LinearMap.range (A.d 1)) U := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ hx
    exact hw x fun i hi => by
      by_contra h
      exact hi ((Finsupp.mem_supported _ _).mp hx (Finsupp.mem_support_iff.mpr h))
  obtain ⟨V, hv, hc⟩ := hd.exists_isCompl
  refine ⟨(Finsupp.linearCombination (ZMod p) w).comp (U.projection V hc.symm), ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, Submodule.projection_apply_of_mem_right hc.symm (hv ⟨x, rfl⟩),
      map_zero]
  · intro i hi
    have h : Finsupp.single i 1 ∈ U := Finsupp.single_mem_supported _ _ hi
    rw [LinearMap.comp_apply, Submodule.projection_apply_of_mem_left hc.symm h,
      Finsupp.linearCombination_single, one_smul]

private theorem potential (L : (A.Orbits 1 →₀ ZMod p) →ₗ[ZMod p] ZMod p)
    (hL : ∀ x, L (A.d 1 x) = 0) :
    ∃ D : (A.Cell 0 →₀ ZMod p) →ₗ[ZMod p] ZMod p, ∀ x : A.Cell 1 →₀ ZMod p,
      D (Flag.boundary _ _ 1 x) = L (project G (ZMod p) x) := by
  let d : (A.Cell 1 →₀ ZMod p) →ₗ[ZMod p] (A.Cell 0 →₀ ZMod p) := Flag.boundary _ _ 1
  let b : (A.Cell 2 →₀ ZMod p) →ₗ[ZMod p] (A.Cell 1 →₀ ZMod p) := Flag.boundary _ _ 2
  have hex : Function.Exact b d := by
    intro x
    constructor
    · exact box_exact A.basis (ZMod p) 0 x
    · rintro ⟨y, rfl⟩
      exact Flag.boundary_sq _ _ (boxStep_antisymm A.basis) 1 y
  let f := L.comp (project G (ZMod p) (X := A.Cell 1))
  have hf : b.dualMap f = 0 := LinearMap.ext fun y =>
    (congrArg L (A.d_project 1 y)).symm.trans (hL _)
  obtain ⟨D, hD⟩ := (LinearMap.exact_dualMap_of_exact b d hex f).mp hf
  exact ⟨D, DFunLike.congr_fun hD⟩

private def vertex (x : ZMod p → G) : A.Cell 0 := ⟨[x], by simp⟩

private theorem potential_step (D : (A.Cell 0 →₀ ZMod p) →ₗ[ZMod p] ZMod p)
    (L : (A.Orbits 1 →₀ ZMod p) →ₗ[ZMod p] ZMod p)
    (hD : ∀ x : A.Cell 1 →₀ ZMod p, D (Flag.boundary _ _ 1 x) = L (project G (ZMod p) x))
    (x y : ZMod p → G) (h : boxStep A.basis x y) (hne : x ≠ y) :
    D (Finsupp.single (A.vertex y) 1) - D (Finsupp.single (A.vertex x) 1) =
      L (Finsupp.single (A.orbit (n := 1) ⟨[x, y], by simp [h, hne]⟩) 1) := by
  let t : A.Cell 1 := ⟨[x, y], by simp [h, hne]⟩
  have he := hD (Finsupp.single t 1)
  rw [Flag.boundary, Finsupp.linearCombination_single, one_smul, project,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at he
  change D (Flag.atom _ _ 1 (A.vertex y).val - (Flag.atom _ _ 1 (A.vertex x).val - 0)) =
    L (Finsupp.single (A.orbit t) 1) at he
  rw [sub_zero, Flag.atom_val, Flag.atom_val, map_sub] at he
  exact he

private theorem invariant_difference (D : (A.Cell 0 →₀ ZMod p) →ₗ[ZMod p] ZMod p)
    (L : (A.Orbits 1 →₀ ZMod p) →ₗ[ZMod p] ZMod p)
    (hD : ∀ x : A.Cell 1 →₀ ZMod p, D (Flag.boundary _ _ 1 x) = L (project G (ZMod p) x))
    (g : G) :
    let d := fun x => D (Finsupp.single (A.vertex x) 1)
    ∀ x, d (A.move g x) - d x = d (A.move g 1) - d 1 := by
  intro d
  apply box_constant A.basis (fun x => d (A.move g x) - d x)
  intro x y h
  by_cases he : x = y
  · rw [he]
  have e₁ := A.potential_step D L hD x y h he
  have e₂ := A.potential_step D L hD _ _ (A.move_step g x y h) ((A.move_inj g).ne he)
  let t : A.Cell 1 := ⟨[x, y], by simp [h, he]⟩
  have hg : A.orbit (g • t) = A.orbit t := MulAction.orbitRel.Quotient.quotient_smul_eq
  have hsub : d (A.move g y) - d (A.move g x) = d y - d x :=
    e₂.trans ((congrArg (fun q => L (Finsupp.single q 1)) hg).trans e₁.symm)
  change d (A.move g x) - d x = d (A.move g y) - d y
  rw [sub_eq_sub_iff_add_eq_add, add_comm, ← sub_eq_sub_iff_add_eq_add]
  exact hsub.symm

private def diagonal (x : G) (_ : ZMod p) := x

private theorem diag_ne (x : G) (j : J) :
    diagonal (p := p) x ≠ diagonal (x * A.basis j) := by
  intro h
  have he : x = x * A.basis j := congrFun h 0
  have hj : A.basis j = 1 := mul_left_cancel (he.symm.trans (mul_one _).symm)
  exact FreeGroup.of_ne_one j (by rw [← A.basis.repr_apply_coe, hj, _root_.map_one])

private def diagEdge (x : G) (j : J) : A.Cell 1 :=
  ⟨[diagonal x, diagonal (x * A.basis j)], rfl,
    List.pairwise_cons.mpr ⟨fun y hy => by
      obtain rfl := List.mem_singleton.mp hy
      exact fun _ => Or.inr ⟨j, rfl⟩, List.pairwise_singleton _ _⟩,
    by simp [A.diag_ne]⟩

private theorem diag_fixed (x : G) (j : J) :
    A.rotation 1 (A.orbit (A.diagEdge x j)) = A.orbit (A.diagEdge x j) := by
  rw [rotation_orbit]
  rfl

private theorem weights (v : G → ZMod p)
    (hv : ∀ g, A.aut g = g → ∀ x y, v (g * y) - v (g * x) = v y - v x) :
    ∃ w : A.Orbits 1 → ZMod p, ∀ x j, w (A.orbit (A.diagEdge x j)) = v (x * A.basis j) - v x := by
  classical
  have he (x y : G) (j k : J) (h : A.orbit (A.diagEdge x j) = A.orbit (A.diagEdge y k)) :
      v (x * A.basis j) - v x = v (y * A.basis k) - v y := by
    obtain ⟨g, hg⟩ : ∃ g : G, g • A.diagEdge y k = A.diagEdge x j := Quotient.exact h
    have h' : [A.move g (diagonal y), A.move g (diagonal (y * A.basis k))] =
        [diagonal x, diagonal (x * A.basis j)] := congrArg Subtype.val hg
    obtain ⟨e, hh⟩ := List.cons.inj h'
    have f := (List.cons.inj hh).1
    have ex : g * y = x := by simpa [move, diagonal] using congrFun e 0
    have ey : g * (y * A.basis k) = x * A.basis j := by
      simpa [move, diagonal] using congrFun f 0
    have eg : A.aut g = g := by
      have := congrFun e 1
      rw [move, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,
        pow_one] at this
      exact mul_right_cancel (this.trans ex.symm)
    rw [← ey, ← ex, hv g eg]
  have hw (q : A.Orbits 1) : ∃ z, ∀ x j,
      q = A.orbit (A.diagEdge x j) → z = v (x * A.basis j) - v x := by
    by_cases h : ∃ x j, q = A.orbit (A.diagEdge x j)
    · obtain ⟨x, j, rfl⟩ := h
      exact ⟨_, fun y k hy => he x y j k hy⟩
    · exact ⟨0, fun x j e => (h ⟨x, j, e⟩).elim⟩
  choose w hw' using hw
  exact ⟨w, fun x j => hw' _ x j rfl⟩

private theorem diag_value (u v : G → ZMod p)
    (h : ∀ x j, u (x * A.basis j) - u x = v (x * A.basis j) - v x) :
    ∀ x, u x - v x = u 1 - v 1 := by
  let f (x : Unit → G) := u (x ()) - v (x ())
  suffices hf : ∀ x y, boxStep A.basis x y → f x = f y from
    fun x => box_constant A.basis f hf (fun _ => x)
  intro x y hxy
  unfold f
  rcases hxy () with he | ⟨j, he⟩
  · rw [he]
  · rw [he, sub_eq_sub_iff_add_eq_add, add_comm, ← sub_eq_sub_iff_add_eq_add]
    exact (h _ _).symm

private theorem extend_weights (hw : ∀ x, (∀ i, A.rotation 1 i ≠ i → A.d 1 x i = 0) → A.d 1 x = 0)
    (v : G → ZMod p)
    (hv : ∀ g, A.aut g = g → ∀ x y, v (g * y) - v (g * x) = v y - v x) :
    ∃ f : G → ZMod p, (∀ g h, f (g * h) = f g + f h) ∧
      ∀ g, A.aut g = g → f g = v g - v 1 := by
  obtain ⟨w, h⟩ := A.weights v hv
  obtain ⟨L, hL, hw'⟩ := A.functional hw w
  obtain ⟨D, hD⟩ := A.potential L hL
  let d (x : ZMod p → G) := D (Finsupp.single (A.vertex x) 1)
  have he (x : G) (j : J) :
      d (diagonal (x * A.basis j)) - d (diagonal x) = v (x * A.basis j) - v x :=
    (A.potential_step D L hD _ _ (fun _ => Or.inr ⟨j, rfl⟩) (A.diag_ne x j)).trans
      ((hw' _ (A.diag_fixed x j)).trans (h x j))
  refine ⟨fun g => d (A.move g 1) - d 1, ?_, ?_⟩
  · intro g h
    have hm : A.move (g * h) 1 = A.move g (A.move h 1) := by
      ext
      simp [move]
    have hv' : d (A.move g (A.move h 1)) - d (A.move h 1) = d (A.move g 1) - d 1 :=
      A.invariant_difference D L hD g _
    dsimp only
    rw [hm, ← hv', sub_add_sub_cancel]
  · intro g hg
    have hp (n : ℕ) : (A.aut ^ n) g = g := by
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ]
        change (A.aut ^ n) (A.aut g) = g
        rw [hg, ih]
    have hm : A.move g 1 = diagonal g := by ext; simp [move, diagonal, hp]
    change d (A.move g 1) - d (diagonal 1) = v g - v 1
    rw [hm]
    have h' := A.diag_value (fun x => d (diagonal x)) v he g
    rw [sub_eq_sub_iff_add_eq_add] at h' ⊢
    exact h'.trans (add_comm _ _)

/-- Let `p` be prime and consider twisted translations for a free basis and an
automorphism killed by `p`. Suppose every one-boundary on the flag orbits over
the prime field that is supported on individually rotation-fixed orbits is zero.
Then every additive character of the fixed subgroup into the prime field extends
to the ambient group. -/
public theorem extend_character
    (hw : ∀ x, (∀ i, A.rotation 1 i ≠ i → A.d 1 x i = 0) → A.d 1 x = 0)
    (χ : MonoidHom.eqLocus A.aut.toMonoidHom (MonoidHom.id G) → ZMod p)
    (hχ : ∀ x y, χ (x * y) = χ x + χ y) :
    ∃ f : G → ZMod p, (∀ x y, f (x * y) = f x + f y) ∧
      ∀ x : MonoidHom.eqLocus A.aut.toMonoidHom (MonoidHom.id G), f x = χ x := by
  let H := MonoidHom.eqLocus A.aut.toMonoidHom (MonoidHom.id G)
  obtain ⟨r, _, hr, hc⟩ := right_representatives H
  let u (x : G) : H := ⟨x * (r x)⁻¹, hr x⟩
  let v (x : G) := χ (u x)
  have he (g : H) (x : G) : v (g.val * x) = χ g + v x := by
    have hr' : r (g.val * x) = r x := hc _ _ (by simp)
    have hu : u (g.val * x) = g * u x := Subtype.ext (by simp [u, hr', mul_assoc])
    exact (congrArg χ hu).trans (hχ _ _)
  have hv (g : G) (hg : A.aut g = g) (x y : G) : v (g * y) - v (g * x) = v y - v x := by
    rw [he (⟨g, hg⟩ : H) y, he (⟨g, hg⟩ : H) x, add_sub_add_left_eq_sub]
  obtain ⟨f, hf, h⟩ := A.extend_weights hw v hv
  refine ⟨f, hf, fun x => (h x x.property).trans ?_⟩
  have h' := he x 1
  rw [mul_one] at h'
  exact sub_eq_of_eq_add h'

end FreeGroup.FixedInertia.Twist
