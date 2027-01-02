/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-isomorphic minimal relation modules

For the product of two cyclic groups of order five, double the second generator. An isomorphism
would act unimodularly on the two integral winding numbers. Counting edges with weights in
`ZMod 5` forces the determinant to be three times a square modulo five, excluding both signs.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MinimalRelationModulesKourovka4Problem54Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.54 (K. W.
Roggenkamp). UnsolvedMath record UM-00700261 (`KOU-4.54`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A minimal relation module of a finite group `G` is `R/[R, R]` for a presentation `1 → R → F → G → 1`
with `F` free of rank `d(G)` (Mathlib's `Group.rank G`, the minimal number of generators), with `G`
acting by conjugation (`g = π(u)` acts through conjugation by `u`, well defined because `R` acts
trivially on `R/[R, R]`). Two such modules are isomorphic as `ℤG`-modules when an isomorphism of the
abelian groups `Abelianization R₁ ≃ Abelianization R₂` intertwines the two actions.
-/

/-- For homomorphisms `π₁, π₂ : F_d → G` with kernels `Rᵢ = ker πᵢ`, some isomorphism
`f : R₁/[R₁, R₁] ≃ R₂/[R₂, R₂]` of the abelianized kernels intertwines conjugation by lifts with
equal images: whenever `π₁ u₁ = π₂ u₂`, `f` carries conjugation by `u₁` on `R₁/[R₁, R₁]` to
conjugation by `u₂` on `R₂/[R₂, R₂]`. When both maps are surjective, these are the relation
modules of two presentations of `G`, `g = π₁(u₁) = π₂(u₂)` acts on `Rᵢ/[Rᵢ, Rᵢ]` through
conjugation by `uᵢ`, and the condition says that `f` is an isomorphism of `ℤG`-modules. -/
def RelationModulesIsomorphic {G : Type*} [Group G] {d : ℕ} (π₁ π₂ : FreeGroup (Fin d) →* G) :
    Prop :=
  ∃ f : Group.Abelianization π₁.ker ≃* Group.Abelianization π₂.ker,
    ∀ u₁ u₂ : FreeGroup (Fin d), π₁ u₁ = π₂ u₂ → ∀ m : Group.Abelianization π₁.ker,
      f (Group.Abelianization.map (MulAut.conjNormal u₁ : π₁.ker ≃* π₁.ker).toMonoidHom m) =
        Group.Abelianization.map (MulAut.conjNormal u₂ : π₂.ker ≃* π₂.ker).toMonoidHom (f m)

/-- Kourovka 4.54 (K. W. Roggenkamp): any two minimal relation modules of a finite group `G` are
isomorphic: for any two presentations `1 → Rᵢ → F → G → 1` with `F` free of rank `d(G)`, the
minimal number of generators of `G`, the `ℤG`-modules `Rᵢ/[Rᵢ, Rᵢ]` are isomorphic. -/
def minimalRelationModulesIsomorphic : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (π₁ π₂ : FreeGroup (Fin (Group.rank G)) →* G),
    Function.Surjective π₁ → Function.Surjective π₂ → RelationModulesIsomorphic π₁ π₂

noncomputable section

open Group.Abelianization
open scoped commutatorElement

/-! ## Two presentations of the same group -/

private abbrev K := ZMod 5
private abbrev G := Multiplicative (K × K)
private abbrev F := FreeGroup (Fin 2)
private abbrev x : F := FreeGroup.of 0
private abbrev y : F := FreeGroup.of 1
private def step (i : Fin 2) : G := Multiplicative.ofAdd (if i = 0 then (1, 0) else (0, 1))
private def π₁ : F →* G := FreeGroup.lift step

private def twist : G ≃* G where
  toFun g := Multiplicative.ofAdd (g.toAdd.1, 2 * g.toAdd.2)
  invFun g := Multiplicative.ofAdd (g.toAdd.1, 3 * g.toAdd.2)
  left_inv g := by
    apply Multiplicative.toAdd.injective
    simp [← mul_assoc, show (3 : K) * 2 = 1 by decide]
  right_inv g := by
    apply Multiplicative.toAdd.injective
    simp [← mul_assoc, show (2 : K) * 3 = 1 by decide]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    simp [mul_add]

private def π₂ : F →* G := twist.toMonoidHom.comp π₁

private lemma fifth (g : G) : g ^ 5 = 1 := by
  apply Multiplicative.toAdd.injective
  ext <;> simp [nsmul_eq_mul, show (5 : K) = 0 by decide]

private lemma coordinates (g : G) : step 0 ^ g.toAdd.1.val * step 1 ^ g.toAdd.2.val = g := by
  apply Multiplicative.toAdd.injective
  ext <;> simp [step, nsmul_eq_mul]

private lemma onto₁ : Function.Surjective π₁ := by
  intro g
  refine ⟨x ^ g.toAdd.1.val * y ^ g.toAdd.2.val, ?_⟩
  simpa only [x, y, π₁, map_mul, map_pow, FreeGroup.lift_apply_of] using coordinates g

private lemma onto₂ : Function.Surjective π₂ := twist.surjective.comp onto₁

private lemma rank_two : Group.rank G = 2 := by
  have hu : Group.rank G ≤ 2 := by
    let s : Finset G := {step 0, step 1}
    have hs : Subgroup.closure (s : Set G) = ⊤ := by
      apply top_unique
      intro g _
      rw [← coordinates g]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [s])) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [s])) _)
    exact (Group.rank_le hs).trans (by change s.card ≤ 2; decide)
  let : Nontrivial G := ⟨step 0, step 1, by decide⟩
  have hp := Group.rank_pos G
  by_contra! hn
  obtain ⟨s, hs, h⟩ := Group.rank_spec G
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] at h
  have hl := orderOf_le_of_pow_eq_one (by decide : 0 < 5) (fifth g)
  rw [← Nat.card_zpowers, h, Subgroup.card_top, Nat.card_eq_fintype_card] at hl
  exact (by decide : ¬ Fintype.card G ≤ 5) hl

private abbrev R := π₁.ker
private abbrev M := Additive (Group.Abelianization R)
private def loop (r : R) : M := Additive.ofMul (of r)
private def act (u : F) : M →+ M :=
  (Group.Abelianization.map (MulAut.conjNormal u : R ≃* R).toMonoidHom).toAdditive

private lemma loop_surjective : Function.Surjective loop := by
  intro m
  obtain ⟨r, hr⟩ := surjective_of R m.toMul
  exact ⟨r, congrArg Additive.ofMul hr⟩

private lemma loop_mul (r s : R) : loop (r * s) = loop r + loop s := by
  simp [loop]

private lemma loop_inv (r : R) : loop r⁻¹ = -loop r := by
  simp [loop]

private def Intertwines (f : M ≃+ M) : Prop :=
  ∀ u v : F, π₁ u = π₂ v → ∀ m, f (act u m) = act v (f m)

private lemma transport (h : RelationModulesIsomorphic π₁ π₂) :
    ∃ f : M ≃+ M, Intertwines f := by
  obtain ⟨f, hf⟩ := h
  have hk : π₂.ker = R := MonoidHom.ker_comp_of_injective π₁ twist.toMonoidHom twist.injective
  let e := MulEquiv.subgroupCongr hk
  refine ⟨(f.trans e.abelianizationCongr).toAdditive, ?_⟩
  intro u v huv m
  change Additive.ofMul (e.abelianizationCongr (f (Group.Abelianization.map
    (MulAut.conjNormal u : R ≃* R).toMonoidHom m.toMul))) = Additive.ofMul
      (Group.Abelianization.map (MulAut.conjNormal v : R ≃* R).toMonoidHom
        (e.abelianizationCongr (f m.toMul)))
  rw [hf u v huv]
  obtain ⟨s, hs⟩ := surjective_of π₂.ker (f m.toMul)
  rw [← hs, map_of, Group.abelianizationCongr_of, Group.abelianizationCongr_of, map_of]
  rfl

/-! ## Commutators and invariant homomorphisms -/

private def turn (u : F) : M := loop ⟨u ^ 5, by rw [MonoidHom.mem_ker, map_pow, fifth]⟩
private def square (u v : F) : M := loop ⟨⁅u, v⁆, by
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]⟩

private lemma square_swap (u v : F) : square v u = -square u v := by
  unfold square
  rw [← loop_inv]
  exact congrArg loop (Subtype.ext (commutatorElement_inv u v).symm)

private lemma act_loop (u : F) (r : R) : act u (loop r) = loop (MulAut.conjNormal u r) := rfl

private lemma square_pow (u v : F) (n : ℕ) :
    square u (v ^ n) = ∑ i ∈ Finset.range n, act (v ^ i) (square u v) := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.sum_empty]
    have h : (⟨⁅u, (1 : F)⁆, by simp⟩ : R) = 1 := by
      apply Subtype.ext
      simp
    unfold square
    rw [h]
    simp [loop]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    unfold square
    rw [act_loop, ← loop_mul]
    apply congrArg loop
    apply Subtype.ext
    change ⁅u, v ^ n * v⁆ = ⁅u, v ^ n⁆ * (v ^ n * ⁅u, v⁆ * (v ^ n)⁻¹)
    rw [commutatorElement_mul_right_eq_mul_conj]
    simp only [mul_assoc]

private lemma turn_diff (u v : F) :
    act u (turn v) - turn v = ∑ i ∈ Finset.range 5, act (v ^ i) (square u v) := by
  rw [← square_pow, sub_eq_add_neg]
  unfold turn
  rw [act_loop, ← loop_inv, ← loop_mul]
  rfl

private lemma turn_fixed (u : F) : act u (turn u) = turn u := by
  unfold turn
  rw [act_loop]
  apply congrArg loop
  apply Subtype.ext
  change u * u ^ 5 * u⁻¹ = u ^ 5
  group

private def Invariant (h : M →+ ℤ) : Prop := ∀ u m, h (act u m) = h m

private def rep (g : G) : F := Function.surjInv onto₁ g

private def closePath (g : G) (w : F) : R :=
  ⟨rep g * w * (rep (g * π₁ w))⁻¹, by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, rep, Function.surjInv_eq, mul_inv_cancel]⟩

private lemma closePath_mul (g : G) (u v : F) :
    closePath g (u * v) = closePath g u * closePath (g * π₁ u) v := by
  apply Subtype.ext
  simp [closePath, mul_assoc]

-- Sum over all possible starting vertices. This extends 25 times an invariant form on
-- loops to a homomorphism on words, so vanishing on the two turns suffices.
private lemma invariant_zero (h : M →+ ℤ) (inv : Invariant h)
    (hx : h (turn x) = 0) (hy : h (turn y) = 0) (m : M) : h m = 0 := by
  let t (w : F) := ∑ g : G, h (loop (closePath g w))
  have tm (u v : F) : t (u * v) = t u + t v := by
    simp only [t, closePath_mul, loop_mul, map_add, Finset.sum_add_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight (π₁ u)) (fun g => h (loop (closePath g v)))
  have tr (r : R) : t r = 25 * h (loop r) := by
    have hr (g : G) : h (loop (closePath g r)) = h (loop r) := by
      have he : closePath g r = MulAut.conjNormal (rep g) r := by
        apply Subtype.ext
        simp [closePath, MonoidHom.mem_ker.mp r.property]
      rw [he, ← act_loop, inv]
    simp only [t, hr, Finset.sum_const, Finset.card_univ, show Fintype.card G = 25 by decide,
      nsmul_eq_mul, Nat.cast_ofNat]
  have tt (u : F) (hu : h (turn u) = 0) : t u = 0 := by
    have ht : t (u ^ 5) = 25 * h (turn u) := tr ⟨u ^ 5, by rw [MonoidHom.mem_ker, map_pow, fifth]⟩
    rw [hu, mul_zero, pow_succ, pow_succ, pow_succ, pow_succ, pow_one, tm, tm, tm, tm] at ht
    omega
  have ht (w : F) : t w = 0 := by
    have ho : t 1 = 0 := by simpa using (tm 1 1).symm
    induction w using FreeGroup.induction_on with
    | one => exact ho
    | of i =>
      fin_cases i
      · exact tt x hx
      · exact tt y hy
    | inv_of i ih =>
      have he := tm (FreeGroup.of i)⁻¹ (FreeGroup.of i)
      rwa [inv_mul_cancel, ho, ih, add_zero, eq_comm] at he
    | mul u v hu hv => rw [tm, hu, hv, add_zero]
  obtain ⟨r, rfl⟩ := loop_surjective m
  have hr := tr r
  rw [ht] at hr
  omega

/-! ## Edge counts on the five-by-five torus -/

private abbrev Weight := Fin 2 → G → ℤ

-- A word gives a path from each possible start. The wreath product uses inverse
-- translation on functions, so the coordinate indexed by g⁻¹ records the path from g.
private def walk (a : Weight) : F →* (Multiplicative ℤ ≀ᵣ G) :=
  FreeGroup.lift fun i => ⟨fun g => Multiplicative.ofAdd (a i g⁻¹), step i⟩

private def path (a : Weight) (w : F) (g : G) : ℤ := ((walk a w).left g⁻¹).toAdd

private lemma path_step (a : Weight) (i : Fin 2) (g : G) :
    path a (FreeGroup.of i) g = a i g := by
  simp [path, walk]

private lemma path_mul (a : Weight) (u v : F) (g : G) :
    path a (u * v) g = path a u g + path a v (g * π₁ u) := by
  have h : RegularWreathProduct.rightHom.comp (walk a) = π₁ := by
    apply FreeGroup.ext_hom
    intro i
    simp [walk, π₁]
  have hu : (walk a u).right = π₁ u := DFunLike.congr_fun h u
  simp [path, hu]

private def integral (a : Weight) : M →+ ℤ :=
  MonoidHom.toAdditiveLeft (Group.Abelianization.lift (show R →* Multiplicative ℤ from
    { toFun := fun r => Multiplicative.ofAdd (path a r 1)
      map_one' := by simp [path]
      map_mul' := by
        intro r s
        simp only [Subgroup.coe_mul, path_mul, MonoidHom.mem_ker.mp r.property, mul_one,
          ofAdd_add] }))

private lemma integral_act (a : Weight) (u : F) (r : R) :
    integral a (act u (loop r)) = path a r (π₁ u) := by
  change path a (u * (r : F) * u⁻¹) 1 = _
  have h := path_mul a u u⁻¹ 1
  rw [mul_inv_cancel, one_mul, show path a 1 1 = 0 by simp [path]] at h
  rw [path_mul, path_mul, map_mul, MonoidHom.mem_ker.mp r.property, mul_one, one_mul]
  omega

-- A path identity compatible with concatenation only has to be checked on positive edges.
private lemma path_zero {A : Type} [AddCommGroup A] (p : F → G → A)
    (hm : ∀ u v g, p (u * v) g = p u g + p v (g * π₁ u))
    (hs : ∀ i g, p (FreeGroup.of i) g = 0) (w : F) (g : G) : p w g = 0 := by
  have h1 (s : G) : p 1 s = 0 := by
    simpa using (hm 1 1 s).symm
  induction w using FreeGroup.induction_on generalizing g with
  | one => exact h1 g
  | of i => exact hs i g
  | inv_of i ih =>
    have h := hm (FreeGroup.of i)⁻¹ (FreeGroup.of i) g
    rwa [inv_mul_cancel, h1, ih, add_zero, eq_comm] at h
  | mul u v hu hv => rw [hm, hu, hv, add_zero]

private def coord (i : Fin 2) (g : G) : K := if i = 0 then g.toAdd.1 else g.toAdd.2
private def wrap (i : Fin 2) : Weight := fun j g => if j = i ∧ coord i g = 4 then 1 else 0
private def weighted (i : Fin 2) : Weight := fun j g => (coord (1 - i) g).val * wrap i j g
private def wind (i : Fin 2) := integral (wrap i)
private def count (i : Fin 2) := (Int.castAddHom K).comp (integral (weighted i))

-- Five times the number of crossings of a cut, plus the change of the chosen coordinate
-- representative, is the exponent sum. For a loop only the first term remains.
private def displacement (i : Fin 2) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if i = j then 1 else 0)

private lemma crossings (i : Fin 2) (r : R) (g : G) :
    5 * path (wrap i) r g = (displacement i r).toAdd := by
  let v (s : G) : ℤ := (coord i s).val
  let p (w : F) (s : G) := 5 * path (wrap i) w s + v (s * π₁ w) - v s -
    (displacement i w).toAdd
  have hm (u w : F) (s : G) : p (u * w) s = p u s + p w (s * π₁ u) := by
    simp only [p, path_mul, map_mul, mul_assoc, toAdd_mul]
    ring
  have hs (j : Fin 2) (s : G) : p (FreeGroup.of j) s = 0 := by
    simp only [p, v, path_step, π₁, displacement, FreeGroup.lift_apply_of, toAdd_ofAdd]
    clear hm p v
    revert i j s
    decide
  have h := path_zero p hm hs r g
  simp only [p, MonoidHom.mem_ker.mp r.property, mul_one] at h
  omega

private lemma wind_invariant (i : Fin 2) : Invariant (wind i) := by
  intro u m
  obtain ⟨r, rfl⟩ := loop_surjective m
  unfold wind
  rw [integral_act]
  change _ = path (wrap i) r 1
  have h := crossings i r (π₁ u)
  have h' := crossings i r 1
  omega

private lemma wind_turn (i j : Fin 2) :
    wind i (turn (FreeGroup.of j)) = if i = j then 1 else 0 := by
  let r : R := ⟨FreeGroup.of j ^ 5, by rw [MonoidHom.mem_ker, map_pow, fifth]⟩
  change path (wrap i) r 1 = _
  have h := crossings i r 1
  simp only [r, map_pow, displacement, FreeGroup.lift_apply_of, toAdd_pow, toAdd_ofAdd,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  exact mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) h

private lemma coord_mul (i : Fin 2) (g h : G) : coord i (g * h) = coord i g + coord i h := by
  unfold coord
  split <;> rfl

-- Translating a weighted crossing adds the transverse displacement to its weight.
private lemma count_diff (i : Fin 2) (u : F) (hu : coord i (π₁ u) = 0) (m : M) :
    count i (act u m) - count i m = coord (1 - i) (π₁ u) * (wind i m : K) := by
  let p (w : F) (g : G) : K := (path (weighted i) w (π₁ u * g) : K) -
    path (weighted i) w g - coord (1 - i) (π₁ u) * path (wrap i) w g
  have hm (v w : F) (g : G) : p (v * w) g = p v g + p w (g * π₁ v) := by
    simp only [p, path_mul, Int.cast_add, mul_assoc]
    ring
  have hs (j : Fin 2) (g : G) : p (FreeGroup.of j) g = 0 := by
    simp [p, path_step, weighted, wrap, coord_mul, hu]
    split <;> simp
  obtain ⟨r, rfl⟩ := loop_surjective m
  change (integral (weighted i) (act u (loop r)) : K) - (path (weighted i) r 1 : K) =
    _ * path (wrap i) r 1
  rw [integral_act]
  simpa only [p, mul_one, sub_eq_zero] using path_zero p hm hs r 1

-- The five translates count each edge of that direction once, with its transverse
-- coordinate as weight. Together the two sums integrate the gradient of (s,t) ↦ s*t.
private lemma count_norm (m : M) :
    (∑ i ∈ Finset.range 5, count 1 (act ((y ^ 3) ^ i) m)) +
      (∑ i ∈ Finset.range 5, count 0 (act (x ^ i) m)) = 0 := by
  let v (g : G) := coord 0 g * coord 1 g
  let p (w : F) (g : G) : K :=
    (∑ i ∈ Finset.range 5, (path (weighted 1) w ((step 1 ^ 3) ^ i * g) : K)) +
      (∑ i ∈ Finset.range 5, (path (weighted 0) w (step 0 ^ i * g) : K)) -
      (v (g * π₁ w) - v g)
  have hm (u w : F) (g : G) : p (u * w) g = p u g + p w (g * π₁ u) := by
    simp only [p, path_mul, Int.cast_add, map_mul, mul_assoc, Finset.sum_add_distrib]
    abel
  have hs (j : Fin 2) (g : G) : p (FreeGroup.of j) g = 0 := by
    simp only [p, v, path_step, π₁, FreeGroup.lift_apply_of]
    revert j g
    decide
  obtain ⟨r, rfl⟩ := loop_surjective m
  have h := path_zero p hm hs r 1
  simp only [p, MonoidHom.mem_ker.mp r.property, mul_one, sub_self, sub_zero] at h
  simpa only [count, AddMonoidHom.comp_apply, Int.coe_castAddHom, integral_act, map_pow,
    x, y, π₁, FreeGroup.lift_apply_of] using h

/-! ## The determinant obstruction -/

private lemma wind_comp (f : M ≃+ M) (hf : Intertwines f) (i : Fin 2) (m : M) :
    wind i (f m) = wind 0 m * wind i (f (turn x)) + wind 1 m * wind i (f (turn y)) := by
  let h := (wind i).comp f.toAddMonoidHom -
    (wind i (f (turn x)) • wind 0 + wind i (f (turn y)) • wind 1)
  have hi : Invariant h := by
    intro u n
    obtain ⟨v, hv⟩ := onto₂ (π₁ u)
    simp [h, hf u v hv.symm, wind_invariant i v, wind_invariant 0 u, wind_invariant 1 u]
  have hz := invariant_zero h hi (by simp [h, x, wind_turn]) (by simp [h, y, wind_turn]) m
  simpa [h, sub_eq_zero, zsmul_eq_mul, mul_comm] using hz

-- The windings of the turns are the two standard basis vectors. Taking windings of
-- their preimages gives an integral right inverse to the matrix of their images.
private lemma unimodular (f : M ≃+ M) (hf : Intertwines f) :
    IsUnit (wind 0 (f (turn x)) * wind 1 (f (turn y)) -
      wind 1 (f (turn x)) * wind 0 (f (turn y))) := by
  let p := f.symm (turn x)
  let q := f.symm (turn y)
  have h (i j : Fin 2) := wind_comp f hf i (f.symm (turn (FreeGroup.of j)))
  simp only [AddEquiv.apply_symm_apply, wind_turn] at h
  rw [isUnit_iff_dvd_one]
  refine ⟨wind 0 p * wind 1 q - wind 1 p * wind 0 q, ?_⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  norm_num at h00 h01 h10 h11
  have hd := congrArg₂ (· - ·) (congrArg₂ (· * ·) h00 h11) (congrArg₂ (· * ·) h01 h10)
  calc
    1 = (1 : ℤ) * 1 - 0 * 0 := by norm_num
    _ = _ := hd.trans (by dsimp [p, q, x, y]; ring)

-- The second presentation lifts the first one's vertical step by y³. Apply the two
-- counters to the conjugation identities for the turns, then eliminate the square.
private lemma residues (f : M ≃+ M) (hf : Intertwines f) :
    (wind 1 (f (turn x)) : K) = 0 ∧ (wind 1 (f (turn y)) : K) = 3 * wind 0 (f (turn x)) := by
  have hx : π₁ x = π₂ x := by
    simp only [π₂, MonoidHom.comp_apply, π₁, x, FreeGroup.lift_apply_of]
    decide
  have hy : π₁ y = π₂ (y ^ 3) := by
    simp only [π₂, MonoidHom.comp_apply, map_pow, π₁, y, FreeGroup.lift_apply_of]
    decide
  have hx' (n : ℕ) : π₁ (x ^ n) = π₂ (x ^ n) := by rw [map_pow, hx, map_pow]
  have hy' (n : ℕ) : π₁ (y ^ n) = π₂ ((y ^ 3) ^ n) := by
    rw [map_pow, map_pow π₂ (y ^ 3), hy]
  have dx (m : M) : count 1 (act x m) - count 1 m = wind 1 m := by
    rw [count_diff 1 x (by simp [coord, π₁, x, step]),
      show coord (1 - 1) (π₁ x) = 1 by simp [coord, π₁, x, step], one_mul]
  have dy (m : M) : count 0 (act (y ^ 3) m) - count 0 m = 3 * wind 0 m := by
    rw [count_diff 0 (y ^ 3) (by simp [coord, π₁, y, step]),
      show coord (1 - 0) (π₁ (y ^ 3)) = 3 by simp [coord, π₁, y, step, nsmul_eq_mul]]
  constructor
  · rw [← dx, ← hf x x hx, turn_fixed, sub_self]
  · have hxy := congrArg (count 1) (congrArg f (turn_diff x y))
    have hyx := congrArg (count 0) (congrArg f (turn_diff y x))
    simp only [map_sub, map_sum, hf x x hx, hf _ _ (hy' _), dx] at hxy
    rw [square_swap x y] at hyx
    simp only [map_sub, map_sum, hf y _ hy, hf _ _ (hx' _), dy, map_neg,
      Finset.sum_neg_distrib] at hyx
    exact hxy.trans ((eq_neg_of_add_eq_zero_left (count_norm (f (square x y)))).trans hyx.symm)

private lemma obstruction (f : M ≃+ M) (hf : Intertwines f) : False := by
  obtain ⟨hb, hd⟩ := residues f hf
  have bad : ∀ a : K, a * (3 * a) ≠ 1 ∧ a * (3 * a) ≠ -1 := by decide
  have h := bad (wind 0 (f (turn x)))
  rcases Int.isUnit_iff.mp (unimodular f hf) with ht | ht
  · apply h.1
    simpa [hb, hd] using congrArg (Int.cast : ℤ → K) ht
  · apply h.2
    simpa [hb, hd] using congrArg (Int.cast : ℤ → K) ht

end

/--
Resolved false: Linnell and Sieradski-Dyer exhibit finite groups with non-isomorphic minimal
relation modules. Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.54 (K. W. Roggenkamp); resolution:
P. A. Linnell, Ph. D. Thesis, Cambridge, 1979; A. J. Sieradski and M. N. Dyer, Distinguishing
arithmetic for certain stably isomorphic modules, J. Pure Appl. Algebra 15 (1979), 199-217, Kourovka
Archive of Solved Problems, Problem 4.54, https://doi.org/10.1016/0022-4049(79)90034-3.
-/
public theorem minimalRelationModulesIsomorphic_refuted : ¬ minimalRelationModulesIsomorphic := by
  intro h
  have hG := h G
  rw [rank_two] at hG
  obtain ⟨f, hf⟩ := transport (hG π₁ π₂ onto₁ onto₂)
  exact obstruction f hf

end MathlibExt.GroupTheory.MinimalRelationModulesKourovka4Problem54Wanted
