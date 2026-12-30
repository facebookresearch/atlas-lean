/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.Stage

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.SmallCancellation.Internal.Displacement
import MathlibExt.GroupTheory.SmallCancellation.Internal.LoxodromicAction
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.PrimitiveRoots
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.QuotientGap
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.RescaledStage

/-!
# The uniform geometric step

This file chooses the constants of the construction and proves `exists_geoStep`: for these
constants, every group with a central element admits the geometric step `GeoStep`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

section SC
variable {z : Γ} {δ D ρ n C : ℕ} {T : ℕ}

private theorem ceilDiv_le_two (a M : ℕ) (hM : 2 ≤ M) : (a ⌈/⌉ M) ≤ (a + 1) / 2 := by
  refine (ceilDiv_le_iff_le_mul (by omega)).2 ?_
  have := Nat.mul_le_mul_right ((a + 1) / 2) hM
  omega

end SC

section Assembly
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- **From the quotient of the cone-off to a new space**: let `T ≥ 2 D + 7 δ + 1`, let the relator
set of a stage with gap constant `ρ'` be admissible at threshold `T`, and let the cone-off be
hyperbolic with constant `Δ ≥ 1`, `r₀ ≥ 1500 Δ` and `4 (r₀ + 1) 2 ^ r₀ ρ' < n`. Suppose that its
quotient is hyperbolic with constant `δb` and satisfies the condition `tors` of `GeoOut`, the
condition `gap` with the constant `ρb`, and the conditions `comm` and `rot` with the constants `Db`
and `C`. If `M ≥ 2`, `⌈δb / M⌉ + 1 ≤ δ`, `⌈Db / M⌉ + 1 ≤ D`, `ρb M ≤ ρ` and
`⌈(D + r₀ + 2) / M⌉ ≤ D`, then division of the distances of the quotient by `M` gives an outcome
`GeoOut` of the geometric step with the constants `δ`, `D`, `ρ`, `n` and `C`. -/
private theorem geoOut_of_quot {ρ' : ℕ} (hs : Stage z δ D ρ' n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} (hT : 2 * D + 7 * δ + 1 ≤ T) {Rel : Set Γ}
    (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hr : 1500 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ) (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ' < n)
    {δb Db ρb M : ℕ} (hM : 2 ≤ M) (hδ : (δb ⌈/⌉ M) + 1 ≤ δ) (hD : (Db ⌈/⌉ M) + 1 ≤ D)
    (hρ : ρb * M ≤ ρ) (hKM : ((D + r₀ + 2) ⌈/⌉ M) ≤ D)
    (hyp : ∀ x y u v : (stQ hs Rel hr₀).V, (stQ hs Rel hr₀).d x y + (stQ hs Rel hr₀).d u v ≤
      max ((stQ hs Rel hr₀).d x u + (stQ hs Rel hr₀).d y v)
        ((stQ hs Rel hr₀).d x v + (stQ hs Rel hr₀).d y u) + 2 * δb)
    (htors : ∀ g : Γ, ∀ m : ℕ, 0 < m → g ^ m ∈ nextN z n N Rel ⊔ zpowers z →
      (∃ c, ∃ r ∈ Rel, ∃ j i : ℤ, (c * (r ^ j * z ^ i) * c⁻¹)⁻¹ * g ∈ nextN z n N Rel) ∨
      (∃ c t, t ^ n ∈ N ⊔ zpowers z ∧ (c * t * c⁻¹)⁻¹ * g ∈ nextN z n N Rel))
    (hgap : ∀ g, g ^ n ∈ nextN z n N Rel ⊔ zpowers z ∨ ∀ k : ℕ, k ≤ ρb *
      (stQ hs Rel hr₀).d (stPt hs Rel hr₀) ((stQ hs Rel hr₀).act (g ^ k) (stPt hs Rel hr₀)))
    (hcomm : ∀ (x y : (stQ hs Rel hr₀).V) (g h : Γ), Db + C * ((stQ hs Rel hr₀).d x
        ((stQ hs Rel hr₀).act g x) + (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act g y) +
        (stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act h x) +
        (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act h y)) ≤ (stQ hs Rel hr₀).d x y →
      g * h * g⁻¹ * h⁻¹ ∈ nextN z n N Rel)
    (hrot : ∀ (x y : (stQ hs Rel hr₀).V) (g : Γ), g ^ n ∈ nextN z n N Rel ⊔ zpowers z →
      g ∉ nextN z n N Rel ⊔ zpowers z → (stQ hs Rel hr₀).d x y ≤ Db + C *
        ((stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act g x) +
          (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act g y))) :
    ∃ (S' : GSpace Γ δ) (x₀' : S'.V),
      GeoOut z δ D ρ n C N S x₀ (nextN z n N Rel) S' x₀' Rel := by
  have hNn := hs.normal
  have hNz := nz_normal hz hs.normal
  have hCL := cohenLyndon_of_coneHyp hs hz hRel hΔ hr hX hn
  have hapex : ∀ r ∈ Rel, ∀ a : ℤ, r ^ a ∈ nextN z n N Rel ⊔ zpowers z → (n : ℤ) ∣ a := by
    intro r hr a ha
    have hlox := (hRel.1 hr).1
    have hn : 0 < n := by omega
    exact apex_of_cohenLyndon n hn Rel hCL r hr (fun m hm => lox_zpow hs hlox hm) a ha
  have hzpow : ∀ j : ℤ, z ^ j ∈ nextN z n N Rel → z ^ j ∈ N := fun j hj =>
    zpow_of_cohenLyndon hz n Rel hCL j hj
  have hinj : ∀ g, S.d x₀ (S.act g x₀) ≤ 4 → g ∈ nextN z n N Rel → g ∈ N := by
    intro g hg4 hgN'
    by_contra hgN
    by_cases hgz : g ∈ N ⊔ zpowers z
    · apply hgN
      obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup_of_normal_left.1 hgz
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hw
      have hzj : z ^ j ∈ nextN z n N Rel := by
        have : z ^ j = u⁻¹ * (u * z ^ j) := by group
        rw [this]
        exact mul_mem (mem_sup_left (inv_mem hu) : u⁻¹ ∈ nextN z n N Rel) hgN'
      exact mul_mem hu (hzpow j hzj)
    · have h5 := green_base hs hz hRel hΔ hr hX hn hgN' hgz x₀
      have h4 := (S.cd_base_max (x₀ := x₀) (Rel := Rel) hr₀ x₀ (S.act g x₀)).trans
        (max_le (by norm_num) hg4)
      omega
  have hK := nextN_normal (z := z) (n := n) hs.normal Rel
  have hNK : N ≤ nextN z n N Rel := le_sup_left
  have hM0 : 0 < M := by omega
  let Sb : GSpace Γ δb := (stQ hs Rel hr₀).toG δb hyp
  let y₀ : Sb.V := stPt hs Rel hr₀
  let S' : GSpace Γ δ := (Sb.rescale M hM0).mono hδ
  refine ⟨S', y₀, ⟨hK, hNK, fun r hr => mem_sup_right (subset_normalClosure ⟨r, hr, rfl⟩), hzpow,
    hapex, htors, stQ_triv hs hr₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun g hg => kill_T hs hz hT hRel g (by omega), hinj⟩⟩
  · intro g
    rw [← stQ_zero_iff hs hr₀ g]
    exact Sb.rescale_d_eq_zero M hM0 _ _
  · intro g
    rcases hgap g with h' | h'
    · exact Or.inl h'
    · right
      intro k
      have := Sb.rescale_gap M hM0 ρb y₀ g h' k
      calc k ≤ ρb * M * (Sb.rescale M hM0).d y₀ ((Sb.rescale M hM0).act (g ^ k) y₀) := this
        _ ≤ ρ * S'.d y₀ (S'.act (g ^ k) y₀) := Nat.mul_le_mul_right _ hρ
  · intro x y g h' hxy
    apply hcomm x y g h'
    apply GSpace.rescale_overlap M hM0 Db C
    change D + C * ((Sb.d x (Sb.act g x) ⌈/⌉ M) + (Sb.d y (Sb.act g y) ⌈/⌉ M) +
      (Sb.d x (Sb.act h' x) ⌈/⌉ M) + (Sb.d y (Sb.act h' y) ⌈/⌉ M)) ≤ (Sb.d x y ⌈/⌉ M) at hxy
    change _ ≤ (Sb.d x y ⌈/⌉ M)
    have : (Db ⌈/⌉ M) + 1 + C * ((Sb.d x (Sb.act g x) ⌈/⌉ M) + (Sb.d y (Sb.act g y) ⌈/⌉ M) +
        (Sb.d x (Sb.act h' x) ⌈/⌉ M) + (Sb.d y (Sb.act h' y) ⌈/⌉ M)) ≤
        D + C * ((Sb.d x (Sb.act g x) ⌈/⌉ M) + (Sb.d y (Sb.act g y) ⌈/⌉ M) +
        (Sb.d x (Sb.act h' x) ⌈/⌉ M) + (Sb.d y (Sb.act h' y) ⌈/⌉ M)) := by omega
    exact le_trans this hxy
  · intro x y g h1 h2
    have := GSpace.rescale_rot M hM0 Db C _ _ _ (hrot x y g h1 h2)
    change (Sb.d x y ⌈/⌉ M) ≤ D + C * ((Sb.d x (Sb.act g x) ⌈/⌉ M) +
      (Sb.d y (Sb.act g y) ⌈/⌉ M))
    exact le_trans this (Nat.add_le_add_right hD _)
  · intro R
    refine (stQ_proper hs hz hRel hr₀ (R * M)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, ?_, rfl⟩
    have hs' := ceilDiv_spec (a := Sb.d y₀ (Sb.act g y₀)) hM0
    change (Sb.d y₀ (Sb.act g y₀) ⌈/⌉ M) ≤ R at hg
    change Sb.d y₀ (Sb.act g y₀) ≤ R * M
    have := Nat.mul_le_mul_left M hg
    nlinarith
  · intro v
    obtain ⟨g, hg⟩ := stQ_cocpt hs hr₀ v
    refine ⟨g, ?_⟩
    change (Sb.d v (Sb.act g y₀) ⌈/⌉ M) ≤ D
    exact le_trans ((gc_mul_ceilDiv hM0).monotone_l hg) hKM
  · intro g
    change (Sb.d y₀ (Sb.act g y₀) ⌈/⌉ M) ≤ _
    exact le_trans ((gc_mul_ceilDiv hM0).monotone_l (stQ_le hs hr₀ g)) (ceilDiv_le_two _ M hM)

/-- The displacement up to which the lifting arguments are used. -/
private abbrev LL (Δ : ℕ) : ℕ := 602 * delQ Δ

/-- For `r₀ ≥ 1` and `2 LL Δ ≤ r₀`, the foot-displacement bound of `foot_disp` for a vertex of level
at most `LL Δ` moved by at most `LL Δ`. -/
private abbrev EE (Δ : ℕ) : ℕ := 2 ^ (2 * LL Δ) * LL Δ

/-- The rotation constant of the quotient. -/
private abbrev Brot (D C r₀ Δ H : ℕ) : ℕ :=
  2 * (r₀ + H + LL Δ + 3) + (D + C * (EE Δ + EE Δ) + 2 * LL Δ + 1)

/-- The commutation constant of the quotient. -/
private abbrev Bcomm (D C r₀ Δ H : ℕ) : ℕ :=
  (D + C * (4 * EE Δ) + 2 * LL Δ + 1) + Brot D C r₀ Δ H + 500 * delQ Δ + 10

/-- **Rotations and commutation in the quotient of the cone-off**: let the relator set be
admissible, let the cone-off be hyperbolic with constant `Δ ≥ 1`, let `δ ≤ delQ Δ`, `r₀ ≥ 10 ^ 9 Δ`,
`r₀ > 10 LL Δ + 15` and `4 (r₀ + 1) 2 ^ r₀ ρ < n`, and let the stage satisfy `AxNear` for `EE Δ` and
`H`. Suppose that, for some `ρb ≥ 1`, every element `g` has `gⁿ ∈ N'⟨z⟩`, where `N'` is the next
normal subgroup, or satisfies `k ≤ ρb d(x₀, gᵏ x₀)` for every `k` in the quotient. Then the quotient
satisfies the condition `rot` of a stage with the constants `Brot D C r₀ Δ H` and `1` instead of `D`
and `C`, and the condition `comm` with the constants `Bcomm D C r₀ Δ H` and `20`. -/
private theorem quot_overlap (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (hδ : δ ≤ delQ Δ) (hL : 10 * LL Δ + 15 < r₀) {H : ℕ}
    (hH : AxNear z N S x₀ Rel (EE Δ) H) {ρb : ℕ} (hρb : 1 ≤ ρb)
    (hgap : ∀ g, g ^ n ∈ nextN z n N Rel ⊔ zpowers z ∨ ∀ k : ℕ, k ≤ ρb *
      (stQ hs Rel hr₀).d (stPt hs Rel hr₀) ((stQ hs Rel hr₀).act (g ^ k) (stPt hs Rel hr₀))) :
    (∀ (x y : (stQ hs Rel hr₀).V) (g : Γ), g ^ n ∈ nextN z n N Rel ⊔ zpowers z →
      g ∉ nextN z n N Rel ⊔ zpowers z → (stQ hs Rel hr₀).d x y ≤ Brot D C r₀ Δ H +
        ((stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act g x) +
          (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act g y))) ∧
    (∀ (x y : (stQ hs Rel hr₀).V) (g h : Γ), Bcomm D C r₀ Δ H + 20 * ((stQ hs Rel hr₀).d x
        ((stQ hs Rel hr₀).act g x) + (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act g y) +
        (stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act h x) +
        (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act h y)) ≤ (stQ hs Rel hr₀).d x y →
      g * h * g⁻¹ * h⁻¹ ∈ nextN z n N Rel) := by
  have hNn := hs.normal
  have hNz := nz_normal hz hs.normal
  have hK := nextN_normal (z := z) (n := n) hs.normal Rel
  have hKz := nz_normal hz hK
  have hNK : N ≤ nextN z n N Rel := le_sup_left
  have h4 := stQ_four hs hz hRel hr₀ hΔ (by omega) hX hn
  have hCL := cohenLyndon_of_coneHyp hs hz hRel hΔ (by omega) hX hn
  have hzinf : ∀ j : ℤ, z ^ j ∈ nextN z n N Rel → j = 0 := fun j hj =>
    hs.zinf j (zpow_of_cohenLyndon hz n Rel hCL j hj)
  have hd1 : 1 ≤ delQ Δ := by unfold delQ; omega
  let Sb : GSpace Γ (delQ Δ) := (stQ hs Rel hr₀).toG (delQ Δ) h4
  let y₀ : Sb.V := stPt hs Rel hr₀
  have htriv : ∀ g ∈ nextN z n N Rel ⊔ zpowers z, ∀ x, Sb.act g x = x :=
    stQ_triv hs hr₀
  have hd2 : ∀ a : ℕ, 1 ≤ a → 7 * a + 1 ≤ 200 * a := fun a h => by omega
  have hd3 : ∀ a : ℕ, 1 ≤ a → δ ≤ a → 4 * δ + 2 ≤ 200 * a := fun a h h' => by omega
  have hLL : 3 * (200 * delQ Δ) + 2 * delQ Δ ≤ LL Δ := by unfold LL; omega
  have hrot : ∀ (x y : Sb.V) (g : Γ), g ^ n ∈ nextN z n N Rel ⊔ zpowers z →
      g ∉ nextN z n N Rel ⊔ zpowers z →
      Sb.d x y ≤ Brot D C r₀ Δ H + (Sb.d x (Sb.act g x) + Sb.d y (Sb.act g y)) :=
    Sb.gen_rot hd1 htriv (n := n) (by omega) _ (fun x y g h1 h2 h3 h5 =>
      small_rot hs hz hRel hr₀ hΔ hσ hX hn (200 * delQ Δ) (LL Δ) H (hd3 _ hd1 hδ) hLL hL hH x y g h1
        h2 (le_trans h3 (hd2 _ hd1)) (le_trans h5 (hd2 _ hd1)))
  refine ⟨hrot, ?_⟩
  have hlox : LoxAct Sb (nextN z n N Rel ⊔ zpowers z) n ρb y₀ :=
    ⟨by omega, hρb, htriv, hgap, _, 1, fun x y g h1 h2 => by rw [one_mul]; exact hrot x y g h1 h2⟩
  intro x y g h hxy
  exact hlox.gen_comm hd1 hz hzinf (Brot D C r₀ Δ H) (D + C * (4 * EE Δ) + 2 * LL Δ + 1) hrot
    (fun x y g h h1 h2 h3 h5 h6 =>
      small_comm hs hz hRel hr₀ hΔ hσ hX hn (200 * delQ Δ) (LL Δ) hLL hL x y g h h1 h2 h3 h5 h6)
    x y g h hxy

end Assembly

private theorem ceilDiv_le_one {a M : ℕ} (hM : 0 < M) (h : a ≤ M) : (a ⌈/⌉ M) ≤ 1 :=
  (ceilDiv_le_iff_le_mul hM).2 (by rwa [mul_one])

/-- The numerical conditions on the constants of the cone-off, for `δ = D = 2`, `C = 20`, threshold
`T = 32` and axes that are `164`-quasi-convex: level `i₀`, number `μ` as in `GSpace.gu_geod`, cone
height `r₀`, hyperbolicity constant `Δ` and gap exponent `K₀`. -/
private structure Consts (i₀ μ r₀ K₀ Δ : ℕ) : Prop where
  hΔ : Δ = GSpace.delB i₀ μ + 12 * GSpace.errM i₀ μ + 4 * i₀ + 12
  h1 : 1 ≤ i₀
  h3 : i₀ + 3 ≤ r₀
  hT : 2 * 32 ≤ 2 ^ i₀
  hbig : 16 * (ovB 2 2 20 32 164 + 5 * (4 * 164 + 20 * 2 + 2) + 2) ≤ 2 ^ i₀
  hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m
  hσ : 1000000000 * Δ ≤ r₀
  hL : 10 * LL Δ + 15 < r₀
  hK : rhoc 2 2 20 32 164 * ((K₀ + 1) * ((2 * K₀ + 1) * (7 * delQ Δ + 1))) + 1 < 2 ^ (K₀ + 1)
  hr : 15 * ((K₀ + 1) * ((2 * K₀ + 1) * (7 * delQ Δ + 1))) + 15 ≤ r₀

private theorem consts_exist : ∃ i₀ μ r₀ K₀ Δ, Consts i₀ μ r₀ K₀ Δ := by
  refine ⟨22, 194, 2 ^ 130, 130, _, rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · norm_num [ovB]
  · intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have e : 104 * 2 ^ 22 * (m + 1) + 520 * 2 ^ 22 + 8 * 2 ^ 130 + 40 =
          (104 * 2 ^ 22 * m + 520 * 2 ^ 22 + 8 * 2 ^ 130 + 40) + 104 * 2 ^ 22 := by ring
      rw [e, pow_succ]
      omega
  · norm_num [GSpace.delB, GSpace.errM]
  · norm_num [GSpace.delB, GSpace.errM, LL, delQ]
  · norm_num [GSpace.delB, GSpace.errM, delQ, rhoc]
  · norm_num [GSpace.delB, GSpace.errM, delQ]

/-- The geometric step for `δ = D = 2`, `C = 20` and constants as in `Consts`, if `M` is at least
`2`, `delQ Δ`, `r₀ + 4` and the constant `Bcomm` for `H = 2 EE Δ + 162`, `ρ ≥ 2 ^ K₀ M`,
`15 ρ + 1 < 2 ^ (J + 1)`, `lam ≥ KJ 2 J`, and `n` is odd with `n > 4 (r₀ + 1) 2 ^ r₀ ρ lam`. -/
private theorem geoStep_of_consts {i₀ μ r₀ K₀ Δ : ℕ} (c : Consts i₀ μ r₀ K₀ Δ) {M ρ J lam n : ℕ}
    (hM : 2 ≤ M) (hM1 : delQ Δ ≤ M) (hM2 : Bcomm 2 20 r₀ Δ (2 * EE Δ + 5 * 32 + 2) ≤ M)
    (hM3 : 2 + r₀ + 2 ≤ M) (hρ : 2 ^ K₀ * M ≤ ρ) (hJ : ρ * (7 * 2 + 1) + 1 < 2 ^ (J + 1))
    (hlam : KJ 2 J ≤ lam) (hn : 4 * (r₀ + 1) * 2 ^ r₀ * (ρ * lam) < n) (hodd : Odd n) (z : Γ)
    (hz : ∀ g, z * g = g * z) : GeoStep z 2 2 ρ n 20 := by
  intro N S x₀ hs
  have hlam2 : 2 ≤ lam := le_trans (by unfold KJ; omega) hlam
  have hlam0 : 0 < lam := by omega
  have hM0 : 0 < M := by omega
  have hc2 : (2 ⌈/⌉ lam) + 1 ≤ 2 := by have := ceilDiv_le_one hlam0 hlam2; omega
  have hρ1 : 1 ≤ ρ := le_trans (Nat.mul_pos (Nat.two_pow_pos _) hM0) hρ
  have hρ' : 1 ≤ ρ * lam := Nat.mul_pos hρ1 hlam0
  have hs' := stage_scaled hs lam hlam0 hc2 hc2
  obtain ⟨Rel, hRel⟩ := exists_admissible (T := 32) hs' hz hodd
  have hQ : ∀ Y ∈ (S.scaled lam hlam0 hc2).axes x₀ Rel,
      (S.scaled lam hlam0 hc2).QConvex Y 164 := by
    rintro _ ⟨g, R, hR, rfl⟩
    exact scaled_qconvex hs J hJ lam hlam0 hc2 hlam (hRel.1 hR) g
  have hr₀ : 1 ≤ r₀ := by have := c.h3; omega
  have hX := coneHyp_of_qconvex hs' hz hRel 164 hQ c.h1 c.h3 c.hT c.hbig μ c.hμ
  rw [← c.hΔ] at hX
  have hΔ1 : 1 ≤ Δ := by rw [c.hΔ]; omega
  have hσ' : 1500 * Δ ≤ r₀ := by have := c.hσ; omega
  have hgap := gap_of_conegap hs' hz hRel hr₀ hΔ1 c.hσ hX hn (rhoc 2 2 20 32 164) K₀
    (fun t ht k => cone_gap_survivor hs' hz (by norm_num) (by norm_num) hRel hr₀ hX 164 hQ
      ht k) c.hK c.hr
  have hnear := scaled_axNear hs hz J hJ lam hlam0 hc2 hlam hRel.1 (EE Δ)
  have h2d : 2 ≤ delQ Δ := by unfold delQ; omega
  obtain ⟨hrot, hcomm⟩ := quot_overlap hs' hz hRel hr₀ hΔ1 c.hσ hX hn h2d c.hL hnear
    (Nat.one_le_two_pow (n := K₀)) hgap
  have h4 := stQ_four hs' hz hRel hr₀ hΔ1 (by have := c.hσ; omega) hX hn
  obtain ⟨S', y₀, o⟩ := geoOut_of_quot (ρ := ρ) (δ := 2) (D := 2) (C := 20) hs' hz (T := 32)
    (by norm_num) hRel hr₀ hΔ1 hσ' hX hn (δb := delQ Δ)
    (Db := Bcomm 2 20 r₀ Δ (2 * EE Δ + 5 * 32 + 2)) (ρb := 2 ^ K₀) hM
    (by have := ceilDiv_le_one hM0 hM1; omega) (by have := ceilDiv_le_one hM0 hM2; omega) hρ
    (by have := ceilDiv_le_one hM0 hM3; omega) h4
    (fun g m hm hg => torsion_class hs' hz hRel hr₀ hΔ1 c.hσ hX hn g m hm hg) hgap hcomm
    (fun x y g h1 h2 => by
      refine le_trans (hrot x y g h1 h2)
        (Nat.add_le_add ?_ (Nat.le_mul_of_pos_left _ (by norm_num)))
      exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hd : ∀ x y : S.V, (S.scaled lam hlam0 hc2).d x y ≤ S.d x y := by
    intro x y
    change (S.d x y ⌈/⌉ lam) ≤ S.d x y
    have h1 := (ceilDiv_spec (a := S.d x y) hlam0).2
    rcases Nat.eq_zero_or_pos (S.d x y) with h0 | h0
    · rw [h0, zero_ceilDiv]
    · by_contra hlt
      push Not at hlt
      have h2 := Nat.mul_le_mul_left lam (show S.d x y + 1 ≤ (S.d x y ⌈/⌉ lam) from hlt)
      have h3 : S.d x y ≤ lam * S.d x y := Nat.le_mul_of_pos_left _ hlam0
      rw [Nat.mul_add] at h2
      omega
  refine ⟨nextN z n N Rel, S', y₀, Rel, o.normal, o.le, o.rel, o.zpow, o.apex, o.tors, o.triv,
    o.zero_iff, o.gap, o.comm, o.rot, o.proper, o.cocpt, ?_, ?_, ?_⟩
  · intro g
    refine le_trans (o.shrink g) (Nat.div_le_div_right (Nat.add_le_add_right (hd _ _) 1))
  · intro g hg
    exact o.kill g (le_trans (hd _ _) hg)
  · intro g hg
    exact o.inj g (le_trans (hd _ _) hg)

/-- For some constants with `D ≥ 2`, `C ≥ 10`, `ρ ≥ 1` and `n > 0`, every group with a central
element `z` admits the geometric step. -/
theorem exists_geoStep : ∃ δ D ρ n C : ℕ, 2 ≤ D ∧ 10 ≤ C ∧ 1 ≤ ρ ∧ 0 < n ∧
    ∀ (Γ : Type) [Group Γ] (z : Γ), (∀ g, z * g = g * z) → GeoStep z δ D ρ n C := by
  obtain ⟨i₀, μ, r₀, K₀, Δ, c⟩ := consts_exist
  obtain ⟨M, hMd⟩ : ∃ M, M = 2 + delQ Δ + Bcomm 2 20 r₀ Δ (2 * EE Δ + 5 * 32 + 2) + (2 + r₀ + 2) :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 ^ K₀ * M := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ρ * (7 * 2 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = KJ 2 J := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (4 * (r₀ + 1) * 2 ^ r₀ * (ρ * lam)) + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by omega
  have hρ1 : 1 ≤ ρ := by rw [hρ]; exact Nat.mul_pos (Nat.two_pow_pos _) hM0
  refine ⟨2, 2, ρ, n, 20, le_rfl, by norm_num, hρ1, by omega, fun Γ _ z hz => ?_⟩
  exact geoStep_of_consts c (M := M) (ρ := ρ) (J := J) (lam := lam) (n := n) (by omega) (by omega)
    (by omega) (by omega) hρ.symm.le (by
      rw [← hJ]
      calc J < J + 1 := Nat.lt_succ_self J
        _ < 2 ^ (J + 1) := Nat.lt_two_pow_self) hlam.symm.le (by omega) ⟨_, hn⟩ z hz

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
