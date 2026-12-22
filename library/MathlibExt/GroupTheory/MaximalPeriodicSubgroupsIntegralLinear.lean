/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import MathlibExt.GroupTheory.SelbergFiniteIndexTorsionFree
import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Stabilization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal periodic subgroups of integral linear groups (Kourovka Notebook Problem 1.73)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.73 (V. P.
Platonov). UnsolvedMath record UM-00700064 (`KOU-1.73`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A finitely generated linear group over the integers is a finitely generated subgroup `G` of some
`GL_n(ℤ)`. A periodic subgroup has all elements of finite order; maximal periodic subgroups of `G`
and their conjugacy are taken inside `G`.

We use a two-block version of the counterexample. On each plane a reflection exchanges the
coordinates and a shear adds four times the second coordinate to the first. The two reflections
are independent, but the shear acts simultaneously on both planes. A reduced orbit calculation
shows that a matrix commuting with the reflection has total shear exponent zero. This separates
infinitely many involutions up to conjugacy. Selberg's lemma makes every periodic subgroup finite,
so finitely many conjugacy classes of maximal periodic subgroups could not contain them all.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MaximalPeriodicSubgroupsIntegralLinearKourovka1Problem73Wanted

/-- The subgroup `H` is periodic: every element has finite order. -/
def IsPeriodic {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ x ∈ H, IsOfFinOrder x

/-- `H` is a maximal periodic subgroup: periodic and contained in no strictly larger periodic
subgroup. -/
def IsMaximalPeriodic {G : Type} [Group G] (H : Subgroup G) : Prop :=
  IsPeriodic H ∧ ∀ K : Subgroup G, IsPeriodic K → H ≤ K → K = H

/-- Kourovka 1.73 (V. P. Platonov): in every finitely generated subgroup `G` of some `GL_n(ℤ)`, the
maximal periodic subgroups fall into finitely many conjugacy classes: there is a finite set `F` of
subgroups such that every maximal periodic subgroup is `g K g⁻¹` for some `K ∈ F` and `g ∈ G`. -/
def finitelyManyMaximalPeriodicClasses : Prop :=
  ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℤ)), G.FG →
    ∃ F : Set (Subgroup G), F.Finite ∧ ∀ H : Subgroup G, IsMaximalPeriodic H →
      ∃ K ∈ F, ∃ g : G, ∀ x : G, x ∈ H ↔ g⁻¹ * x * g ∈ K

private abbrev Plane := GL (Fin 2) ℤ
private abbrev Vector := Fin 2 → ℤ

-- An alternating sequence of nonzero shears, with its longer coordinate written first.
private inductive Ray : ℤ → ℤ → ℤ → Prop
  | base : Ray 1 1 0
  | turn {x y t : ℤ} (h : Ray x y t) {k : ℤ} (hk : k ≠ 0) :
      Ray (y + 4 * k * x) x (t + k)

private theorem growth {x y k : ℤ} (hx : 0 < |x|) (hy : |y| ≤ |x|) (hk : k ≠ 0) :
    |x| < |y + 4 * k * x| := by
  have htriangle := abs_add_le (y + 4 * k * x) (-y)
  rw [show y + 4 * k * x + -y = 4 * k * x by ring, abs_neg, abs_mul, abs_mul] at htriangle
  have hpos := abs_pos.mpr hk
  have hprod := mul_nonneg (show 0 ≤ |k| - 1 by omega) (abs_nonneg x)
  norm_num at htriangle
  nlinarith

private theorem ray_bounds {x y t : ℤ} (h : Ray x y t) :
    0 < |x| ∧ |y| ≤ |x| ∧ (x = y → t = 0) := by
  induction h with
  | base => decide
  | turn h hk ih =>
    have hg := growth ih.1 ih.2.1 hk
    refine ⟨lt_trans ih.1 hg, hg.le, fun he => ?_⟩
    rw [he] at hg
    exact (lt_irrefl _ hg).elim

private def Reach (x y t : ℤ) : Prop := Ray x y t ∨ Ray y x t

private theorem reach_translate {x y t : ℤ} (h : Reach x y t) (k : ℤ) :
    Reach (x + 4 * k * y) y (t + k) := by
  by_cases hk : k = 0
  · simpa [hk] using h
  rcases h with h | h
  · cases h with
    | base => exact Or.inl (.turn .base hk)
    | @turn _ b u lprev l _ =>
      rw [show b + 4 * l * y + 4 * k * y = b + 4 * (l + k) * y by ring, add_assoc u]
      by_cases hz : l + k = 0
      · simpa [hz, Reach] using (Or.inr lprev : Ray b y u ∨ Ray y b u)
      · exact Or.inl (.turn lprev hz)
  · exact Or.inl (.turn h hk)

private def reflection : Plane := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

private def shear (k : ℤ) : Plane where
  val := !![1, 4 * k; 0, 1]
  inv := !![1, -(4 * k); 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem shear_add (k l : ℤ) : shear (k + l) = shear k * shear l := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_comm]

private theorem shear_nat (n : ℕ) : shear (n : ℤ) = shear 1 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.cast_succ, shear_add, ih, pow_succ]

private def act (A : Plane) (v : Vector) : Vector := A.val.mulVec v

private theorem act_one (v : Vector) : act 1 v = v := Matrix.one_mulVec _

private theorem act_mul (A B : Plane) (v : Vector) : act (A * B) v = act A (act B v) :=
  (Matrix.mulVec_mulVec _ _ _).symm

private theorem act_flip (v : Vector) : act reflection v = ![v 1, v 0] := by
  funext i; fin_cases i <;> simp [act, reflection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem act_shear (k : ℤ) (v : Vector) : act (shear k) v = ![v 0 + 4 * k * v 1, v 1] := by
  funext i; fin_cases i <;> simp [act, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def Shifts (A : Plane) (k : ℤ) : Prop :=
  ∀ v : Vector, ∀ t : ℤ, Reach (v 0) (v 1) t ↔ Reach (act A v 0) (act A v 1) (t + k)

private theorem shifts_one : Shifts 1 0 := by simp [Shifts, act_one]

private theorem shifts_mul {A B : Plane} {k l : ℤ} (ha : Shifts A k) (hb : Shifts B l) :
    Shifts (A * B) (k + l) := by
  intro v t
  simpa [act_mul, add_assoc, add_comm l k] using (hb v t).trans (ha (act B v) (t + l))

private theorem shifts_inv {A : Plane} {k : ℤ} (ha : Shifts A k) : Shifts A⁻¹ (-k) := by
  intro v t
  simpa [← act_mul, act_one] using (ha (act A⁻¹ v) (t + -k)).symm

private theorem shifts_flip : Shifts reflection 0 := by
  intro v t
  simpa [act_flip, Reach] using (or_comm (a := Ray (v 0) (v 1) t) (b := Ray (v 1) (v 0) t))

private theorem shifts_shear (k : ℤ) : Shifts (shear k) k := by
  intro v t
  simp only [act_shear, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · exact fun h => reach_translate h k
  · intro h
    have h' := reach_translate h (-k)
    convert h' using 1 <;> ring

private theorem centralizer_shift {A : Plane} {k : ℤ} (hs : Shifts A k)
    (hc : reflection * A = A * reflection) : k = 0 := by
  let v : Vector := ![1, 1]
  have hv : act reflection v = v := by rw [act_flip]; rfl
  have hfix : act reflection (act A v) = act A v := by rw [← act_mul, hc, act_mul, hv]
  have hxy : act A v 1 = act A v 0 := by simpa [act_flip] using congrFun hfix 0
  have hh := (hs v 0).mp (Or.inl Ray.base)
  rw [zero_add] at hh
  exact hh.elim (fun h => (ray_bounds h).2.2 hxy.symm) (fun h => (ray_bounds h).2.2 hxy)

private abbrev PairGroup := Plane × Plane

private def generators : Set PairGroup :=
  {(reflection, 1), (1, reflection), (shear 1, shear 1)}

private abbrev diagonalGroup := Subgroup.closure generators

private theorem common_shift (g : diagonalGroup) :
    ∃ k : ℤ, Shifts g.val.1 k ∧ Shifts g.val.2 k := by
  have hj : ∀ g ∈ generators, ∃ k : ℤ, Shifts g.1 k ∧ Shifts g.2 k := by
    intro g hg
    rcases hg with h | h | h <;> subst g
    · exact ⟨0, shifts_flip, shifts_one⟩
    · exact ⟨0, shifts_one, shifts_flip⟩
    · exact ⟨1, shifts_shear _, shifts_shear _⟩
  obtain ⟨a, ha⟩ := g
  change ∃ k : ℤ, Shifts a.1 k ∧ Shifts a.2 k
  induction ha using Subgroup.closure_induction with
  | mem g hg => exact hj g hg
  | one => exact ⟨0, shifts_one, shifts_one⟩
  | mul a b _ _ ha hb =>
    obtain ⟨k, hk₁, hk₂⟩ := ha
    obtain ⟨l, hl₁, hl₂⟩ := hb
    exact ⟨k + l, shifts_mul hk₁ hl₁, shifts_mul hk₂ hl₂⟩
  | inv a _ ha =>
    obtain ⟨k, hk₁, hk₂⟩ := ha
    exact ⟨-k, shifts_inv hk₁, shifts_inv hk₂⟩

private def tilted (n : ℕ) : Plane := (shear n)⁻¹ * reflection * shear n

private def witness (n : ℕ) : diagonalGroup := by
  have h₁ : (reflection, (1 : Plane)) ∈ diagonalGroup :=
    Subgroup.subset_closure (by simp [generators])
  have h₂ : ((1 : Plane), reflection) ∈ diagonalGroup :=
    Subgroup.subset_closure (by simp [generators])
  have h₃ : (shear 1, shear 1) ∈ diagonalGroup := Subgroup.subset_closure (by simp [generators])
  have h₄ := diagonalGroup.pow_mem h₃ n
  refine ⟨(reflection, tilted n), ?_⟩
  have hw := diagonalGroup.mul_mem h₁
    (diagonalGroup.mul_mem (diagonalGroup.mul_mem (diagonalGroup.inv_mem h₄) h₂) h₄)
  change (reflection * ((shear 1 ^ n)⁻¹ * 1 * shear 1 ^ n),
    1 * ((shear 1 ^ n)⁻¹ * reflection * shear 1 ^ n)) ∈ diagonalGroup at hw
  simpa [tilted, shear_nat] using hw

private theorem witness_square (n : ℕ) : witness n * witness n = 1 := by
  have hr : reflection * reflection = 1 := by decide
  apply Subtype.ext
  apply Prod.ext
  · exact hr
  · change ((shear n)⁻¹ * reflection * shear n) * ((shear n)⁻¹ * reflection * shear n) = 1
    calc
      _ = (shear n)⁻¹ * (reflection * reflection) * shear n := by group
      _ = 1 := by simp [hr]

private theorem separate {m n : ℕ} (g : diagonalGroup) (h : witness m * g = g * witness n) :
    m = n := by
  obtain ⟨k, h₁, h₂⟩ := common_shift g
  have hc₁ : reflection * g.val.1 = g.val.1 * reflection :=
    congrArg (fun z : diagonalGroup => z.val.1) h
  have hc₂ : tilted m * g.val.2 = g.val.2 * tilted n :=
    congrArg (fun z : diagonalGroup => z.val.2) h
  have hk := centralizer_shift h₁ hc₁
  have hc : reflection * (shear m * g.val.2 * (shear n)⁻¹) =
      shear m * g.val.2 * (shear n)⁻¹ * reflection := by
    calc
      _ = shear m * (tilted m * g.val.2) * (shear n)⁻¹ := by unfold tilted; group
      _ = shear m * (g.val.2 * tilted n) * (shear n)⁻¹ := by rw [hc₂]
      _ = _ := by unfold tilted; group
  have hz := centralizer_shift
    (shifts_mul (shifts_mul (shifts_shear m) h₂) (shifts_inv (shifts_shear n))) hc
  omega

open Matrix.GeneralLinearGroup in
private def blocks : PairGroup →* GL (Fin 4) ℤ :=
  (reindexMulEquiv (finSumFinEquiv (m := 2) (n := 2))).toMonoidHom.comp
    (blockDiagonalHom (Fin 2) (Fin 2) ℤ)

open Matrix.GeneralLinearGroup in
private theorem blocks_inj : Function.Injective blocks := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have he := (reindexMulEquiv (A := ℤ) (finSumFinEquiv (m := 2) (n := 2))).injective h
  have hv := congrArg Units.val he
  simp only [coe_blockDiagonalHom] at hv
  exact Prod.ext (Units.ext (congrArg Matrix.toBlocks₁₁ hv))
    (Units.ext (congrArg Matrix.toBlocks₂₂ hv))

private theorem image_fg {X Y : Type} [Group X] [Group Y] (G : Subgroup X) (f : X →* Y)
    (hG : G.FG) : (G.map f).FG := by
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp hG
  exact (Subgroup.fg_iff _).mpr ⟨f '' S, by rw [← MonoidHom.map_closure, hS], hfin.image _⟩

open MathlibExt.GroupTheory.LinearGroupFinitenessWanted in
private theorem periodic_finite {n : ℕ} (G : Subgroup (GL (Fin n) ℤ)) (hG : G.FG)
    (P : Subgroup G) (hP : IsPeriodic P) : Finite P := by
  let f : GL (Fin n) ℤ →* GL (Fin n) ℚ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)
  have hf : Function.Injective f := by
    intro a b h
    apply Units.ext
    apply Matrix.ext
    intro i j
    have he := congrArg (fun A : GL (Fin n) ℚ => A.val i j) h
    exact_mod_cast (show (a.val i j : ℚ) = (b.val i j : ℚ) from he)
  let e := G.equivMapOfInjective f hf
  have hfg : Group.FG (G.map f) := (Group.fg_iff_subgroup_fg _).mpr (image_fg G f hG)
  obtain ⟨N, hN, ht⟩ := selberg_finiteIndex_torsionFree (G.map f) hfg
  let := hN
  let := ht
  apply Finite.of_injective (fun a : P => (QuotientGroup.mk (e a.val) : (G.map f) ⧸ N))
  intro a b hab
  have hm : e (a.val⁻¹ * b.val) ∈ N := by simpa using (QuotientGroup.eq.mp hab)
  let z : N := ⟨_, hm⟩
  obtain ⟨k, hk, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (hP _ (P.mul_mem (P.inv_mem a.property) b.property))
  have hz : z ^ k = 1 := by
    apply Subtype.ext
    change (e (a.val⁻¹ * b.val)) ^ k = 1
    rw [← map_pow, hpow, map_one]
  have hzone := (pow_eq_one_iff_left hk.ne').mp hz
  have hdone : a.val⁻¹ * b.val = 1 :=
    e.injective ((congrArg Subtype.val hzone).trans (map_one e).symm)
  exact Subtype.ext (inv_mul_eq_one.mp hdone)

private theorem maximal_over {X : Type} [Group X] {x : X} (hx : IsOfFinOrder x) :
    ∃ H : Subgroup X, IsMaximalPeriodic H ∧ x ∈ H := by
  let P : Set (Subgroup X) := {K | IsPeriodic K}
  have hcyc : Subgroup.zpowers x ∈ P := by
    rintro _ ⟨k, rfl⟩
    exact hx.zpow
  obtain ⟨H, hle, hmax⟩ := zorn_le_nonempty₀ P (fun C hC hc K₀ h₀ =>
    ⟨sSup C, fun y hy => by
      obtain ⟨K, hK, hyK⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K₀, h₀⟩ hc.directedOn).mp hy
      exact hC hK y hyK, fun _ hK => le_sSup hK⟩) _ hcyc
  exact ⟨H, ⟨hmax.1, fun K hK hHK => le_antisymm (hmax.2 hK hHK) hHK⟩,
    hle (show x ∈ Subgroup.zpowers x from ⟨1, zpow_one x⟩)⟩

-- If the maximal periodic subgroups have finitely many representatives, their finite union
-- meets every conjugacy class of involutions. Representatives not used by the hypothesis
-- need not be periodic, so we discard them before taking the union.
private theorem collide {n : ℕ} (G : Subgroup (GL (Fin n) ℤ)) (hG : G.FG)
    (h : finitelyManyMaximalPeriodicClasses) (d : ℕ → G) (hd : ∀ i, d i * d i = 1) :
    ∃ i j : ℕ, i ≠ j ∧ ∃ g : G, d i * g = g * d j := by
  classical
  obtain ⟨F, hF, cover⟩ := h _ G hG
  let S := {K ∈ F | IsPeriodic K}
  have hS : S.Finite := hF.subset fun _ hk => hk.1
  have hU : (⋃ K ∈ S, (K : Set G)).Finite := hS.biUnion fun K hk => by
    let := periodic_finite G hG K hk.2
    exact Set.toFinite _
  have chooseConj (i : ℕ) : ∃ g : G, g⁻¹ * d i * g ∈ ⋃ K ∈ S, (K : Set G) := by
    obtain ⟨H, hH, hm⟩ := maximal_over (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide,
      (pow_two (d i)).trans (hd i)⟩)
    obtain ⟨K, hK, g, hg⟩ := cover H hH
    have hp : IsPeriodic K := by
      intro x hx
      let y := g * x * g⁻¹
      have he : g⁻¹ * y * g = x := by dsimp [y]; group
      have hy : y ∈ H := (hg y).mpr (he.symm ▸ hx)
      obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hH.1 y hy)
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
      have hp := congrArg (MulAut.conj g⁻¹) hpow
      simpa only [MulAut.conj_apply, inv_inv, he] using
        (show (MulAut.conj g⁻¹ y) ^ k = 1 by simpa only [map_pow, map_one] using hp)
    exact ⟨g, Set.mem_iUnion₂.mpr ⟨K, ⟨hK, hp⟩, (hg _).mp hm⟩⟩
  choose g hg using chooseConj
  let f (i : ℕ) : ↥(⋃ K ∈ S, (K : Set G)) := ⟨_, hg i⟩
  let := hU.fintype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hv : (g i)⁻¹ * d i * g i = (g j)⁻¹ * d j * g j := congrArg Subtype.val he
  refine ⟨i, j, hij, g i * (g j)⁻¹, ?_⟩
  calc
    _ = g i * ((g i)⁻¹ * d i * g i) * (g j)⁻¹ := by group
    _ = _ := by rw [hv]; group

/--
Resolved false: the Kourovka Archive answers 1.73 "Not always" with Merzlyakov's counterexample: `H
= F(a, b) ⋊ ⟨φ⟩`, `φ : a ↦ a⁻¹, b ↦ b`, is linear over the integers, and the subgroup `G ≤ H × H'`
generated by `a`, `φ`, `a'φ'`, `bb'` contains the maximal periodic subgroups `T_n = ⟨c₀, c_n'⟩`,
`c_n = φ b⁻ⁿ a bⁿ`, which are pairwise non-conjugate in `G`. Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 1.73 (V. P. Platonov); resolution: Yu. I. Merzlyakov
(1973), as recorded in the Kourovka Archive, Problem 1.73, Archive answer: Not always; G ≤ H × H'
generated by a, φ, a'φ', bb', with H the extension of F(a, b) by φ : a ↦ a⁻¹, b ↦ b, contains
pairwise non-conjugate maximal periodic subgroups T_n = ⟨c₀, c_n'⟩,
https://arxiv.org/abs/1401.0300v49.
-/
public theorem finitelyManyMaximalPeriodicClasses_refuted :
    ¬ finitelyManyMaximalPeriodicClasses := by
  intro h
  let G := diagonalGroup.map blocks
  let e : diagonalGroup ≃* G := diagonalGroup.equivMapOfInjective blocks blocks_inj
  have hfg : diagonalGroup.FG := (Subgroup.fg_iff _).mpr ⟨generators, rfl, by simp [generators]⟩
  obtain ⟨m, n, hne, g, he⟩ := collide G (image_fg diagonalGroup blocks hfg) h
    (fun n => e (witness n))
    (fun n => by rw [← map_mul, witness_square, map_one])
  apply hne
  apply separate (e.symm g)
  apply e.injective
  simpa only [map_mul, MulEquiv.apply_symm_apply] using he

end MathlibExt.GroupTheory.MaximalPeriodicSubgroupsIntegralLinearKourovka1Problem73Wanted
