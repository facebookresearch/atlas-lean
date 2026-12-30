/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedChainHomotopy

/-!
# Simplicial homotopies indexed by the simplices of the interval

An `IntervalHomotopy` between two maps of simplicial objects is a family of maps `X_n ⟶ Y_n` indexed
by the maps `[n] ⟶ [1]` and compatible with every simplicial operator. This form of a simplicial
homotopy needs no product with the interval, so it is preserved by any functor applied in each
degree. It gives a homotopy of the usual combinatorial kind, hence equal maps on the homology of the
normalized complexes of an abelian category.

`SimplexCategory.toLast` is the standard contraction of a simplex to its last vertex, in this form.
-/

@[expose] public section

noncomputable section

universe v u v' u'

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

namespace SimplexCategory

-- The operator equal to `θ` before the jump of `τ` and to the last vertex after it.
def toLast {m n : SimplexCategory} (θ : m ⟶ n) (τ : m ⟶ ⦋1⦌) : m ⟶ n :=
  mkHom
    ⟨fun j => if τ j = 0 then θ j else Fin.last n.len, fun a b hab => by
      have h₁ : τ a ≤ τ b := τ.toOrderHom.monotone hab
      have h₂ : θ a ≤ θ b := θ.toOrderHom.monotone hab
      dsimp only
      split_ifs with ha hb hb
      · exact h₂
      · exact Fin.le_last _
      · exact absurd (le_antisymm (hb ▸ h₁) (Fin.zero_le _)) ha
      · exact le_rfl⟩

theorem toLast_zero {m n : SimplexCategory} (θ : m ⟶ n) :
    toLast θ (const m ⦋1⦌ 0) = θ := by
  ext i : 3
  change (if (0 : Fin 2) = 0 then θ i else Fin.last n.len) = θ i
  exact ite_eq_left rfl

theorem toLast_one {m n : SimplexCategory} (θ : m ⟶ n) :
    toLast θ (const m ⦋1⦌ 1) =
      const m ⦋0⦌ 0 ≫ const ⦋0⦌ n (Fin.last n.len) := by
  ext i : 3
  change (if (1 : Fin 2) = 0 then θ i else Fin.last n.len) = Fin.last n.len
  exact ite_eq_right (by decide)

-- The operator onto the interval that jumps just after the vertex `i`.
def jump {n : ℕ} (i : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  mkHom
    ⟨fun j => if j ≤ i.castSucc then 0 else 1, fun a b hab => by
      dsimp only
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (hab.trans ‹_›) h₁
      · exact le_rfl⟩

theorem jump_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    jump i j = if j ≤ i.castSucc then 0 else 1 := rfl

end SimplexCategory

namespace CategoryTheory.SimplicialObject

-- A homotopy between two maps `f g : X ⟶ Y` of simplicial objects, given by maps
-- `X_n ⟶ Y_n` indexed by the `n`-simplices of the interval `Δ[1]`, compatible with all simplicial
-- operators, which are `f` at the constant simplex `0` and `g` at the constant simplex `1`.
structure IntervalHomotopy {C : Type u} [Category.{v} C] {X Y : SimplicialObject C}
    (f g : X ⟶ Y) where
  -- the component at a simplex of the interval
  map (n : SimplexCategory) (τ : n ⟶ ⦋1⦌) : X.obj (op n) ⟶ Y.obj (op n)
  naturality {m n : SimplexCategory} (θ : m ⟶ n) (τ : n ⟶ ⦋1⦌) :
    X.map θ.op ≫ map m (θ ≫ τ) = map n τ ≫ Y.map θ.op
  map_zero (n : SimplexCategory) : map n (SimplexCategory.const n ⦋1⦌ 0) = f.app (op n)
  map_one (n : SimplexCategory) : map n (SimplexCategory.const n ⦋1⦌ 1) = g.app (op n)

namespace IntervalHomotopy

open SimplexCategory (jump jump_apply)

variable {C : Type u} [Category.{v} C] {X Y : SimplicialObject C} {f g : X ⟶ Y}

-- Apply a functor degreewise.
@[simps]
def whiskerRight (H : IntervalHomotopy f g) {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    IntervalHomotopy (Functor.whiskerRight f F) (Functor.whiskerRight g F) where
  map n τ := F.map (H.map n τ)
  naturality θ τ := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, H.naturality]
  map_zero n := by rw [H.map_zero]; rfl
  map_one n := by rw [H.map_one]; rfl

private def comb (H : IntervalHomotopy f g) {m n : SimplexCategory} (a : m ⟶ n) (τ : m ⟶ ⦋1⦌) :
    X.obj (op n) ⟶ Y.obj (op m) := X.map a.op ≫ H.map m τ

private theorem map_comb (H : IntervalHomotopy f g) {m n p : SimplexCategory} (a : m ⟶ n)
    (τ : m ⟶ ⦋1⦌) (b : n ⟶ p) : X.map b.op ≫ H.comb a τ = H.comb (a ≫ b) τ := by
  rw [comb, comb, ← Category.assoc, ← X.map_comp, ← op_comp]

private theorem comb_map (H : IntervalHomotopy f g) {m n p : SimplexCategory} (a : m ⟶ n)
    (τ : m ⟶ ⦋1⦌) (c : p ⟶ m) : H.comb a τ ≫ Y.map c.op = H.comb (c ≫ a) (c ≫ τ) := by
  rw [comb, comb, Category.assoc, ← H.naturality, op_comp, X.map_comp, Category.assoc]

private theorem comb_congr (H : IntervalHomotopy f g) {m n : SimplexCategory} {a a' : m ⟶ n}
    {τ τ' : m ⟶ ⦋1⦌} (h : a = a') (h' : ∀ i, τ i = τ' i) : H.comb a τ = H.comb a' τ' := by
  obtain rfl := h
  obtain rfl : τ = τ' := by ext i : 3; exact h' i
  rfl

private theorem jump_apply_val {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    jump i j = if (j : ℕ) ≤ i then 0 else 1 := by
  rw [jump_apply]
  refine if_congr ?_ rfl rfl
  rw [Fin.le_def, Fin.val_castSucc]

private theorem jump_eq_of_iff {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) {m : ℕ}
    (i' : Fin (m + 1)) (j' : Fin (m + 2)) (h : (j : ℕ) ≤ i ↔ (j' : ℕ) ≤ i') :
    jump i j = jump i' j' := by
  rw [jump_apply_val, jump_apply_val]
  exact if_congr h rfl rfl

private theorem val_δ {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom k : ℕ) = if (k : ℕ) < i then (k : ℕ) else k + 1 := by
  change ((i.succAbove k : Fin (n + 2)) : ℕ) = _
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rwa [Fin.lt_def, Fin.val_castSucc]),
      Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.val_castSucc]; omega),
      Fin.val_succ]

private theorem val_σ {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    ((SimplexCategory.σ i).toOrderHom k : ℕ) = if (k : ℕ) ≤ i then (k : ℕ) else k - 1 := by
  change ((i.predAbove k : Fin (n + 1)) : ℕ) = _
  split_ifs with h
  · rw [Fin.predAbove_of_le_castSucc _ _ (by rwa [Fin.le_def, Fin.val_castSucc]),
      Fin.coe_castPred]
  · rw [Fin.predAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; omega),
      Fin.val_pred]

-- The combinatorial homotopy with components `X_n ⟶ Y_{n+1}`.
@[no_expose]
def toHomotopy (H : IntervalHomotopy f g) : Homotopy f g where
  h i := H.comb (SimplexCategory.σ i) (jump i)
  h_zero_comp_δ_zero n := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n + 1))))
      (τ' := SimplexCategory.const _ ⦋1⦌ 1) fun k => ?_).trans ?_)
    · refine (jump_apply_val (0 : Fin (n + 1))
        ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom k)).trans ?_
      rw [val_δ, Fin.val_zero, Fin.val_zero]
      split_ifs <;> first | rfl | omega
    · rw [comb, H.map_one, op_id, X.map_id, Category.id_comp]
  h_last_comp_δ_last n := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      (SimplexCategory.δ_comp_σ_succ (i := Fin.last n))
      (τ' := SimplexCategory.const _ ⦋1⦌ 0) fun k => ?_).trans ?_)
    · refine (jump_apply_val _ ((SimplexCategory.δ _).toOrderHom k)).trans ?_
      have hk : (k : ℕ) < n + 1 := k.2
      rw [val_δ, Fin.val_last, Fin.val_last]
      split_ifs <;> first | rfl | omega
    · rw [comb, H.map_zero, op_id, X.map_id, Category.id_comp]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      (SimplexCategory.δ_comp_σ_of_le hij) fun k => ?_).trans (H.map_comb _ _ _).symm)
    refine jump_eq_of_iff _ _ _ _ ?_
    rw [Fin.le_def, Fin.val_castSucc] at hij
    rw [val_δ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  h_succ_comp_δ_castSucc_succ j := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      ((SimplexCategory.δ_comp_σ_self (i := j.succ)).trans
        (SimplexCategory.δ_comp_σ_succ (i := j.castSucc)).symm) fun k => ?_).trans
          (H.comb_map _ _ _).symm)
    refine jump_eq_of_iff _ _ _ _ ?_
    rw [val_δ, Fin.val_succ, Fin.val_castSucc]
    simp only [Fin.val_succ]
    split_ifs <;> omega
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      (SimplexCategory.δ_comp_σ_of_gt hji) fun k => ?_).trans (H.map_comb _ _ _).symm)
    refine jump_eq_of_iff _ _ _ _ ?_
    rw [Fin.lt_def, Fin.val_castSucc] at hji
    rw [val_δ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  h_comp_σ_castSucc_of_le i j hij := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      (SimplexCategory.σ_comp_σ hij) fun k => ?_).trans (H.map_comb _ _ _).symm)
    refine jump_eq_of_iff _ _ _ _ ?_
    rw [Fin.le_def] at hij
    rw [val_σ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  h_comp_σ_succ_of_lt i j hji := by
    refine (H.comb_map _ _ _).trans ((H.comb_congr
      (SimplexCategory.σ_comp_σ hji).symm fun k => ?_).trans (H.map_comb _ _ _).symm)
    refine jump_eq_of_iff _ _ _ _ ?_
    rw [Fin.le_def] at hji
    rw [val_σ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega

-- A map with a section, whose other composite is homotopic to the identity, is a
-- quasi-isomorphism on normalized complexes.
theorem quasiIso_normalizedMooreComplex_map {A : Type u} [Category.{v} A] [Abelian A]
    {X Y : SimplicialObject A} (f : X ⟶ Y) (g : Y ⟶ X) (h : g ≫ f = 𝟙 Y)
    (H : IntervalHomotopy (𝟙 X) (f ≫ g)) : QuasiIso ((normalizedMooreComplex A).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨HomologicalComplex.homologyMap ((normalizedMooreComplex A).map g) n, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      ← H.toHomotopy.normalized_homologyMap_eq, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, h,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

end IntervalHomotopy

end CategoryTheory.SimplicialObject
