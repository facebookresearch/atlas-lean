/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.TotalSwap
import MathlibExt.CategoryTheory.DGSourceMore.SimplexSubinterval
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Alexander–Whitney map is symmetric up to homotopy

Let `F` and `H` be simplicial Nisnevich sheaves of abelian groups over a field, with a tensor
product of Nisnevich sheaves which is additive in both variables, and let `C` denote the alternating
complex. The Alexander–Whitney map from `C(F ⊗ H)` to `C(F) ⊗ C(H)` uses the front faces of `F` and
the back faces of `H`. Let an exchange `K ⊗ L ⟶ L ⊗ K` of the factors be natural in both sheaves and
equal to its own inverse. Exchanging the two factors before and after the Alexander–Whitney map of
`H` and `F` gives a second map, which uses the back faces of `F` and the front faces of `H`. The two
maps are chain homotopic.
-/

set_option autoImplicit false

/-! ## The two orders in the Alexander–Whitney map are homotopic

Let `T` be a bifunctor from a preadditive category to a preadditive category which is additive in
both variables. Let `X` and `Y` be simplicial objects for which the total complex of `T(X, Y)`,
formed with the alternating complexes of `X` and `Y`, exists. The Alexander–Whitney map from the
alternating complex of `n ↦ T(Xₙ, Yₙ)` to this total complex is given by the front faces of `X` and
the back faces of `Y`. The opposite map is given by the back faces of `X` and the front faces of
`Y`, with the sign `(-1) ^ (r * q)` in bidegree `(r, q)`. If two chain maps have these components,
then they are chain homotopic. The complexes are not normalized.
-/

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite Finset
open scoped Simplicial

namespace AlgebraicTopology.AlexanderWhitney.Symmetry

/-! ### Maps of ordinals given by functions on natural numbers -/

/- The monotone map `⦋r⦌ ⟶ ⦋n⦌` whose value at `l` is the largest of `f 0, …, f l`, cut off
at `n`. -/
private def clamp (r n : ℕ) (f : ℕ → ℕ) : ⦋r⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun l => ⟨min n ((range (l + 1)).sup f), by omega⟩
      monotone' := fun a b h => by
        have h' : (a : ℕ) ≤ b := h
        change min n ((range ((a : ℕ) + 1)).sup f) ≤ min n ((range ((b : ℕ) + 1)).sup f)
        exact min_le_min (le_refl n) (sup_mono (range_mono (Nat.add_le_add_right h' 1))) }

/- Let `f` be a monotone function on the natural numbers with `f r ≤ n`. The monotone map
`⦋r⦌ ⟶ ⦋n⦌` which it gives has the value `f l` at `l`. -/
private theorem val_clamp {r n : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hn : f r ≤ n) (l : Fin (r + 1)) :
    ((clamp r n f).toOrderHom l : ℕ) = f l := by
  have h₁ : (range ((l : ℕ) + 1)).sup f = f l := by
    apply le_antisymm
    · exact Finset.sup_le fun x hx => hf (Nat.lt_succ_iff.1 (mem_range.1 hx))
    · exact le_sup (f := f) (mem_range.2 (Nat.lt_succ_self _))
  change min n ((range ((l : ℕ) + 1)).sup f) = f l
  rw [h₁]
  exact min_eq_right ((hf (Nat.lt_succ_iff.1 l.2)).trans hn)

private theorem clamp_congr {r n : ℕ} {f f' : ℕ → ℕ} (h : ∀ l ≤ r, f l = f' l) :
    clamp r n f = clamp r n f' := by
  ext l : 3
  apply Fin.ext
  change min n ((range ((l : ℕ) + 1)).sup f) = min n ((range ((l : ℕ) + 1)).sup f')
  have hl : (l : ℕ) < r + 1 := l.2
  rw [Finset.sup_congr rfl fun x hx => h x (by have := mem_range.1 hx; omega)]

/- The function on natural numbers which skips the value `k`: it sends `l` to itself if `l < k`,
and to `l + 1` otherwise. -/
private def skip (k l : ℕ) : ℕ := if l < k then l else l + 1

private theorem skip_spec (k l : ℕ) : l < k ∧ skip k l = l ∨ k ≤ l ∧ skip k l = l + 1 := by
  unfold skip
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨not_lt.1 h, rfl⟩

private theorem monotone_skip (k : ℕ) : Monotone (skip k) := by
  intro a b h
  have := skip_spec k a
  have := skip_spec k b
  omega

private theorem val_δ {n : ℕ} (k : Fin (n + 2)) (l : Fin (n + 1)) :
    ((SimplexCategory.δ k).toOrderHom l : ℕ) = skip k l := by
  simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def, apply_ite Fin.val, skip]

private theorem δ_comp_clamp {r n : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hn : f (r + 1) ≤ n)
    (k : Fin (r + 2)) :
    SimplexCategory.δ k ≫ clamp (r + 1) n f = clamp r n (f ∘ skip k) := by
  ext l : 3
  apply Fin.ext
  have hs : f (skip k r) ≤ n := (hf (by have := skip_spec k r; omega)).trans hn
  rw [val_clamp (hf.comp (monotone_skip k)) hs]
  change ((clamp (r + 1) n f).toOrderHom ((SimplexCategory.δ k).toOrderHom l) : ℕ) = _
  rw [val_clamp hf hn, val_δ]
  rfl

private theorem clamp_comp_δ {r n : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hn : f r ≤ n)
    (k : Fin (n + 2)) :
    clamp r n f ≫ SimplexCategory.δ k = clamp r (n + 1) (skip k ∘ f) := by
  ext l : 3
  apply Fin.ext
  have hs : skip k (f r) ≤ n + 1 := by have := skip_spec k (f r); omega
  rw [val_clamp ((monotone_skip k).comp hf) hs]
  change ((SimplexCategory.δ k).toOrderHom ((clamp r n f).toOrderHom l) : ℕ) = _
  rw [val_δ, val_clamp hf hn]
  rfl

/-! ### The cancellation of the terms of the homotopy -/

/- The function on natural numbers with values `0, …, a, a + q, a + q + 1, …`. -/
private def outer (a q l : ℕ) : ℕ := if l ≤ a then l else l + q - 1

/- The function on natural numbers with values `a, a + 1, …`. -/
private def inner (a l : ℕ) : ℕ := l + a

private theorem outer_spec (a q l : ℕ) :
    l ≤ a ∧ outer a q l = l ∨ a < l ∧ outer a q l = l + q - 1 := by
  unfold outer
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨not_le.1 h, rfl⟩

private theorem monotone_outer (a q : ℕ) : Monotone (outer a q) := by
  intro x y h
  have := outer_spec a q x
  have := outer_spec a q y
  omega

/- The function on the natural numbers with values `a, a + 1, …` sends `l` to `l + a`. -/
private theorem inner_apply (a l : ℕ) : inner a l = l + a := rfl

/- The function on the natural numbers with values `a, a + 1, …` is monotone. -/
private theorem monotone_inner (a : ℕ) : Monotone (inner a) := fun _ _ h => Nat.add_le_add_right h a

section Cancellation

variable {M : Type*} [AddCommGroup M]

private theorem cancel {x y : ℕ} {c c' : M} (hxy : Odd (x + y)) (h : c = c') :
    (-1 : ℤ) ^ x • c + (-1 : ℤ) ^ y • c' = 0 := by
  subst h
  rw [← add_smul]
  have h₁ : (-1 : ℤ) ^ x + (-1 : ℤ) ^ y = 0 := by
    rcases Nat.even_or_odd x with hx | hx
    · rw [hx.neg_one_pow, ((Nat.odd_add'.1 hxy).2 hx).neg_one_pow]
      norm_num
    · rw [hx.neg_one_pow, ((Nat.odd_add.1 hxy).1 hx).neg_one_pow]
      norm_num
  rw [h₁, zero_smul]

/- The three families of terms of the homotopy in a fixed bidegree `(ρ + 1, Q)` cancel, up to
the two terms with the front and back faces. -/
private theorem sum_cancel (ρ Q : ℕ) (c : (ℕ → ℕ) → (ℕ → ℕ) → M)
    (hc : ∀ f f' g g' : ℕ → ℕ, (∀ l ≤ ρ + 1, f l = f' l) → (∀ l ≤ Q, g l = g' l) →
      c f g = c f' g') :
    ∑ a ∈ range (ρ + 2), ∑ k ∈ range (ρ + 3),
        (-1 : ℤ) ^ (a + (ρ + 1 - a) * Q + k) • c (outer a Q ∘ skip k) (inner a) +
      ∑ a ∈ range (ρ + 1), ∑ k ∈ range (Q + 2),
        (-1 : ℤ) ^ (a + (ρ - a) * (Q + 1) + (ρ + 1) + k) •
          c (outer a (Q + 1)) (inner a ∘ skip k) +
      ∑ a ∈ range (ρ + 1), ∑ k ∈ range (ρ + Q + 2),
        (-1 : ℤ) ^ (a + (ρ - a) * Q + k) • c (skip k ∘ outer a Q) (skip k ∘ inner a) =
    (-1 : ℤ) ^ ((ρ + 1) * Q) • c (inner Q) id - c id (inner (ρ + 1)) := by
  set T₁ : ℕ → ℕ → M := fun a k =>
    (-1 : ℤ) ^ (a + (ρ + 1 - a) * Q + k) • c (outer a Q ∘ skip k) (inner a) with hT₁
  set T₂ : ℕ → ℕ → M := fun a k =>
    (-1 : ℤ) ^ (a + (ρ - a) * (Q + 1) + (ρ + 1) + k) • c (outer a (Q + 1)) (inner a ∘ skip k)
    with hT₂
  set T₃ : ℕ → ℕ → M := fun a k =>
    (-1 : ℤ) ^ (a + (ρ - a) * Q + k) • c (skip k ∘ outer a Q) (skip k ∘ inner a) with hT₃
  -- the rows, split at the special faces
  have r₁ : ∀ a ∈ range (ρ + 2), ∑ k ∈ range (ρ + 3), T₁ a k =
      ∑ k ∈ range a, T₁ a k + T₁ a a + T₁ a (a + 1) +
        ∑ k ∈ range (ρ + 1 - a), T₁ a (a + 2 + k) := by
    intro a ha
    have ha' := mem_range.1 ha
    rw [show ρ + 3 = (a + 1 + 1) + (ρ + 1 - a) by omega, sum_range_add, sum_range_succ,
      sum_range_succ]
  have r₂ : ∀ a ∈ range (ρ + 1), ∑ k ∈ range (Q + 2), T₂ a k =
      T₂ a 0 + ∑ k ∈ range Q, T₂ a (k + 1) + T₂ a (Q + 1) := by
    intro a _
    rw [sum_range_succ, sum_range_succ', add_comm (∑ k ∈ range Q, _)]
  have r₃ : ∀ a ∈ range (ρ + 1), ∑ k ∈ range (ρ + Q + 2), T₃ a k =
      ∑ k ∈ range (a + 1), T₃ a k + ∑ k ∈ range Q, T₃ a (a + 1 + k) +
        ∑ k ∈ range (ρ + 1 - a), T₃ a (a + 1 + Q + k) := by
    intro a ha
    have ha' := mem_range.1 ha
    rw [show ρ + Q + 2 = (a + 1 + Q) + (ρ + 1 - a) by omega, sum_range_add, sum_range_add]
  rw [sum_congr rfl r₁, sum_congr rfl r₂, sum_congr rfl r₃]
  simp only [sum_add_distrib]
  -- the matched families
  have m₁ : ∀ a ∈ range (ρ + 1), ∑ k ∈ range (a + 1), T₁ (a + 1) k +
      ∑ k ∈ range (a + 1), T₃ a k = 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    rw [← sum_add_distrib]
    refine sum_eq_zero fun k hk => ?_
    have hk' := mem_range.1 hk
    refine cancel ?_ (hc _ _ _ _ (fun l _ => ?_) fun l _ => ?_)
    · rw [show ρ + 1 - (a + 1) = ρ - a by omega]
      exact ⟨a + (ρ - a) * Q + k, by ring⟩
    · simp only [Function.comp_apply]
      have := skip_spec k l
      have := outer_spec (a + 1) Q (skip k l)
      have := outer_spec a Q l
      have := skip_spec k (outer a Q l)
      omega
    · simp only [Function.comp_apply, inner_apply]
      have := skip_spec k (l + a)
      omega
  have m₂ : ∀ a ∈ range (ρ + 1), ∑ k ∈ range (ρ + 1 - a), T₁ a (a + 2 + k) +
      ∑ k ∈ range (ρ + 1 - a), T₃ a (a + 1 + Q + k) = 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    obtain ⟨b, rfl⟩ : ∃ b, ρ = a + b := ⟨ρ - a, by omega⟩
    rw [← sum_add_distrib]
    refine sum_eq_zero fun k _ => ?_
    refine cancel ?_ (hc _ _ _ _ (fun l _ => ?_) fun l hl => ?_)
    · rw [show a + b + 1 - a = b + 1 by omega, show a + b - a = b by omega]
      exact ⟨a + b * Q + Q + a + k + 1, by ring⟩
    · simp only [Function.comp_apply]
      have := skip_spec (a + 2 + k) l
      have := outer_spec a Q (skip (a + 2 + k) l)
      have := outer_spec a Q l
      have := skip_spec (a + 1 + Q + k) (outer a Q l)
      omega
    · simp only [Function.comp_apply, inner_apply]
      have := skip_spec (a + 1 + Q + k) (l + a)
      omega
  have m₃ : ∀ a ∈ range (ρ + 1), ∑ k ∈ range Q, T₂ a (k + 1) +
      ∑ k ∈ range Q, T₃ a (a + 1 + k) = 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    obtain ⟨b, rfl⟩ : ∃ b, ρ = a + b := ⟨ρ - a, by omega⟩
    rw [← sum_add_distrib]
    refine sum_eq_zero fun k hk => ?_
    have hk' := mem_range.1 hk
    refine cancel ?_ (hc _ _ _ _ (fun l _ => ?_) fun l _ => ?_)
    · rw [show a + b - a = b by omega]
      exact ⟨2 * a + b * Q + b + k + 1, by ring⟩
    · simp only [Function.comp_apply]
      have := outer_spec a (Q + 1) l
      have := outer_spec a Q l
      have := skip_spec (a + 1 + k) (outer a Q l)
      omega
    · simp only [Function.comp_apply, inner_apply]
      have := skip_spec (k + 1) l
      have := skip_spec (a + 1 + k) (l + a)
      omega
  have m₄ : ∀ a ∈ range (ρ + 1), T₁ (a + 1) (a + 1) + T₂ a 0 = 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    obtain ⟨b, rfl⟩ : ∃ b, ρ = a + b := ⟨ρ - a, by omega⟩
    refine cancel ?_ (hc _ _ _ _ (fun l _ => ?_) fun l _ => ?_)
    · rw [show a + b + 1 - (a + 1) = b by omega, show a + b - a = b by omega]
      exact ⟨2 * a + b * Q + b + 1, by ring⟩
    · simp only [Function.comp_apply]
      have := skip_spec (a + 1) l
      have := outer_spec (a + 1) Q (skip (a + 1) l)
      have := outer_spec a (Q + 1) l
      omega
    · simp only [Function.comp_apply, inner_apply]
      have := skip_spec 0 l
      omega
  have m₅ : ∀ a ∈ range (ρ + 1), T₁ a (a + 1) + T₂ a (Q + 1) = 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    obtain ⟨b, rfl⟩ : ∃ b, ρ = a + b := ⟨ρ - a, by omega⟩
    refine cancel ?_ (hc _ _ _ _ (fun l _ => ?_) fun l hl => ?_)
    · rw [show a + b + 1 - a = b + 1 by omega, show a + b - a = b by omega]
      exact ⟨2 * a + b * Q + Q + b + 1, by ring⟩
    · simp only [Function.comp_apply]
      have := skip_spec (a + 1) l
      have := outer_spec a Q (skip (a + 1) l)
      have := outer_spec a (Q + 1) l
      omega
    · simp only [Function.comp_apply, inner_apply]
      have := skip_spec (Q + 1) l
      omega
  have s₁ := sum_eq_zero m₁
  have s₂ := sum_eq_zero m₂
  have s₃ := sum_eq_zero m₃
  have s₄ := sum_eq_zero m₄
  have s₅ := sum_eq_zero m₅
  rw [sum_add_distrib] at s₁ s₂ s₃ s₄ s₅
  -- the two terms which are left
  have e₁ : T₁ 0 0 = (-1 : ℤ) ^ ((ρ + 1) * Q) • c (inner Q) id := by
    rw [hT₁]
    dsimp only
    rw [Nat.sub_zero, zero_add, add_zero]
    congr 1
    refine hc _ _ _ _ (fun l _ => ?_) fun l _ => ?_
    · simp only [Function.comp_apply, inner_apply]
      have := skip_spec 0 l
      have := outer_spec 0 Q (skip 0 l)
      omega
    · exact inner_apply 0 l
  have e₂ : T₁ (ρ + 1) (ρ + 1 + 1) = -c id (inner (ρ + 1)) := by
    rw [hT₁]
    dsimp only
    rw [Nat.sub_self, zero_mul, add_zero,
      Odd.neg_one_pow (show Odd (ρ + 1 + (ρ + 1 + 1)) from ⟨ρ + 1, by ring⟩), neg_one_smul]
    congr 1
    refine hc _ _ _ _ (fun l hl => ?_) fun l _ => rfl
    simp only [Function.comp_apply, id]
    have := skip_spec (ρ + 1 + 1) l
    have := outer_spec (ρ + 1) Q (skip (ρ + 1 + 1) l)
    omega
  rw [sum_range_succ' (fun a => ∑ k ∈ range a, T₁ a k), sum_range_succ' (fun a => T₁ a a),
    sum_range_succ (fun a => T₁ a (a + 1)),
    sum_range_succ (fun a => ∑ k ∈ range (ρ + 1 - a), T₁ a (a + 2 + k)), e₁, e₂, range_zero,
    sum_empty, Nat.sub_self, range_zero, sum_empty, add_zero, add_zero]
  linear_combination (norm := module) s₁ + s₂ + s₃ + s₄ + s₅

end Cancellation

/-! ### The homotopy -/


noncomputable section Homotopy

variable {C D : Type*} [Category* C] [Category* D] (T : C ⥤ C ⥤ D) (X Y : SimplicialObject C)

/- For a bifunctor `T` and simplicial objects `X` and `Y`, the simplicial object `n ↦ T(Xₙ, Yₙ)`.
-/
private def diagonal : SimplicialObject D where
  obj n := (T.obj (X.obj n)).obj (Y.obj n)
  map {n m} a := (T.map (X.map a)).app (Y.obj n) ≫ (T.obj (X.obj m)).map (Y.map a)
  map_id n := by simp
  map_comp {n m t} a b := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [NatTrans.naturality_assoc]

variable [Preadditive C] [Preadditive D] [T.Additive] [∀ Z : C, (T.obj Z).Additive]

/- The alternating complex of a simplicial object `X` of a preadditive category: its term of degree
`n` is `Xₙ`, and its differential is the alternating sum of the faces. -/
private abbrev alternating (X : SimplicialObject C) : ChainComplex C ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex C).obj X

variable [HomologicalComplex.HasMapBifunctor (alternating X) (alternating Y) T
  (ComplexShape.down ℕ)]

/- The total complex of the bicomplex `T(X, Y)` of the alternating complexes of two simplicial
objects `X` and `Y`. -/
private abbrev total : ChainComplex D ℕ :=
  HomologicalComplex.mapBifunctor (alternating X) (alternating Y) T (ComplexShape.down ℕ)

/- For a bifunctor `T` and simplicial objects `X` and `Y`, the map `T(Xₙ, Yₙ) ⟶ T(X_r, Y_q)` given
by two maps of ordinals `⦋r⦌ ⟶ ⦋n⦌` and `⦋q⦌ ⟶ ⦋n⦌`, followed by the inclusion in degree `m` of the
total complex, or by zero if `r + q ≠ m`. -/
private def cell (n m : ℕ) {r q : ℕ} (u : ⦋r⦌ ⟶ ⦋n⦌) (v : ⦋q⦌ ⟶ ⦋n⦌) :
    (diagonal T X Y).obj (op ⦋n⦌) ⟶ (total T X Y).X m :=
  (T.map (X.map u.op)).app (Y.obj (op ⦋n⦌)) ≫ (T.obj (X.obj (op ⦋r⦌))).map (Y.map v.op) ≫
    HomologicalComplex.ιMapBifunctorOrZero (alternating X) (alternating Y) T
      (ComplexShape.down ℕ) r q m

variable {n m r q : ℕ}

private theorem cell_eq_zero (u : ⦋r⦌ ⟶ ⦋n⦌) (v : ⦋q⦌ ⟶ ⦋n⦌) (h : r + q ≠ m) :
    cell T X Y n m u v = 0 := by
  rw [cell, HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, comp_zero, comp_zero]

private theorem δ_comp_cell (u : ⦋r⦌ ⟶ ⦋n⦌) (v : ⦋q⦌ ⟶ ⦋n⦌) (k : Fin (n + 2)) :
    (diagonal T X Y).δ k ≫ cell T X Y n m u v =
      cell T X Y (n + 1) m (u ≫ SimplexCategory.δ k) (v ≫ SimplexCategory.δ k) := by
  change ((T.map (X.map (SimplexCategory.δ k).op)).app _ ≫
    (T.obj _).map (Y.map (SimplexCategory.δ k).op)) ≫ _ = _
  rw [cell, cell, Category.assoc, NatTrans.naturality_assoc, op_comp, op_comp, X.map_comp,
    Y.map_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]

private theorem cell_comp_D₁_succ (u : ⦋r + 1⦌ ⟶ ⦋n⦌) (v : ⦋q⦌ ⟶ ⦋n⦌) (h : r + 1 + q = m + 1) :
    cell T X Y n (m + 1) u v ≫ HomologicalComplex.mapBifunctor.D₁ (alternating X) (alternating Y)
        T (ComplexShape.down ℕ) (m + 1) m =
      ∑ k : Fin (r + 2), (-1 : ℤ) ^ (k : ℕ) • cell T X Y n m (SimplexCategory.δ k ≫ u) v := by
  have hd : (alternating X).d (r + 1) r =
      ∑ k : Fin (r + 2), (-1 : ℤ) ^ (k : ℕ) • X.map (SimplexCategory.δ k).op := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    rfl
  have hε : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (r + 1, q) = 1 := rfl
  rw [cell, HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, Category.assoc,
    Category.assoc, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (i₁' := r) rfl, hε, one_smul, hd,
    Functor.map_sum, NatTrans.app_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Functor.map_zsmul, NatTrans.app_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, cell, op_comp, X.map_comp, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]
  congr 2
  exact (T.map (X.map (SimplexCategory.δ k).op)).naturality_assoc (Y.map v.op) _

private theorem cell_comp_D₂_succ (u : ⦋r⦌ ⟶ ⦋n⦌) (v : ⦋q + 1⦌ ⟶ ⦋n⦌) (h : r + (q + 1) = m + 1) :
    cell T X Y n (m + 1) u v ≫ HomologicalComplex.mapBifunctor.D₂ (alternating X) (alternating Y)
        T (ComplexShape.down ℕ) (m + 1) m =
      (-1 : ℤ) ^ r • ∑ k : Fin (q + 2),
        (-1 : ℤ) ^ (k : ℕ) • cell T X Y n m u (SimplexCategory.δ k ≫ v) := by
  have hd : (alternating Y).d (q + 1) q =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) • Y.map (SimplexCategory.δ k).op := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    rfl
  have hε : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (r, q + 1) = (-1 : ℤˣ) ^ r := rfl
  rw [cell, HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, Category.assoc,
    Category.assoc, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ (i₂' := q) rfl, hε, hd,
    Functor.map_sum, Preadditive.sum_comp, Units.smul_def, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, Preadditive.comp_sum, Preadditive.comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, cell, op_comp, Y.map_comp, Functor.map_comp, Category.assoc]
  rfl

private theorem cell_comp_D₂_zero (u : ⦋r⦌ ⟶ ⦋n⦌) (v : ⦋0⦌ ⟶ ⦋n⦌) (h : r + 0 = m + 1) :
    cell T X Y n (m + 1) u v ≫ HomologicalComplex.mapBifunctor.D₂ (alternating X) (alternating Y)
        T (ComplexShape.down ℕ) (m + 1) m = 0 := by
  rw [cell, HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, Category.assoc,
    Category.assoc, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp), comp_zero, comp_zero]

/- For functions `f` and `g` on the natural numbers, the map `T(Xₙ, Yₙ) ⟶ T(X_r, Y_q)` given by two
monotone maps `⦋r⦌ ⟶ ⦋n⦌` and `⦋q⦌ ⟶ ⦋n⦌`, followed by the inclusion in degree `m` of the total
complex, or by zero if `r + q ≠ m`. The value at `l` of the first monotone map is the largest of
`f 0, …, f l`, cut off at `n`, and that of the second one is the largest of `g 0, …, g l`, cut off
at `n`. These values are `f l` and `g l` when `f` and `g` are monotone, `f r ≤ n` and `g q ≤ n`. -/
private def natCell (n m r q : ℕ) (f g : ℕ → ℕ) : (diagonal T X Y).obj (op ⦋n⦌) ⟶ (total T X Y).X m
    :=
  cell T X Y n m (clamp r n f) (clamp q n g)

private theorem natCell_congr {f f' g g' : ℕ → ℕ} (hf : ∀ l ≤ r, f l = f' l)
    (hg : ∀ l ≤ q, g l = g' l) :
    natCell T X Y n m r q f g = natCell T X Y n m r q f' g' := by
  rw [natCell, natCell, clamp_congr hf, clamp_congr hg]

private theorem natCell_comp_D₁_succ {f g : ℕ → ℕ} (hf : Monotone f) (hn : f (r + 1) ≤ n)
    (h : r + 1 + q = m + 1) :
    natCell T X Y n (m + 1) (r + 1) q f g ≫ HomologicalComplex.mapBifunctor.D₁ (alternating X)
        (alternating Y) T (ComplexShape.down ℕ) (m + 1) m =
      ∑ k ∈ range (r + 2), (-1 : ℤ) ^ k • natCell T X Y n m r q (f ∘ skip k) g := by
  rw [natCell, cell_comp_D₁_succ _ _ _ _ _ h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [δ_comp_clamp hf hn, natCell]

private theorem natCell_comp_D₂_succ {f g : ℕ → ℕ} (hg : Monotone g) (hn : g (q + 1) ≤ n)
    (h : r + (q + 1) = m + 1) :
    natCell T X Y n (m + 1) r (q + 1) f g ≫ HomologicalComplex.mapBifunctor.D₂ (alternating X)
        (alternating Y) T (ComplexShape.down ℕ) (m + 1) m =
      (-1 : ℤ) ^ r • ∑ k ∈ range (q + 2), (-1 : ℤ) ^ k • natCell T X Y n m r q f (g ∘ skip k) := by
  rw [natCell, cell_comp_D₂_succ _ _ _ _ _ h, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [δ_comp_clamp hg hn, natCell]

private theorem d_comp_natCell {f g : ℕ → ℕ} (hf : Monotone f) (hfn : f r ≤ n) (hg : Monotone g)
    (hgn : g q ≤ n) :
    (alternating (diagonal T X Y)).d (n + 1) n ≫ natCell T X Y n m r q f g =
      ∑ k ∈ range (n + 2),
        (-1 : ℤ) ^ k • natCell T X Y (n + 1) m r q (skip k ∘ f) (skip k ∘ g) := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, Preadditive.sum_comp,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.zsmul_comp, natCell, δ_comp_cell, clamp_comp_δ hf hfn, clamp_comp_δ hg hgn,
    natCell]

/- The degree `n` part of the Alexander–Whitney map: the front faces of `X` and the back faces
of `Y`. -/
private def frontBack (n : ℕ) : (diagonal T X Y).obj (op ⦋n⦌) ⟶ (total T X Y).X n :=
  ∑ p ∈ antidiagonal n, natCell T X Y n n p.1 p.2 id (inner p.1)

/- The degree `n` part of the opposite Alexander–Whitney map: the back faces of `X` and the front
faces of `Y`, with signs. -/
private def backFront (n : ℕ) : (diagonal T X Y).obj (op ⦋n⦌) ⟶ (total T X Y).X n :=
  ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ (p.1 * p.2) • natCell T X Y n n p.1 p.2 (inner p.2) id

/- The components of the homotopy between the two orders in the Alexander–Whitney map. In degree `n`
it is the sum over `r + q = n` and `0 ≤ a ≤ r` of the maps `T(Xₙ, Yₙ) ⟶ T(X_(r + 1), Y_q)` given by
the functions with values `0, …, a, a + q, a + q + 1, …` and `a, a + 1, …`, with the signs
`(-1) ^ (a + (r - a) * q)`. -/
private def homotopyHom (n m : ℕ) : (diagonal T X Y).obj (op ⦋n⦌) ⟶ (total T X Y).X m :=
  ∑ p ∈ antidiagonal n, ∑ a ∈ range (p.1 + 1), (-1 : ℤ) ^ (a + (p.1 - a) * p.2) •
    natCell T X Y n m (p.1 + 1) p.2 (outer a p.2) (inner a)

private theorem homotopyHom_eq_zero (h : n + 1 ≠ m) : homotopyHom T X Y n m = 0 := by
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun a _ => ?_
  have hp' := mem_antidiagonal.1 hp
  rw [natCell, cell_eq_zero _ _ _ _ _ (by omega), smul_zero]

/- The term of the homotopy with index `a`, followed by the first differential, in bidegree
`(r, q)`. -/
private theorem homotopyHom_D₁ (hrq : r + q = n) {a : ℕ} (ha : a ≤ r) :
    (-1 : ℤ) ^ (a + (r - a) * q) • natCell T X Y n (n + 1) (r + 1) q (outer a q) (inner a) ≫
        HomologicalComplex.mapBifunctor.D₁ (alternating X) (alternating Y) T
          (ComplexShape.down ℕ) (n + 1) n =
      ∑ k ∈ range (r + 2), (-1 : ℤ) ^ (a + (r - a) * q + k) •
        natCell T X Y n n r q (outer a q ∘ skip k) (inner a) := by
  have hb : outer a q (r + 1) ≤ n := by have := outer_spec a q (r + 1); omega
  rw [natCell_comp_D₁_succ T X Y (monotone_outer a q) hb (by omega), smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← pow_add]

/- The term of the homotopy with index `a`, followed by the second differential, in bidegree
`(r + 1, q)`. -/
private theorem homotopyHom_D₂ (hrq : r + (q + 1) = n) {a : ℕ} (ha : a ≤ r) :
    (-1 : ℤ) ^ (a + (r - a) * (q + 1)) •
        natCell T X Y n (n + 1) (r + 1) (q + 1) (outer a (q + 1)) (inner a) ≫
        HomologicalComplex.mapBifunctor.D₂ (alternating X) (alternating Y) T
          (ComplexShape.down ℕ) (n + 1) n =
      ∑ k ∈ range (q + 2), (-1 : ℤ) ^ (a + (r - a) * (q + 1) + (r + 1) + k) •
        natCell T X Y n n (r + 1) q (outer a (q + 1)) (inner a ∘ skip k) := by
  have hb : inner a (q + 1) ≤ n := by rw [inner_apply]; omega
  rw [natCell_comp_D₂_succ T X Y (monotone_inner a) hb (by omega), smul_smul, ← pow_add, smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← pow_add]

/- The differential of the source followed by the term of the homotopy with index `a`, in bidegree
`(r + 1, q)`. -/
private theorem d_homotopyHom (hrq : r + q = n) {a : ℕ} (ha : a ≤ r) :
    (-1 : ℤ) ^ (a + (r - a) * q) • (alternating (diagonal T X Y)).d (n + 1) n ≫
        natCell T X Y n (n + 1) (r + 1) q (outer a q) (inner a) =
      ∑ k ∈ range (r + q + 2), (-1 : ℤ) ^ (a + (r - a) * q + k) •
        natCell T X Y (n + 1) (n + 1) (r + 1) q (skip k ∘ outer a q) (skip k ∘ inner a) := by
  have hb : outer a q (r + 1) ≤ n := by have := outer_spec a q (r + 1); omega
  have hb' : inner a q ≤ n := by rw [inner_apply]; omega
  rw [d_comp_natCell T X Y (monotone_outer a q) hb (monotone_inner a) hb', smul_sum, hrq]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← pow_add]

/- The terms of the homotopy in a fixed bidegree `(r + 1, q)` give the terms with the back and
front faces, minus those with the front and back faces. -/
private theorem homotopy_bidegree (r q : ℕ) :
    ∑ a ∈ range (r + 1 + 1), ∑ k ∈ range (r + 1 + 2), (-1 : ℤ) ^ (a + (r + 1 - a) * q + k) •
        natCell T X Y (r + q + 1) (r + q + 1) (r + 1) q (outer a q ∘ skip k) (inner a) +
      ∑ a ∈ range (r + 1), ∑ k ∈ range (q + 2),
        (-1 : ℤ) ^ (a + (r - a) * (q + 1) + (r + 1) + k) •
          natCell T X Y (r + q + 1) (r + q + 1) (r + 1) q (outer a (q + 1)) (inner a ∘ skip k) +
      ∑ a ∈ range (r + 1), ∑ k ∈ range (r + q + 2), (-1 : ℤ) ^ (a + (r - a) * q + k) •
        natCell T X Y (r + q + 1) (r + q + 1) (r + 1) q (skip k ∘ outer a q) (skip k ∘ inner a) =
    (-1 : ℤ) ^ ((r + 1) * q) • natCell T X Y (r + q + 1) (r + q + 1) (r + 1) q (inner q) id -
      natCell T X Y (r + q + 1) (r + q + 1) (r + 1) q id (inner (r + 1)) :=
  sum_cancel r q (natCell T X Y (r + q + 1) (r + q + 1) (r + 1) q)
    fun _ _ _ _ hf hg => natCell_congr T X Y hf hg

/- The terms of the homotopy in bidegree `(0, n)`. -/
private theorem homotopy_bidegree_zero (n : ℕ) :
    ∑ a ∈ range (0 + 1), ∑ k ∈ range (0 + 2), (-1 : ℤ) ^ (a + (0 - a) * n + k) •
        natCell T X Y n n 0 n (outer a n ∘ skip k) (inner a) =
    (-1 : ℤ) ^ (0 * n) • natCell T X Y n n 0 n (inner n) id -
      natCell T X Y n n 0 n id (inner 0) := by
  have h₀ : natCell T X Y n n 0 n (outer 0 n ∘ skip 0) (inner 0) =
      natCell T X Y n n 0 n (inner n) id := by
    refine natCell_congr T X Y (fun l _ => ?_) fun l _ => inner_apply 0 l
    simp only [Function.comp_apply, inner_apply]
    have := skip_spec 0 l
    have := outer_spec 0 n (skip 0 l)
    omega
  have h₁ : natCell T X Y n n 0 n (outer 0 n ∘ skip 1) (inner 0) =
      natCell T X Y n n 0 n id (inner 0) := by
    refine natCell_congr T X Y (fun l hl => ?_) fun l _ => rfl
    simp only [Function.comp_apply, id]
    have := skip_spec 1 l
    have := outer_spec 0 n (skip 1 l)
    omega
  simp [sum_range_succ, h₀, h₁, sub_eq_add_neg]

private theorem homotopyHom_comp_D₁ (n : ℕ) :
    homotopyHom T X Y n (n + 1) ≫ HomologicalComplex.mapBifunctor.D₁ (alternating X)
        (alternating Y) T (ComplexShape.down ℕ) (n + 1) n =
      ∑ p ∈ antidiagonal n, ∑ a ∈ range (p.1 + 1), ∑ k ∈ range (p.1 + 2),
        (-1 : ℤ) ^ (a + (p.1 - a) * p.2 + k) •
          natCell T X Y n n p.1 p.2 (outer a p.2 ∘ skip k) (inner a) := by
  rw [homotopyHom, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Preadditive.zsmul_comp]
  exact homotopyHom_D₁ T X Y (mem_antidiagonal.1 hp) (Nat.lt_succ_iff.1 (mem_range.1 ha))

private theorem homotopyHom_comp_D₂_zero : homotopyHom T X Y 0 1 ≫
    HomologicalComplex.mapBifunctor.D₂ (alternating X) (alternating Y) T
      (ComplexShape.down ℕ) 1 0 = 0 := by
  rw [homotopyHom, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨r, q⟩ := p
  have hp' : r + q = 0 := mem_antidiagonal.1 hp
  obtain rfl : q = 0 := by omega
  rw [Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Preadditive.zsmul_comp, natCell, cell_comp_D₂_zero _ _ _ _ _ (by omega), smul_zero]

private theorem homotopyHom_comp_D₂_succ (n : ℕ) :
    homotopyHom T X Y (n + 1) (n + 2) ≫ HomologicalComplex.mapBifunctor.D₂ (alternating X)
        (alternating Y) T (ComplexShape.down ℕ) (n + 2) (n + 1) =
      ∑ p ∈ antidiagonal n, ∑ a ∈ range (p.1 + 1), ∑ k ∈ range (p.2 + 2),
        (-1 : ℤ) ^ (a + (p.1 - a) * (p.2 + 1) + (p.1 + 1) + k) •
          natCell T X Y (n + 1) (n + 1) (p.1 + 1) p.2 (outer a (p.2 + 1)) (inner a ∘ skip k) := by
  rw [homotopyHom, Preadditive.sum_comp, Finset.Nat.sum_antidiagonal_succ']
  have h₀ : (∑ a ∈ range (n + 1 + 1), (-1 : ℤ) ^ (a + (n + 1 - a) * 0) •
      natCell T X Y (n + 1) (n + 2) (n + 1 + 1) 0 (outer a 0) (inner a)) ≫
        HomologicalComplex.mapBifunctor.D₂ (alternating X) (alternating Y) T
          (ComplexShape.down ℕ) (n + 2) (n + 1) = 0 := by
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Preadditive.zsmul_comp, natCell, cell_comp_D₂_zero _ _ _ _ _ (by omega), smul_zero]
  rw [h₀, zero_add]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.1 hp
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Preadditive.zsmul_comp]
  exact homotopyHom_D₂ T X Y (n := n + 1) (by omega) (Nat.lt_succ_iff.1 (mem_range.1 ha))

private theorem d_comp_homotopyHom (n : ℕ) :
    (alternating (diagonal T X Y)).d (n + 1) n ≫ homotopyHom T X Y n (n + 1) =
      ∑ p ∈ antidiagonal n, ∑ a ∈ range (p.1 + 1), ∑ k ∈ range (p.1 + p.2 + 2),
        (-1 : ℤ) ^ (a + (p.1 - a) * p.2 + k) •
          natCell T X Y (n + 1) (n + 1) (p.1 + 1) p.2 (skip k ∘ outer a p.2)
            (skip k ∘ inner a) := by
  rw [homotopyHom, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Preadditive.comp_zsmul]
  exact d_homotopyHom T X Y (mem_antidiagonal.1 hp) (Nat.lt_succ_iff.1 (mem_range.1 ha))

/- The homotopy identity in degree zero. -/
private theorem homotopyHom_comp_d_zero :
    homotopyHom T X Y 0 1 ≫ (total T X Y).d 1 0 = backFront T X Y 0 - frontBack T X Y 0 := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add, homotopyHom_comp_D₁,
    homotopyHom_comp_D₂_zero, add_zero, backFront, frontBack, Finset.Nat.antidiagonal_zero,
    sum_singleton, sum_singleton, sum_singleton]
  exact homotopy_bidegree_zero T X Y 0

/- The homotopy identity in positive degrees. -/
private theorem homotopyHom_comp_d_succ (n : ℕ) :
    homotopyHom T X Y (n + 1) (n + 2) ≫ (total T X Y).d (n + 2) (n + 1) +
        (show (diagonal T X Y).obj (op ⦋n + 1⦌) ⟶ (total T X Y).X (n + 1) from
          (alternating (diagonal T X Y)).d (n + 1) n ≫ homotopyHom T X Y n (n + 1)) =
      backFront T X Y (n + 1) - frontBack T X Y (n + 1) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add, homotopyHom_comp_D₁,
    homotopyHom_comp_D₂_succ, d_comp_homotopyHom, backFront, frontBack,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, homotopy_bidegree_zero, add_assoc, add_assoc,
    ← sum_add_distrib, ← sum_add_distrib, add_sub_add_comm, ← sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨r, q⟩ := p
  obtain rfl : r + q = n := mem_antidiagonal.1 hp
  exact (add_assoc _ _ _).symm.trans (homotopy_bidegree T X Y r q)

/- **The two orders in the Alexander–Whitney map are homotopic.** Let `T` be a bifunctor which is
additive in both variables, and let `X` and `Y` be simplicial objects for which the total complex of
`T(X, Y)` exists. Let `φ` and `ψ` be chain maps from the alternating complex of `n ↦ T(Xₙ, Yₙ)` to
this total complex, where `φ` is given by the back faces of `X` and the front faces of `Y`, with the
sign `(-1) ^ (r * q)` in bidegree `(r, q)`, and `ψ` by the front faces of `X` and the back faces of
`Y`. This is an explicit chain homotopy from `φ` to `ψ`. -/
private def homotopy (φ ψ : alternating (diagonal T X Y) ⟶ total T X Y)
    (hφ : ∀ n, φ.f n = backFront T X Y n) (hψ : ∀ n, ψ.f n = frontBack T X Y n) :
    Homotopy φ ψ where
  hom := homotopyHom T X Y
  zero i j hij := by exact homotopyHom_eq_zero T X Y hij
  comm n := by
    rw [hφ, hψ, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]
    cases n with
    | zero =>
      rw [dNext_eq_zero _ _ (by simp), zero_add]
      exact (sub_eq_iff_eq_add.1 (homotopyHom_comp_d_zero T X Y).symm)
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), add_comm (_ ≫ _)]
      exact (sub_eq_iff_eq_add.1 (homotopyHom_comp_d_succ T X Y n).symm)

end Homotopy

end AlgebraicTopology.AlexanderWhitney.Symmetry

end

/-! ## The Alexander–Whitney map of simplicial Nisnevich sheaves is symmetric up to homotopy

Suppose that the tensor product of Nisnevich sheaves is additive in both variables, and take an
exchange of its factors which is natural and equal to its own inverse. For simplicial Nisnevich
sheaves of abelian groups `F` and `H` over a field, the Alexander–Whitney map of `F` and `H` is
homotopic to the composition of the exchange of the factors, of the Alexander–Whitney map of `H` and
`F` and of the signed exchange of the factors of the tensor product of complexes.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicAlexanderWhitneySymmetry

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicCupSquare.Internal
open AlgebraicTopology.AlexanderWhitney.Symmetry
open scoped Simplicial

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k)

section Faces

private theorem clamp_id (n a : ℕ) (h : 0 + a ≤ n) :
    clamp a n id = SimplexCategory.subinterval 0 a h := by
  ext l : 3
  apply Fin.ext
  rw [val_clamp monotone_id (by simpa using h), SimplexCategory.val_subinterval_toOrderHom_apply]
  rfl

private theorem clamp_inner (n a q : ℕ) (h : a + q ≤ n) :
    clamp q n (inner a) = SimplexCategory.subinterval a q h := by
  ext l : 3
  apply Fin.ext
  rw [val_clamp (monotone_inner a) (by rw [inner_apply]; omega),
    SimplexCategory.val_subinterval_toOrderHom_apply]
  rfl

end Faces

-- In what follows the tensor product of Nisnevich sheaves is supposed additive in both variables.
variable [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]
  (F H : SimplicialObject (NisModules (k := k)))

/- One term of the Alexander–Whitney map. -/
private theorem natCell_front_back (n a : ℕ) (h : a ≤ n) :
    natCell N.functor F H n n a (n - a) id (inner a) =
      (N.functor.map (F.map (SimplexCategory.subinterval 0 a (by omega)).op)).app (H.obj (op ⦋n⦌)) ≫
        (N.functor.obj (F.obj (op ⦋a⦌))).map
          (H.map (SimplexCategory.subinterval a (n - a) (by omega)).op) ≫
        HomologicalComplex.ιMapBifunctor (alternatingChains F) (alternatingChains H) N.functor
          (ComplexShape.down ℕ) a (n - a) n (by dsimp; omega) := by
  rw [natCell, cell, clamp_id n a (by omega), clamp_inner n a (n - a) (by omega),
    HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (show a + (n - a) = n by omega)]

/- One term of the opposite Alexander–Whitney map. -/
private theorem natCell_back_front (n a : ℕ) (h : a ≤ n) :
    natCell N.functor F H n n (n - a) a (inner a) id =
      (N.functor.map (F.map (SimplexCategory.subinterval a (n - a) (by omega)).op)).app
          (H.obj (op ⦋n⦌)) ≫
        (N.functor.obj (F.obj (op ⦋n - a⦌))).map
          (H.map (SimplexCategory.subinterval 0 a (by omega)).op) ≫
        HomologicalComplex.ιMapBifunctor (alternatingChains F) (alternatingChains H) N.functor
          (ComplexShape.down ℕ) (n - a) a n (by dsimp; omega) := by
  rw [natCell, cell, clamp_id n a (by omega), clamp_inner n a (n - a) (by omega),
    HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (show n - a + a = n by omega)]

private theorem alexanderWhitneyComponent_eq_frontBack (n : ℕ) :
    alexanderWhitneyComponent N F H n = frontBack N.functor F H n := by
  rw [frontBack, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r q => natCell N.functor F H n n r q id (inner r)), ← Fin.sum_univ_eq_sum_range]
  unfold alexanderWhitneyComponent
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [natCell_front_back N F H n a (Nat.lt_succ_iff.1 a.2), Category.assoc]

variable {N} {τ : N.functor ⟶ N.functor.flip}
  (hτ : ∀ K L : NisModules (k := k), (τ.app K).app L ≫ (τ.app L).app K = 𝟙 _)

omit [N.functor.Additive] [∀ F, (N.functor.obj F).Additive] in
include hτ in
/- Exchanging the two factors before and after a tensor product of morphisms. -/
private theorem swap_tensor_swap {K K' L L' M : NisModules (k := k)} (f : L ⟶ L') (g : K ⟶ K')
    (i : (N.functor.obj K').obj L' ⟶ M) :
    (τ.app K).app L ≫ (N.functor.map f).app K ≫ (N.functor.obj L').map g ≫
        (τ.app L').app K' ≫ i =
      (N.functor.map g).app L ≫ (N.functor.obj K').map f ≫ i := by
  have h₁ : (N.functor.map f).app K ≫ (τ.app L').app K =
      (τ.app L).app K ≫ (N.functor.obj K).map f := NatTrans.congr_app (τ.naturality f) K
  have h₂ : (N.functor.obj L').map g ≫ (τ.app L').app K' =
      (τ.app L').app K ≫ (N.functor.map g).app L' := (τ.app L').naturality g
  have h₃ : (N.functor.obj K).map f ≫ (N.functor.map g).app L' =
      (N.functor.map g).app L ≫ (N.functor.obj K').map f := (N.functor.map g).naturality f
  rw [reassoc_of% h₂, reassoc_of% h₁, reassoc_of% hτ K L, reassoc_of% h₃]

include hτ in
private theorem swap_front_back (n a : ℕ) (h : a ≤ n) :
    (τ.app (F.obj (op ⦋n⦌))).app (H.obj (op ⦋n⦌)) ≫
        natCell N.functor H F n n a (n - a) id (inner a) ≫
        (totalSwap (ComplexShape.down ℕ) τ (alternatingChains H)
          (alternatingChains F)).f n =
      (-1 : ℤ) ^ ((n - a) * a) • natCell N.functor F H n n (n - a) a (inner a) id := by
  have hσ : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (n - a) a = (-1 : ℤˣ) ^ ((n - a) * a) := rfl
  rw [natCell_front_back N H F n a h, natCell_back_front N F H n a h, Category.assoc,
    Category.assoc, ι_totalSwap (ComplexShape.down ℕ) τ
      (alternatingChains H) (alternatingChains F) a (n - a) n (by dsimp; omega) (by dsimp; omega),
    Linear.comp_units_smul, Linear.comp_units_smul, Linear.comp_units_smul, Units.smul_def, hσ,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  congr 1
  exact swap_tensor_swap hτ (H.map (SimplexCategory.subinterval 0 a (by omega)).op)
    (F.map (SimplexCategory.subinterval a (n - a) (by omega)).op) _

/- The exchange of the factors, followed by the Alexander–Whitney map and by the exchange of the
factors with its Koszul sign, is the opposite Alexander–Whitney map in every degree. -/
include hτ in
private theorem oppositeAlexanderWhitney_f (Z : EilenbergZilberModel N) (n : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialSwap τ F H) ≫
      Z.alexanderWhitney H F ≫
        totalSwap (ComplexShape.down ℕ) τ (alternatingChains H) (alternatingChains F)).f n =
          backFront N.functor F H n := by
  have h₁ : ((AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialSwap τ F H) ≫
      Z.alexanderWhitney H F ≫
        totalSwap (ComplexShape.down ℕ) τ (alternatingChains H) (alternatingChains F)).f n =
      (τ.app (F.obj (op ⦋n⦌))).app (H.obj (op ⦋n⦌)) ≫ (Z.alexanderWhitney H F).f n ≫
        (totalSwap (ComplexShape.down ℕ) τ (alternatingChains H) (alternatingChains F)).f n := rfl
  rw [h₁, Z.alexanderWhitney_component, alexanderWhitneyComponent_eq_frontBack, frontBack,
    backFront, ← Finset.Nat.sum_antidiagonal_swap, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨r, a⟩ := p
  have hp' : r + a = n := Finset.mem_antidiagonal.1 hp
  obtain rfl : r = n - a := by omega
  exact swap_front_back F H hτ n a (by omega)

end MathlibExt.AlgebraicGeometry.MotivicAlexanderWhitneySymmetry

end

/-! ## The result used in other modules -/

section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicAlexanderWhitneySymmetry
open AlgebraicTopology.AlexanderWhitney.Symmetry

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {N : NisTensorSystem k} [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]

-- Suppose that the tensor product of Nisnevich sheaves is additive in both variables, and let `τ`
-- be an exchange of its factors which is its own inverse. The Alexander–Whitney map of `F` and `H`
-- is chain homotopic to the exchange of the factors, followed by the Alexander–Whitney map of `H`
-- and `F` and by the exchange of the factors with its Koszul sign.
public theorem nonempty_homotopy_alexanderWhitney (τ : N.functor ⟶ N.functor.flip)
    (hτ : ∀ K L : NisModules (k := k), (τ.app K).app L ≫ (τ.app L).app K = 𝟙 _)
    (Z : EilenbergZilberModel N) (F H : SimplicialObject (NisModules (k := k))) :
    Nonempty (Homotopy ((AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialSwap τ F H) ≫
        Z.alexanderWhitney H F ≫
          totalSwap (ComplexShape.down ℕ) τ (alternatingChains H) (alternatingChains F))
      (Z.alexanderWhitney F H)) :=
  ⟨homotopy N.functor F H _ (Z.alexanderWhitney F H)
    (by exact oppositeAlexanderWhitney_f F H hτ Z) fun n => by
      rw [Z.alexanderWhitney_component, alexanderWhitneyComponent_eq_frontBack]⟩

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end
