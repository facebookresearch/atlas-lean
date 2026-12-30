/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.TorusMap
public import MathlibExt.GroupTheory.SpecialLinearGrowth.ClassCount
import Mathlib.Algebra.Polynomial.Roots

/-!
# Counting products in a diagonal subgroup

At fixed connectors and fixed output, expand the product ratio between
two tuples diagonal in the same basis. Subtract the pivot ratio in each
slot. All prescribed readings vanish if their eigenvalues agree with
the pivot eigenvalues in the respective slots. When these variations
vanish entirely, each factor is determined up to a scalar. For
determinant-one factors in positive dimension there are at most as many
such scalars as the dimension. Separation bounds the remaining multiplicity
for tuples with injective tests.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset Polynomial
open scoped MatrixGroups

variable {E I G X : Type*} [Field E] [Fintype I] [DecidableEq I]

local notation "J" => Option (Option I)
local notation "V" => Option (J × I)
local notation "L" => Finset.toList (univ : Finset J)

private theorem factor_ratio {S x y : GL I E} {a b : I → E}
    (hx : Framed S x a) (hy : Framed S y b) (r : E) :
    (y * x⁻¹).val = r • (1 : Matrix I I E) +
      S.val * diagonal (fun i => b i / a i - r) * (S⁻¹).val := by
  have e : r • (1 : Matrix I I E) = S.val * diagonal (fun _ => r) * (S⁻¹).val := by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]
  rw [e, ← add_mul, ← mul_add, diagonal_add]
  apply x.isUnit.mul_right_cancel
  apply S.isUnit.mul_right_cancel
  rw [Units.val_mul, Matrix.mul_assoc y.val, Units.inv_mul, mul_one, hy, Matrix.mul_assoc _ x.val,
    hx, Matrix.mul_assoc _ (S⁻¹).val, ← Matrix.mul_assoc (S⁻¹).val, Units.inv_mul,
    one_mul, Matrix.mul_assoc, diagonal_mul_diagonal]
  simp [div_mul_cancel₀ _ (hx.ne _)]

private def agrees (S : GL I E) (p c : I) (wall : Bool) (x : J → GL I E) :=
  ∀ q, let a := reading p c wall q
    spectrumIn S (x a.1) a.2 = spectrumIn S (x a.1) p

private theorem difference (S : GL I E) (p c : I) (wall : Bool) (g x y : J → GL I E)
    (hx : ∀ j, InTorus S (x j)) (hy : ∀ j, InTorus S (y j))
    (ax : agrees S p c wall x) (ay : agrees S p c wall y)
    (eq : ordered L g y = ordered L g x) :
    ∃ w : V → E, torusTest p c wall (effective L g x S) (effective L g y S) w = 0 ∧
      (w = 0 → ∀ j, ∃ a : E, (y j).val = a • (x j).val) := by
  let r (j : J) := spectrumIn S (y j) p / spectrumIn S (x j) p
  let v (j : J) (i : I) := spectrumIn S (y j) i / spectrumIn S (x j) i - r j
  have nz (j) : r j ≠ 0 := div_ne_zero (Framed.ne (hy j) p) (Framed.ne (hx j) p)
  have h (j) : (y j * (x j)⁻¹).val = r j • (1 : Matrix I I E) +
      S.val * diagonal (v j) * (S⁻¹).val := factor_ratio (hx j) (hy j) _
  obtain ⟨t, _, u, hu, exp⟩ := product_expansion L (nodup_toList _) g x y S r v nz h
  simp only [mem_toList, mem_univ, forall_const] at hu
  rw [eq, mul_inv_cancel, Units.val_one, toList_toFinset] at exp
  let w : V → E := fun b => b.elim (t - 1) fun z => u z.1 z.2
  refine ⟨w, (torusTest_eq_zero ..).mpr ⟨?_, ?_⟩, ?_⟩
  · change (t - 1) • (1 : Matrix I I E) + (∑ j, (effective L g y S j).val *
      diagonal (u j) * ((effective L g x S j)⁻¹).val) = 0
    rw [sub_smul, one_smul, sub_add_eq_add_sub, ← exp, sub_self]
  · intro q
    let z := reading p c wall q
    have e : v z.1 z.2 = 0 := by
      unfold v r
      rw [show spectrumIn S (y z.1) z.2 = _ from ay q,
        show spectrumIn S (x z.1) z.2 = _ from ax q, sub_self]
    obtain ⟨a,_,a_eq⟩ := hu z.1
    change u z.1 z.2 = 0
    rw [a_eq, Pi.smul_apply, e, smul_zero]
  intro zero j
  obtain ⟨a,na,ha⟩ := hu j
  have hv : v j = fun _ => 0 := by
    funext i
    have e : u j i = 0 := congrFun zero (some (j,i))
    rw [ha, Pi.smul_apply, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left na
  refine ⟨r j, ?_⟩
  apply (x j)⁻¹.isUnit.mul_right_cancel
  rw [← Units.val_mul, h, hv, diagonal_zero, mul_zero, zero_mul, add_zero,
    Matrix.smul_mul, Units.mul_inv]

private theorem scalar_count [Nonempty I] (x : X → J → GL I E)
    (inj : Function.Injective x) (det : ∀ a j, (x a j).val.det = 1)
    (a : X) (s : Finset X) (h : ∀ b ∈ s, ∀ j, ∃ t : E, (x b j).val = t • (x a j).val) :
    s.card ≤ Fintype.card I ^ (Fintype.card I + 2) := by
  classical
  let roots := nthRootsFinset (Fintype.card I) (1 : E)
  have size : roots.card ≤ Fintype.card I := by
    rw [show roots = _ from nthRootsFinset_def _ (1 : E)]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  choose t ht using fun (b : s) j => h b.val b.property j
  have ok (b : s) (j : J) : t b j ∈ roots := by
    apply (mem_nthRootsFinset Fintype.card_pos _).mpr
    have e := det b.val j
    rw [ht b j, det_smul, det, mul_one] at e
    exact e
  let f (b : s) (j : J) : roots := ⟨t b j, ok b j⟩
  have injf : Function.Injective f := by
    intro b c eq
    refine Subtype.ext (inj (funext fun j => Units.ext ?_))
    rw [ht b j, ht c j, show t b j = t c j from congrArg Subtype.val (congrFun eq j)]
  have bound := Fintype.card_le_of_injective f injf
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_coe] at bound
  exact bound.trans (Nat.pow_le_pow_left size _)

/-- Bound used for a product fiber of `n+2` determinant-one blocks in positive
dimension `n` with injective tests and vanishing readings, including the
possible scalar choices for each block. -/
def torusLimit (n : ℕ) := ((n + 2) * (n * n) + 1) ^ ((n + 2) * n + 1) * n ^ (n + 2)

private theorem torus_fiber [Fintype X] (S : GL I E) (p c : I) (wall : Bool)
    (g : J → GL I E) (x : X → J → GL I E)
    (inj : Function.Injective x) (det : ∀ a j, (x a j).val.det = 1)
    (diag : ∀ a j, InTorus S (x a j)) (agree : ∀ a, agrees S p c wall (x a))
    (good : ∀ a, let F := effective L g (x a) S
      Function.Injective (torusTest p c wall F F))
    (eq : ∀ a b, ordered L g (x a) = ordered L g (x b)) :
    Fintype.card X ≤ torusLimit (Fintype.card I) := by
  let _ : Nonempty I := ⟨p⟩
  let T (a : X) := effective L g (x a) S
  let M (a b : X) := torusTest p c wall (T a) (T b)
  let z (a : X) (r : J × I × I) := (T a r.1).val r.2.1 r.2.2
  choose w hw zero using fun a b =>
    difference S p c wall g (x a) (x b) (diag a) (diag b) (agree a) (agree b) (eq b a)
  simpa [torusLimit] using
    separation z w M (fun a => torus_left_low p c wall (T a) T) good hw
      (fun a s h => scalar_count x inj det a s (fun b hb => zero a b (h b hb)))

variable [Group G] {U : Type*} [Fintype U]

private theorem count_products [IsAlgClosed E] [Fintype X]
    (φ : G →* GL I E) (faithful : Function.Injective φ) (det : ∀ a, (φ a).val.det = 1)
    (u : U → G) {d : ℕ} (hit : Detects paired d (fun g : GL I E => g.val.det = 1) (φ ∘ u))
    (deg : torusDegree (Fintype.card I) ≤ d)
    (S : GL I E) (p c : I) (pc : p ≠ c) (wall : Bool) (x : X → J → G)
    (inj : Function.Injective x) (diag : ∀ a j, InTorus S (φ (x a j)))
    (agree : ∀ a, agrees S p c wall (φ ∘ x a)) (C : Finset G)
    (outputs : ∀ a (b : J → U), ordered L (u ∘ b) (x a) ∈ C) :
    Fintype.card X ≤ (Fintype.card U ^ (Fintype.card I + 2) * C.card) *
      torusLimit (Fintype.card I) := by
  classical
  let y (a : X) := φ ∘ x a
  choose b good using fun a => torus_connectors hit deg p c pc wall (y a) S
  let f (a : X) : (J → U) × C := (b a, ⟨_, outputs a (b a)⟩)
  suffices bound : ∀ s : Finset X, (∀ a ∈ s, ∀ t ∈ s, f a = f t) →
      s.card ≤ torusLimit (Fintype.card I) by simpa using count_map f bound
  intro s same
  rcases s.eq_empty_or_nonempty with emp | ⟨t, ht⟩
  · simp [emp]
  let g := (φ ∘ u) ∘ b t
  have fixed (a : s) : b t = b a.val := congrArg Prod.fst (same _ ht _ a.property)
  have hgood (a : s) : let F := effective L g (y a.val) S
      Function.Injective (torusTest p c wall F F) := by
    unfold g
    rw [fixed a]
    exact good _
  have eq (a : s) : ordered L g (y a.val) = φ (f t).2.val := by
    unfold g
    rw [fixed a, same _ ht _ a.property]
    simp only [f, y, ordered, map_list_prod, List.map_map, Function.comp_def, map_mul]
  have hinj : Function.Injective (fun a : s => y a.val) := by
    intro a c e
    exact Subtype.ext (inj (funext fun i => faithful (congrFun e i)))
  rw [← Fintype.card_coe]
  exact torus_fiber S p c wall g _ hinj (fun _ _ => det _) (fun a => diag a.val)
    (fun a => agree a.val) hgood (fun a c => (eq a).trans (eq c).symm)

/-- In a faithful determinant-one representation over an algebraically closed
field, take a finite set diagonal in `S`. Suppose the finite connector family
detects nonvanishing on the special linear group through `torusDegree`. Assume
the ordered products over the full block list with these connectors and factors
in the set or equal to one lie in `C`. For distinct `p,c`, bound the size to
power `n+1`, or to power `n+2` when the eigenvalues at `p,c` agree throughout
the set. -/
theorem torus_count [IsAlgClosed E]
    (φ : G →* GL I E) (faithful : Function.Injective φ) (det : ∀ a, (φ a).val.det = 1)
    (u : U → G) {d : ℕ} (hit : Detects paired d (fun g : GL I E => g.val.det = 1) (φ ∘ u))
    (deg : torusDegree (Fintype.card I) ≤ d)
    (S : GL I E) (p c : I) (pc : p ≠ c) (wall : Bool)
    (B C : Finset G) (diag : ∀ x ∈ B, InTorus S (φ x))
    (same : wall = true → ∀ x ∈ B, spectrumIn S (φ x) c = spectrumIn S (φ x) p)
    (outputs : ∀ x : J → G, (∀ j, x j ∈ B ∨ x j = 1) →
      ∀ b : J → U, ordered L (u ∘ b) x ∈ C) :
    B.card ^ (if wall then Fintype.card I + 2 else Fintype.card I + 1) ≤
      (Fintype.card U ^ (Fintype.card I + 2) * C.card) * torusLimit (Fintype.card I) := by
  cases wall
  · let x (a : Option I → B) (j : J) : G := j.elim 1 fun i => (a i).val
    have inj : Function.Injective x := by
      intro a b e
      exact funext fun i => Subtype.ext (congrFun e (some i))
    have hx (a : Option I → B) (j : J) : x a j ∈ B ∨ x a j = 1 := by
      cases j with
      | none => exact Or.inr rfl
      | some i => exact Or.inl (a i).property
    have hd (a : Option I → B) (j : J) : InTorus S (φ (x a j)) := by
      rcases hx a j with m | e
      · exact diag _ m
      · rw [e, map_one]; exact inTorus_one _
    have ag (a : Option I → B) : agrees S p c false (φ ∘ x a) := by
      rintro (j | i)
      · rfl
      · change spectrumIn S (φ 1) i = spectrumIn S (φ 1) p
        simp [spectrumIn]
    simpa using count_products φ faithful det u hit deg S p c pc false x inj hd ag C
      (fun a => outputs _ (hx a))
  · let x (a : J → B) (j : J) : G := (a j).val
    have inj : Function.Injective x := by
      intro a b e
      exact funext fun i => Subtype.ext (congrFun e i)
    have ag (a : J → B) : agrees S p c true (φ ∘ x a) := by
      rintro (j | i)
      · rfl
      · exact same rfl _ (a (some (some i))).property
    simpa using count_products φ faithful det u hit deg S p c pc true x inj
      (fun a j => diag _ (a j).property) ag C
      (fun a => outputs _ (fun j => Or.inl (a j).property))

end MetaMathlibExt.SpecialLinearGrowth
