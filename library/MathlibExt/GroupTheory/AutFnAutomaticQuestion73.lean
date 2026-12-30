/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Automaticity of automorphisms of free groups

The theorem `MathlibExt.GroupTheory.AutFnAutomaticQuestion73Wanted.conjecture_refuted` uses
rank four as a counterexample to automaticity. The sign character gives a finite-index subgroup
with an integral matrix representation. The induced signed area has bounded contributions on
triangles of bounded word length. An automatic structure would then bound the areas of closed
walks quadratically, but explicit commutator walks have exponentially growing area.


## Attribution
UnsolvedMath record `AMR-109-0302`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.AutFnAutomaticQuestion73Wanted

/-- **Automatic group.** A group $G$ is automatic if there are a finite alphabet $A$, an
involution $\iota$ of $A$, a map $\mathrm{ev} \colon A \to G$ with
$\mathrm{ev}(\iota(a)) = \mathrm{ev}(a)^{-1}$ for all $a \in A$, a language $L$ of words over $A$
that is exactly the set of words accepted by some deterministic finite automaton, and a natural
number $k$ with the following properties. Write $\overline{w} \in G$ for the product of the
images under $\mathrm{ev}$ of the letters of a word $w$, and $w(t)$ for the prefix of $w$ of
length $t$ (all of $w$ if $t$ exceeds its length). Every element of $G$ equals $\overline{w}$ for
some $w \in L$. For all $u, v \in L$ such that $\overline{u} = \overline{v}$, or
$\overline{u}\,\mathrm{ev}(a) = \overline{v}$ for some letter $a$, and for every $t \in \mathbb{N}$,
the element $\overline{u(t)}^{-1}\,\overline{v(t)}$ equals $\overline{w}$ for some word $w$ of
length at most $k$.

This is the fellow-traveller characterization of automatic groups (Epstein et al., Word
Processing in Groups, Theorem 2.3.5).

Source: Question 7.3 [AMR-109-0302], Farb - Problems on Mapping Class Groups and Related Topics,
PDF p. 339, https://www.math.uchicago.edu/~farb/papers/mcgbook.pdf. -/
def IsAutomaticGroup (G : Type*) [Group G] : Prop :=
  ∃ (A : Type) (_ : Fintype A) (inv : A → A),
    (∀ a, inv (inv a) = a) ∧
    ∃ (eval : A → G),
      (∀ a, eval (inv a) = (eval a)⁻¹) ∧
      ∃ (L : List A → Prop),
        (∃ (State : Type) (_ : Fintype State) (start : State)
            (step : State → A → State) (accept : State → Bool),
            ∀ w : List A, L w ↔ accept (List.foldl step start w) = true) ∧
        (∀ g : G, ∃ w : List A, L w ∧ List.prod (List.map eval w) = g) ∧
        ∃ k : ℕ,
          (∀ u v : List A, L u → L v →
              List.prod (List.map eval u) = List.prod (List.map eval v) →
              ∀ t : ℕ, ∃ w : List A,
                List.length w ≤ k ∧
                  (List.prod (List.map eval (List.take t u)))⁻¹ *
                    List.prod (List.map eval (List.take t v)) =
                    List.prod (List.map eval w)) ∧
          ∀ u v : List A, L u → L v → ∀ a : A,
            List.prod (List.map eval u) * eval a =
              List.prod (List.map eval v) →
            ∀ t : ℕ, ∃ w : List A,
              List.length w ≤ k ∧
                (List.prod (List.map eval (List.take t u)))⁻¹ *
                  List.prod (List.map eval (List.take t v)) =
                  List.prod (List.map eval w)

/-- **Automaticity of automorphism groups of free groups (Farb's Question 7.3).** The statement
that for every natural number $n > 3$ the automorphism group $\mathrm{Aut}(F_n)$ of the free group
$F_n$ on $n$ generators is an automatic group.

Source: Question 7.3 [AMR-109-0302], Farb - Problems on Mapping Class Groups and Related Topics,
PDF p. 339, https://www.math.uchicago.edu/~farb/papers/mcgbook.pdf. -/
def conjecture : Prop :=
  ∀ n : ℕ, 3 < n → IsAutomaticGroup (MulAut (FreeGroup (Fin n)))

private abbrev F := FreeGroup (Fin 4)
private abbrev Aut := MulAut F
private abbrev Vec := Fin 3 → ℤ
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

open Matrix

-- The first three generators act by translations and the fourth acts by negation.
private def scalarAction : ℤˣ →* MulAut (Multiplicative Vec) where
  toFun s :=
    { toFun := fun v i => (s : ℤ) * v i
      invFun := fun v i => (↑s⁻¹ : ℤ) * v i
      left_inv := by intro v; funext i; simp [← mul_assoc]
      right_inv := by intro v; funext i; simp [← mul_assoc]
      map_mul' := by intro x y; funext i; exact mul_add _ _ _ }
  map_one' := by ext v i; exact one_mul (v i)
  map_mul' := by intro s t; ext v i; exact mul_assoc (s : ℤ) t (v i)

private abbrev Aff := Multiplicative Vec ⋊[scalarAction] ℤˣ

private def affine : F →* Aff :=
  FreeGroup.lift (Fin.lastCases ⟨1, -1⟩ fun j => ⟨Multiplicative.ofAdd (Pi.single j 1), 1⟩)

private def sign : F →* ℤˣ := SemidirectProduct.rightHom.comp affine

private def displacement (x : F) : Vec := (affine x).left

@[simp] private theorem sign_of_castSucc (j : Fin 3) :
    sign (FreeGroup.of j.castSucc) = 1 := by
  change (affine _).right = _
  simp only [affine, FreeGroup.lift_apply_of, Fin.lastCases_castSucc]

@[simp] private theorem sign_of_last : sign (FreeGroup.of (Fin.last 3)) = -1 := by
  change (affine _).right = _
  simp only [affine, FreeGroup.lift_apply_of, Fin.lastCases_last]

@[simp] private theorem displacement_of_castSucc (j : Fin 3) :
    displacement (FreeGroup.of j.castSucc) = Pi.single j 1 := by
  change (affine _).left = _
  simp only [affine, FreeGroup.lift_apply_of, Fin.lastCases_castSucc]
  rfl

@[simp] private theorem displacement_of_last : displacement (FreeGroup.of (Fin.last 3)) = 0 := by
  change (affine _).left = _
  simp only [affine, FreeGroup.lift_apply_of, Fin.lastCases_last]
  rfl

private theorem displacement_mul (x y : F) :
    displacement (x * y) = displacement x + (sign x : ℤ) • displacement y := by
  funext i
  simp only [displacement, sign, map_mul, SemidirectProduct.mul_left, MonoidHom.comp_apply]
  rfl

private def preservesSign : Subgroup Aut where
  carrier := {f | ∀ x, sign (f x) = sign x}
  one_mem' := fun _ => rfl
  mul_mem' hf hg x := (hf _).trans (hg x)
  inv_mem' {f} hf x := by simpa using (hf (f⁻¹ x)).symm

private def matrixOf (f : Aut) : Mat :=
  Matrix.of fun i j => displacement (f (FreeGroup.of j.castSucc)) i

-- Doubling the translation part keeps the correction for the fourth generator integral.
private def affineMap (M : Mat) (b : Vec) : Aff →* Aff where
  toFun x := ⟨(2 : ℤ) • (M *ᵥ x.left.toAdd) + (1 - (x.right : ℤ)) • b, x.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change (2 : ℤ) • (M *ᵥ (0 : Vec)) + (1 - (1 : ℤ)) • b = (0 : Vec)
      simp
    · rfl
  map_mul' := by
    intro x y
    apply SemidirectProduct.ext
    · change (2 : ℤ) • (M *ᵥ (x.left.toAdd + (x.right : ℤ) • y.left.toAdd)) +
          (1 - ((x.right : ℤ) * (y.right : ℤ))) • b =
        ((2 : ℤ) • (M *ᵥ x.left.toAdd) + (1 - (x.right : ℤ)) • b) +
          (x.right : ℤ) • ((2 : ℤ) • (M *ᵥ y.left.toAdd) + (1 - (y.right : ℤ)) • b)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rfl

private theorem displacement_map (f : preservesSign) (x : F) (hx : sign x = 1) :
    displacement (f.val x) = matrixOf f.val *ᵥ displacement x := by
  let b := displacement (f.val (FreeGroup.of (Fin.last 3)))
  have hf : ∀ y, sign (f.val y) = sign y := f.property
  have he : (affineMap 1 0).comp (affine.comp f.val.toMonoidHom) =
      (affineMap (matrixOf f.val) b).comp affine := by
    apply FreeGroup.ext_hom
    intro j
    apply SemidirectProduct.ext
    · change (2 : ℤ) • ((1 : Mat) *ᵥ displacement (f.val (FreeGroup.of j))) +
          (1 - (sign (f.val (FreeGroup.of j)) : ℤ)) • (0 : Vec) =
        (2 : ℤ) • (matrixOf f.val *ᵥ displacement (FreeGroup.of j)) +
          (1 - (sign (FreeGroup.of j) : ℤ)) • b
      induction j using Fin.lastCases with
      | last =>
        rw [Matrix.one_mulVec, smul_zero, add_zero, sign_of_last, displacement_of_last,
          Matrix.mulVec_zero, smul_zero, zero_add]
        change (2 : ℤ) • b = (1 - (-1 : ℤ)) • b
        norm_num
      | cast j =>
        simp only [sign_of_castSucc, displacement_of_castSucc, Matrix.one_mulVec,
          smul_zero, add_zero, Matrix.mulVec_single_one, Units.val_one, sub_self, zero_smul]
        rfl
    · exact hf _
  have hh := congrArg (fun h : F →* Aff => (h x).left) he
  change (2 : ℤ) • ((1 : Mat) *ᵥ displacement (f.val x)) +
      (1 - (sign (f.val x) : ℤ)) • (0 : Vec) =
    (2 : ℤ) • (matrixOf f.val *ᵥ displacement x) + (1 - (sign x : ℤ)) • b at hh
  simp only [Matrix.one_mulVec, smul_zero, add_zero, hx, Units.val_one, sub_self, zero_smul]
    at hh
  funext i
  have hi := congrFun hh i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  omega

private def matrixHom : preservesSign →* Mat where
  toFun f := matrixOf f.val
  map_one' := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec, Matrix.mulVec_single_one]
    funext i
    exact displacement_of_castSucc j ▸ rfl
  map_mul' f g := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [Matrix.mulVec_single_one]
    change (fun i => displacement (f.val (g.val (FreeGroup.of j.castSucc))) i) =
      (matrixOf f.val * matrixOf g.val).col j
    rw [displacement_map f _ (g.property _ |>.trans (sign_of_castSucc j))]
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl

-- This character records the right coset of the subgroup preserving the sign.
private def character (g : Aut) (j : Fin 4) : ℤˣ := sign (g (FreeGroup.of j))

private theorem sign_comp_eq {g h : Aut} (he : character g = character h) (x : F) :
    sign (g x) = sign (h x) := by
  have hh : sign.comp g.toMonoidHom = sign.comp h.toMonoidHom :=
    FreeGroup.ext_hom _ _ (congrFun he)
  exact DFunLike.congr_fun hh x

private noncomputable def representative (s : Fin 4 → ℤˣ) : Aut := by
  classical
  exact if s = character 1 then 1 else
      if he : ∃ g, character g = s then he.choose else 1

private theorem character_representative (g : Aut) :
    character (representative (character g)) = character g := by
  classical
  unfold representative
  split_ifs with h hh
  · exact h.symm
  · exact hh.choose_spec
  · exact False.elim (hh ⟨g, rfl⟩)

private noncomputable def normalizeAut (g : Aut) : preservesSign :=
  ⟨g * (representative (character g))⁻¹, fun x => by
    rw [MulAut.mul_apply, ← sign_comp_eq (character_representative g)]
    simp⟩

private theorem normalizeAut_apply (g : preservesSign) :
    normalizeAut g.val = g := by
  have he : character g.val = character 1 := funext fun j => g.property (FreeGroup.of j)
  apply Subtype.ext
  change g.val * (representative (character g.val))⁻¹ = g.val
  simp [he, representative]

private abbrev QMat := Matrix (Fin 3) (Fin 3) ℚ

private def rationalMatrix : preservesSign →* QMat :=
  (Int.castRingHom ℚ).mapMatrix.toMonoidHom.comp matrixHom

private theorem rationalMatrix_apply (f : preservesSign) (i j : Fin 3) :
    rationalMatrix f i j = (matrixHom f i j : ℚ) := rfl

private theorem abs_det_rationalMatrix (g : preservesSign) : |(rationalMatrix g).det| = 1 := by
  have h : (matrixHom g).det * (matrixHom g⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
  have hu : IsUnit (matrixHom g).det := isUnit_iff_exists_inv.mpr ⟨_, h⟩
  change |((Int.castRingHom ℚ).mapMatrix (matrixHom g)).det| = 1
  rw [← RingHom.map_det]
  rcases Int.isUnit_eq_one_or hu with he | he <;> simp [he]

private theorem exists_pivot (g : preservesSign) : ∃ j, matrixHom g 2 j ≠ 0 := by
  by_contra! h
  have he : matrixHom g * matrixHom g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hr := congrArg (fun M : Mat => M 2 2) he
  simp [Matrix.mul_apply, h] at hr

-- A nonzero integer entry in the last row gives a bounded vector sent to height one.
private noncomputable def pivotVector (g : preservesSign) : Fin 3 → ℚ :=
  let j := (exists_pivot g).choose
  Pi.single j ((rationalMatrix g 2 j)⁻¹)

private theorem pivotVector_bound (g : preservesSign) (j : Fin 3) :
    |pivotVector g j| ≤ 1 := by
  classical
  let i := (exists_pivot g).choose
  by_cases h : j = i
  · subst j
    have hi : matrixHom g 2 i ≠ 0 := (exists_pivot g).choose_spec
    have hb : 1 ≤ |matrixHom g 2 i| := by
      have := abs_pos.mpr hi
      omega
    have hb' : (1 : ℚ) ≤ |(matrixHom g 2 i : ℚ)| := by exact_mod_cast hb
    simpa [pivotVector, i, rationalMatrix_apply, abs_inv] using inv_le_one_of_one_le₀ hb'
  · simp [pivotVector, Pi.single_eq_of_ne h, i]

private noncomputable def position (g : preservesSign) : Fin 3 → ℚ :=
  rationalMatrix g *ᵥ pivotVector g

private theorem position_last (g : preservesSign) : position g 2 = 1 := by
  let i := (exists_pivot g).choose
  have hi : rationalMatrix g 2 i ≠ 0 := by
    rw [rationalMatrix_apply, Int.cast_ne_zero]
    exact (exists_pivot g).choose_spec
  change (rationalMatrix g *ᵥ Pi.single i (rationalMatrix g 2 i)⁻¹) 2 = 1
  rw [Matrix.mulVec_single]
  change rationalMatrix g 2 i * (rationalMatrix g 2 i)⁻¹ = 1
  exact mul_inv_cancel₀ hi

private noncomputable def areaEdge (g h : Aut) : ℚ :=
  position (normalizeAut g) 0 * position (normalizeAut h) 1 -
    position (normalizeAut g) 1 * position (normalizeAut h) 0

private theorem finite_units_int : Finite ℤˣ := by
  refine Finite.of_surjective (fun b : Bool => if b then 1 else -1) ?_
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

set_option maxHeartbeats 750000 in
-- Expanding the three-by-three determinant and its column bounds needs extra elaboration.
private theorem bounded_triangle {S : Set Aut} (hS : S.Finite) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ g s t : Aut, s ∈ S → t ∈ S →
      |areaEdge g (g * s) + areaEdge (g * s) (g * t) - areaEdge g (g * t)| ≤ C := by
  classical
  let instLocalAuto1 : Finite ℤˣ := finite_units_int
  let instLocalAuto2 : Finite S := hS.to_subtype
  let value : (Fin 4 → ℤˣ) × S × (Fin 4 → ℤˣ) × Fin 3 × Fin 3 → ℚ :=
    fun ⟨l, s, r, i, j⟩ => |(matrixOf (representative l * s.val * (representative r)⁻¹) i j : ℚ)|
  obtain ⟨B, hB⟩ := (Set.finite_range value).bddAbove
  let K := max 1 B
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  refine ⟨6 * (3 * K) ^ 3, by positivity, ?_⟩
  intro g s t hs ht
  let x := normalizeAut g
  let y := normalizeAut (g * s)
  let z := normalizeAut (g * t)
  have relative (u : Aut) (hu : u ∈ S) (i j : Fin 3) :
      |rationalMatrix (x⁻¹ * normalizeAut (g * u)) i j| ≤ K := by
    have he : (x⁻¹ * normalizeAut (g * u)).val =
        representative (character g) * u * (representative (character (g * u)))⁻¹ := by
      change (g * (representative (character g))⁻¹)⁻¹ *
          ((g * u) * (representative (character (g * u)))⁻¹) = _
      group
    rw [rationalMatrix_apply]
    change |(matrixOf (x⁻¹ * normalizeAut (g * u)).val i j : ℚ)| ≤ K
    rw [he]
    exact (hB ⟨⟨character g, ⟨u, hu⟩, character (g * u), i, j⟩, rfl⟩).trans
      (le_max_right _ _)
  -- Pull the three height-one vectors back by the matrix at the first vertex.
  let V : QMat := Matrix.of fun i j =>
    ![pivotVector x,
      rationalMatrix (x⁻¹ * y) *ᵥ pivotVector y,
      rationalMatrix (x⁻¹ * z) *ᵥ pivotVector z] j i
  have hv (w : preservesSign) (hw : ∀ i j, |rationalMatrix (x⁻¹ * w) i j| ≤ K)
      (i : Fin 3) : |(rationalMatrix (x⁻¹ * w) *ᵥ pivotVector w) i| ≤ 3 * K := by
    rw [Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j : Fin 3, |rationalMatrix (x⁻¹ * w) i j * pivotVector w j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, K * 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        gcongr
        · exact hw i j
        · exact pivotVector_bound w j
      _ = _ := by simp
  have hV (i j : Fin 3) : |V i j| ≤ 3 * K := by
    fin_cases j
    · exact (pivotVector_bound x i).trans (by dsimp [K]; linarith [le_max_left 1 B])
    · exact hv y (relative s hs) i
    · exact hv z (relative t ht) i
  let W : QMat := Matrix.of fun i j => ![position x, position y, position z] j i
  have hW : rationalMatrix x * V = W := by
    have hcol (w : preservesSign) :
        rationalMatrix x *ᵥ (rationalMatrix (x⁻¹ * w) *ᵥ pivotVector w) = position w := by
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel_left]
      rfl
    ext i j
    fin_cases j
    · rfl
    · exact congrFun (hcol y) i
    · exact congrFun (hcol z) i
  have he : W.det = areaEdge g (g * s) + areaEdge (g * s) (g * t) - areaEdge g (g * t) := by
    rw [Matrix.det_fin_three]
    change position x 0 * position y 1 * position z 2 -
        position x 0 * position z 1 * position y 2 -
        position y 0 * position x 1 * position z 2 +
        position y 0 * position z 1 * position x 2 +
        position z 0 * position x 1 * position y 2 -
        position z 0 * position y 1 * position x 2 = _
    simp only [position_last, mul_one, areaEdge]
    change _ = position x 0 * position y 1 - position x 1 * position y 0 +
      (position y 0 * position z 1 - position y 1 * position z 0) -
      (position x 0 * position z 1 - position x 1 * position z 0)
    ring
  rw [← he, ← hW, Matrix.det_mul, abs_mul, abs_det_rationalMatrix, one_mul]
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ p : Equiv.Perm (Fin 3), |(Equiv.Perm.sign p : ℚ) * ∏ i, V (p i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin 3), (3 * K) ^ 3 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hp : |(Equiv.Perm.sign p : ℚ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
      rw [abs_mul, hp, one_mul, Fin.prod_univ_three, abs_mul, abs_mul, pow_succ, pow_two]
      gcongr <;> exact hV _ _
    _ = _ := by norm_num [Fintype.card_perm, Nat.factorial]

section Filling

variable {G : Type} [Group G]

private def walkArea (edge : G → G → ℚ) : G → List G → ℚ
  | _, [] => 0
  | x, a :: w => edge x (x * a) + walkArea edge (x * a) w

private theorem walkArea_append (edge : G → G → ℚ) (x : G) (w v : List G) :
    walkArea edge x (w ++ v) = walkArea edge x w + walkArea edge (x * w.prod) v := by
  induction w generalizing x with
  | nil => simp [walkArea]
  | cons a w ih => simp [walkArea, ih, mul_assoc, add_assoc]

private def traceArea (edge : G → G → ℚ) (p : ℕ → G) : ℕ → ℚ
  | 0 => 0
  | n + 1 => traceArea edge p n + edge (p n) (p (n + 1))

omit [Group G] in
private theorem traceArea_le (edge : G → G → ℚ) (p q : ℕ → G) {B : ℚ}
    (n : ℕ)
    (h : ∀ i < n, |edge (p i) (p (i + 1)) + edge (p (i + 1)) (q (i + 1)) -
      edge (p i) (q i) - edge (q i) (q (i + 1))| ≤ B) :
    |traceArea edge p n + edge (p n) (q n) - edge (p 0) (q 0) - traceArea edge q n|
      ≤ B * n := by
  induction n with
  | zero => simp [traceArea]
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    rw [Nat.cast_succ, mul_add, mul_one]
    have he : traceArea edge p (n + 1) + edge (p (n + 1)) (q (n + 1)) -
        edge (p 0) (q 0) - traceArea edge q (n + 1) =
      (traceArea edge p n + edge (p n) (q n) - edge (p 0) (q 0) - traceArea edge q n) +
        (edge (p n) (p (n + 1)) + edge (p (n + 1)) (q (n + 1)) -
          edge (p n) (q n) - edge (q n) (q (n + 1))) := by
      simp only [traceArea]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private def wordValue {A : Type} (ev : A → G) (w : List A) : G := (w.map ev).prod

@[simp] private theorem wordValue_append {A : Type} (ev : A → G) (w v : List A) :
    wordValue ev (w ++ v) = wordValue ev w * wordValue ev v := by
  simp [wordValue]

private def wordBall {A : Type} (ev : A → G) (n : ℕ) : Set G :=
  wordValue ev '' {w : List A | w.length ≤ n}

private theorem wordBall_finite {A : Type} [Finite A] (ev : A → G) (n : ℕ) :
    (wordBall ev n).Finite :=
  (List.finite_length_le A n).image _

private theorem wordBall_mono {A : Type} {ev : A → G} {n m : ℕ} (h : n ≤ m) :
    wordBall ev n ⊆ wordBall ev m := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

private theorem wordBall_mul {A : Type} {ev : A → G} {n m : ℕ} {g h : G}
    (hg : g ∈ wordBall ev n) (hh : h ∈ wordBall ev m) : g * h ∈ wordBall ev (n + m) := by
  obtain ⟨u, hu, rfl⟩ := hg
  obtain ⟨v, hv, rfl⟩ := hh
  exact ⟨u ++ v, by simpa only [Set.mem_ofPred_eq, List.length_append] using add_le_add hu hv,
    wordValue_append ev u v⟩

private theorem pref_step {A : Type} (ev : A → G) (w : List A) (t : ℕ) :
    (wordValue ev (w.take t))⁻¹ * wordValue ev (w.take (t + 1)) ∈ wordBall ev 1 := by
  rw [List.take_add, wordValue_append, inv_mul_cancel_left]
  exact ⟨_, by simp, rfl⟩

-- If the automaton repeats a state and the path repeats a vertex, delete the intervening word.
private theorem no_repeated_prefix {A Q : Type} (ev : A → G) (start : Q) (step : Q → A → Q)
    (accept : Q → Bool) (v : List A)
    (hmin : ∀ w : List A, accept (w.foldl step start) = true →
      wordValue ev w = wordValue ev v → v.length ≤ w.length)
    (hv : accept (v.foldl step start) = true) {i j : ℕ} (hij : i < j) (hj : j ≤ v.length)
    (hs : (v.take i).foldl step start = (v.take j).foldl step start)
    (hg : wordValue ev (v.take i) = wordValue ev (v.take j)) : False := by
  have hw : accept (((v.take i) ++ v.drop j).foldl step start) = true := by
    rw [List.foldl_append, hs, ← List.foldl_append, List.take_append_drop]
    exact hv
  have he : wordValue ev (v.take i ++ v.drop j) = wordValue ev v := by
    rw [wordValue_append, hg, ← wordValue_append, List.take_append_drop]
  have hb := hmin _ hw he
  simp only [List.length_append, List.length_take, List.length_drop] at hb
  omega

private theorem adjacent_length {A Q : Type} [Fintype Q] (ev : A → G)
    {k : ℕ} [Fintype (wordBall ev k)] (start : Q) (step : Q → A → Q)
    (accept : Q → Bool) (u v : List A)
    (hmin : ∀ w : List A, accept (w.foldl step start) = true →
      wordValue ev w = wordValue ev v → v.length ≤ w.length)
    (hv : accept (v.foldl step start) = true)
    (hft : ∀ t, (wordValue ev (u.take t))⁻¹ * wordValue ev (v.take t) ∈ wordBall ev k) :
    v.length ≤ u.length + Fintype.card (Q × wordBall ev k) := by
  let N := Fintype.card (Q × wordBall ev k)
  change v.length ≤ u.length + N
  by_contra! hlen
  let code (i : Fin (N + 1)) : Q × wordBall ev k :=
    ⟨(v.take (u.length + i)).foldl step start,
      ⟨(wordValue ev u)⁻¹ * wordValue ev (v.take (u.length + i)), by
        simpa only [List.take_of_length_le (by omega : u.length ≤ u.length + (i : ℕ))]
          using hft (u.length + i)⟩⟩
  have hne : ¬ Function.Injective code := by
    intro hinj
    have := Fintype.card_le_of_injective code hinj
    simp only [Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall] at hne
  obtain ⟨i, j, he, hne⟩ := hne
  suffices ∀ i j : Fin (N + 1), i < j → code i = code j → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact this i j hlt he
    · exact this j i hgt he.symm
  intro i j hij he
  exact no_repeated_prefix ev start step accept v hmin hv (by omega) (by omega)
    (congrArg Prod.fst he) (mul_left_cancel (congrArg (fun p => p.2.val) he))

private theorem ribbon_bound (edge : G → G → ℚ) {B : ℚ}
    {S : Set G} (h : ∀ g s t : G, s ∈ S → t ∈ S →
      |edge g (g * s) + edge (g * s) (g * t) - edge g (g * t)| ≤ B)
    (p q : ℕ → G) (n : ℕ)
    (h₁ : ∀ i < n, (p i)⁻¹ * p (i + 1) ∈ S)
    (h₂ : ∀ i < n, (p i)⁻¹ * q i ∈ S)
    (h₃ : ∀ i < n, (p i)⁻¹ * q (i + 1) ∈ S) :
    |traceArea edge p n + edge (p n) (q n) - edge (p 0) (q 0) - traceArea edge q n|
      ≤ (2 * B) * n := by
  apply traceArea_le edge p q
  intro i hi
  have hleft := h (p i) _ _ (h₁ i hi) (h₃ i hi)
  have hright := h (p i) _ _ (h₂ i hi) (h₃ i hi)
  simp only [mul_inv_cancel_left] at hleft hright
  calc
    _ ≤ |edge (p i) (p (i + 1)) + edge (p (i + 1)) (q (i + 1)) -
          edge (p i) (q (i + 1))| +
        |edge (p i) (q i) + edge (q i) (q (i + 1)) - edge (p i) (q (i + 1))| := by
      have he : edge (p i) (p (i + 1)) + edge (p (i + 1)) (q (i + 1)) -
          edge (p i) (q i) - edge (q i) (q (i + 1)) =
        (edge (p i) (p (i + 1)) + edge (p (i + 1)) (q (i + 1)) - edge (p i) (q (i + 1))) -
          (edge (p i) (q i) + edge (q i) (q (i + 1)) - edge (p i) (q (i + 1))) := by ring
      rw [he]
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le
        (edge (p i) (p (i + 1)) + edge (p (i + 1)) (q (i + 1)) - edge (p i) (q (i + 1)))
        (-(edge (p i) (q i) + edge (q i) (q (i + 1)) - edge (p i) (q (i + 1))))
    _ ≤ _ := by linarith

private theorem walkArea_bound (edge : G → G → ℚ) (potential : G → ℚ) (K : ℚ)
    {S : Set G} (size : G → ℕ) (N T : ℕ) (x : G) (w : List G)
    (hw : ∀ a ∈ w, a ∈ S) (hx : size x + N * w.length ≤ T)
    (step : ∀ g a, a ∈ S → size (g * a) ≤ size g + N)
    (h : ∀ g a, a ∈ S → size g + N ≤ T →
      |potential g + edge g (g * a) - potential (g * a)| ≤ K) :
    |potential x + walkArea edge x w - potential (x * w.prod)| ≤ K * w.length := by
  induction w generalizing x with
  | nil => simp [walkArea]
  | cons a w ih =>
    have hm := hw a (by simp)
    simp only [List.length_cons, Nat.mul_succ] at hx
    have ha := h x a hm (by omega)
    have ht := ih (x * a) (fun b hb => hw b (by simp [hb])) (by have := step x a hm; omega)
    rw [walkArea, List.prod_cons, ← mul_assoc, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    have he : potential x + (edge x (x * a) + walkArea edge (x * a) w) -
        potential ((x * a) * w.prod) =
      (potential (x * a) + walkArea edge (x * a) w - potential ((x * a) * w.prod)) +
        (potential x + edge x (x * a) - potential (x * a)) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add ht ha)

private theorem traceArea_stable {A : Type} (edge : G → G → ℚ) (diag : ∀ g, edge g g = 0)
    (ev : A → G) (v : List A) (n : ℕ) (h : v.length ≤ n) :
    traceArea edge (fun t => wordValue ev (v.take t)) n =
      traceArea edge (fun t => wordValue ev (v.take t)) v.length := by
  induction n with
  | zero => rw [show v.length = 0 by omega]
  | succ n ih =>
    by_cases hn : v.length ≤ n
    · rw [traceArea, ih hn, List.take_of_length_le hn,
        List.take_of_length_le (hn.trans (Nat.le_succ n)), diag, add_zero]
    · congr 1
      omega

-- The areas of strips between adjacent normal forms sum to the area of a closed walk.
set_option maxHeartbeats 1000000 in
-- The automatic structure introduces several dependent witnesses and finite types.
private theorem automatic_area_bound (ha : IsAutomaticGroup G)
    (edge : G → G → ℚ) (diag : ∀ g, edge g g = 0)
    (triangle : ∀ {S : Set G}, S.Finite → ∃ B : ℚ, 0 ≤ B ∧ ∀ g s t : G, s ∈ S → t ∈ S →
      |edge g (g * s) + edge (g * s) (g * t) - edge g (g * t)| ≤ B)
    {S : Set G} (hS : S.Finite) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ w : List G, (∀ a ∈ w, a ∈ S) → w.prod = 1 →
      |walkArea edge 1 w| ≤ C * (w.length + 1) ^ 2 := by
  classical
  obtain ⟨A, instA, _, _, ev, _, L, ⟨Q, instQ, start, step, accept, lang⟩, surj, k, _, adj⟩ := ha
  let instBall : Fintype (wordBall ev k) := (wordBall_finite ev k).fintype
  let N := Fintype.card (Q × wordBall ev k)
  have best (g : G) : ∃ w : List A, L w ∧ wordValue ev w = g ∧
      ∀ v : List A, L v → wordValue ev v = g → w.length ≤ v.length := by
    have h : ∃ n, ∃ w : List A, L w ∧ wordValue ev w = g ∧ w.length = n := by
      obtain ⟨w, hw, he⟩ := surj g
      exact ⟨_, w, hw, he, rfl⟩
    obtain ⟨w, hw, he, hlen⟩ := Nat.find_spec h
    exact ⟨w, hw, he, fun v hv hv' => hlen.trans_le (Nat.find_min' h ⟨v, hv, hv', rfl⟩)⟩
  choose norm hnL hnE hnmin using best
  let pref (g : G) (t : ℕ) := wordValue ev ((norm g).take t)
  let size (g : G) := (norm g).length
  have fellow (g : G) (a : A) (t : ℕ) :
      (pref g t)⁻¹ * pref (g * ev a) t ∈ wordBall ev k := by
    have he : wordValue ev (norm g) * ev a = wordValue ev (norm (g * ev a)) := by
      rw [hnE, hnE]
    obtain ⟨v, hv, hval⟩ := adj _ _ (hnL g) (hnL _) a he t
    exact ⟨v, hv, hval.symm⟩
  have length_step (g : G) (a : A) : size (g * ev a) ≤ size g + N := by
    apply adjacent_length ev start step accept (norm g) (norm (g * ev a))
    · intro w hw he
      apply hnmin _ w ((lang w).mpr hw)
      exact he.trans (hnE _)
    · exact (lang _).mp (hnL _)
    · exact fellow g a
  have longer (g : G) (w : List A) :
      size (g * wordValue ev w) ≤ size g + N * w.length ∧
      ∀ t, (pref g t)⁻¹ * pref (g * wordValue ev w) t ∈ wordBall ev (k * w.length) := by
    induction w generalizing g with
    | nil =>
      refine ⟨by simp [wordValue], fun t => ?_⟩
      exact ⟨[], by simp, by simp [wordValue]⟩
    | cons a w ih =>
      have hE : g * wordValue ev (a :: w) = (g * ev a) * wordValue ev w := by
        simp [wordValue, mul_assoc]
      obtain ⟨hl, hft⟩ := ih (g * ev a)
      rw [hE]
      refine ⟨by simp only [List.length_cons, Nat.mul_succ]; have := length_step g a; omega,
        fun t => ?_⟩
      have hh := wordBall_mul (fellow g a t) (hft t)
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm k, mul_assoc,
        mul_inv_cancel_left] using hh
  let instLocalAuto3 : Finite S := hS.to_subtype
  obtain ⟨D, hD⟩ := (Set.finite_range (fun a : S => size a.val)).bddAbove
  have hg (g a : G) (hs : a ∈ S) :
      size (g * a) ≤ size g + N * D ∧
      ∀ t, (pref g t)⁻¹ * pref (g * a) t ∈ wordBall ev (k * D) := by
    have hl : (norm a).length ≤ D := hD ⟨⟨a, hs⟩, rfl⟩
    obtain ⟨hsize, hnear⟩ := longer g (norm a)
    rw [hnE] at hsize hnear
    exact ⟨hsize.trans (by gcongr), fun t => wordBall_mono (Nat.mul_le_mul_left _ hl) (hnear t)⟩
  obtain ⟨B, hB, htri⟩ := triangle (wordBall_finite ev (k * D + 1))
  let potential (g : G) := traceArea edge (pref g) (size g)
  have hedge (g a : G) (hs : a ∈ S) (T : ℕ) (hT : size g + N * D ≤ T) :
      |potential g + edge g (g * a) - potential (g * a)| ≤ (2 * B) * T := by
    obtain ⟨hsize, hnear⟩ := hg g a hs
    have hterm (x : G) (hx : size x ≤ T) : pref x T = x := by
      dsimp [pref]
      rw [List.take_of_length_le hx, hnE]
    have hzero (x : G) : pref x 0 = 1 := rfl
    have h := ribbon_bound edge htri (pref g) (pref (g * a)) T
      (fun i _ => wordBall_mono (by omega) (pref_step ev (norm g) i))
      (fun i _ => wordBall_mono (by omega) (hnear i))
      (fun i _ => by
        have hn := pref_step ev (norm (g * a)) i
        change (pref (g * a) i)⁻¹ * pref (g * a) (i + 1) ∈ wordBall ev 1 at hn
        simpa only [mul_assoc, mul_inv_cancel_left] using wordBall_mul (hnear i) hn)
    rw [hterm g (by omega), hterm (g * a) (by omega), hzero g, hzero (g * a), diag, sub_zero,
      traceArea_stable edge diag ev (norm g) T (by change size g ≤ T; omega),
      traceArea_stable edge diag ev (norm (g * a)) T (hsize.trans hT)] at h
    exact h
  refine ⟨2 * B * (size 1 + N * D), by positivity, fun w hw hprod => ?_⟩
  let T := size 1 + (N * D) * w.length
  have h := walkArea_bound edge potential (2 * B * T) size (N * D) T 1 w hw (by rfl)
    (fun g a hs => (hg g a hs).1) (fun g a hs ht => hedge g a hs T ht)
  rw [hprod, mul_one, add_sub_cancel_left] at h
  refine h.trans ?_
  dsimp [T]
  push_cast
  nlinarith [show (0 : ℚ) ≤ B * size 1 by positivity,
    show (0 : ℚ) ≤ B * size 1 * w.length by positivity,
    show (0 : ℚ) ≤ B * N * D by positivity,
    show (0 : ℚ) ≤ B * N * D * w.length by positivity]

end Filling

private abbrev letter := FreeGroup.of (α := Fin 4)

private def nielsenHom (i j : Fin 4) (left positive : Bool) : F →* F :=
  FreeGroup.lift fun k =>
    let v := if positive then letter j else (letter j)⁻¹
    if k = i then (if left then v * letter i else letter i * v) else letter k

private theorem nielsenHom_of_ne {i j k : Fin 4} (left positive : Bool) (h : k ≠ i) :
    nielsenHom i j left positive (letter k) = letter k := by
  simp [nielsenHom, h]

private theorem nielsenHom_apply (i j : Fin 4) (left positive : Bool) :
    nielsenHom i j left positive (letter i) =
      if left then (if positive then letter j else (letter j)⁻¹) * letter i
      else letter i * (if positive then letter j else (letter j)⁻¹) := by
  simp [nielsenHom]

private theorem nielsenHom_comp {i j : Fin 4} (h : i ≠ j) (left positive : Bool) :
    (nielsenHom i j left (!positive)).comp (nielsenHom i j left positive) =
      MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro k
  change nielsenHom i j left (!positive) (nielsenHom i j left positive (letter k)) = letter k
  by_cases hk : k = i
  · subst k
    rw [nielsenHom_apply]
    cases left <;> cases positive <;>
      simp [map_mul, map_inv, nielsenHom_apply, nielsenHom_of_ne _ _ h.symm, mul_assoc]
  · rw [nielsenHom_of_ne _ _ hk, nielsenHom_of_ne _ _ hk]

private def nielsen (i j : Fin 4) (h : i ≠ j) (left : Bool) : Aut where
  toFun := nielsenHom i j left true
  invFun := nielsenHom i j left false
  left_inv x := DFunLike.congr_fun (nielsenHom_comp h left true) x
  right_inv x := DFunLike.congr_fun (nielsenHom_comp h left false) x
  map_mul' := map_mul _

private theorem nielsen_sign {i j : Fin 4} (h : i ≠ j) (left : Bool)
    (hj : sign (letter j) = 1) : nielsen i j h left ∈ preservesSign := by
  change ∀ x, sign (nielsenHom i j left true x) = sign x
  have he : sign.comp (nielsenHom i j left true) = sign := by
    apply FreeGroup.ext_hom
    intro k
    change sign (nielsenHom i j left true (letter k)) = sign (letter k)
    by_cases hk : k = i
    · subst k
      cases left <;> simp [nielsenHom_apply, hj]
    · rw [nielsenHom_of_ne _ _ hk]
  exact DFunLike.congr_fun he

private def base : Subgroup F :=
  Subgroup.closure (Set.range fun j : {i : Fin 4 // i ≠ 2} => letter j.val)

private theorem letter_mem_base {i : Fin 4} (h : i ≠ 2) : letter i ∈ base :=
  Subgroup.subset_closure ⟨⟨i, h⟩, rfl⟩

private theorem nielsenHom_base (i j : Fin 4) (left positive : Bool)
    (hj : j ≠ 2) {x : F} (hx : x ∈ base) : nielsenHom i j left positive x ∈ base := by
  have hl : base ≤ base.comap (nielsenHom i j left positive) := by
    rw [base, Subgroup.closure_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    change nielsenHom i j left positive (letter k) ∈ base
    by_cases he : k = i
    · subst k
      rw [nielsenHom_apply]
      have hmem : (if positive then letter j else (letter j)⁻¹) ∈ base := by
        split <;> simp [letter_mem_base hj]
      split
      · exact base.mul_mem hmem (letter_mem_base hk)
      · exact base.mul_mem (letter_mem_base hk) hmem
    · rw [nielsenHom_of_ne _ _ he]
      exact letter_mem_base hk
  exact hl hx

private theorem nielsenHom_fix_base (j : Fin 4) (left positive : Bool)
    {x : F} (hx : x ∈ base) : nielsenHom 2 j left positive x = x := by
  have hl : base ≤ MonoidHom.eqLocus (nielsenHom 2 j left positive) (MonoidHom.id F) := by
    rw [base, Subgroup.closure_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact nielsenHom_of_ne _ _ hk
  exact hl hx

private def expand : Aut :=
  nielsen 1 0 (by decide) true * nielsen 0 1 (by decide) true

private def leftMove : Aut := nielsen 2 0 (by decide) true

private def rightMove : Aut := nielsen 2 1 (by decide) false

private theorem expand_sign : expand ∈ preservesSign :=
  preservesSign.mul_mem
    (nielsen_sign (by decide) true (sign_of_castSucc 0))
    (nielsen_sign (by decide) true (sign_of_castSucc 1))

private theorem leftMove_sign : leftMove ∈ preservesSign :=
  nielsen_sign (by decide) true (sign_of_castSucc 0)

private theorem rightMove_sign : rightMove ∈ preservesSign :=
  nielsen_sign (by decide) false (sign_of_castSucc 1)

private theorem expand_fix (n : ℕ) (i : Fin 4) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    (expand ^ n) (letter i) = letter i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change nielsenHom 1 0 true true (nielsenHom 0 1 true true (letter i)) = _
    rw [nielsenHom_of_ne _ _ hi0, nielsenHom_of_ne _ _ hi1]

private theorem expand_base (n : ℕ) (x : F) (hx : x ∈ base) :
    (expand ^ n) x ∈ base := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact nielsenHom_base 1 0 true true (by decide)
      (nielsenHom_base 0 1 true true (by decide) ih)

private theorem expand_inv_base (n : ℕ) (x : F) (hx : x ∈ base) :
    (expand ^ n)⁻¹ x ∈ base := by
  rw [← inv_pow]
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    change nielsenHom 0 1 true false (nielsenHom 1 0 true false ((expand⁻¹ ^ n) x)) ∈ base
    exact nielsenHom_base 0 1 true false (by decide)
      (nielsenHom_base 1 0 true false (by decide) ih)

private def longMove (n : ℕ) : Aut := expand ^ n * leftMove * (expand ^ n)⁻¹

private theorem longMove_base (n : ℕ) (i : Fin 4) (hi : i ≠ 2) :
    longMove n (letter i) = letter i := by
  simp only [longMove, MulAut.mul_apply]
  have h : leftMove ((expand ^ n)⁻¹ (letter i)) = (expand ^ n)⁻¹ (letter i) :=
    nielsenHom_fix_base 0 true true (expand_inv_base n _ (letter_mem_base hi))
  rw [h]
  simp

private theorem longMove_letter (n : ℕ) :
    longMove n (letter 2) = (expand ^ n) (letter 0) * letter 2 := by
  have hfix := expand_fix n 2 (by decide) (by decide)
  have hi : (expand ^ n)⁻¹ (letter 2) = letter 2 := by
    simpa using (congrArg (fun x : F => (expand ^ n)⁻¹ x) hfix).symm
  simp only [longMove, MulAut.mul_apply, hi]
  change (expand ^ n) (nielsenHom 2 0 true true (letter 2)) = _
  rw [nielsenHom_apply]
  simp [hfix]

private theorem longMove_commutes (n : ℕ) : Commute (longMove n) rightMove := by
  change longMove n * rightMove = rightMove * longMove n
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  change longMove n (rightMove (letter i)) = rightMove (longMove n (letter i))
  by_cases hi : i = 2
  · subst i
    have hr : rightMove (letter 2) = letter 2 * letter 1 := by
      exact nielsenHom_apply 2 1 false true
    have hf : rightMove ((expand ^ n) (letter 0)) = (expand ^ n) (letter 0) :=
      nielsenHom_fix_base 1 false true (expand_base n _ (letter_mem_base (by decide)))
    rw [hr, map_mul, longMove_letter, longMove_base _ _ (by decide), map_mul, hf, hr, mul_assoc]
  · have hr : rightMove (letter i) = letter i := nielsenHom_of_ne _ _ hi
    rw [hr, longMove_base _ _ hi, hr]

@[simp] private theorem displacement_letter_zero :
    displacement (letter 0) = (Pi.single 0 1 : Vec) := displacement_of_castSucc 0

@[simp] private theorem displacement_letter_one :
    displacement (letter 1) = (Pi.single 1 1 : Vec) := displacement_of_castSucc 1

@[simp] private theorem displacement_letter_two :
    displacement (letter 2) = (Pi.single 2 1 : Vec) := displacement_of_castSucc 2

@[simp] private theorem sign_letter_zero : sign (letter 0) = 1 := sign_of_castSucc 0
@[simp] private theorem sign_letter_one : sign (letter 1) = 1 := sign_of_castSucc 1
@[simp] private theorem sign_letter_two : sign (letter 2) = 1 := sign_of_castSucc 2

private theorem matrix_expand :
    matrixOf expand = !![2, 1, 0; 1, 1, 0; 0, 0, 1] := by
  have h₀ : expand (letter 0) = (letter 0 * letter 1) * letter 0 := by
    change nielsenHom 1 0 true true (nielsenHom 0 1 true true (letter 0)) = _
    rw [nielsenHom_apply]
    simp only [ite_true, map_mul]
    rw [nielsenHom_apply, nielsenHom_of_ne _ _ (by decide : (0 : Fin 4) ≠ 1)]
    rfl
  have h₁ : expand (letter 1) = letter 0 * letter 1 := by
    change nielsenHom 1 0 true true (nielsenHom 0 1 true true (letter 1)) = _
    rw [nielsenHom_of_ne _ _ (by decide : (1 : Fin 4) ≠ 0)]
    exact nielsenHom_apply 1 0 true true
  have h₂ : expand (letter 2) = letter 2 := by
    simpa only [pow_one] using expand_fix 1 2 (by decide) (by decide)
  ext i j
  fin_cases j
  · change displacement (expand (letter 0)) i = _
    rw [h₀]
    fin_cases i <;> norm_num [displacement_mul, Pi.single_apply, Pi.add_apply]
  · change displacement (expand (letter 1)) i = _
    rw [h₁]
    fin_cases i <;> norm_num [displacement_mul, Pi.single_apply, Pi.add_apply]
  · change displacement (expand (letter 2)) i = _
    rw [h₂]
    fin_cases i <;> norm_num [Pi.single_apply]

private theorem matrix_moves :
    matrixOf leftMove = !![1, 0, 1; 0, 1, 0; 0, 0, 1] ∧
      matrixOf rightMove = !![1, 0, 0; 0, 1, 1; 0, 0, 1] := by
  constructor
  · ext i j
    fin_cases j
    · change displacement (nielsenHom 2 0 true true (letter 0)) i = _
      rw [nielsenHom_of_ne _ _ (by decide : (0 : Fin 4) ≠ 2)]
      fin_cases i <;> norm_num [Pi.single_apply]
    · change displacement (nielsenHom 2 0 true true (letter 1)) i = _
      rw [nielsenHom_of_ne _ _ (by decide : (1 : Fin 4) ≠ 2)]
      fin_cases i <;> norm_num [Pi.single_apply]
    · change displacement (nielsenHom 2 0 true true (letter 2)) i = _
      rw [nielsenHom_apply]
      fin_cases i <;> norm_num [displacement_mul, Pi.single_apply, Pi.add_apply]
  · ext i j
    fin_cases j
    · change displacement (nielsenHom 2 1 false true (letter 0)) i = _
      rw [nielsenHom_of_ne _ _ (by decide : (0 : Fin 4) ≠ 2)]
      fin_cases i <;> norm_num [Pi.single_apply]
    · change displacement (nielsenHom 2 1 false true (letter 1)) i = _
      rw [nielsenHom_of_ne _ _ (by decide : (1 : Fin 4) ≠ 2)]
      fin_cases i <;> norm_num [Pi.single_apply]
    · change displacement (nielsenHom 2 1 false true (letter 2)) i = _
      rw [nielsenHom_apply]
      fin_cases i <;> norm_num [displacement_mul, Pi.single_apply, Pi.add_apply]

private def unitVec (j : Fin 3) : Fin 3 → ℚ := Pi.single j 1

private def rowStab : Subgroup preservesSign where
  carrier := {g | unitVec 2 ᵥ* rationalMatrix g = unitVec 2}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change unitVec 2 ᵥ* rationalMatrix (g * h) = unitVec 2
    rw [map_mul, ← Matrix.vecMul_vecMul]
    exact (congrArg (fun v => v ᵥ* rationalMatrix h) hg).trans hh
  inv_mem' {g} hg := by
    change unitVec 2 ᵥ* rationalMatrix g = unitVec 2 at hg
    change unitVec 2 ᵥ* rationalMatrix g⁻¹ = unitVec 2
    calc
      _ = (unitVec 2 ᵥ* rationalMatrix g) ᵥ* rationalMatrix g⁻¹ := by rw [hg]
      _ = _ := by rw [Matrix.vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one]

private theorem mem_rowStab (g : preservesSign)
    (hg : ∀ j, rationalMatrix g 2 j = unitVec 2 j) : g ∈ rowStab := by
  change Pi.single 2 1 ᵥ* rationalMatrix g = _
  rw [Matrix.single_one_vecMul]
  exact funext hg

private theorem rowStab_row (g : rowStab) (j : Fin 3) :
    rationalMatrix g.val 2 j = unitVec 2 j := by
  have hg : Pi.single 2 1 ᵥ* rationalMatrix g.val = _ := g.property
  rw [Matrix.single_one_vecMul] at hg
  exact congrFun hg j

private def expandRow : rowStab :=
  ⟨⟨expand, expand_sign⟩, by
    apply mem_rowStab
    intro j
    rw [rationalMatrix_apply]
    change (matrixOf expand 2 j : ℚ) = _
    rw [matrix_expand]
    fin_cases j <;> norm_num [unitVec, Pi.single_apply]⟩

private def leftRow : rowStab :=
  ⟨⟨leftMove, leftMove_sign⟩, by
    apply mem_rowStab
    intro j
    rw [rationalMatrix_apply]
    change (matrixOf leftMove 2 j : ℚ) = _
    rw [matrix_moves.1]
    fin_cases j <;> norm_num [unitVec, Pi.single_apply]⟩

private def rightRow : rowStab :=
  ⟨⟨rightMove, rightMove_sign⟩, by
    apply mem_rowStab
    intro j
    rw [rationalMatrix_apply]
    change (matrixOf rightMove 2 j : ℚ) = _
    rw [matrix_moves.2]
    fin_cases j <;> norm_num [unitVec, Pi.single_apply]⟩

private def fromRow : rowStab →* Aut := preservesSign.subtype.comp rowStab.subtype

private def rowMatrix : rowStab →* QMat := rationalMatrix.comp rowStab.subtype

private theorem position_fromRow (g : rowStab) :
    position (normalizeAut (fromRow g)) = rowMatrix g *ᵥ unitVec 2 := by
  change position (normalizeAut g.val.val) = _
  rw [normalizeAut_apply]
  have hi := (exists_pivot g.val).choose_spec
  let j := (exists_pivot g.val).choose
  have hj : j = 2 := by
    by_contra he
    apply hi
    have h := rowStab_row g j
    rw [unitVec, Pi.single_eq_of_ne he, rationalMatrix_apply, Int.cast_eq_zero] at h
    exact h
  have h₂ : rationalMatrix g.val 2 2 = 1 := by simp [rowStab_row, unitVec]
  change rationalMatrix g.val *ᵥ Pi.single j (rationalMatrix g.val 2 j)⁻¹ = _
  simp only [hj, h₂, inv_one]
  rfl

private theorem rowMatrix_expand :
    rowMatrix expandRow = !![2, 1, 0; 1, 1, 0; 0, 0, 1] := by
  ext i j
  change (matrixOf expand i j : ℚ) = _
  rw [matrix_expand]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem rowMatrix_left :
    rowMatrix leftRow = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  ext i j
  change (matrixOf leftMove i j : ℚ) = _
  rw [matrix_moves.1]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem rowMatrix_right :
    rowMatrix rightRow = !![1, 0, 0; 0, 1, 1; 0, 0, 1] := by
  ext i j
  change (matrixOf rightMove i j : ℚ) = _
  rw [matrix_moves.2]
  fin_cases i <;> fin_cases j <;> norm_num

private def rowPosition (g : rowStab) : Fin 3 → ℚ := rowMatrix g *ᵥ unitVec 2

private def rowEdge (g h : rowStab) : ℚ :=
  rowPosition g 0 * rowPosition h 1 - rowPosition g 1 * rowPosition h 0

private theorem walkArea_fromRow (g : rowStab) (w : List rowStab) :
    walkArea areaEdge (fromRow g) (w.map fromRow) = walkArea rowEdge g w := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, walkArea, ← map_mul, ih, areaEdge, position_fromRow]
    rfl

private theorem expand_unit : rowMatrix expandRow *ᵥ unitVec 2 = unitVec 2 := by
  rw [rowMatrix_expand, unitVec, Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> norm_num [Pi.single_apply]

private theorem expand_inv_unit : rowMatrix expandRow⁻¹ *ᵥ unitVec 2 = unitVec 2 := by
  conv_lhs => rw [← expand_unit]
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

private theorem rowPosition_mul (g a : rowStab)
    (ha : rowMatrix a *ᵥ unitVec 2 = unitVec 2) :
    rowPosition (g * a) = rowPosition g := by
  unfold rowPosition
  rw [map_mul, ← Matrix.mulVec_mulVec, ha]

private theorem rowPosition_pow (g a : rowStab) (ha : rowMatrix a *ᵥ unitVec 2 = unitVec 2)
    (n : ℕ) : rowPosition (g * a ^ n) = rowPosition g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, rowPosition_mul _ _ ha, ih]

private theorem rowWalk_replicate (g a : rowStab) (ha : rowMatrix a *ᵥ unitVec 2 = unitVec 2)
    (n : ℕ) : walkArea rowEdge g (List.replicate n a) = 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, walkArea, ih, add_zero]
    simp [rowEdge, rowPosition_mul _ _ ha, mul_comm]

-- The expansion and its inverse leave the position fixed along each conjugating path.
private def compressed (n : ℕ) (a : rowStab) : List rowStab :=
  List.replicate n expandRow ++ [a] ++ List.replicate n expandRow⁻¹

private theorem compressed_prod (n : ℕ) (a : rowStab) :
    (compressed n a).prod = expandRow ^ n * a * (expandRow ^ n)⁻¹ := by
  simp [compressed, List.prod_append, List.prod_replicate, inv_pow, mul_assoc]

private theorem compressed_area (g : rowStab) (n : ℕ) (a : rowStab) :
    walkArea rowEdge g (compressed n a) = rowEdge g (g * (compressed n a).prod) := by
  simp only [compressed, walkArea_append, rowWalk_replicate _ _ expand_unit,
    rowWalk_replicate _ _ expand_inv_unit, List.prod_append, List.prod_replicate, List.prod_cons,
    List.prod_nil, walkArea, add_zero, zero_add, mul_one, ← mul_assoc]
  unfold rowEdge
  rw [rowPosition_pow _ _ expand_unit, rowPosition_pow _ _ expand_inv_unit]

private def rectangle (n : ℕ) : List rowStab :=
  compressed n leftRow ++ [rightRow] ++ compressed n leftRow⁻¹ ++ [rightRow⁻¹]

private theorem fromRow_compressed (n : ℕ) :
    fromRow (compressed n leftRow).prod = longMove n := by
  rw [compressed_prod, map_mul, map_mul, map_inv, map_pow]
  rfl

private theorem compressed_inv (n : ℕ) :
    (compressed n leftRow⁻¹).prod = (compressed n leftRow).prod⁻¹ := by
  rw [compressed_prod, compressed_prod]
  group

private theorem rectangle_corners (n : ℕ) :
    (compressed n leftRow).prod * rightRow * (compressed n leftRow⁻¹).prod = rightRow := by
  have hc : Commute (compressed n leftRow).prod rightRow := by
    apply (show Function.Injective fromRow from fun _ _ h => Subtype.ext (Subtype.ext h))
    rw [map_mul, map_mul, fromRow_compressed]
    exact (longMove_commutes n).eq
  rw [compressed_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem rectangle_prod (n : ℕ) : (rectangle n).prod = 1 := by
  simp only [rectangle, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [rectangle_corners, mul_inv_cancel]

private theorem right_unit : rowMatrix rightRow *ᵥ unitVec 2 = unitVec 2 + unitVec 1 := by
  rw [rowMatrix_right, unitVec, Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> norm_num [unitVec, Pi.single_apply, Pi.add_apply]

private theorem left_unit : rowMatrix leftRow *ᵥ unitVec 2 = unitVec 2 + unitVec 0 := by
  rw [rowMatrix_left, unitVec, Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> norm_num [unitVec, Pi.single_apply, Pi.add_apply]

private theorem compressed_unit_one (n : ℕ) :
    rowMatrix (compressed n leftRow).prod *ᵥ unitVec 1 = unitVec 1 := by
  change rowMatrix (compressed n leftRow).prod *ᵥ Pi.single 1 1 = _
  rw [Matrix.mulVec_single_one]
  funext i
  change (matrixOf (fromRow (compressed n leftRow).prod) i 1 : ℚ) = _
  rw [fromRow_compressed]
  change (displacement (longMove n (letter 1)) i : ℚ) = _
  rw [longMove_base _ _ (by decide), displacement_letter_one]
  simp [unitVec, Pi.single_apply]

private def growth (n : ℕ) : Fin 3 → ℚ := rowMatrix (expandRow ^ n) *ᵥ unitVec 0

private theorem position_compressed (n : ℕ) :
    rowPosition (compressed n leftRow).prod = unitVec 2 + growth n := by
  rw [compressed_prod, ← inv_pow, rowPosition_pow _ _ expand_inv_unit]
  unfold rowPosition growth
  rw [map_mul, ← Matrix.mulVec_mulVec, left_unit, Matrix.mulVec_add]
  congr 1
  simpa only [rowPosition, map_one, Matrix.one_mulVec, one_mul] using
    rowPosition_pow 1 expandRow expand_unit n

private theorem area_rectangle (n : ℕ) : walkArea rowEdge 1 (rectangle n) = 2 * growth n 0 := by
  let u := (compressed n leftRow).prod
  have h₁ : rowPosition 1 = unitVec 2 := by simp [rowPosition]
  have hu : rowPosition u = unitVec 2 + growth n := position_compressed n
  have hv : rowPosition rightRow = unitVec 2 + unitVec 1 := right_unit
  have huv : rowPosition (u * rightRow) = unitVec 2 + growth n + unitVec 1 := by
    unfold rowPosition
    rw [map_mul, ← Matrix.mulVec_mulVec, right_unit, Matrix.mulVec_add]
    exact congrArg₂ (· + ·) hu (compressed_unit_one n)
  have hc : u * rightRow * (compressed n leftRow⁻¹).prod = rightRow := rectangle_corners n
  simp only [rectangle, walkArea_append, compressed_area, List.prod_append, walkArea,
    List.prod_cons, List.prod_nil, add_zero, mul_one, one_mul]
  change rowEdge 1 u + rowEdge u (u * rightRow) +
    rowEdge (u * rightRow) (u * rightRow * _) +
    rowEdge (u * rightRow * _) (u * rightRow * _ * rightRow⁻¹) = _
  rw [hc, mul_inv_cancel]
  unfold rowEdge
  rw [h₁, hu, hv, huv]
  norm_num [unitVec, Pi.single_apply, Pi.add_apply]
  ring

private theorem growth_step (n : ℕ) :
    growth (n + 1) 0 = 2 * growth n 0 + growth n 1 ∧
      growth (n + 1) 1 = growth n 0 + growth n 1 := by
  have h : growth (n + 1) = rowMatrix expandRow *ᵥ growth n := by
    simp only [growth, pow_succ', map_mul, Matrix.mulVec_mulVec]
  rw [h, rowMatrix_expand]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem growth_exponential (n : ℕ) : (2 : ℚ) ^ n ≤ growth n 0 ∧ 0 ≤ growth n 1 := by
  induction n with
  | zero => simp [growth, unitVec]
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := growth_step n
    have h₂ : 0 ≤ growth n 0 := (by positivity : 0 ≤ (2 : ℚ) ^ n).trans ih.1
    rw [h₀, h₁, pow_succ]
    constructor <;> linarith [ih.1, ih.2]

private theorem rectangle_length (n : ℕ) : (rectangle n).length = 4 * n + 4 := by
  simp only [rectangle, compressed, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem cube_le_pow (n : ℕ) (hn : 16 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
      nlinarith only [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]
    rw [pow_succ' 2 n]
    exact h.trans (Nat.mul_le_mul_left _ ih)

private theorem not_automatic_rank_four : ¬ IsAutomaticGroup Aut := by
  intro ha
  let S : Set Aut :=
    {fromRow expandRow, fromRow expandRow⁻¹, fromRow leftRow, fromRow leftRow⁻¹,
      fromRow rightRow, fromRow rightRow⁻¹}
  have hS : S.Finite := by simp [S]
  obtain ⟨C, hC, hbound⟩ := automatic_area_bound ha areaEdge
    (fun g => by simp [areaEdge, mul_comm]) bounded_triangle hS
  obtain ⟨n, hn⟩ := exists_nat_gt (81 * C + 16)
  have hn16 : (16 : ℕ) ≤ n := by
    exact_mod_cast (show (16 : ℚ) ≤ (n : ℚ) by linarith)
  have hnpos : (0 : ℚ) < n := by linarith
  have hNC : 81 * C < (n : ℚ) := by linarith
  have hpoly : C * (4 * (n : ℚ) + 5) ^ 2 < (n : ℚ) ^ 3 := by
    have hp : 4 * (n : ℚ) + 5 ≤ 9 * n := by linarith
    calc
      _ ≤ C * (9 * (n : ℚ)) ^ 2 := by gcongr
      _ = 81 * C * (n : ℚ) ^ 2 := by ring
      _ < (n : ℚ) ^ 3 := by
        have hc := mul_lt_mul_of_pos_right hNC (pow_pos hnpos 2)
        rw [pow_succ]
        linarith only [hc]
  let w := (rectangle n).map fromRow
  have hw : ∀ a ∈ w, a ∈ S := by
    intro a ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
    simp only [rectangle, compressed, List.mem_append, List.mem_replicate, List.mem_singleton]
      at hb
    rcases hb with (((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) |
      ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩)) | rfl) <;> simp [S]
  have he : w.prod = 1 := by
    change ((rectangle n).map fromRow).prod = 1
    rw [List.prod_hom, rectangle_prod, map_one]
  have h := hbound w hw he
  change |walkArea areaEdge (fromRow 1) ((rectangle n).map fromRow)| ≤ _ at h
  rw [walkArea_fromRow, area_rectangle, List.length_map, rectangle_length] at h
  push_cast at h
  have h₁ : (n : ℚ) ^ 3 ≤ (2 : ℚ) ^ n := by exact_mod_cast cube_le_pow n hn16
  have h₂ := (growth_exponential n).1
  linarith [le_abs_self (2 * growth n 0), (by positivity : 0 ≤ (2 : ℚ) ^ n)]

/--
**Negative answer to Farb's Question 7.3.** It is not the case that for every natural number
$n > 3$ the automorphism group $\mathrm{Aut}(F_n)$ of the free group on $n$ generators is
automatic.

Bridson and Vogtmann, with Handel and Mosher, proved more: $\mathrm{Aut}(F_n)$ has exponential
Dehn function for every $n \ge 3$, while automatic groups have at most quadratic Dehn functions
(Epstein et al.), so $\mathrm{Aut}(F_n)$ is automatic for no $n \ge 3$.

Source: M. R. Bridson, K. Vogtmann, The Dehn functions of Out(F_n) and Aut(F_n), Annales de
l'Institut Fourier 62(5) (2012) 1811-1817, arXiv:1011.1506, https://arxiv.org/abs/1011.1506.
Moved from `OpenConjectures/GroupTheory/AutFnAutomaticQuestion73`.
-/
public theorem conjecture_refuted : ¬ conjecture
    := fun h => not_automatic_rank_four (h 4 (by decide))

end MathlibExt.GroupTheory.AutFnAutomaticQuestion73Wanted
