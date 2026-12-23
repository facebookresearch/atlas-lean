/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicMixedModels
import MathlibExt.Algebra.Homology.DGCyclicBarConstruction
import MathlibExt.Algebra.Homology.HomogeneousTensor
import Mathlib.Algebra.Ring.GeomSum
import MathlibExt.Algebra.Homology.DGHochschildMixedModel.CyclicFaces
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The boundary and Connes operator on DG bar terms

For a DG algebra `A` over a commutative ring `k`, the signed rotation on the `n + 1` tensor
factors satisfies `tₙ^(n+1) = 1`. The cyclic norm annihilates `1 - tₙ` on either side.
The alternating bar boundary `b` and Connes operator `B` satisfy `b² = 0`, `B² = 0` and
`bB + Bb = 0`, with `B₀ ≫ boundary A 0 = 0` at bar degree zero.

## References

* [J.-L. Loday, *Cyclic Homology* (2nd ed., §§1.1, 2.1)][Loday1998Cyclic] (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGHochschildMixedModel

open _root_.CategoryTheory MonoidalCategory Preadditive Limits
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open WantedExt.AlgebraicGeometry.DGCyclicBarModelsWanted
open AlgebraicTopology.AlternatingFaceMapComplex

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

private abbrev bar (n : ℕ) := tensorPower A.X (n + 1)

/-- The alternating sum of the cyclic bar faces, as a cochain map. -/
def boundary (n : ℕ) : tensorPower A.X (n + 2) ⟶ tensorPower A.X (n + 1) :=
  ∑ i : Fin (n + 2), signedMap i.val (barFace A n i)

private lemma faces (M : CyclicBarModel A) (n : ℕ) :
    (M.termIso (n + 1)).hom ≫ boundary A n = objD M.simplicial n ≫ (M.termIso n).hom := by
  simp only [boundary, signedMap, objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp, M.face_eq]

/-- Consecutive alternating bar boundaries compose to zero. -/
theorem boundary_sq (n : ℕ) : boundary A (n + 1) ≫ boundary A n = 0 := by
  let M := dg_cyclic_bar_model k A
  apply (cancel_epi (M.termIso (n + 2)).hom).1
  rw [← Category.assoc, faces, Category.assoc, faces, ← Category.assoc, d_squared,
    zero_comp, comp_zero]

open MathlibExt.DGSource HomologicalComplex
open MathlibExt.CategoryTheory.MonoidalTensorWordModels
open MathlibExt.Algebra.Homology.HomogeneousTensor

private def types {X : Cochains k} (xs : List (Elem X)) := xs.map fun _ => X

private def pureWord {X : Cochains k} : (xs : List (Elem X)) → Elem (word (types xs))
  | [] => unitElem
  | x :: xs => pair x (pureWord xs)

private def wt {X : Cochains k} (xs : List (Elem X)) := (pureWord xs).1

private lemma wt_cons {X : Cochains k} (x : Elem X) (xs : List (Elem X)) :
    wt (x :: xs) = x.1 + wt xs := rfl

private lemma wt_append {X : Cochains k} (xs ys : List (Elem X)) :
    wt (xs ++ ys) = wt xs + wt ys := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons x xs ih => change x.1 + wt (xs ++ ys) = (x.1 + wt xs) + wt ys; rw [ih, add_assoc]

private lemma types_eq {X : Cochains k} (xs : List (Elem X)) {n : ℕ} (h : xs.length = n) :
    types xs = List.replicate n X := by subst n; simp [types]

private lemma gen_eq_aux {X : Cochains k} (xs : List (Elem X)) {n : ℕ} (h : xs.length = n) :
    word (types xs) = tensorPower X n := by rw [tensorPower_eq_word, types_eq xs h]

private def gen {X : Cochains k} (xs : List (Elem X)) {n : ℕ} (h : xs.length = n) :
    Elem (tensorPower X n) := act (eqToHom (gen_eq_aux xs h)) (pureWord xs)

private lemma gen_cons {X : Cochains k} (x : Elem X) (xs : List (Elem X))
    {n : ℕ} (h : xs.length = n) :
    gen (x :: xs) (congrArg Nat.succ h) = pair x (gen xs h) :=
  act_eqToHom_pair (gen_eq_aux xs h) x (pureWord xs)

private lemma split_word {X : Cochains k} (xs ys : List (Elem X)) :
    act (eqToHom (congrArg word (List.map_append ..)) ≫ (appendIso (types xs) (types ys)).hom)
      (pureWord (xs ++ ys)) = pair (pureWord xs) (pureWord ys) := by
  induction xs with
  | nil => exact act_leftUnitor_inv (pureWord ys)
  | cons x xs ih =>
    let e : word (types (xs ++ ys)) = word (types xs ++ types ys) :=
      congrArg word (List.map_append ..)
    change act (eqToHom (congrArg (X ⊗ ·) e) ≫
      ((𝟙 X ⊗ₘ (appendIso (types xs) (types ys)).hom) ≫ (α_ _ _ _).inv))
      (pair x (pureWord (xs ++ ys))) = pair (pair x (pureWord xs)) (pureWord ys)
    change act (appendIso (types xs) (types ys)).hom (act (eqToHom e) (pureWord (xs ++ ys))) =
      pair (pureWord xs) (pureWord ys) at ih
    rw [act_comp, act_eqToHom_pair e, act_comp, act_pair, act_id, ih, act_associator_inv]

private lemma rotate_cast {X : Cochains k} {l m : List (Cochains k)} (h : l = m) :
    eqToHom (congrArg (fun z => word (z ++ [X])) h) ≫ (rotateLast m X).hom =
      (rotateLast l X).hom ≫ eqToHom (congrArg (fun z => word (X :: z)) h) := by
  subst m; simp

private lemma rotate_pure {X : Cochains k} (xs : List (Elem X)) (x : Elem X) :
    act (rotateLast (types xs) X).hom
      (act (eqToHom (congrArg word (List.map_append ..))) (pureWord (xs ++ [x]))) =
      sign (wt xs * x.1) (pureWord (x :: xs)) := by
  have hs := split_word xs [x]
  have hr : act (ρ_ X).hom (pureWord [x]) = x := by
    change act (ρ_ X).hom (pair x unitElem) = x
    rw [← act_rightUnitor_inv, ← act_comp, Iso.inv_hom_id, act_id]
  simp only [rotateLast, Iso.trans_hom, act_comp]
  change act (appendIso (types xs) (types [x])).hom
    (act (eqToHom _) (pureWord (xs ++ [x]))) = _ at hs
  erw [hs]
  change act (β_ (word (types xs)) X).hom
    (act (𝟙 (word (types xs)) ⊗ₘ (ρ_ X).hom) (pair (pureWord xs) (pureWord [x]))) = _
  erw [act_pair, act_id, hr, act_braiding]
  rfl

private lemma rotate_gen {X : Cochains k} (xs : List (Elem X)) (x : Elem X) {n : ℕ}
    (h : xs.length = n) :
    act (cyclicRotation X n).hom (gen (xs ++ [x]) (by simp [h])) =
      sign (wt xs * x.1) (gen (x :: xs) (congrArg Nat.succ h)) := by
  let e := types_eq xs h
  let f : word (types (xs ++ [x])) = word (types xs ++ [X]) :=
    congrArg word (List.map_append ..)
  let g := gen_eq_aux (x :: xs) (congrArg Nat.succ h)
  have he : eqToHom (gen_eq_aux (xs ++ [x]) (show (xs ++ [x]).length = n + 1 by simp [h])) ≫
      (cyclicRotation X n).hom = eqToHom f ≫ (rotateLast (types xs) X).hom ≫ eqToHom g := by
    simp only [cyclicRotation, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc]
    rw [show eqToHom _ ≫ (rotateLast (List.replicate n X) X).hom ≫ _ =
        eqToHom f ≫ eqToHom (congrArg (fun z => word (z ++ [X])) e) ≫
          (rotateLast (List.replicate n X) X).hom ≫ _ by rw [eqToHom_trans_assoc]]
    rw [reassoc_of% (rotate_cast (X := X) e), eqToHom_trans]
  simp only [gen, ← act_comp] at ⊢
  rw [he, act_comp, act_comp, rotate_pure]
  exact act_sign (eqToHom g) _ _

private lemma word_ext (X : Cochains k) (n : ℕ) (T : ℤ → ModuleCat.{u} k)
    (F G : ∀ i, (tensorPower X (n + 1)).X i ⟶ T i)
    (h : ∀ (xs : List (Elem X)) (hx : xs.length = n + 1), agrees F G (gen xs hx)) :
    ∀ i, F i = G i := by
  induction n generalizing T with
  | zero =>
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let y : Elem (X ⊗ 𝟙_ _) := ⟨i, x⟩
    let z := act (ρ_ X).hom y
    have hz : pair z unitElem = y := by
      rw [← act_rightUnitor_inv, show z = _ from rfl, ← act_comp, Iso.hom_inv_id, act_id]
    have hh : agrees F G (pair z unitElem) := h [z] rfl
    exact (congrArg (agrees (X := X ⊗ 𝟙_ _) F G) hz).mp hh
  | succ n ih =>
    intro i
    refine mapBifunctor.hom_ext fun r s (hrs : r + s = i) =>
      ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    subst i
    let Y := tensorPower X (n + 1)
    let l (j : ℤ) : Y.X j ⟶ (X ⊗ Y).X (r + j) :=
      ModuleCat.ofHom (TensorProduct.mk k (X.X r) (Y.X j) x) ≫ ιTensorObj X Y r j _ rfl
    have hh := ih (fun j => T (r + j)) (fun j => l j ≫ F (r + j))
      (fun j => l j ≫ G (r + j)) (fun xs hx => by
        let z : Elem X := ⟨r, x⟩
        have he := h (z :: xs) (congrArg Nat.succ hx)
        rw [gen_cons z xs hx] at he
        exact he) s
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) y

private lemma bar_ext {X Y : Cochains k} {n : ℕ} {f g : tensorPower X (n + 1) ⟶ Y}
    (h : ∀ (xs : List (Elem X)) (hx : xs.length = n + 1), act f (gen xs hx) = act g (gen xs hx)) :
    f = g := by
  apply HomologicalComplex.Hom.ext
  exact funext (word_ext X n Y.X f.f g.f fun xs hx => (Sigma.mk.inj (h xs hx)).2.eq)

private lemma gen_congr {X : Cochains k} {xs ys : List (Elem X)} {n : ℕ} (e : xs = ys)
    (h : xs.length = n) : gen xs h = gen ys (e ▸ h) := by subst ys; rfl

private lemma signed_gen (n : ℕ) (p : List (Elem A.X)) (x : Elem A.X) (hp : p.length = n) :
    act (signedRotation A n) (gen (p ++ [x]) (by simp [hp])) =
      sign ((n : ℤ) + wt p * x.1) (gen (x :: p) (congrArg Nat.succ hp)) := by
  have e (y : Elem (bar A n)) : act (signedRotation A n) y =
      sign n (act (cyclicRotation A.X n).hom y) := by
    apply congrArg (Sigma.mk (β := fun i => ↥((bar A n).X i)) y.1)
    change ((-1 : ℤ) ^ n) • ((cyclicRotation A.X n).hom.f y.1).hom y.2 =
      ((n : ℤ).negOnePow : ℤ) • ((cyclicRotation A.X n).hom.f y.1).hom y.2
    rw [Int.coe_negOnePow_natCast]
  rw [e, rotate_gen p x hp, sign_add]

private lemma rotate_block (n : ℕ) (p q : List (Elem A.X)) (h : p.length + q.length = n + 1) :
    act (cyclicIterate A n q.length) (gen (p ++ q) (by simpa using h)) =
      sign (n * (q.length : ℤ) + wt p * wt q) (gen (q ++ p) (by simpa [Nat.add_comm] using h)) := by
  induction q generalizing p with
  | nil =>
    change gen (p ++ []) (n := n + 1) (by simpa using h) =
      sign (n * (0 : ℤ) + wt p * 0) (gen p (by simpa using h))
    simpa only [mul_zero, add_zero, sign_zero] using gen_congr (X := A.X) (List.append_nil p)
      (show (p ++ []).length = n + 1 by simpa using h)
  | cons x q ih =>
    have hh : (p ++ [x]).length + q.length = n + 1 := by simp_all; omega
    have hm : (q ++ p).length = n := by simp_all; omega
    change act (cyclicIterate A n (q.length + 1)) (gen (p ++ x :: q) _) =
      sign (n * ((q.length : ℤ) + 1) + wt p * wt (x :: q)) (gen (x :: (q ++ p)) _)
    rw [cyclicIterate, act_comp,
      gen_congr (show p ++ x :: q = (p ++ [x]) ++ q from (List.append_assoc p [x] q).symm),
      ih (p ++ [x]) hh, act_sign,
      gen_congr (List.append_assoc q p [x]).symm, signed_gen A n (q ++ p) x hm, sign_add]
    simp only [wt_append, wt_cons, show wt [x] = x.1 from add_zero _]
    exact sign_eq_of_eq_add_two_mul _ _ (wt q * x.1) (by ring) _

/-- A full turn of the signed rotation is the identity, including its Koszul sign. -/
theorem signedRotation_fullTurn (n : ℕ) : cyclicIterate A n (n + 1) = 𝟙 _ := by
  apply bar_ext
  intro xs hx
  have e := rotate_block A n [] xs (by simpa using hx)
  rw [gen_congr (List.append_nil xs), show wt ([] : List (Elem A.X)) = 0 from rfl,
    zero_mul, add_zero] at e
  change act (cyclicIterate A n xs.length) (gen xs hx) = sign (n * (xs.length : ℤ)) (gen xs hx) at e
  rw [hx] at e
  have he : Even ((n : ℤ) * (n + 1 : ℕ)) := by exact_mod_cast Nat.even_mul_succ_self n
  rw [act_id]
  simp only [sign, Int.negOnePow_even _ he, one_smul] at e
  exact e

private lemma iterate_eq (n i : ℕ) :
    cyclicIterate A n i = rotationPower (signedRotation A n) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [cyclicIterate, ih, rotationPower, pow_succ', End.mul_asHom]

private lemma norm_eq (n : ℕ) : cyclicNorm A n =
    ∑ i : Fin (n + 1), rotationPower (signedRotation A n) i.val := by
  rw [Fin.sum_univ_eq_sum_range, cyclicNorm]; simp only [iterate_eq]

private lemma rotation_order (n : ℕ) : rotationPower (signedRotation A n) (n + 1) = 𝟙 _ :=
  ((iterate_eq A n _).symm.trans (signedRotation_fullTurn A n))

private lemma norm_products {C : Type*} [Category* C] [Preadditive C] {X : C} (t N : X ⟶ X) (m : ℕ)
    (ht : rotationPower t m = 𝟙 X) (hN : N = ∑ i : Fin m, rotationPower t i.val) :
    (𝟙 X - t) ≫ N = 0 ∧ N ≫ (𝟙 X - t) = 0 := by
  let u := End.of t
  have he : u ^ m = 1 := End.ext ht
  have hs : (∑ i ∈ Finset.range m, u ^ i).asHom = N := by
    rw [End.sum_asHom, hN, Fin.sum_univ_eq_sum_range]; rfl
  have left := congrArg End.asHom (geom_sum_mul_neg u m)
  have right := congrArg End.asHom (mul_neg_geom_sum u m)
  simp only [he, sub_self, End.zero_asHom, End.mul_asHom, End.sub_asHom, End.one_asHom, hs]
    at left right
  exact ⟨left, right⟩

/-- The cyclic norm kills the difference of the identity and the signed rotation. -/
theorem one_sub_rotation_comp_norm (n : ℕ) :
    (𝟙 _ - signedRotation A n) ≫ cyclicNorm A n = 0 :=
  (norm_products _ _ _ (rotation_order A n) (norm_eq A n)).1

/-- The norm also kills the rotation difference on the other side. -/
theorem norm_comp_one_sub_rotation (n : ℕ) :
    cyclicNorm A n ≫ (𝟙 _ - signedRotation A n) = 0 :=
  (norm_products _ _ _ (rotation_order A n) (norm_eq A n)).2

private lemma norm_absorb (n : ℕ) : signedRotation A n ≫ cyclicNorm A n = cyclicNorm A n := by
  symm
  simpa only [sub_comp, Category.id_comp, sub_eq_zero] using one_sub_rotation_comp_norm A n

private lemma norm_absorb_right (n : ℕ) : cyclicNorm A n ≫ signedRotation A n = cyclicNorm A n := by
  symm
  simpa only [comp_sub, Category.comp_id, sub_eq_zero] using norm_comp_one_sub_rotation A n

/-- Consecutive Connes operators on the bar terms compose to zero. -/
theorem connesBar_comp_succ (n : ℕ) : connesBar A n ≫ connesBar A (n + 1) = 0 :=
  connesComposite_sq _ _ _ _ _ _ (norm_absorb A (n + 1))

open scoped MonObj

private def mulElem (x y : Elem A.X) := act μ[A.X] (pair x y)

private lemma head_pair {X T : Cochains k} (f : X ⊗ X ⟶ X) (x y : Elem X) (z : Elem T) :
    act ((α_ X X T).inv ≫ (f ⊗ₘ 𝟙 T)) (pair x (pair y z)) = pair (act f (pair x y)) z := by
  rw [act_comp, act_associator_inv, act_pair, act_id]

private lemma inner_head (n : ℕ) (x y : Elem A.X) (q : List (Elem A.X)) (eq : q.length = n) :
    act (internalFace A n 0) (gen (x :: y :: q) (congrArg Nat.succ (congrArg Nat.succ eq))) =
      gen (mulElem A x y :: q) (congrArg Nat.succ eq) := by
  rw [gen_cons x (y :: q) (congrArg Nat.succ eq), gen_cons y q eq, gen_cons (mulElem A x y) q eq,
    internalFace_zero]
  exact head_pair μ[A.X] x y (gen q eq)

private lemma inner_gen (n : ℕ) (i : Fin (n + 1)) (p : List (Elem A.X)) (x y : Elem A.X)
    (q : List (Elem A.X)) (hp : p.length = i.val) (hq : p.length + q.length = n) :
    act (internalFace A n i) (gen (p ++ x :: y :: q) (by simp; omega)) =
      gen (p ++ mulElem A x y :: q) (by simp; omega) := by
  induction p generalizing n with
  | nil =>
    obtain rfl : i = 0 := Fin.ext hp.symm
    exact inner_head A n x y q (by simpa using hq)
  | cons z p ih =>
    cases n with
    | zero => simp at hq
    | succ n =>
      have hq' : p.length + q.length = n := by simpa [Nat.succ_add] using hq
      let j : Fin (n + 1) := ⟨p.length, Nat.lt_succ_of_le (hq' ▸ Nat.le_add_right ..)⟩
      obtain rfl : i = j.succ := Fin.ext hp.symm
      have hl : (p ++ x :: y :: q).length = n + 2 := by simp; omega
      have hl' : (p ++ mulElem A x y :: q).length = n + 1 := by simp; omega
      change act (𝟙 A.X ⊗ₘ internalFace A n j) (gen (z :: (p ++ x :: y :: q))
        (congrArg Nat.succ hl)) = gen (z :: (p ++ mulElem A x y :: q)) (congrArg Nat.succ hl')
      rw [gen_cons z _ hl, act_pair, act_id, ih n j rfl hq', gen_cons z _ hl']

private lemma face_inner (n : ℕ) (i : Fin (n + 1)) : barFace A n i.castSucc =
    internalFace A n i := by simp only [barFace, Fin.lastCases_castSucc]

private lemma face_last (n : ℕ) : barFace A n (Fin.last (n + 1)) =
    (cyclicRotation A.X (n + 1)).hom ≫ internalFace A n 0 := by
  simp only [barFace, Fin.lastCases_last]

private lemma split_pair {α : Type*} (xs : List α) (i : ℕ) (h : i + 2 ≤ xs.length) :
    ∃ (p : List α) (x y : α) (q : List α), p.length = i ∧ xs = p ++ x :: y :: q := by
  let p := xs.take i
  have hp : p.length = i := by simp [p, Nat.min_eq_left (show i ≤ xs.length by omega)]
  have he : p ++ xs.drop i = xs := List.take_append_drop ..
  generalize hz : xs.drop i = z at he
  have hl := congrArg List.length he
  simp only [List.length_append, hp] at hl
  cases z with
  | nil => simp at hl; omega
  | cons x z =>
    cases z with
    | nil => simp at hl; omega
    | cons y q => exact ⟨p, x, y, q, hp, he.symm⟩

private lemma slide_inner (n : ℕ) (i : Fin (n + 1)) :
    (cyclicRotation A.X (n + 2)).hom ≫ internalFace A (n + 1) i.succ =
      internalFace A (n + 1) i.castSucc ≫ (cyclicRotation A.X (n + 1)).hom := by
  apply bar_ext
  intro xs hx
  obtain rfl | ⟨w, z, rfl⟩ := xs.eq_nil_or_concat'
  · simp at hx
  simp only [List.length_append, List.length_singleton] at hx
  obtain ⟨p, x, y, q, hp, rfl⟩ := split_pair w i.val (by omega)
  have hl : p.length + q.length = n := by simp_all; omega
  rw [act_comp, act_comp, rotate_gen _ z (by simp; omega), act_sign]
  have lhs := inner_gen A (n + 1) i.succ (z :: p) x y q (congrArg Nat.succ hp) (by simp; omega)
  have rhs := inner_gen A (n + 1) i.castSucc p x y (q ++ [z]) hp (by simp; omega)
  simp only [List.cons_append] at lhs
  rw [lhs, gen_congr (show (p ++ x :: y :: q) ++ [z] = p ++ x :: y :: (q ++ [z]) by simp), rhs,
    gen_congr (show p ++ mulElem A x y :: (q ++ [z]) = (p ++ mulElem A x y :: q) ++ [z] by simp),
    rotate_gen _ z (by simp; omega)]
  simp only [wt_append, wt_cons, show (mulElem A x y).1 = x.1 + y.1 from rfl, add_assoc]

private def sf (n : ℕ) (i : Fin (n + 1)) : tensorPower A.X (n + 2) ⟶ tensorPower A.X (n + 1) :=
  signedMap i.val (internalFace A n i)

private def truncBoundary (n : ℕ) : bar A (n + 1) ⟶ bar A n := ∑ i, sf A n i

private lemma boundary_split (n : ℕ) :
    boundary A n = (∑ i, sf A n i) + signedRotation A (n + 1) ≫ sf A n 0 :=
  split_signed_sum n (barFace A n) (internalFace A n) (cyclicRotation A.X (n + 1)).hom
    (face_inner A n) (face_last A n)

private lemma sf_slide (n : ℕ) (i : Fin n) :
    signedRotation A (n + 1) ≫ sf A n i.succ = sf A n i.castSucc ≫ signedRotation A n := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact signed_slide (n + 1) i.val _ _ _ _ (slide_inner A n i)

private def prepend {C : Type*} [Category* C] [MonoidalCategory C] (V : C) [MonObj V]
    (T : C) : T ⟶ V ⊗ T := (λ_ T).inv ≫ η[V] ▷ T

private lemma prepend_head {C : Type*} [Category* C] [MonoidalCategory C] (V : C) [MonObj V]
    (T : C) : prepend V (V ⊗ T) ≫ (α_ V V T).inv ≫ μ[V] ▷ T = 𝟙 _ := by
  simp only [prepend, Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    MonObj.one_mul]
  monoidal

private lemma prepend_whisker {C : Type*} [Category* C] [MonoidalCategory C] (V : C) [MonObj V]
    {T U : C} (f : T ⟶ U) : prepend V T ≫ V ◁ f = f ≫ prepend V U := by
  simp only [prepend, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange]

private lemma extra_eq (n : ℕ) : extraDegeneracy A n = prepend A.X (bar A n) := by
  simp only [extraDegeneracy, prepend, tensorHom_id, bar]
  rfl

private lemma extra_head (n : ℕ) : extraDegeneracy A n ≫ sf A n 0 = 𝟙 _ := by
  rw [extra_eq, sf, signedMap, Fin.val_zero, pow_zero, one_smul, internalFace_zero]
  exact prepend_head A.X (tensorPower A.X n)

private lemma extra_tail (n : ℕ) (i : Fin (n + 1)) :
    extraDegeneracy A (n + 1) ≫ sf A (n + 1) i.succ = -(sf A n i ≫ extraDegeneracy A n) := by
  apply signed_extra i.val
  have h : internalFace A (n + 1) i.succ = A.X ◁ internalFace A n i :=
    id_tensorHom A.X (internalFace A n i)
  rw [extra_eq, extra_eq, h]
  exact prepend_whisker A.X (internalFace A n i)

private lemma contract (n : ℕ) : extraDegeneracy A (n + 1) ≫ truncBoundary A (n + 1) +
    truncBoundary A n ≫ extraDegeneracy A n = 𝟙 _ := by
  rw [truncBoundary, Fin.sum_univ_succ, comp_add, extra_head, comp_sum, truncBoundary, sum_comp]
  simp only [extra_tail, Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]

/-- The Hochschild boundary anticommutes with the Connes operator at positive bar degrees. -/
theorem bar_anticomm (n : ℕ) : connesBar A (n + 1) ≫ boundary A (n + 1) +
    boundary A n ≫ connesBar A n = 0 :=
  family_anticomm (tensorPower A.X) (signedRotation A) (cyclicNorm A) (extraDegeneracy A)
    (sf A) (boundary A) (sf_slide A) (boundary_split A) (rotation_order A) (norm_eq A)
    (norm_absorb A) (norm_absorb_right A) (contract A) (connesBar A) (fun _ => rfl) n

private lemma connes_norm_zero : connesBar A 0 ≫ cyclicNorm A 1 = 0 := by
  simp only [connesBar, connesComposite, Category.assoc, sub_comp, Category.id_comp, norm_absorb,
    sub_self, comp_zero]

private lemma boundary_zero : boundary A 0 = cyclicNorm A 1 ≫ internalFace A 0 0 := by
  have h : barFace A 0 0 = internalFace A 0 0 := face_inner A 0 0
  have h' : barFace A 0 1 = (cyclicRotation A.X 1).hom ≫ internalFace A 0 0 := face_last A 0
  simp [boundary, Fin.sum_univ_two, h, h', cyclicNorm, Finset.sum_range_succ, cyclicIterate,
    signedRotation, add_comp, neg_comp]

/-- In degree zero the mixed boundary relation has only its outgoing Connes term. -/
theorem connesBar_zero_comp_boundary : connesBar A 0 ≫ boundary A 0 = 0 := by
  rw [boundary_zero, ← Category.assoc, connes_norm_zero, zero_comp]

end MathlibExt.Algebra.Homology.DGHochschildMixedModel
