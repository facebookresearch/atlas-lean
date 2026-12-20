/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
import MathlibExt.AlgebraicTopology.SimplicialObject.ToSimplicial
import MathlibExt.CategoryTheory.DGBarDiagonalModels
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# The all-object cyclic bar of a DG category

We check the identities on composable strings of homogeneous arrows. Cutting a string
into two blocks and interchanging them contributes the Koszul sign for the two total
degrees. In particular the two signs in each interior face cancel.

Source: the construction is derived here from the prescribed maps in
`MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels`.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.MonoidalTensorWordModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels

namespace MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels

universe u
variable {k : Type u} [CommRing k] {X Y Z W : Cochains k}

-- Packing the degree with the element keeps all transports local to the tensor laws.
private abbrev Elem (X : Cochains k) := Σ i : ℤ, X.X i

private def act (f : X ⟶ Y) (x : Elem X) : Elem Y := ⟨x.1, (f.f x.1).hom x.2⟩

private def sign (i : ℤ) (x : Elem X) : Elem X := ⟨x.1, i.negOnePow • x.2⟩

private def pair (x : Elem X) (y : Elem Y) : Elem (X ⊗ Y) :=
  ⟨x.1 + y.1, MathlibExt.CategoryTheory.DGBarDiagonalModels.tensorElement X Y rfl x.2 y.2⟩

private def unity (k : Type u) [CommRing k] : Elem (𝟙_ (Cochains k)) :=
  ⟨0, (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv 1⟩

private lemma act_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Elem X) :
    act (f ≫ g) x = act g (act f x) := rfl

private lemma act_id (x : Elem X) : act (𝟙 X) x = x := rfl

private lemma act_sign (f : X ⟶ Y) (i : ℤ) (x : Elem X) :
    act f (sign i x) = sign i (act f x) := by
  exact congrArg (Sigma.mk (β := fun i => ↥(Y.X i)) x.1)
    (map_zsmul_unit (f.f x.1).hom i.negOnePow x.2)

private lemma sign_zero (x : Elem X) : sign 0 x = x := by simp [sign]

private lemma sign_add (i j : ℤ) (x : Elem X) : sign i (sign j x) = sign (i + j) x := by
  simp only [sign, smul_smul, Int.negOnePow_add]

private lemma sign_even (i j m : ℤ) (h : i = j + 2 * m) (x : Elem X) :
    sign i x = sign j x := by
  have e : i.negOnePow = j.negOnePow := (Int.negOnePow_eq_iff i j).mpr ⟨m, by rw [h]; ring⟩
  simp only [sign, e]

private lemma act_pair (f : X ⟶ Z) (g : Y ⟶ W) (x : Elem X) (y : Elem Y) :
    act (f ⊗ₘ g) (pair x y) = pair (act f x) (act g y) := by
  exact congrArg (Sigma.mk (β := fun i => ↥((Z ⊗ W).X i)) (x.1 + y.1))
    (ι_tensorHom_apply f g _ _ _ rfl x.2 y.2)

private lemma pair_eq (x : Elem X) (y : Elem Y) {d : ℤ} (h : x.1 + y.1 = d) :
    pair x y = ⟨d, (ιTensorObj X Y _ _ d h).hom (x.2 ⊗ₜ[k] y.2)⟩ := by subst d; rfl

private lemma act_assoc (x : Elem X) (y : Elem Y) (z : Elem Z) :
    act (α_ X Y Z).inv (pair x (pair y z)) = pair (pair x y) z := by
  rw [pair_eq (pair x y) z (show (pair x y).1 + z.1 = x.1 + (y.1 + z.1) from add_assoc ..)]
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_ι_associator_inv X Y Z x.1 y.1 z.1 _ _ _ rfl rfl (add_assoc ..) rfl))
      (x.2 ⊗ₜ[k] (y.2 ⊗ₜ[k] z.2))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at e
  exact congrArg (Sigma.mk (β := fun i => ↥(((X ⊗ Y) ⊗ Z).X i)) _) e

private lemma act_left (x : Elem X) : act (λ_ X).inv x = pair (unity k) x := by
  rw [pair_eq (unity k) x (zero_add x.1)]
  simp only [act, unity, leftUnitor_inv_f, leftUnitor'_inv, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  rfl

private lemma act_right (x : Elem X) : act (ρ_ X).inv x = pair x (unity k) := by
  rw [pair_eq x (unity k) (add_zero x.1)]
  simp only [act, unity, rightUnitor_inv_f, rightUnitor'_inv, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  rfl

private lemma act_braid (x : Elem X) (y : Elem Y) :
    act (β_ X Y).hom (pair x y) = sign (x.1 * y.1) (pair y x) := by
  rw [pair_eq y x (add_comm y.1 x.1)]
  have e := ι_koszulBraidingHom (ModuleCat.{u} k) X Y x.1 y.1 _ rfl
  rw [koszulBraidingSummand_def] at e
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (x.2 ⊗ₜ[k] y.2)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.hom_smul, LinearMap.smul_apply] at h
  rw [braiding_eq_koszulBraiding, koszulBraiding_hom]
  exact congrArg (Sigma.mk (β := fun i => ↥((Y ⊗ X).X i)) _) h

-- Reverse the quiver so that `Path.cons` adds the first tensor factor.
variable {C : DGCat k} {a b c d : C}

private abbrev Edge (a b : C) := Elem (dgHomComplex k a b)

local instance instReverseArrows (C : DGCat k) : Quiver C where
  Hom b a := Edge a b

private abbrev Chain (a b : C) := Quiver.Path b a

private def cat (p : Chain a b) (q : Chain b c) : Chain a c := q.comp p
private def push (f : Edge a b) (p : Chain b c) : Chain a c := p.cons f
private def single (f : Edge a b) : Chain a b := push f .nil
private def unit (a : C) : Edge a a := ⟨0, dgId k a⟩
private def mul (f : Edge a b) (g : Edge b c) : Edge a c :=
  ⟨f.1 + g.1, dgComp k f.2 g.2 rfl⟩

local infixr:66 " ⋈ₚ " => cat
local infixr:67 " ::ₚ " => push
local infixr:70 " •ₚ " => mul

private lemma mul_eq (f : Edge a b) (g : Edge b c) {i : ℤ} (h : f.1 + g.1 = i) :
    f •ₚ g = ⟨i, dgComp k f.2 g.2 h⟩ := by subst i; rfl

private lemma mul_assoc (f : Edge a b) (g : Edge b c) (l : Edge c d) :
    (f •ₚ g) •ₚ l = f •ₚ g •ₚ l := by
  rw [mul_eq (f •ₚ g) l (add_assoc f.1 g.1 l.1)]
  exact congrArg (Sigma.mk (β := fun i => DGHom k i a d) _)
    (dgComp_assoc k f.2 g.2 l.2 rfl rfl (add_assoc ..))

private lemma mul_unit (f : Edge a b) : f •ₚ unit b = f := by
  rw [mul_eq f (unit b) (add_zero f.1)]
  exact congrArg (Sigma.mk (β := fun i => DGHom k i a b) _) (dgComp_dgId k f.2)

private lemma unit_mul (f : Edge a b) : unit a •ₚ f = f := by
  rw [mul_eq (unit a) f (zero_add f.1)]
  exact congrArg (Sigma.mk (β := fun i => DGHom k i a b) _) (dgId_dgComp k f.2)

private lemma cat_assoc (p : Chain a b) (q : Chain b c) (r : Chain c d) :
    (p ⋈ₚ q) ⋈ₚ r = p ⋈ₚ q ⋈ₚ r := (Quiver.Path.comp_assoc r q p).symm

private lemma cat_nil (p : Chain a b) : p ⋈ₚ .nil = p := Quiver.Path.nil_comp p

private lemma push_cat (f : Edge a b) (p : Chain b c) (q : Chain c d) :
    (f ::ₚ p) ⋈ₚ q = f ::ₚ (p ⋈ₚ q) := rfl

private lemma len_cat (p : Chain a b) (q : Chain b c) :
    (p ⋈ₚ q).length = p.length + q.length := (Quiver.Path.length_comp q p).trans (add_comm ..)

private lemma len_push (f : Edge a b) (p : Chain b c) : (f ::ₚ p).length = p.length + 1 := rfl

private def factors : {a : C} → Chain a b → List (Cochains k)
  | _, .nil => []
  | a, @Quiver.Path.cons _ _ _ x _ p _ => dgHomComplex k a x :: factors p

private def pureWord : {a : C} → (p : Chain a b) → Elem (word (factors p))
  | _, .nil => unity k
  | _, .cons p f => pair f (pureWord p)

private def wt (p : Chain a b) : ℤ := (pureWord p).1

private lemma wt_push (f : Edge a b) (p : Chain b c) : wt (f ::ₚ p) = f.1 + wt p := rfl

private lemma wt_cat (p : Chain a b) (q : Chain b c) : wt (p ⋈ₚ q) = wt p + wt q := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons p f ih =>
    change _ + wt (p ⋈ₚ q) = (_ + wt p) + _
    rw [ih, add_assoc]

private lemma factors_cat (p : Chain a b) (q : Chain b c) :
    factors (p ⋈ₚ q) = factors p ++ factors q := by
  induction p with
  | nil => rfl
  | cons p f ih => exact congrArg (_ :: ·) ih

private lemma split_word (p : Chain a b) (q : Chain b c) :
    act (eqToHom (congrArg word (factors_cat p q)) ≫ (appendIso (factors p) (factors q)).hom)
      (pureWord (p ⋈ₚ q)) = pair (pureWord p) (pureWord q) := by
  induction p with
  | nil => exact act_left (pureWord q)
  | @cons x a p f ih =>
    let X := dgHomComplex k a x
    have h : eqToHom (congrArg word (factors_cat (f ::ₚ p) q)) =
        𝟙 X ⊗ₘ eqToHom (congrArg word (factors_cat p q)) := by
      rw [id_tensorHom, whiskerLeft_eqToHom]
    rw [h]
    change act ((𝟙 X ⊗ₘ _) ≫ ((𝟙 X ⊗ₘ (appendIso (factors p) (factors q)).hom) ≫
      (α_ X _ _).inv)) (pair f (pureWord (p ⋈ₚ q))) = pair (pair f (pureWord p)) _
    rw [act_comp] at ih
    rw [act_comp, act_pair, act_id, act_comp, act_pair, act_id, ih, act_assoc]

private lemma factors_eq (p : Chain a b) (xs : List C) (h : p.toList = xs ++ [b]) :
    factors p = pathFactors C a xs b := by
  induction xs generalizing a with
  | nil =>
    cases p with
    | nil => cases h
    | cons q f => cases q <;> simp_all [Quiver.Path.toList, factors, pathFactors]
  | cons y ys ih =>
    cases p with
    | nil => cases h
    | cons q f =>
      obtain ⟨rfl, hq⟩ := List.cons.inj h
      exact congrArg (_ :: ·) (ih q hq)

private lemma vertices_of_length (p : Chain a b) {n : ℕ} (h : p.length = n + 1) :
    ∃ t : Fin n → C, p.toList = List.ofFn t ++ [b] := by
  induction n generalizing a with
  | zero =>
    cases p with
    | nil => cases h
    | cons q f =>
      refine ⟨Fin.elim0, ?_⟩
      cases q <;> simp_all [Quiver.Path.toList]
  | succ n ih =>
    cases p with
    | nil => cases h
    | @cons y _ q f =>
      obtain ⟨t, ht⟩ := ih q (Nat.succ.inj h)
      exact ⟨Fin.cons y t, by rw [List.ofFn_cons]; exact congrArg (y :: ·) ht⟩

private def incl (n : ℕ) (p : Chain a a) : word (factors p) ⟶ barTerm C n := by
  classical
  exact if h : ∃ t : Fin n → C, p.toList = List.ofFn t ++ [a] then
    eqToHom (congrArg word (factors_eq p _ h.choose_spec)) ≫
      Limits.Sigma.ι (fun s : CyclicObjects C n => cycleTensor C s) ⟨a, h.choose⟩
  else 0

private lemma incl_eq {n : ℕ} (p : Chain a a) (t : Fin n → C)
    (h : p.toList = List.ofFn t ++ [a]) :
    incl n p = eqToHom (congrArg word (factors_eq p _ h)) ≫
      Limits.Sigma.ι (fun s : CyclicObjects C n => cycleTensor C s) ⟨a, t⟩ := by
  have w : ∃ t : Fin n → C, p.toList = List.ofFn t ++ [a] := ⟨t, h⟩
  have e := List.ofFn_injective (List.append_cancel_right (w.choose_spec.symm.trans h))
  unfold incl
  rw [dite_eq_left w]
  subst t
  rfl

private def gen (n : ℕ) (p : Chain a a) : Elem (barTerm C n) := act (incl n p) (pureWord p)

private lemma act_cast_pair (e : Y = Z) (x : Elem X) (y : Elem Y) :
    act (eqToHom (congrArg (X ⊗ ·) e)) (pair x y) = pair x (act (eqToHom e) y) := by
  subst Z; rfl

private lemma extra_gen (n : ℕ) (p : Chain a a) (hp : p.length = n + 1) :
    act (extraDegeneracy C n) (gen n p) = gen (n + 1) (unit a ::ₚ p) := by
  obtain ⟨t, ht⟩ := vertices_of_length p hp
  have hu : (unit a ::ₚ p).toList = List.ofFn (Fin.cons a t) ++ [a] := by
    rw [List.ofFn_cons]; exact congrArg (a :: ·) ht
  rw [gen, gen, incl_eq p t ht, incl_eq _ _ hu, ← act_comp]
  simp only [extraDegeneracy, Category.assoc, Limits.Sigma.ι_comp_desc, extraWord]
  let e : word (factors p) = cycleTensor C (⟨a, t⟩ : CyclicObjects C n) :=
    congrArg word (factors_eq p _ ht)
  have hunit : act (eId (Cochains k) a) (unity k) = unit a := by
    unfold unit
    rw [dgId_def]
    rfl
  simp only [act_comp]
  erw [act_left, act_pair, act_id, hunit, ← act_cast_pair e, ← act_comp _ (eqToHom _),
    eqToHom_trans]
  rfl

private lemma contract_pair (f : Edge a b) (g : Edge b c) (xs : List (Cochains k))
    (x : Elem (word xs)) :
    act (contractHead (eComp (Cochains k) a b c) xs) (pair f (pair g x)) =
      pair (f •ₚ g) x := by
  rw [contractHead, act_comp, act_assoc, act_pair, act_id]
  unfold mul
  rw [← dgCompMap_tmul, dgCompMap_def]
  rfl

private lemma contract_word (f : Edge a b) (g : Edge b c) (p : Chain c a) (xs : List C)
    (h : c :: p.toList = xs ++ [a])
    (e : word (factors (f ::ₚ g ::ₚ p)) = pathTensor C a (b :: xs) a)
    (e' : word (factors ((f •ₚ g) ::ₚ p)) = pathTensor C a xs a) :
    act (contractFirst C a b xs a) (act (eqToHom e) (pureWord (f ::ₚ g ::ₚ p))) =
      act (eqToHom e') (pureWord ((f •ₚ g) ::ₚ p)) := by
  cases xs with
  | nil =>
    obtain ⟨rfl, hp⟩ := List.cons.inj h
    cases p with
    | nil => exact contract_pair f g [] (unity k)
    | cons => cases hp
  | cons z zs =>
    obtain ⟨rfl, hp⟩ := List.cons.inj h
    have he := congrArg word (factors_eq p _ hp)
    change act (contractHead _ (pathFactors C c zs a))
      (act (eqToHom (congrArg (dgHomComplex k a b ⊗ ·)
        (congrArg (dgHomComplex k b c ⊗ ·) he))) (pair f (pair g (pureWord p)))) =
      act (eqToHom (congrArg (dgHomComplex k a c ⊗ ·) he)) (pair (f •ₚ g) (pureWord p))
    rw [act_cast_pair (congrArg (dgHomComplex k b c ⊗ ·) he), act_cast_pair he,
      act_cast_pair he, contract_pair]

private lemma head_gen (n : ℕ) (f : Edge a b) (g : Edge b c) (p : Chain c a)
    (hp : p.length = n) :
    act (headFace C n) (gen (n + 1) (f ::ₚ g ::ₚ p)) = gen n ((f •ₚ g) ::ₚ p) := by
  obtain ⟨t, ht⟩ := vertices_of_length (g ::ₚ p) (congrArg Nat.succ hp)
  have hu : (f ::ₚ g ::ₚ p).toList = List.ofFn (Fin.cons b t) ++ [a] := by
    rw [List.ofFn_cons]; exact congrArg (b :: ·) ht
  rw [gen, gen, incl_eq _ _ hu, incl_eq _ t ht, ← act_comp]
  simp only [headFace, Category.assoc, Limits.Sigma.ι_comp_desc, headFaceWord,
    eqToHom_trans_assoc]
  simp only [act_comp]
  exact congrArg (act _) (contract_word f g p (List.ofFn t) ht _ _)

private lemma rotate_word {n : ℕ} (s : CyclicObjects C (n + 1)) (x : C) (xs : List (Cochains k))
    (hx : s.tail (Fin.last n) = x)
    (hxs : xs = pathFactors C s.root (List.ofFn fun i : Fin n => s.tail i.castSucc) x)
    (e : word (xs ++ [dgHomComplex k x s.root]) = cycleTensor C s)
    (e' : word (dgHomComplex k x s.root :: xs) = cycleTensor C (rotatedObjects C (n + 1) s)) :
    eqToHom e ≫ (rotationWordIso C (n + 1) s).hom =
      (rotateLast xs (dgHomComplex k x s.root)).hom ≫ eqToHom e' := by
  subst x xs
  simp only [rotationWordIso, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

private lemma rotate_pair (p : Chain a b) (f : Edge b a) :
    act (rotateLast (factors p) (dgHomComplex k b a)).hom
      (act (eqToHom (congrArg word (factors_cat p (single f)))) (pureWord (p ⋈ₚ single f))) =
      sign (wt p * f.1) (pureWord (f ::ₚ p)) := by
  have hr : act (ρ_ (dgHomComplex k b a)).hom (pureWord (single f)) = f := by
    change act (ρ_ _).hom (pair f (unity k)) = f
    rw [← act_right, ← act_comp, Iso.inv_hom_id, act_id]
  have hs := split_word p (single f)
  rw [act_comp] at hs
  simp only [rotateLast, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, act_comp]
  erw [hs, act_pair, act_id, hr, act_braid]
  rfl

private lemma rotate_gen_succ (n : ℕ) (p : Chain a b) (f : Edge b a) (hp : p.length = n + 1) :
    act (rotation C (n + 1)) (gen (n + 1) (p ⋈ₚ single f)) =
      sign (wt p * f.1) (gen (n + 1) (f ::ₚ p)) := by
  obtain ⟨t, ht⟩ := vertices_of_length p hp
  let s : CyclicObjects C (n + 1) := ⟨a, Fin.snoc t b⟩
  have hx : s.tail (Fin.last n) = b := by simp [s]
  have he : (fun i : Fin n => s.tail i.castSucc) = t := by funext i; simp [s]
  have hs : List.ofFn s.tail = p.toList := by
    rw [List.ofFn_succ', List.concat_eq_append, hx, he, ht]
  have h₁ : (p ⋈ₚ single f).toList = List.ofFn s.tail ++ [a] := by
    rw [hs, cat, Quiver.Path.toList_comp]; rfl
  have h₂ : (f ::ₚ p).toList = List.ofFn (Fin.cons a t) ++ [b] := by
    rw [List.ofFn_cons]; exact congrArg (a :: ·) ht
  have h₃ : rotatedObjects C (n + 1) s = ⟨b, Fin.cons a t⟩ := by
    simp only [rotatedObjects, hx, he]; rfl
  have e : word (factors p ++ [dgHomComplex k b a]) = cycleTensor C s :=
    (congrArg word (factors_cat p (single f))).symm.trans (congrArg word (factors_eq _ _ h₁))
  have e' : word (dgHomComplex k b a :: factors p) =
      cycleTensor C (rotatedObjects C (n + 1) s) := by
    rw [h₃]; exact congrArg word (factors_eq _ _ h₂)
  have r := rotate_word s b (factors p) hx (by rw [he]; exact factors_eq p _ ht) e e'
  have hinc : incl (n + 1) (p ⋈ₚ single f) ≫ rotation C (n + 1) =
      eqToHom (congrArg word (factors_cat p (single f))) ≫
        (rotateLast (factors p) (dgHomComplex k b a)).hom ≫ incl (n + 1) (f ::ₚ p) := by
    rw [incl_eq _ _ h₁, Category.assoc, rotation, Limits.Sigma.ι_comp_desc]
    change eqToHom _ ≫ (rotationWordIso C (n + 1) s).hom ≫ _ = _
    have h : incl (n + 1) (f ::ₚ p) = eqToHom e' ≫
        Limits.Sigma.ι (fun u : CyclicObjects C (n + 1) => cycleTensor C u)
          (rotatedObjects C (n + 1) s) := by
      clear r
      generalize rotatedObjects C (n + 1) s = u at h₃ e' ⊢
      subst u; exact incl_eq _ _ h₂
    rw [h, ← Category.assoc (rotateLast _ _).hom, ← r, Category.assoc, eqToHom_trans_assoc]
  rw [gen, ← act_comp, hinc, act_comp, act_comp, rotate_pair, act_sign]
  rfl

-- An arbitrary homogeneous element suffices in the last slot, by the right unitor.
-- In all other slots, test on each bidegree summand and use tensor extensionality.
private def agrees {T : ℤ → ModuleCat.{u} k} (F G : ∀ i, X.X i ⟶ T i) (x : Elem X) : Prop :=
  (F x.1).hom x.2 = (G x.1).hom x.2

private lemma path_ext (xs : List C) (T : ℤ → ModuleCat.{u} k)
    (F G : ∀ i, (pathTensor C a xs b).X i ⟶ T i)
    (h : ∀ (p : Chain a b) (hp : p.toList = xs ++ [b]),
      agrees F G (act (eqToHom (congrArg word (factors_eq p _ hp))) (pureWord p))) :
    ∀ i, F i = G i := by
  induction xs generalizing a T with
  | nil =>
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let y : Elem (pathTensor C a [] b) := ⟨i, x⟩
    let f : Edge a b := act (ρ_ (dgHomComplex k a b)).hom y
    have he : pair f (unity k) = y := by
      rw [← act_right, show f = _ from rfl, ← act_comp, Iso.hom_inv_id, act_id]
    have hh : agrees F G (pair f (unity k)) := h (single f) rfl
    rw [he] at hh
    exact hh
  | cons c xs ih =>
    intro i
    refine mapBifunctor.hom_ext fun r s (hrs : r + s = i) =>
      ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    subst i
    let X := dgHomComplex k a c
    let Y := pathTensor C c xs b
    let l : ∀ j, Y.X j ⟶ (pathTensor C a (c :: xs) b).X (r + j) := fun j =>
      ModuleCat.ofHom (TensorProduct.mk k (X.X r) (Y.X j) x) ≫ ιTensorObj X Y r j _ rfl
    have hh := ih (a := c) (fun j => T (r + j)) (fun j => l j ≫ F (r + j))
      (fun j => l j ≫ G (r + j)) (fun p hp => by
        let f : Edge a c := ⟨r, x⟩
        have e := congrArg word (factors_eq p _ hp)
        have hh := h (f ::ₚ p) (congrArg (c :: ·) hp)
        change agrees F G (act (eqToHom (congrArg (X ⊗ ·) e)) (pair f (pureWord p))) at hh
        rw [act_cast_pair e] at hh
        exact hh) s
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) y

private lemma bar_ext {n : ℕ} {F G : barTerm C n ⟶ X}
    (h : ∀ (a : C) (p : Chain a a), p.length = n + 1 → act F (gen n p) = act G (gen n p)) :
    F = G := by
  apply Limits.Sigma.hom_ext
  rintro ⟨a, t⟩
  apply HomologicalComplex.Hom.ext
  refine funext (path_ext (a := a) (b := a) (List.ofFn t) X.X _ _ ?_)
  intro p hp
  have hl : p.toList.length = p.length := by
    suffices ∀ {x y : C} (q : Chain x y), q.toList.length = q.length from this p
    intro x y q
    induction q <;> simp_all only [Quiver.Path.toList, List.length_cons, List.length_nil,
      Quiver.Path.length_cons, Quiver.Path.length_nil]
  have he := h a p (by rw [← hl, hp]; simp)
  rw [gen, incl_eq p t hp, act_comp] at he
  exact (Sigma.mk.inj he).2.eq

private lemma rotate_gen (n : ℕ) (p : Chain a b) (f : Edge b a) (hp : p.length = n) :
    act (rotation C n) (gen n (p ⋈ₚ single f)) = sign (wt p * f.1) (gen n (f ::ₚ p)) := by
  cases n with
  | succ n => exact rotate_gen_succ n p f hp
  | zero =>
    obtain rfl := p.eq_of_length_zero hp
    obtain rfl := p.eq_nil_of_length_zero hp
    have hr : rotation C 0 = 𝟙 _ := by
      apply Limits.Sigma.hom_ext
      intro s
      rw [rotation, Limits.Sigma.ι_comp_desc, rotationWordIso, Iso.refl_hom, Category.id_comp]
      exact (Category.comp_id _).symm
    rw [hr, act_id, show wt (.nil : Chain b b) = 0 from rfl, zero_mul, sign_zero]
    rfl

private lemma rotate_block (n : ℕ) (p : Chain a b) (q : Chain b a)
    (h : p.length + q.length = n + 1) :
    act (rotationPower C n q.length) (gen n (p ⋈ₚ q)) =
      sign (wt p * wt q) (gen n (q ⋈ₚ p)) := by
  induction q with
  | nil =>
    rw [cat_nil, show wt (.nil : Chain a a) = 0 from rfl, mul_zero, sign_zero]
    rfl
  | @cons c b q f ih =>
    change p.length + (q.length + 1) = n + 1 at h
    change act (rotationPower C n (q.length + 1)) (gen n (p ⋈ₚ (f ::ₚ q))) =
      sign (wt p * wt (f ::ₚ q)) (gen n ((f ::ₚ q) ⋈ₚ p))
    have hp : p ⋈ₚ (f ::ₚ q) = (p ⋈ₚ single f) ⋈ₚ q := (cat_assoc p (single f) q).symm
    have hlen : (p ⋈ₚ single f).length + q.length = n + 1 := by
      rw [len_cat, show (single f).length = 1 from rfl]; omega
    rw [rotationPower, act_comp, hp, ih (p ⋈ₚ single f) hlen, act_sign, ← cat_assoc,
      rotate_gen n _ f (by rw [len_cat]; omega), sign_add, push_cat, wt_cat, wt_cat, wt_push,
      show wt (single f) = f.1 from add_zero _]
    exact sign_even _ _ (wt q * f.1) (by ring) _

private lemma full_turn (C : DGCat k) (n : ℕ) : rotationPower C n (n + 1) = 𝟙 _ := by
  apply bar_ext
  intro a p hp
  have h := rotate_block n (.nil : Chain a a) p (by rw [Quiver.Path.length_nil, zero_add, hp])
  rw [hp, cat_nil, show wt (.nil : Chain a a) = 0 from rfl, zero_mul, sign_zero] at h
  exact h

private lemma power_mod (C : DGCat k) (n m : ℕ) (h : m ≤ n + 1) :
    rotationPower C n (m % (n + 1)) = rotationPower C n m := by
  rcases h.eq_or_lt with rfl | h
  · rw [Nat.mod_self, full_turn, rotationPower]
  · rw [Nat.mod_eq_of_lt h]

private lemma sign_cancel (i j : ℤ) (x : Elem X) :
    sign (i * j) (sign (j * i) x) = x := by
  rw [sign_add, sign_even _ 0 (i * j) (by ring), sign_zero]

private lemma face_gen {n : ℕ} (i : Fin (n + 2)) (p : Chain a b) (f : Edge b c)
    (g : Edge c d) (q : Chain d a) (hp : p.length = i.val) (hq : p.length + q.length = n) :
    act (face C n i) (gen (n + 1) (p ⋈ₚ (f ::ₚ g ::ₚ q))) =
      gen n (p ⋈ₚ ((f •ₚ g) ::ₚ q)) := by
  have e : n + 2 - i.val = (f ::ₚ g ::ₚ q).length := by rw [len_push, len_push]; omega
  rw [face, power_mod C (n + 1) _ (by omega), power_mod C n _ (by omega), e, ← hp,
    act_comp, rotate_block _ p _ (by omega), push_cat, push_cat, act_sign, act_comp,
    head_gen n f g _ (by rw [len_cat]; omega), ← push_cat,
    rotate_block n _ p (by rw [len_push]; omega), wt_push, wt_push, wt_push,
    show (f •ₚ g).1 = f.1 + g.1 from rfl, add_assoc, sign_cancel]

private lemma last_gen {n : ℕ} (i : Fin (n + 2)) (f : Edge a b) (p : Chain b c)
    (g : Edge c a) (hi : i.val = n + 1) (hp : p.length = n) :
    act (face C n i) (gen (n + 1) (f ::ₚ (p ⋈ₚ single g))) =
      sign ((f.1 + wt p) * g.1) (gen n ((g •ₚ f) ::ₚ p)) := by
  rw [face, hi, power_mod C (n + 1) _ (by omega), Nat.mod_self,
    show n + 2 - (n + 1) = 1 by omega, rotationPower, rotationPower, rotationPower,
    Category.id_comp, Category.comp_id, act_comp, ← push_cat,
    rotate_gen _ _ g (by rw [len_push, hp]), act_sign, head_gen n g f p hp, wt_push]

private lemma degen_gen {n : ℕ} (i : Fin (n + 1)) (p : Chain a b) (q : Chain b a)
    (hp : p.length = i.val + 1) (hq : p.length + q.length = n + 1) :
    act (degeneracy C n i) (gen n (p ⋈ₚ q)) = gen (n + 1) (p ⋈ₚ (unit b ::ₚ q)) := by
  have e : (n + 1 - ((i.val + 1) % (n + 1))) % (n + 1) = q.length := by
    by_cases hi : i.val + 1 = n + 1
    · rw [hi, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (show i.val + 1 < n + 1 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [degeneracy, e, ← hp, act_comp, rotate_block n _ _ hq, act_sign, act_comp,
    extra_gen n _ (by rw [len_cat]; omega), ← push_cat,
    rotate_block _ _ p (by rw [len_push]; omega), wt_push, show (unit b).1 = 0 from rfl,
    zero_add, sign_cancel]

-- Split in tensor order, i.e. take a suffix in the reversed quiver.
private lemma splitAt (p : Chain a b) (m : ℕ) (h : m ≤ p.length) :
    ∃ (c : C) (q : Chain a c) (r : Chain c b),
      q.length = m ∧ r.length = p.length - m ∧ p = q ⋈ₚ r := by
  obtain ⟨c, r, q, e, hr⟩ := p.exists_eq_comp_of_le_length (Nat.sub_le p.length m)
  have he := congrArg Quiver.Path.length e
  rw [Quiver.Path.length_comp] at he
  exact ⟨c, q, r, by omega, hr, e⟩

private lemma firstEdge (p : Chain a b) (h : 0 < p.length) :
    ∃ (c : C) (f : Edge a c) (q : Chain c b), p = f ::ₚ q ∧ q.length + 1 = p.length := by
  obtain ⟨c, q, f, rfl⟩ := p.length_ne_zero_iff_eq_cons.mp h.ne'
  exact ⟨c, f, q, rfl, rfl⟩

private lemma single_cat (f : Edge a b) (p : Chain b c) : single f ⋈ₚ p = f ::ₚ p := rfl

private lemma len_single (f : Edge a b) : (single f).length = 1 := rfl

private lemma inner_faces {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) (hj : j.val ≤ n)
    (C : DGCat k) : face C (n + 1) j.succ ≫ face C n i =
      face C (n + 1) i.castSucc ≫ face C n j := by
  apply bar_ext
  intro a x hx
  obtain ⟨b, p, u, hp, _, rfl⟩ := splitAt x i.val (by omega)
  rw [len_cat] at hx
  obtain ⟨c, f, v, rfl, _⟩ := firstEdge u (by omega)
  rw [len_push] at hx
  obtain ⟨d, g, w, rfl, _⟩ := firstEdge v (by omega)
  rw [len_push] at hx
  rw [act_comp, act_comp, face_gen i.castSucc p f g w hp (by omega)]
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨e, l, q, rfl, _⟩ := firstEdge w (by omega)
    rw [len_push] at hx
    rw [← single_cat f (g ::ₚ l ::ₚ q), ← cat_assoc,
      face_gen i.succ _ g l _ (by rw [len_cat, len_single, Fin.val_succ, hp])
        (by rw [len_cat, len_single]; omega), cat_assoc, single_cat,
      face_gen _ _ _ _ _ hp (by omega), face_gen _ _ _ _ _ hp (by omega), mul_assoc]
  · obtain ⟨e, q, t, hq, ht, rfl⟩ := splitAt w (j.val - i.val - 1) (by omega)
    rw [len_cat] at hx
    obtain ⟨e', l, v, rfl, _⟩ := firstEdge t (by omega)
    rw [len_push] at hx
    obtain ⟨e'', m, r, rfl, _⟩ := firstEdge v (by omega)
    rw [len_push] at hx
    rw [← push_cat g, ← push_cat f, ← cat_assoc,
      face_gen _ _ l m r (by rw [len_cat, len_push, len_push, Fin.val_succ]; omega)
        (by rw [len_cat, len_push, len_push]; omega), cat_assoc, push_cat, push_cat,
      face_gen i p f g _ hp (by rw [len_cat, len_push]; omega), ← push_cat (f •ₚ g) q,
      ← cat_assoc, ← push_cat (f •ₚ g) q, ← cat_assoc,
      face_gen j _ l m r (by rw [len_cat, len_push]; omega) (by rw [len_cat, len_push]; omega)]

private lemma inner_mixed_left {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (hij : i ≤ j.castSucc) (C : DGCat k) :
    degeneracy C (n + 1) j.succ ≫ face C (n + 1) i.castSucc =
      face C n i ≫ degeneracy C n j := by
  change i.val ≤ j.val at hij
  apply bar_ext
  intro a x hx
  obtain ⟨b, p, u, hp, _, rfl⟩ := splitAt x i.val (by omega)
  rw [len_cat] at hx
  obtain ⟨c, f, v, rfl, _⟩ := firstEdge u (by omega)
  rw [len_push] at hx
  obtain ⟨d, g, w, rfl, _⟩ := firstEdge v (by omega)
  rw [len_push] at hx
  obtain ⟨e, q, r, hq, _, rfl⟩ := splitAt w (j.val - i.val) (by omega)
  rw [len_cat] at hx
  rw [act_comp, act_comp, face_gen i p f g _ hp (by rw [len_cat]; omega),
    ← push_cat g, ← push_cat f, ← cat_assoc,
    degen_gen j.succ _ r (by rw [Fin.val_succ, len_cat, len_push, len_push]; omega)
      (by rw [len_cat, len_push, len_push]; omega), cat_assoc, push_cat, push_cat,
    face_gen i.castSucc p f g _ hp (by rw [len_cat, len_push]; omega),
    ← push_cat (f •ₚ g) q r, ← cat_assoc p _ r,
    degen_gen j _ r (by rw [len_cat, len_push]; omega) (by rw [len_cat, len_push]; omega),
    cat_assoc, push_cat]

private lemma inner_mixed_right {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (hij : j.castSucc < i) (hi : i.val ≤ n) (C : DGCat k) :
    degeneracy C (n + 1) j.castSucc ≫ face C (n + 1) i.succ =
      face C n i ≫ degeneracy C n j := by
  change j.val < i.val at hij
  apply bar_ext
  intro a x hx
  obtain ⟨b, p, u, hp, _, rfl⟩ := splitAt x (j.val + 1) (by omega)
  rw [len_cat] at hx
  obtain ⟨c, q, v, hq, _, rfl⟩ := splitAt u (i.val - (j.val + 1)) (by omega)
  rw [len_cat] at hx
  obtain ⟨d, f, w, rfl, _⟩ := firstEdge v (by omega)
  rw [len_push] at hx
  obtain ⟨e, g, r, rfl, _⟩ := firstEdge w (by omega)
  rw [len_push] at hx
  rw [act_comp, act_comp, degen_gen j.castSucc p _ hp (by rw [len_cat, len_push, len_push]; omega),
    ← push_cat, ← cat_assoc,
    face_gen i.succ _ f g r (by rw [Fin.val_succ, len_cat, len_push]; omega)
      (by rw [len_cat, len_push]; omega),
    cat_assoc, push_cat, ← cat_assoc p q (f ::ₚ g ::ₚ r),
    face_gen i _ f g r (by rw [len_cat]; omega) (by rw [len_cat]; omega), cat_assoc,
    degen_gen j p _ hp (by rw [len_cat, len_push]; omega)]

private lemma two_degens {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (C : DGCat k) :
    degeneracy C n j ≫ degeneracy C (n + 1) i.castSucc =
      degeneracy C n i ≫ degeneracy C (n + 1) j.succ := by
  apply bar_ext
  intro a x hx
  obtain ⟨b, p, u, hp, _, rfl⟩ := splitAt x (i.val + 1) (by omega)
  rw [len_cat] at hx
  obtain ⟨c, q, r, hq, _, rfl⟩ := splitAt u (j.val - i.val) (by omega)
  rw [len_cat] at hx
  rw [act_comp, act_comp, degen_gen i p _ hp (by rw [len_cat]; omega), ← cat_assoc,
    degen_gen j _ r (by rw [len_cat]; omega) (by rw [len_cat]; omega), cat_assoc,
    degen_gen i.castSucc p _ hp (by rw [len_cat, len_push]; omega),
    ← push_cat (unit b) q r, ← cat_assoc p _ r,
    degen_gen j.succ _ r (by rw [Fin.val_succ, len_cat, len_push]; omega)
      (by rw [len_cat, len_push]; omega), cat_assoc, push_cat]

private lemma unit_right {n : ℕ} (i : Fin (n + 1)) (C : DGCat k) :
    degeneracy C n i ≫ face C n i.castSucc = 𝟙 _ := by
  apply bar_ext
  intro a x hx
  obtain ⟨b, p, u, hp, _, rfl⟩ := splitAt x i.val (by omega)
  rw [len_cat] at hx
  obtain ⟨c, f, q, rfl, _⟩ := firstEdge u (by omega)
  rw [len_push] at hx
  rw [act_comp, act_id, ← single_cat f q, ← cat_assoc,
    degen_gen i _ q (by rw [len_cat, len_single, hp]) (by rw [len_cat, len_single]; omega),
    cat_assoc, single_cat, face_gen i.castSucc p _ _ _ hp (by omega), mul_unit,
    cat_assoc, single_cat]

private lemma unit_left {n : ℕ} (i : Fin (n + 1)) (C : DGCat k) :
    degeneracy C n i ≫ face C n i.succ = 𝟙 _ := by
  apply bar_ext
  intro a x hx
  rw [act_comp, act_id]
  by_cases h : i.val = n
  · obtain ⟨b, f, p, rfl, _⟩ := firstEdge x (by omega)
    rw [len_push] at hx
    have e := degen_gen i (f ::ₚ p) (.nil : Chain a a) (by rw [len_push]; omega)
      (by rw [len_push, Quiver.Path.length_nil]; omega)
    rw [cat_nil] at e
    rw [e, push_cat, show unit a ::ₚ .nil = single (unit a) from rfl,
      last_gen i.succ f p (unit a) (by rw [Fin.val_succ, h]) (by omega), unit_mul,
      show (unit a).1 = 0 from rfl, mul_zero, sign_zero]
  · obtain ⟨b, p, u, hp, _, rfl⟩ := splitAt x (i.val + 1) (by omega)
    rw [len_cat] at hx
    obtain ⟨c, f, q, rfl, _⟩ := firstEdge u (by omega)
    rw [len_push] at hx
    rw [degen_gen i p _ hp (by rw [len_push]; omega), face_gen i.succ p _ _ _ hp (by omega),
      unit_mul]

-- Move the seam one place. These identities use only the chosen rotation powers,
-- so the remaining boundary cases reduce to the interior identities above.
private lemma rotate_power (C : DGCat k) (n m : ℕ) :
    rotation C n ≫ rotationPower C n m = rotationPower C n (m + 1) := by
  induction m with
  | zero => simp only [rotationPower, Category.comp_id, Category.id_comp]
  | succ m ih => rw [rotationPower, ← Category.assoc, ih]; rfl

private lemma slide_face {n : ℕ} (C : DGCat k) (i : Fin (n + 1)) :
    rotation C (n + 1) ≫ face C n i.succ = face C n i.castSucc ≫ rotation C n := by
  rw [face, face, Fin.val_succ, Fin.val_castSucc,
    power_mod C (n + 1) _ (by omega), power_mod C n (i.val + 1) (by omega),
    power_mod C (n + 1) _ (by omega), power_mod C n i.val (by omega),
    ← Category.assoc, rotate_power, show n + 2 - (i.val + 1) + 1 = n + 2 - i.val by omega,
    Category.assoc, Category.assoc]
  rfl

private lemma end_face (C : DGCat k) (n : ℕ) :
    face C n (Fin.last (n + 1)) = rotation C (n + 1) ≫ face C n 0 := by
  rw [face, face, Fin.val_last, Fin.val_zero, Nat.sub_zero, Nat.mod_self, Nat.mod_self,
    Nat.zero_mod, power_mod C (n + 1) _ (by omega), show n + 2 - (n + 1) = 1 by omega]
  simp only [rotationPower, Category.id_comp]

private lemma slide_degen {n : ℕ} (C : DGCat k) (j : Fin (n + 1)) :
    rotation C (n + 1) ≫ degeneracy C (n + 1) j.succ =
      degeneracy C (n + 1) j.castSucc ≫ rotation C (n + 2) := by
  have e : (n + 2 - ((j.val + 1 + 1) % (n + 2))) % (n + 2) = n - j.val := by
    by_cases h : j.val = n
    · rw [h, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.sub_self]
    · rw [Nat.mod_eq_of_lt (show j.val + 1 + 1 < n + 2 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [degeneracy, degeneracy, Fin.val_succ, Fin.val_castSucc, e,
    Nat.mod_eq_of_lt (show j.val + 1 < n + 2 by omega), Nat.mod_eq_of_lt (by omega),
    ← Category.assoc, rotate_power, show n - j.val + 1 = n + 2 - (j.val + 1) by omega,
    Category.assoc, Category.assoc]
  rfl

private lemma outer_faces {n : ℕ} (i : Fin (n + 2)) (hi : i.val ≤ n) (C : DGCat k) :
    face C (n + 1) (Fin.last (n + 2)) ≫ face C n i =
      face C (n + 1) i.castSucc ≫ face C n (Fin.last (n + 1)) := by
  rw [end_face, end_face, Category.assoc, ← Category.assoc (face C (n + 1) i.castSucc),
    ← slide_face, Category.assoc, inner_faces (i := 0) (Fin.zero_le i) hi C]
  rfl

private lemma two_faces {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) (C : DGCat k) :
    face C (n + 1) j.succ ≫ face C n i = face C (n + 1) i.castSucc ≫ face C n j := by
  by_cases hj : j.val ≤ n
  · exact inner_faces hij hj C
  obtain rfl : j = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; omega)
  by_cases hi : i.val ≤ n
  · exact outer_faces i hi C
  obtain rfl : i = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; omega)
  have h := outer_faces (0 : Fin (n + 2)) (by simp) C
  rw [Fin.castSucc_zero] at h
  rw [Fin.succ_last, end_face C (n + 1), Category.assoc, ← h, end_face C n,
    ← Category.assoc, ← Fin.succ_last, slide_face, Category.assoc]

private lemma mixed_right {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (hij : j.castSucc < i) (C : DGCat k) :
    degeneracy C (n + 1) j.castSucc ≫ face C (n + 1) i.succ =
      face C n i ≫ degeneracy C n j := by
  by_cases hi : i.val ≤ n
  · exact inner_mixed_right hij hi C
  obtain rfl : i = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; omega)
  rw [Fin.succ_last, end_face, end_face, ← Category.assoc, ← slide_degen,
    Category.assoc, Category.assoc]
  exact congrArg (rotation C (n + 1) ≫ ·) (inner_mixed_left (Fin.zero_le j.castSucc) C)

private def generators (C : DGCat k) : SimplicialObject.Data (Cochains k) where
  obj := barTerm C
  δ := fun {n} => face C n
  σ := fun {n} => degeneracy C n
  δ_comp_δ h := two_faces h C
  δ_comp_σ_of_le h := inner_mixed_left h C
  δ_comp_σ_self := fun {_ i} => unit_right i C
  δ_comp_σ_succ := fun {_ i} => unit_left i C
  δ_comp_σ_of_gt h := mixed_right h C
  σ_comp_σ h := two_degens h C

end MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

/-- Assemble the actual all-object cyclic Hom bar, with its fixed faces, units and rotation. -/
public def dg_category_cyclic_bar (k : Type u) [Field k] (C : DGCat k) : CyclicBarModel C where
  simplicial := (generators C).toSimplicialObject
  termIso _ := Iso.refl _
  face_eq n i := by
    rw [SimplicialObject.δ_def, SimplicialObject.Data.toSimplicialObject_map_δ, Iso.refl_hom,
      Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  degeneracy_eq n i := by
    rw [SimplicialObject.σ_def, SimplicialObject.Data.toSimplicialObject_map_σ, Iso.refl_hom,
      Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  rotation_order := full_turn C

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
