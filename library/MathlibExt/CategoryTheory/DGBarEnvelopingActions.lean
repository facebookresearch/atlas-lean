/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBarPathFaces
public import MathlibExt.Algebra.Homology.HomogeneousTensor
public import MathlibExt.Algebra.Homology.DGCategoryCyclicBarConstruction

/-!
# Enveloping actions on the two-sided bar

Each column carries the coproduct action transported from the specified free modules.
On totalizing, a homogeneous morphism of degree `p` acts on column `n` with sign `(-1)^(np)`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.CategoryTheory.MonoidalTensorWordModels HomologicalComplex
open scoped TensorProduct

namespace MathlibExt.CategoryTheory.DGBar

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (F : FreeDiagonalSystem C)

/-- The value of a single column at a point of the enveloping category. -/
abbrev colObj (n : ℕ) (X : (enveloping C C)ᵒᵖ) : Cochains k :=
  diagonalBarTerm C n X.unop.1.unop (op X.unop.2)

/-- The bar complex at the pair determined by the enveloping index. -/
abbrev totalObj (X : (enveloping C C)ᵒᵖ) : Cochains k := total X.unop.1.unop (op X.unop.2)

/-- Inclusion of the free module of a single path into its column. -/
def injectPath (n : ℕ) (v : PathVertices C n) (X : (enveloping C C)ᵒᵖ) :
    (F.free n v).module.toEnrichedFunctor.obj X ⟶ colObj n X :=
  (freeToPathIso F n v X.unop.1.unop (op X.unop.2)).hom ≫
    Sigma.ι (fun w : PathVertices C n => pathTensor C X.unop.2 w.val X.unop.1.unop) v

/-- For a free diagonal system `F`, the path inclusions exhibit degree `i` of column `n` at `X`
as a coproduct of the corresponding graded pieces of the free path modules. -/
lemma path_colimit (n : ℕ) (X : (enveloping C C)ᵒᵖ) (i : ℤ) :
    Nonempty (IsColimit (Cofan.mk (f := fun v : PathVertices C n =>
      ((F.free n v).module.toEnrichedFunctor.obj X).X i) ((colObj n X).X i)
        (fun v => (injectPath F n v X).f i))) := by
  let W (v : PathVertices C n) := pathTensor C X.unop.2 v.val X.unop.1.unop
  let E := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ) i
  let e (v : PathVertices C n) := E.mapIso (freeToPathIso F n v X.unop.1.unop (op X.unop.2))
  let h := (Cofan.isColimitMapCoconeEquiv E W (colimit.cocone (Discrete.functor W)))
    (isColimitOfPreserves E (colimit.isColimit (Discrete.functor W)))
  refine ⟨Cofan.IsColimit.mk _ (fun s => h.desc (Cofan.mk _ (fun v => (e v).inv ≫ s.inj v)))
    (fun s v => ?_) (fun s m hm => ?_)⟩
  · change ((e v).hom ≫ E.map (Sigma.ι W v)) ≫ _ = s.inj v
    rw [Category.assoc]
    exact (congrArg ((e v).hom ≫ ·) (h.fac _ ⟨v⟩)).trans (Iso.hom_inv_id_assoc _ _)
  · apply h.hom_ext
    rintro ⟨v⟩
    rw [h.fac]
    exact (Iso.eq_inv_comp (e v)).mpr ((Category.assoc _ _ _).symm.trans (hm v))

/-- The universal property of a column, evaluated in any single degree. -/
def pathCofan (F : FreeDiagonalSystem C) (n : ℕ) (X : (enveloping C C)ᵒᵖ) (i : ℤ) :=
  (path_colimit F n X i).some

/-- Two module maps out of degree `i` of column `n` at `X` agree if they agree after every path
inclusion of the free diagonal system `F` in that degree. -/
lemma col_ext {n : ℕ} {X : (enveloping C C)ᵒᵖ} {i : ℤ} {M : ModuleCat.{u} k}
    {f g : (colObj n X).X i ⟶ M}
    (h : ∀ v, (injectPath F n v X).f i ≫ f = (injectPath F n v X).f i ≫ g) : f = g :=
  (pathCofan F n X i).hom_ext (fun v => h v.as)

variable {X Y Z : (enveloping C C)ᵒᵖ}

/-- Descend the individual actions on the degree components of the free summands. -/
def act (F : FreeDiagonalSystem C) (n : ℕ) (p : ℤ) (a : DGHom k p X Y) :
    Cochain (colObj n X) (colObj n Y) p :=
  Cochain.mk (fun i j e => (pathCofan F n X i).desc (Cofan.mk ((colObj n Y).X j) fun v =>
    ((F.free n v).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫
      (injectPath F n v Y).f j))

private lemma act_inj (n : ℕ) (v : PathVertices C n) (p : ℤ) (a : DGHom k p X Y)
    (i j : ℤ) (e : i + p = j) :
    (injectPath F n v X).f i ≫ (act F n p a).v i j e =
      ((F.free n v).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫
        (injectPath F n v Y).f j := by
  unfold act
  rw [Cochain.mk_v]
  exact (pathCofan F n X i).fac _ ⟨v⟩

/-- The componentwise unshifted action. -/
def colAction (F : FreeDiagonalSystem C) (n : ℕ) (p : ℤ) :
    DGHom k p X Y →ₗ[k] DGHom k p (colObj n X) (colObj n Y) where
  toFun := act F n p
  map_add' a b := by
    apply Cochain.ext
    intro i j e
    apply col_ext F
    intro v
    rw [Cochain.add_v, Preadditive.comp_add, act_inj, act_inj, act_inj, map_add,
      Cochain.add_v, Preadditive.add_comp]
  map_smul' r a := by
    apply Cochain.ext
    intro i j e
    apply col_ext F
    intro v
    rw [RingHom.id_apply, Cochain.smul_v, Linear.comp_smul, act_inj, act_inj, map_smul,
      Cochain.smul_v, Linear.smul_comp]

/-- For a degree-`p` arrow from `X` to `Y`, the path inclusion intertwines the action on the free
summand with the column action from degree `i` to degree `i + p`. -/
lemma colAction_inj (n : ℕ) (v : PathVertices C n) (p : ℤ) (a : DGHom k p X Y)
    (i j : ℤ) (e : i + p = j) :
    (injectPath F n v X).f i ≫ (colAction F n p a : Cochain _ _ p).v i j e =
      ((F.free n v).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫
        (injectPath F n v Y).f j := by
  exact act_inj F n v p a i j e

/-- For every homogeneous arrow, acting on column `n` by its DG differential gives the DG
differential of its action on that column. -/
lemma colAction_d (n : ℕ) (p : ℤ) (a : DGHom k p X Y) :
    colAction F n (p + 1) (dgDifferential k p a) = dgDifferential k p (colAction F n p a) := by
  apply Cochain.ext
  intro i j e
  apply col_ext F
  intro v
  rw [colAction_inj, EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
    dgDifferential_linearHomComplex, δ_v _ _ rfl _ _ _ _ (i + p) (i + 1) (by omega) rfl,
    δ_v _ _ rfl _ _ _ _ (i + p) (i + 1) (by omega) rfl, Preadditive.add_comp,
    Preadditive.comp_add, Linear.units_smul_comp, Linear.comp_units_smul,
    Category.assoc, Category.assoc,
    ← Category.assoc ((injectPath F n v X).f _), colAction_inj, Category.assoc,
    (injectPath F n v Y).comm, ← Category.assoc ((injectPath F n v X).f _),
    (injectPath F n v X).comm,
    Category.assoc, colAction_inj]

/-- The degree-zero identity at `X` acts on column `n` by the DG identity of `colObj n X`. -/
lemma colAction_id (n : ℕ) (X : (enveloping C C)ᵒᵖ) :
    colAction F n 0 (dgId k X) = dgId k (colObj n X) := by
  apply Cochain.ext
  intro i j e
  obtain rfl : i = j := by omega
  apply col_ext F
  intro v
  rw [colAction_inj, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex, dgId_linearHomComplex]
  rfl

/-- For composable homogeneous arrows of degrees `p` and `q` with `p + q = t`, the column action
of their degree-`t` composite is the DG composite of their column actions. -/
lemma colAction_comp (n : ℕ) {p q t : ℤ} (a : DGHom k p X Y) (b : DGHom k q Y Z)
    (h : p + q = t) : colAction F n t (dgComp k a b h) =
      dgComp k (colAction F n p a) (colAction F n q b) h := by
  apply Cochain.ext
  intro i j e
  apply col_ext F
  intro v
  rw [colAction_inj, EnrichedFunctor.dgMap_dgComp, dgComp_v k _ _ h i (i + p) j rfl (by omega),
    dgComp_v k _ _ h i (i + p) j rfl (by omega), Linear.units_smul_comp, Linear.comp_units_smul,
    Category.assoc, ← Category.assoc ((injectPath F n v X).f _), colAction_inj, Category.assoc,
    colAction_inj]

/-- Column `n`, with the unshifted action. -/
def column (F : FreeDiagonalSystem C) (n : ℕ) : RightModule k (enveloping C C) :=
  ⟨EnrichedFunctor.ofDGMap (colObj n) (fun {_ _} => colAction F n)
    (fun p a => colAction_d F n p a) (colAction_id F n) (fun a b h => colAction_comp F n a b h)⟩

section
variable {A : Type u} [DGCategory k A] {M N : RightModule k A}
  (f : ∀ X, M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X)
  (hf : ∀ {X Y : Aᵒᵖ} (p : ℤ) (a : DGHom k p X Y) (i j : ℤ) (e : i + p = j),
    (f X).f i ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e =
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫ (f Y).f j)

/-- Package cochain maps that commute with every homogeneous action. -/
def moduleMap (f : ∀ X, M.toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X)
    (hf : ∀ {X Y : Aᵒᵖ} (p : ℤ) (a : DGHom k p X Y) (i j : ℤ) (e : i + p = j),
      (f X).f i ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e =
        (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫ (f Y).f j) : M ⟶ N :=
  DGNatTrans.ofDGApp (fun X => Cochain.ofHom (f X)) (by
    intro X
    rw [mem_dgCycles, dgDifferential_linearHomComplex]
    simp) (by
    intro X Y p a
    apply Cochain.ext
    intro i j e
    rw [dgComp_v k _ _ _ i j j e (add_zero _), dgComp_v k _ _ _ i i j (add_zero _) e,
      mul_zero, zero_mul, Int.negOnePow_zero, one_smul, one_smul]
    exact (hf p a i j e).symm)

/-- If a family `f` of cochain maps commutes with every homogeneous action, the module map it
defines has component `f X` at `X`. -/
lemma component_moduleMap (X : Aᵒᵖ) : moduleComponent (moduleMap (M := M) (N := N) f hf) X =
    f X := by
  ext i : 1
  change (((moduleMap (M := M) (N := N) f hf).dgApp X : Cochain _ _ 0).v i i (add_zero i)) = _
  rw [moduleMap, DGNatTrans.dgApp_ofDGApp]
  · rfl
  · intro U V p a
    apply Cochain.ext
    intro i j e
    rw [dgComp_v k _ _ _ i j j e (add_zero _), dgComp_v k _ _ _ i i j (add_zero _) e,
      mul_zero, zero_mul, Int.negOnePow_zero, one_smul, one_smul]
    exact (hf p a i j e).symm

end

/-- By `EnrichedFunctor.dgMap_ofDGMap`, the action on every homogeneous arrow in column
`n` is the coproduct action transported through the supplied free system. -/
lemma column_map (n : ℕ) (p : ℤ) (a : DGHom k p X Y) :
    (column F n).toEnrichedFunctor.dgMap p a = colAction F n p a := by
  simp only [column, EnrichedFunctor.dgMap_ofDGMap]

/-- The free summand as a module map into its column. -/
def inj (F : FreeDiagonalSystem C) (n : ℕ) (v : PathVertices C n) :
    (F.free n v).module ⟶ column F n :=
  moduleMap (M := (F.free n v).module) (N := column F n) (injectPath F n v)
    (fun p a i j e => by rw [column_map]; exact colAction_inj F n v p a i j e)

/-- At `X`, the inclusion of the free summand indexed by `v` in column `n` is the cochain map
`injectPath F n v X`. -/
lemma component_inj (n : ℕ) (v : PathVertices C n) (X : (enveloping C C)ᵒᵖ) :
    moduleComponent (inj F n v) X = injectPath F n v X := by
  unfold inj
  rw [component_moduleMap]

namespace Words

open MathlibExt.Algebra.Homology.HomogeneousTensor hiding act
open MathlibExt.Algebra.Homology.HomogeneousTensor renaming act → run
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels renaming mul_assoc → mult_assoc

-- Unlike the cyclic bar, these words have two independent endpoints and a fixed list of
-- interior vertices. The extensionality proof adapts the one in DGCategoryCyclicBarConstruction.
variable {K L : Cochains k}

/-- Evaluate a homogeneous cochain, adding its degree. -/
def applyC {p : ℤ} (f : Cochain K L p) (z : Elem K) : Elem L :=
  ⟨z.1 + p, f.v z.1 _ rfl z.2⟩

/-- Evaluation of a degree-`p` cochain commutes with the sign `(-1)^d` for every integer `d`. -/
lemma apply_twist {p : ℤ} (f : Cochain K L p) (d : ℤ) (z : Elem K) :
    applyC f (sign d z) = sign d (applyC f z) :=
  congrArg (Sigma.mk (β := fun i => ↥(L.X i)) _) (map_zsmul_unit _ _ _)

private lemma twist_twice (p : ℤ) (z : Elem K) : sign p (sign p z) = z := by
  rw [sign_add, sign_eq_of_eq_add_two_mul _ 0 p (by ring), sign_zero]

variable {a b c d : C} {xs : List C}

/-- A homogeneous choice of all edges, including the last edge to the endpoint. -/
inductive Route {k : Type u} [CommRing k] {C : DGCat k} (b : C) : C → List C → Type u where
  | last {a : C} (f : Edge a b) : Route b a []
  | cons {a c : C} {xs : List C} (f : Edge a c) (r : Route b c xs) : Route b a (c :: xs)

namespace Route

/-- The pure word of all the edges with the final tensor unit. -/
def wordOf : {a : C} → {xs : List C} → Route b a xs → Elem (pathTensor C a xs b)
  | _, _, .last f => pair f (unitElem (k := k))
  | _, _, .cons f r => pair f r.wordOf

/-- Precompose the initial edge. -/
def first (f : Edge c a) : Route b a xs → Route b c xs
  | .last g => .last (mul f g)
  | .cons g r => .cons (mul f g) r

/-- Postcompose the terminal edge. -/
def final (g : Edge b d) : {a : C} → {xs : List C} → Route b a xs → Route d a xs
  | _, _, .last f => .last (mul f g)
  | _, _, .cons f r => .cons f (r.final g)

/-- Remove a vertex and compose its two incident edges. -/
def drop : {a : C} → {xs : List C} → Route b a xs → (i : Fin xs.length) →
    Route b a (xs.eraseIdx i.val)
  | _, _, .last _, i => Fin.elim0 i
  | _, _, .cons f r, i => Fin.cases (r.first f) (fun j => .cons f (r.drop j)) i

private lemma first_first (f : Edge c a) (g : Edge d c) (r : Route b a xs) :
    (r.first f).first g = r.first (mul g f) := by
  cases r <;> simp only [first, mult_assoc]

private lemma final_first (f : Edge c a) (g : Edge b d) (r : Route b a xs) :
    (r.first f).final g = (r.final g).first f := by
  cases r <;> simp only [first, final, mult_assoc]

private lemma drop_first (f : Edge c a) (r : Route b a xs) (i : Fin xs.length) :
    (r.first f).drop i = (r.drop i).first f := by
  cases r with
  | last => exact Fin.elim0 i
  | cons g r =>
    cases i using Fin.cases with
    | zero => exact (first_first g f r).symm
    | succ => rfl

private lemma drop_final (g : Edge b d) (r : Route b a xs) (i : Fin xs.length) :
    (r.final g).drop i = (r.drop i).final g := by
  induction r with
  | last => exact Fin.elim0 i
  | cons f r ih =>
    cases i using Fin.cases with
    | zero => exact (final_first f g r).symm
    | succ j => exact congrArg (cons f) (ih j)

private lemma run_drop (r : Route b a xs) (i : Fin xs.length) :
    run (contractVertex C a xs i b) r.wordOf = (r.drop i).wordOf := by
  induction r with
  | last => exact Fin.elim0 i
  | cons f r ih =>
    cases i using Fin.cases with
    | zero =>
      cases r with
      | last g => exact contract_pair f g [] (unitElem (k := k))
      | cons g s => exact contract_pair f g _ s.wordOf
    | succ j =>
      simp only [contractVertex, Fin.cases_succ, wordOf, drop, act_pair, act_id, ih]

/-- Tensor together all edges except the terminal one. -/
def mid : {a : C} → {xs : List C} → Route b a xs → Elem (word (middleFactors C a xs))
  | _, _, .last _ => unitElem
  | _, _, .cons f r => pair f r.mid

/-- Extract the terminal edge. -/
def out : {a : C} → {xs : List C} → Route b a xs → Edge (endObject C a xs) b
  | _, _, .last f => f
  | _, _, .cons _ r => r.out

private lemma mid_final (g : Edge b d) (r : Route b a xs) : (r.final g).mid = r.mid := by
  induction r with
  | last => rfl
  | cons f r ih => exact congrArg (pair f) ih

private lemma out_final (g : Edge b d) (r : Route b a xs) : (r.final g).out = mul r.out g := by
  induction r with
  | last => rfl
  | cons _ _ ih => exact ih

private lemma split (r : Route b a xs) :
    run (appendIso (middleFactors C a xs) [dgHomComplex k (endObject C a xs) b]).hom
      (run (eqToHom (congrArg word (pathFactors_eq_middle C a b xs))) r.wordOf) =
      pair r.mid (pair r.out (unitElem (k := k))) := by
  induction r with
  | last f => exact act_leftUnitor_inv (pair f (unitElem (k := k)))
  | @cons a c xs f r ih =>
    let e := congrArg word (pathFactors_eq_middle C c b xs)
    let T := word [dgHomComplex k (endObject C c xs) b]
    let A := appendIso (middleFactors C c xs) [dgHomComplex k (endObject C c xs) b]
    change run ((𝟙 (dgHomComplex k a c) ⊗ₘ A.hom) ≫ (α_ _ _ T).inv)
      (run (eqToHom (congrArg (dgHomComplex k a c ⊗ ·) e)) (pair f r.wordOf)) = _
    rw [act_eqToHom_pair e, act_comp, act_pair, act_id]
    unfold A e
    rw [ih, act_associator_inv]
    rfl

private lemma weight (r : Route b a xs) : r.wordOf.1 = r.mid.1 + r.out.1 := by
  have h := congrArg Sigma.fst r.split
  change r.wordOf.1 = r.mid.1 + (r.out.1 + 0) at h
  rwa [add_zero] at h

/-- Two families of module maps from the graded pieces of a path tensor agree in every degree if
they agree on the word of every homogeneous route through the given vertices. -/
lemma ext_degree (xs : List C) (T : ℤ → ModuleCat.{u} k)
    (f g : ∀ i, (pathTensor C a xs b).X i ⟶ T i)
    (h : ∀ r : Route b a xs, f r.wordOf.1 r.wordOf.2 = g r.wordOf.1 r.wordOf.2) :
    ∀ i, f i = g i := by
  induction xs generalizing a T with
  | nil =>
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let w : Elem (pathTensor C a [] b) := ⟨i, z⟩
    let t := run (ρ_ (dgHomComplex k a b)).hom w
    have e : (last t).wordOf = w := by
      rw [wordOf, ← act_rightUnitor_inv]
      unfold t
      rw [← act_comp, Iso.hom_inv_id, act_id]
    have h' := h (last t)
    rw [e] at h'
    exact h'
  | cons c xs ih =>
    intro i
    refine mapBifunctor.hom_ext fun p q (hp : p + q = i) =>
      ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    subst i
    let U := dgHomComplex k a c
    let V := pathTensor C c xs b
    let L (s : ℤ) := ModuleCat.ofHom (TensorProduct.mk k (U.X p) (V.X s) x) ≫
      ιTensorObj U V p s _ rfl
    have e := ih (a := c) (fun s => T (p + s)) (fun s => L s ≫ f (p + s))
      (fun s => L s ≫ g (p + s)) (fun r => h (.cons ⟨p, x⟩ r)) q
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) y

end Route

private lemma pair_twist (x : Elem K) (y : Elem L) (p : ℤ) :
    pair x (sign p y) = sign p (pair x y) := by
  let f := (ιTensorObj K L x.1 y.1 _ rfl).hom.comp (TensorProduct.mk k _ _ x.2)
  exact congrArg (Sigma.mk (β := fun i => ↥((K ⊗ L).X i)) _) (map_zsmul_unit f _ y.2)

private lemma run_inv {e : K ≅ L} {x : Elem K} {y : Elem L} (h : run e.hom x = y) :
    run e.inv y = x := by
  rw [← h, ← act_comp, Iso.hom_inv_id, act_id]

private lemma unpack {n : ℕ} (h : (a :: xs).length = n + 1) (f : Edge c a) (r : Route b a xs) :
    run (freePathTensorIso (C := C) (n := n) ⟨a :: xs, h⟩ b (op c)).hom
        (pair r.mid (pair r.out f)) =
      sign ((r.mid.1 + r.out.1) * f.1) (Route.cons f r).wordOf := by
  let A := appendIso (middleFactors C a xs) [dgHomComplex k (endObject C a xs) b]
  let e := congrArg word (pathFactors_eq_middle C a b xs)
  let K := word (middleFactors C a xs)
  let L := dgHomComplex k (endObject C a xs) b
  let S := dgHomComplex k c a
  change run (eqToHom (congrArg (S ⊗ ·) e.symm))
    (run (𝟙 S ⊗ₘ ((𝟙 K ⊗ₘ (ρ_ L).inv) ≫ A.inv))
      (run (β_ (K ⊗ L) S).hom (run (α_ K L S).inv (pair r.mid (pair r.out f))))) = _
  rw [act_associator_inv, act_braiding, act_sign, act_sign, act_pair, act_id, act_comp,
    act_pair, act_id, act_rightUnitor_inv, run_inv r.split, act_eqToHom_pair e.symm,
    ← act_comp, eqToHom_trans]
  rfl

private lemma twist_pair (x : Elem K) (y : Elem L) (p : ℤ) :
    pair (sign p x) y = sign p (pair x y) := by
  let f := (ιTensorObj K L x.1 y.1 _ rfl).hom.comp (TensorProduct.mk k _ _ |>.flip <| y.2)
  exact congrArg (Sigma.mk (β := fun i => ↥((K ⊗ L).X i)) _) (map_zsmul_unit f _ x.2)

private lemma mult_op (f : Edge a b) (g : Edge c a) :
    mul (C := oppositeCategory C) (a := op b) (b := op a) (c := op c) f g =
      sign (f.1 * g.1) (mul g f) := by
  rw [mul_eq g f (add_comm ..)]
  exact congrArg (Sigma.mk (β := fun i => DGHom k i c b) _)
    (dgComp_op k (X := b) (Y := a) (Z := c) f.2 g.2 rfl)

private lemma mult_pair {B : DGCat k} {x y z : B} (f : Edge a b) (g : Edge x y)
    (l : Edge b c) (t : Edge y z) :
    mul (C := tensor C B) (a := (a,x)) (b := (b,y)) (c := (c,z)) (pair f g) (pair l t) =
      sign (g.1 * l.1) (pair (mul f l) (mul g t)) := by
  rw [pair_at (mul f l) (mul g t) (i := f.1 + g.1 + (l.1 + t.1))
    (by change f.1 + l.1 + (g.1 + t.1) = _; omega)]
  have h := dgComp_dgTensorHom k (X := (a,x)) (Y := (b,y)) (Z := (c,z)) f.2 g.2 l.2 t.2 rfl rfl rfl
  simp only [dgTensorHom_def] at h
  exact congrArg (Sigma.mk (β := fun i => DGHom k i (a,x) (c,z)) _) h

/-- In the right module represented by `z`, a homogeneous arrow `f` from `x` to `y` acts on a
homogeneous arrow `g` from `y` to `z` by precomposition, giving `mul f g`. -/
lemma rep_action {B : DGCat k} {x y z : B} (f : Edge x y) (g : Edge y z) :
    applyC ((dgRepresentable k z).dgMap f.1 (X := op y) (Y := op x) f.2) g = mul f g := by
  rw [dgRepresentable_dgMap]
  rw [mul_eq f g (add_comm ..)]
  exact congrArg (Sigma.mk (β := fun i => DGHom k i x z) _) (dgPrecomp_v k z f.2 _ _ rfl g.2)

private lemma scalar_action {B : DGCat k} {R : RightModule k B} (S : ScalarTensorModuleModel K R)
    {X Y : Bᵒᵖ} {p : ℤ} (f : DGHom k p X Y) (m : Elem K) (v : Elem (R.toEnrichedFunctor.obj X)) :
    run (S.valueIso Y).hom (applyC (S.module.toEnrichedFunctor.dgMap p f)
      (run (S.valueIso X).inv (pair m v))) =
    sign (p * m.1) (pair m (applyC (R.toEnrichedFunctor.dgMap p f) v)) := by
  rw [pair_at m (applyC (R.toEnrichedFunctor.dgMap p f) v)
    (i := m.1 + v.1 + p) (add_assoc _ _ _).symm]
  exact congrArg (Sigma.mk (β := fun i => ↥((K ⊗ R.toEnrichedFunctor.obj Y).X i)) _)
    (S.action X Y p _ _ _ _ rfl rfl f m.2 v.2)

private lemma inj_action (n : ℕ) (v : PathVertices C n) {p : ℤ} (a : DGHom k p X Y)
    (z : Elem ((F.free n v).module.toEnrichedFunctor.obj X)) :
    applyC (colAction F n p a) (run (injectPath F n v X) z) =
      run (injectPath F n v Y) (applyC ((F.free n v).module.toEnrichedFunctor.dgMap p a) z) :=
  congrArg (Sigma.mk (β := fun i => ↥((colObj n Y).X i)) _)
    (congrArg (fun f => f z.2) (colAction_inj F n v p a z.1 _ rfl))

variable {x x' y y' : C}

private lemma rep_pair {s t : C} (f : Edge x x') (g : Edge y' y) (l : Edge s x) (u : Edge y t) :
    applyC ((dgRepresentable k (C := enveloping C C) (op s, t)).dgMap (f.1 + g.1)
      (X := moduleIndex C C x (op y)) (Y := moduleIndex C C x' (op y')) (pair f g).2)
      (pair l u) = sign (g.1 * l.1 + f.1 * l.1) (pair (mul l f) (mul g u)) := by
  refine (rep_action (B := enveloping C C) (x := (op x', y')) (y := (op x, y)) (z := (op s, t))
    (pair f g) (pair l u)).trans ?_
  refine (mult_pair (C := oppositeCategory C) (B := C)
    (a := op x') (b := op x) (c := op s) f g l u).trans ?_
  rw [mult_op f l, twist_pair, sign_add]

/-- Include a word with prescribed vertices in the coproduct of all paths. -/
def leg {n : ℕ} (v : PathVertices C n) (x y : C) :
    pathTensor C y v.val x ⟶ diagonalBarTerm C n x (op y) :=
  Sigma.ι (fun w : PathVertices C n => pathTensor C y w.val x) v

private lemma free_action {n : ℕ} (v : PathVertices C n) {p : ℤ}
    (a : DGHom k p (moduleIndex C C x (op y)) (moduleIndex C C x' (op y')))
    (m : Elem (middleComplex v)) (t : Elem ((pathRepresentable v).toEnrichedFunctor.obj
      (moduleIndex C C x (op y)))) :
    applyC (colAction F n p a) (run (leg v x y)
      (run (freePathTensorIso v x (op y)).hom (pair m t))) =
    sign (p * m.1) (run (leg v x' y') (run (freePathTensorIso v x' (op y')).hom
      (pair m (applyC ((pathRepresentable v).toEnrichedFunctor.dgMap p a) t)))) := by
  let X := moduleIndex C C x (op y)
  let Y := moduleIndex C C x' (op y')
  let S := F.free n v
  have eq := inj_action F n v a (run (S.valueIso X).inv (pair m t))
  change applyC (colAction F n p a) (run (((S.valueIso X).hom ≫
    (freePathTensorIso v x (op y)).hom) ≫ leg v x y) (run (S.valueIso X).inv (pair m t))) =
    run (((S.valueIso Y).hom ≫ (freePathTensorIso v x' (op y')).hom) ≫ leg v x' y')
      (applyC (S.module.toEnrichedFunctor.dgMap p a) (run (S.valueIso X).inv (pair m t))) at eq
  rw [Category.assoc, Category.assoc, ← act_comp, Iso.inv_hom_id_assoc, act_comp,
    act_comp (S.valueIso Y).hom, scalar_action S, act_sign, act_comp] at eq
  exact eq

private lemma outer_sign (p q i l t : ℤ) :
    ((i + l) * t + ((p + q) * i + ((q * l + p * l) + (i + (l + p)) * (q + t)))).negOnePow =
      (p * q + p * (t + (i + l))).negOnePow := by
  apply (Int.negOnePow_eq_iff ..).mpr
  exact ⟨i * q + l * q + i * t + l * t, by ring⟩

/-- On an included route word of degree `i`, the column action of `f ⊗ g` precomposes the first
arrow with `g` and postcomposes the last with `f`, with sign `(-1)^(p*q + p*i)` for `p = deg f`
and `q = deg g`. -/
lemma on_word {n : ℕ} (v : PathVertices C n) (r : Route x y v.val)
    (f : Edge x x') (g : Edge y' y) :
    applyC (colAction F n (f.1 + g.1) (X := moduleIndex C C x (op y))
      (Y := moduleIndex C C x' (op y')) (pair f g).2) (run (leg v x y) r.wordOf) =
    sign (f.1 * g.1 + f.1 * r.wordOf.1)
      (run (leg v x' y') ((r.first g).final f).wordOf) := by
  rcases v with ⟨_ | ⟨c, xs⟩, h⟩
  · simp at h
  cases r with
  | cons t r =>
    let v : PathVertices C n := ⟨c :: xs, h⟩
    let a : DGHom k (f.1 + g.1) (moduleIndex C C x (op y)) (moduleIndex C C x' (op y')) :=
      (pair f g).2
    have eq := free_action F v a r.mid (pair r.out t)
    have er : applyC ((pathRepresentable v).toEnrichedFunctor.dgMap (f.1 + g.1) a)
        (pair r.out t) = sign (g.1 * r.out.1 + f.1 * r.out.1)
          (pair (mul r.out f) (mul g t)) := rep_pair f g r.out t
    rw [er, pair_twist, act_sign, act_sign, unpack h t r, act_sign, apply_twist,
      ← r.mid_final f, ← r.out_final f, unpack h (mul g t) (r.final f), act_sign] at eq
    have eh := congrArg (sign ((r.mid.1 + r.out.1) * t.1)) eq
    simp only [Route.mid_final, Route.out_final, twist_twice, sign_add] at eh
    have hs := outer_sign f.1 g.1 r.mid.1 r.out.1 t.1
    have hw : (Route.cons t r).wordOf.1 = t.1 + (r.mid.1 + r.out.1) :=
      congrArg (t.1 + ·) r.weight
    rw [hw]
    exact eh.trans (congrArg (fun u : ℤˣ => (⟨_, u • (run (leg v x' y')
      (Route.cons (mul g t) (r.final f)).wordOf).2⟩ : Elem (diagonalBarTerm C n x' (op y')))) hs)

/-- The `i`th bar face of an included route word in column `n + 1` is the included word obtained
by contracting the route at vertex `i` and deleting that vertex. -/
lemma leg_drop {n : ℕ} (v : PathVertices C (n + 1)) (i : Fin (n + 2))
    (r : Route x y v.val) :
    run (diagonalBarFace C n x (op y) i) (run (leg v x y) r.wordOf) =
      run (leg (deletedVertices C n v i) x y) (r.drop (Fin.cast v.property.symm i)).wordOf := by
  rw [← act_comp]
  simp only [leg, diagonalBarFace, diagonalBarTerm, Sigma.ι_comp_desc, act_comp, Route.run_drop]

/-- Given a free diagonal system, two degree-`p` cochains from a bar column to `K` are equal if
they agree on every route word included from every path summand. -/
lemma word_ext (F : FreeDiagonalSystem C) {n : ℕ} {p : ℤ}
    {U V : Cochain (diagonalBarTerm C n x (op y)) K p}
    (h : ∀ (v : PathVertices C n) (r : Route x y v.val),
      applyC U (run (leg v x y) r.wordOf) = applyC V (run (leg v x y) r.wordOf)) : U = V := by
  apply Cochain.ext
  intro i j e
  subst j
  apply col_ext (X := moduleIndex C C x (op y)) (n := n) F
  intro v
  have eq := Route.ext_degree (a := y) (b := x) v.val (fun i => K.X (i + p))
    (fun i => (leg v x y).f i ≫ U.v i (i + p) rfl)
    (fun i => (leg v x y).f i ≫ V.v i (i + p) rfl)
    (fun r => by
      have e := h v r
      unfold applyC at e
      exact eq_of_heq (Sigma.mk.inj e).2) i
  rw [injectPath, HomologicalComplex.comp_f, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) eq

private lemma pure_face {n : ℕ} (i : Fin (n + 2)) (f : Edge x x') (g : Edge y' y)
    (v : PathVertices C (n + 1)) (r : Route x y v.val) :
    applyC (colAction F n (f.1 + g.1) (X := moduleIndex C C x (op y))
      (Y := moduleIndex C C x' (op y')) (pair f g).2)
      (run (diagonalBarFace C n x (op y) i) (run (leg v x y) r.wordOf)) =
    run (diagonalBarFace C n x' (op y') i)
      (applyC (colAction F (n + 1) (f.1 + g.1) (X := moduleIndex C C x (op y))
        (Y := moduleIndex C C x' (op y')) (pair f g).2) (run (leg v x y) r.wordOf)) := by
  have hw := congrArg Sigma.fst (r.run_drop (Fin.cast v.property.symm i))
  change r.wordOf.1 = _ at hw
  rw [leg_drop, on_word, on_word, act_sign, leg_drop, Route.drop_final, Route.drop_first, hw]

/-- By `dgTensorHom_induction`, a property holds for every degree-`p` arrow between the two
enveloping indices if it is closed under addition and holds for all pure tensors of arrows
`x ⟶ x'` and `y' ⟶ y` of degrees `i` and `j` with `i + j = p`. -/
lemma tensor_induction {p : ℤ} {motive : DGHom k p (moduleIndex C C x (op y))
    (moduleIndex C C x' (op y')) → Prop}
    (pure : ∀ (i j : ℤ) (e : i + j = p) (f : DGHom k i x x') (g : DGHom k j y' y),
      motive (tensorElement (dgHomComplex k x x') (dgHomComplex k y' y) e f g))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (a) : motive a := by
  refine dgTensorHom_induction k (C := Cᵒᵖ) (D := C) (X := (op x', y')) (Y := (op x, y))
    (motive := motive) ?_ add a
  intro i j e f g
  rw [dgTensorHom_def]
  exact pure i j e f g

end Words

open Words in
private lemma face_naturality (n : ℕ) (l : Fin (n + 2)) (p : ℤ) (a : DGHom k p X Y)
    (i j : ℤ) (e : i + p = j) :
    (diagonalBarFace C n X.unop.1.unop (op X.unop.2) l).f i ≫
      (colAction F n p a : Cochain _ _ p).v i j e =
    (colAction F (n + 1) p a : Cochain _ _ p).v i j e ≫
      (diagonalBarFace C n Y.unop.1.unop (op Y.unop.2) l).f j := by
  obtain ⟨⟨⟨x⟩, y⟩⟩ := X
  obtain ⟨⟨⟨x'⟩, y'⟩⟩ := Y
  let U (b : DGHom k p (moduleIndex C C x (op y)) (moduleIndex C C x' (op y'))) :=
    Cochain.mk (F := diagonalBarTerm C (n + 1) x (op y)) (G := diagonalBarTerm C n x' (op y'))
      (n := p) fun r s h => (diagonalBarFace C n x (op y) l).f r ≫
        (colAction F n p b : Cochain _ _ p).v r s h
  let V (b : DGHom k p (moduleIndex C C x (op y)) (moduleIndex C C x' (op y'))) :=
    Cochain.mk (F := diagonalBarTerm C (n + 1) x (op y)) (G := diagonalBarTerm C n x' (op y'))
      (n := p) fun r s h => (colAction F (n + 1) p b : Cochain _ _ p).v r s h ≫
        (diagonalBarFace C n x' (op y') l).f s
  suffices h : U a = V a from congrArg (fun c => c.v i j e) h
  refine tensor_induction (x := x) (x' := x') (y := y) (y' := y') (motive := fun b => U b = V b)
    ?_ ?_ a
  · intro s t h f g
    subst p
    apply word_ext F
    intro v r
    exact pure_face F l (x := x) (x' := x') (y := y) (y' := y') ⟨s, f⟩ ⟨t, g⟩ v r
  · intro b c hb hc
    apply Cochain.ext
    intro r s h
    have hb' := congrArg (fun z => z.v r s h) hb
    have hc' := congrArg (fun z => z.v r s h) hc
    simp only [U, V, Cochain.mk_v, map_add] at hb' hc' ⊢
    rw [Cochain.add_v, Cochain.add_v, Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) hb' hc'

/-- The bar boundary from column `n + 1` to column `n` commutes with the column actions of a
degree-`p` arrow from degree `i` to degree `i + p`. -/
lemma boundary_naturality (n : ℕ) (p : ℤ) (a : DGHom k p X Y)
    (i j : ℤ) (e : i + p = j) :
    (boundary X.unop.1.unop (op X.unop.2) n).f i ≫ (colAction F n p a : Cochain _ _ p).v i j e =
    (colAction F (n + 1) p a : Cochain _ _ p).v i j e ≫
      (boundary Y.unop.1.unop (op Y.unop.2) n).f j := by
  have eq (x : C) (y : Cᵒᵖ) (i : ℤ) : (boundary x y n).f i =
      ∑ l : Fin (n + 2), (-1 : ℤ) ^ l.val • (diagonalBarFace C n x y l).f i := by
    apply ModuleCat.hom_ext
    rw [boundary_f, ModuleCat.hom_sum]
    simp only [ModuleCat.hom_zsmul]
  rw [eq, eq, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, face_naturality]

/-- The alternating boundary as a morphism of modules. -/
def external (F : FreeDiagonalSystem C) (n : ℕ) : column F (n + 1) ⟶ column F n :=
  moduleMap (M := column F (n + 1)) (N := column F n)
    (fun X => boundary X.unop.1.unop (op X.unop.2) n) (by
      intro X Y p a i j e
      rw [column_map, column_map]
      exact boundary_naturality F n p a i j e)

/-- At an enveloping index `X`, the external module differential from column `n + 1` to column
`n` is the bar boundary at the endpoints of `X`. -/
lemma component_external (n : ℕ) (X : (enveloping C C)ᵒᵖ) :
    moduleComponent (external F n) X = boundary X.unop.1.unop (op X.unop.2) n := by
  rw [external, component_moduleMap]
  intro U V p a i j e
  rw [column_map, column_map]
  exact boundary_naturality F n p a i j e

/-- Two module maps out of total degree `r` at `X` agree if they agree on the inclusion of
internal degree `r + n` from every column `n`. -/
lemma total_ext {X : (enveloping C C)ᵒᵖ} {r : ℤ} {M : ModuleCat.{u} k}
    {f g : (totalObj X).X r ⟶ M}
    (h : ∀ (n : ℕ) (z : (colObj n X).X (r + n)),
      f (put X.unop.1.unop (op X.unop.2) n _ r rfl z) =
        g (put X.unop.1.unop (op X.unop.2) n _ r rfl z)) : f = g := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext k
  exact fun n => LinearMap.ext (h n)

/-- The component of the signed action before packaging linearity in the acting arrow. -/
def shifted (F : FreeDiagonalSystem C) (p : ℤ) (a : DGHom k p X Y) :
    Cochain (totalObj X) (totalObj Y) p :=
  Cochain.mk (fun r s e => ModuleCat.ofHom (DirectSum.toModule k ℕ
    (DiagonalValues C Y.unop.1.unop (op Y.unop.2) s) fun n =>
      ((n : ℤ) * p).negOnePow • (includeDiagonal C Y.unop.1.unop (op Y.unop.2) s n).comp
        (((colAction F n p a : Cochain _ _ p).v (r + n) (s + n) (by omega)).hom)))

/-- For `i = r + n`, `s = r + p`, and `j = s + n`, the shifted cochain of a degree-`p`
arrow acts on the column-`n` summand from total degree `r` to `s` by the column action
from internal degree `i` to `j` with sign `(-1)^(n*p)`. -/
lemma shifted_put (n : ℕ) (p : ℤ) (a : DGHom k p X Y) (i r j s : ℤ)
    (hi : r + n = i) (hr : r + p = s) (hj : s + n = j) (z : (colObj n X).X i) :
    ((shifted F p a).v r s hr) (put X.unop.1.unop (op X.unop.2) n i r hi z) =
    ((n : ℤ) * p).negOnePow • put Y.unop.1.unop (op Y.unop.2) n j s hj
      (((colAction F n p a : Cochain _ _ p).v i j (by omega)) z) := by
  subst i j
  exact DirectSum.toModule_lof k (M := fun l : ℕ => ↥((colObj l X).X (r + l)))
    (φ := fun l : ℕ => ((l : ℤ) * p).negOnePow •
      (includeDiagonal C Y.unop.1.unop (op Y.unop.2) s l).comp
        (((colAction F l p a : Cochain _ _ p).v (r + l) (s + l) (by omega)).hom)) n z

/-- `LinearMap.add_apply` on the underlying maps of module morphisms. -/
lemma plus_apply {U V : ModuleCat.{u} k} (f g : U ⟶ V) (z : U) : (f + g) z = f z + g z :=
  LinearMap.add_apply f.hom g.hom z
/-- `LinearMap.smul_apply` on the underlying map of a module morphism. -/
lemma scale_apply {U V : ModuleCat.{u} k} (t : k) (f : U ⟶ V) (z : U) : (t • f) z = t • f z :=
  LinearMap.smul_apply t f.hom z
/-- `LinearMap.smul_apply` for the sign action on module morphisms. -/
lemma sign_apply {U V : ModuleCat.{u} k} (t : ℤˣ) (f : U ⟶ V) (z : U) : (t • f) z = t • f z :=
  LinearMap.smul_apply t f.hom z

/-- The signed action on the direct sum. -/
def totalAction (F : FreeDiagonalSystem C) (p : ℤ) :
    DGHom k p X Y →ₗ[k] DGHom k p (totalObj X) (totalObj Y) where
  toFun := shifted F p
  map_add' a b := by
    apply Cochain.ext
    intro r s h
    apply total_ext (X := X)
    intro n z
    rw [Cochain.add_v, plus_apply, shifted_put F n p _ _ _ (s + n) _ _ _ rfl,
      shifted_put F n p _ _ _ (s + n) _ _ _ rfl, shifted_put F n p _ _ _ (s + n) _ _ _ rfl,
      map_add, Cochain.add_v, plus_apply, map_add, smul_add]
  map_smul' t a := by
    apply Cochain.ext
    intro r s h
    apply total_ext (X := X)
    intro n z
    rw [RingHom.id_apply, Cochain.smul_v, scale_apply,
      shifted_put F n p _ _ _ (s + n) _ _ _ rfl, shifted_put F n p _ _ _ (s + n) _ _ _ rfl,
      map_smul, Cochain.smul_v, scale_apply, map_smul, smul_comm]

/-- For `i = r + n`, `s = r + p`, and `j = s + n`, the total action of a degree-`p` arrow on
a column-`n` vector included in total degree `r` is the column action from internal degree `i`
to `j` followed by inclusion in total degree `s`, with sign `(-1)^(n*p)`. -/
lemma totalAction_put (n : ℕ) (p : ℤ) (a : DGHom k p X Y) (i r j s : ℤ)
    (hi : r + n = i) (hr : r + p = s) (hj : s + n = j) (z : (colObj n X).X i) :
    ((totalAction F p a : Cochain _ _ p).v r s hr)
      (put X.unop.1.unop (op X.unop.2) n i r hi z) =
    ((n : ℤ) * p).negOnePow • put Y.unop.1.unop (op Y.unop.2) n j s hj
      (((colAction F n p a : Cochain _ _ p).v i j (by omega)) z) := by
  exact shifted_put F n p a i r j s hi hr hj z

/-- The degree-zero identity at `X` acts on the total complex by the DG identity of `totalObj X`. -/
lemma totalAction_id (X : (enveloping C C)ᵒᵖ) :
    totalAction F 0 (dgId k X) = dgId k (totalObj X) := by
  apply Cochain.ext
  intro i j e
  obtain rfl : i = j := by omega
  apply total_ext (X := X)
  intro n z
  rw [totalAction_put F n _ _ _ _ (i + n) _ _ _ rfl, mul_zero, Int.negOnePow_zero,
    one_smul, colAction_id, dgId_linearHomComplex, dgId_linearHomComplex]
  rfl

/-- For composable homogeneous arrows of degrees `p` and `q` with `p + q = t`, the total action
of their degree-`t` composite is the DG composite of their total actions. -/
lemma totalAction_comp {p q t : ℤ} (a : DGHom k p X Y) (b : DGHom k q Y Z)
    (h : p + q = t) : totalAction F t (dgComp k a b h) =
      dgComp k (totalAction F p a) (totalAction F q b) h := by
  apply Cochain.ext
  intro r s e
  apply total_ext (X := X)
  intro n z
  rw [totalAction_put F n t _ _ _ (s + n) _ _ _ rfl, colAction_comp,
    dgComp_v k _ _ h (r + n) (r + p + n) (s + n) (by omega) (by omega),
    dgComp_v k _ _ h r (r + p) s rfl (by omega), sign_apply, sign_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    totalAction_put F n p _ _ _ (r + p + n) _ _ _ rfl, map_zsmul_unit, map_zsmul_unit,
    totalAction_put F n q _ _ _ (s + n) _ _ _ rfl, smul_comm ((n : ℤ) * t).negOnePow,
    show ((n : ℤ) * t).negOnePow = ((n : ℤ) * p).negOnePow * ((n : ℤ) * q).negOnePow by
      rw [← h, mul_add, Int.negOnePow_add], mul_smul]

private lemma sign_split (n : ℕ) (p : ℤ) :
    ((n : ℤ) * (p + 1)).negOnePow = ((n : ℤ) * p).negOnePow * (n : ℤ).negOnePow := by
  rw [mul_add, mul_one, Int.negOnePow_add]

private lemma shift_cancel (n : ℕ) (p : ℤ) :
    ((↑(n + 1 : ℕ) : ℤ) * p).negOnePow = -((p + 1).negOnePow * ((n : ℤ) * p).negOnePow) := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Int.negOnePow_add, Int.negOnePow_add,
    Int.negOnePow_one, mul_neg_one, neg_mul, neg_neg, mul_comm]

/-- On an element of total degree `r`, the differential to degree `r + 1` acts by
`diagonalDifferential C x y r`. -/
lemma total_d_apply (x : C) (y : Cᵒᵖ) (r : ℤ) (z : (total x y).X r) :
    (total x y).d r (r + 1) z = diagonalDifferential C x y r z := by
  rw [total_d]
  rfl

private lemma signed_sum {M : Type u} [AddCommGroup M] (n : ℕ) (p : ℤ) (a b c : M) :
    ((↑(n + 1 : ℕ) : ℤ) * (p + 1)).negOnePow • (a + (p + 1).negOnePow • b) =
      ((↑(n + 1 : ℕ) : ℤ) * p).negOnePow • ((-1 : ℤ) ^ (n + 1) • a + c) +
      (p + 1).negOnePow • ((-1 : ℤ) ^ (n + 1) • ((↑(n + 1 : ℕ) : ℤ) * p).negOnePow • b +
        ((n : ℤ) * p).negOnePow • c) := by
  have e (z : M) : (-1 : ℤ) ^ (n + 1) • z = (↑(n + 1 : ℕ) : ℤ).negOnePow • z := by
    change _ = ((↑(n + 1 : ℕ) : ℤ).negOnePow.val : ℤ) • z
    have eq := Int.coe_negOnePow ℤ (↑(n + 1 : ℕ))
    rw [Int.cast_id, Int.natAbs_natCast] at eq
    rw [eq]
  have hneg (t : ℤˣ) (z : M) : (-t) • z = -(t • z) := neg_smul (t : ℤ) z
  rw [sign_split, mul_smul, e, e, smul_add, smul_add, smul_add, smul_add,
    smul_comm (↑(n + 1 : ℕ) : ℤ).negOnePow (p + 1).negOnePow,
    smul_comm ((↑(n + 1 : ℕ) : ℤ) * p).negOnePow (p + 1).negOnePow,
    smul_comm ((↑(n + 1 : ℕ) : ℤ) * p).negOnePow (↑(n + 1 : ℕ) : ℤ).negOnePow b,
    shift_cancel, hneg _ c, mul_smul _ _ c]
  abel

/-- For every homogeneous arrow, acting on the total complex by its DG differential gives the DG
differential of its action on the total complex. -/
lemma totalAction_d (p : ℤ) (a : DGHom k p X Y) :
    totalAction F (p + 1) (dgDifferential k p a) = dgDifferential k p (totalAction F p a) := by
  apply Cochain.ext
  intro r s e
  obtain rfl : r + p + 1 = s := by omega
  apply total_ext (X := X)
  intro n z
  rw [dgDifferential_linearHomComplex, δ_v _ _ rfl _ _ _ _ (r + p) (r + 1) (by omega) rfl,
    plus_apply, sign_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    totalAction_put F n _ _ _ _ (r + p + n + 1) _ _ _ (by omega),
    colAction_d, dgDifferential_linearHomComplex,
    δ_v _ _ rfl _ _ _ _ (r + p + n) (r + n + 1) (by omega) rfl,
    plus_apply, sign_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    totalAction_put F n _ _ _ _ (r + p + n) _ _ _ rfl, map_zsmul_unit, map_add, map_zsmul_unit]
  unfold totalObj
  rw [total_d_apply, total_d_apply]
  cases n with
  | zero =>
    rw [diff_zero, diff_zero, totalAction_put F 0 p _ _ _ (r + p + ↑(0 : ℕ) + 1) _ _ _ (by omega)]
    simp
  | succ n =>
    rw [diff_succ, diff_succ, map_add, map_zsmul,
      totalAction_put F (n + 1) p _ _ _ (r + p + ↑(n + 1 : ℕ) + 1) _ _ _ (by omega),
      totalAction_put F n p _ _ _ (r + p + ↑(n + 1 : ℕ)) _ _ _ (by omega),
      ← ConcreteCategory.comp_apply (f := (boundary _ _ n).f _), boundary_naturality,
      ConcreteCategory.comp_apply]
    exact signed_sum n p _ _ _

/-- The two-sided bar as a DG module over the enveloping category. -/
def bar (F : FreeDiagonalSystem C) : RightModule k (enveloping C C) :=
  ⟨EnrichedFunctor.ofDGMap totalObj (fun {_ _} => totalAction F)
    (fun p a => totalAction_d F p a) (totalAction_id F) (fun a b h => totalAction_comp F a b h)⟩

/-- By `EnrichedFunctor.dgMap_ofDGMap`, the bar acts on every homogeneous arrow by the
signed action of the total complex. -/
lemma bar_map (p : ℤ) (a : DGHom k p X Y) :
    (bar F).toEnrichedFunctor.dgMap p a = totalAction F p a := by
  simp only [bar, EnrichedFunctor.dgMap_ofDGMap]

end MathlibExt.CategoryTheory.DGBar
