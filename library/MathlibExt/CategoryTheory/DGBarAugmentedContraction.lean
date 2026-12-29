/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBarEnvelopingActions

/-!
# The augmented bar contracts at each pair of objects

The augmentation is a morphism of DG modules. Its objectwise section and homotopy insert
an initial identity. These splittings need not respect the action.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels

namespace MathlibExt.CategoryTheory.DGBar

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (x : C) (y : Cᵒᵖ)

open Words
open MathlibExt.Algebra.Homology.HomogeneousTensor hiding act
open MathlibExt.Algebra.Homology.HomogeneousTensor renaming act → run
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels renaming mul_assoc → mult_assoc
set_option backward.isDefEq.respectTransparency false

/-- The longer path with a new vertex at its source. -/
def extend {n : ℕ} (v : PathVertices C n) : PathVertices C (n + 1) :=
  ⟨y.unop :: v.val, by simp [v.property]⟩

/-- Prepend the identity at the source to the tensor word. -/
def prepend (K : Cochains k) : K ⟶ dgHomComplex k y.unop y.unop ⊗ K :=
  (λ_ K).inv ≫ (eId (Cochains k) y.unop ⊗ₘ 𝟙 K)

/-- Insert an initial identity in a bar column. -/
def extra (n : ℕ) : diagonalBarTerm C n x y ⟶ diagonalBarTerm C (n + 1) x y :=
  Sigma.desc (fun v : PathVertices C n =>
    prepend y (pathTensor C y.unop v.val x) ≫ leg (extend y v) x y.unop)

/-- Insert an identity before a single arrow. -/
def extraBase : dgHomComplex k y.unop x ⟶ diagonalBarTerm C 0 x y :=
  (ρ_ (dgHomComplex k y.unop x)).inv ≫ prepend y (pathTensor C y.unop [] x) ≫
    leg (n := 0) ⟨[y.unop], rfl⟩ x y.unop

private lemma prepend_run {K : Cochains k} (z : Elem K) :
    run (prepend y K) z = pair (unit y.unop) z := by
  rw [prepend, act_comp, act_leftUnitor_inv, act_pair, act_id, unit, dgId_def]
  rfl

private lemma extra_run {n : ℕ} (v : PathVertices C n) (r : Route x y.unop v.val) :
    run (extra x y n) (run (leg v x y.unop) r.wordOf) =
      run (leg (extend y v) x y.unop) (Route.cons (unit y.unop) r).wordOf := by
  rw [← act_comp]
  simp only [leg, extra, diagonalBarTerm, Sigma.ι_comp_desc, act_comp, prepend_run]
  rfl

private lemma base_run (f : Edge y.unop x) :
    run (extraBase x y) f = run (leg (n := 0) ⟨[y.unop], rfl⟩ x y.unop)
      (Route.cons (unit y.unop) (.last f)).wordOf := by
  rw [extraBase, act_comp, act_rightUnitor_inv, act_comp]
  exact congrArg (run (leg (n := 0) ⟨[y.unop], rfl⟩ x y.unop))
    (prepend_run y (K := pathTensor C y.unop [] x) (pair f (unitElem (k := k))))

private lemma aug_run {a : C} (f : Edge y.unop a) (g : Edge a x) :
    run (diagonalAugmentationBar C x y) (run (leg (n := 0) ⟨[a], rfl⟩ x y.unop)
      (Route.cons f (.last g)).wordOf) = mul f g := by
  rw [← act_comp]
  simp only [leg, diagonalAugmentationBar, diagonalBarTerm, Sigma.ι_comp_desc]
  change run (contractFirst C y.unop a [] x ≫ (ρ_ (dgHomComplex k y.unop x)).hom)
    (pair f (pair g (unitElem (k := k)))) = _
  rw [act_comp, contractFirst, contract_pair, ← act_rightUnitor_inv, ← act_comp,
    Iso.inv_hom_id, act_id]

private lemma extraBase_augmentation : extraBase x y ≫ diagonalAugmentationBar C x y = 𝟙 _ := by
  ext i z
  have hc := (congrArg (run (diagonalAugmentationBar C x y)) (base_run x y ⟨i, z⟩)).trans
    ((aug_run x y _ _).trans (unit_mul _))
  unfold run at hc
  exact eq_of_heq (Sigma.mk.inj hc).2

private lemma bar_hom_ext {n : ℕ} {K : Cochains k} {f g : diagonalBarTerm C n x y ⟶ K}
    (h : ∀ (v : PathVertices C n) (r : Route x y.unop v.val),
      run f (run (leg v x y.unop) r.wordOf) = run g (run (leg v x y.unop) r.wordOf)) : f = g := by
  apply Sigma.hom_ext
  intro v
  apply HomologicalComplex.Hom.ext
  refine funext (Route.ext_degree (a := y.unop) (b := x) v.val K.X _ _ ?_)
  intro r
  have e := h v r
  unfold run at e
  exact eq_of_heq (Sigma.mk.inj e).2

private lemma extra_first (n : ℕ) : extra x y n ≫ diagonalBarFace C n x y 0 = 𝟙 _ := by
  apply bar_hom_ext
  intro v r
  rw [act_comp, extra_run, leg_drop, act_id]
  have hc : r.first (unit y.unop) = r := by
    generalize v.val = t at r
    cases r <;> simp only [Route.first, unit_mul]
  exact congrArg (fun w => run (leg v x y.unop) w.wordOf) hc

private lemma extra_other (n : ℕ) (i : Fin (n + 2)) :
    extra x y (n + 1) ≫ diagonalBarFace C (n + 1) x y i.succ =
    diagonalBarFace C n x y i ≫ extra x y n := by
  apply bar_hom_ext
  intro v r
  rw [act_comp, act_comp, extra_run, leg_drop, leg_drop, extra_run]
  rfl

private lemma extra_last : extra x y 0 ≫ diagonalBarFace C 0 x y 1 =
    diagonalAugmentationBar C x y ≫ extraBase x y := by
  apply bar_hom_ext
  rintro ⟨_ | ⟨a, xs⟩, h⟩ r <;> simp at h
  subst xs
  cases r with
  | cons f s =>
    cases s with
    | last g =>
      rw [act_comp, act_comp, extra_run, leg_drop, aug_run, base_run]
      rfl

private lemma extra_zero : extra x y 0 ≫ boundary x y 0 + diagonalAugmentationBar C x y ≫
    extraBase x y = 𝟙 _ := by
  simp [boundary, Fin.sum_univ_two, Preadditive.comp_add, extra_first, extra_last]

private lemma extra_succ (n : ℕ) : extra x y (n + 1) ≫ boundary x y (n + 1) +
    boundary x y n ≫ extra x y n = 𝟙 _ := by
  rw [boundary, Fin.sum_univ_succ, boundary, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Fin.val_zero, pow_zero, one_smul,
    extra_first, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Preadditive.comp_neg, extra_other,
    Finset.sum_neg_distrib]
  abel

private lemma total_cases {r : ℤ} {K : ModuleCat.{u} k} {f g : (total x y).X r ⟶ K}
    (h0 : ∀ z, f (put x y 0 r r (by simp) z) = g (put x y 0 r r (by simp) z))
    (hs : ∀ (n : ℕ) (z : (diagonalBarTerm C (n + 1) x y).X (r + ↑(n + 1 : ℕ))),
      f (put x y (n + 1) _ r rfl z) = g (put x y (n + 1) _ r rfl z)) : f = g := by
  apply total_ext (X := moduleIndex C C x y)
  rintro (_ | n)
  · have e (i : ℤ) (hi : r + ↑(0 : ℕ) = i) (z : (diagonalBarTerm C 0 x y).X i) :
        f (put x y 0 i r hi z) = g (put x y 0 i r hi z) := by
      obtain rfl : i = r := by omega
      exact h0 z
    exact e _ rfl
  · exact hs n

private lemma aug_zero (r : ℤ) (z : (diagonalBarTerm C 0 x y).X r) :
    diagonalAugmentation C x y r (put x y 0 r r (by simp) z) =
    (diagonalAugmentationBar C x y).f r z := by
  simp only [diagonalAugmentation, put, includeDiagonal, LinearMap.comp_apply,
    DirectSum.toModule_lof]
  have e (i : ℤ) (hi : i = r) :
      MathlibExt.Algebra.Homology.DGCyclicMixedModels.degreeCast (diagonalBarTerm C 0 x y) hi
        (MathlibExt.Algebra.Homology.DGCyclicMixedModels.degreeCast _ hi.symm z) = z := by
    subst i
    rfl
  rw [e]

/-- The diagonal augmentation kills column `n + 1` in total degree `r`, where the internal degree
is `r + (n + 1)`. -/
lemma aug_succ (n : ℕ) (i r : ℤ) (e : r + ↑(n + 1 : ℕ) = i) (z) :
    diagonalAugmentation C x y r (put x y (n + 1) i r e z) = 0 := by
  simp only [diagonalAugmentation, put, includeDiagonal, LinearMap.comp_apply,
    DirectSum.toModule_lof]
  rfl

/-- The degreewise diagonal augmentation intertwines the total differential from degree `r`
to `r + 1` with the differential on the DG Hom complex from `y.unop` to `x`. -/
lemma aug_comm (r : ℤ) :
    ModuleCat.ofHom (diagonalAugmentation C x y r) ≫ (dgHomComplex k y.unop x).d r (r + 1) =
      (total x y).d r (r + 1) ≫ ModuleCat.ofHom (diagonalAugmentation C x y (r + 1)) := by
  apply total_cases x y
  · intro z
    change (dgHomComplex k y.unop x).d r (r + 1) (diagonalAugmentation C x y r _) =
      diagonalAugmentation C x y (r + 1) ((total x y).d r (r + 1) _)
    rw [aug_zero, total_d_apply, diff_zero, aug_zero, ← ConcreteCategory.comp_apply,
      HomologicalComplex.Hom.comm, ConcreteCategory.comp_apply]
  · intro n z
    change (dgHomComplex k y.unop x).d r (r + 1) (diagonalAugmentation C x y r _) =
      diagonalAugmentation C x y (r + 1) ((total x y).d r (r + 1) _)
    rw [aug_succ, map_zero, total_d_apply, diff_succ, map_add, map_zsmul, aug_succ,
      smul_zero, zero_add]
    cases n with
    | succ n => rw [aug_succ]
    | zero =>
      have h (i : ℤ) (e : r + 1 + ↑(0 : ℕ) = i) (w : (diagonalBarTerm C 1 x y).X i) :
          diagonalAugmentation C x y (r + 1)
            (put x y 0 i (r + 1) e ((boundary x y 0).f i w)) = 0 := by
        obtain rfl : r + 1 = i := by omega
        rw [aug_zero, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
          boundary_augmentation]
        rfl
      exact (h _ (by omega) z).symm

/-- The given augmentation as a cochain map. -/
def aug : total x y ⟶ dgHomComplex k y.unop x :=
  CochainComplex.ofHom (fun r => ModuleCat.ofHom (diagonalAugmentation C x y r)) (aug_comm x y)

/-- The linear splitting in column zero is a map of complexes. -/
def sectionMap : dgHomComplex k y.unop x ⟶ total x y :=
  CochainComplex.ofHom (fun r => (extraBase x y).f r ≫
    ModuleCat.ofHom (put x y 0 r r (by simp))) (by
      intro r
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (total x y).d r (r + 1) (put x y 0 r r (by simp) ((extraBase x y).f r z)) =
        put x y 0 (r + 1) (r + 1) (by simp)
          ((extraBase x y).f (r + 1) ((dgHomComplex k y.unop x).d _ _ z))
      rw [total_d_apply, diff_zero, ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm,
        ConcreteCategory.comp_apply])

/-- Inserting a vertex decreases total degree by one without changing internal degree. -/
def insertHomotopy : Cochain (total x y) (total x y) (-1) :=
  Cochain.mk fun r s h => ModuleCat.ofHom (DirectSum.toModule k ℕ (DiagonalValues C x y s)
    fun n : ℕ => (put x y (n + 1) (r + n) s (by omega)).comp ((extra x y n).f (r + n)).hom)

private lemma insert_put (n : ℕ) (i r s : ℤ) (e : r + n = i) (h : r + -1 = s) (z) :
    (insertHomotopy x y).v r s h (put x y n i r e z) =
    put x y (n + 1) i s (by omega) ((extra x y n).f i z) := by
  subst i
  exact DirectSum.toModule_lof k
    (M := fun l : ℕ => ↥((diagonalBarTerm C l x y).X (r + l)))
    (φ := fun l : ℕ =>
      (put x y (l + 1) (r + l) s (by omega)).comp ((extra x y l).f (r + l)).hom) n z

private lemma insertion_d (n : ℕ) (i r s : ℤ) (e : r + n = i) (h : r + -1 = s) (z) :
    (total x y).d s r ((insertHomotopy x y).v r s h (put x y n i r e z)) =
    (-1 : ℤ) ^ (n + 1) • put x y (n + 1) (i + 1) r (by omega)
      ((extra x y n).f (i + 1) ((diagonalBarTerm C n x y).d i (i + 1) z)) +
    put x y n i r e ((boundary x y n).f i ((extra x y n).f i z)) := by
  obtain rfl : s + 1 = r := by omega
  rw [insert_put, total_d_apply, diff_succ,
    ← ConcreteCategory.comp_apply (f := (extra x y n).f i), (extra x y n).comm,
    ConcreteCategory.comp_apply]

private lemma insert_identity (n : ℕ) (i : ℤ) (z : (diagonalBarTerm C (n + 1) x y).X i) :
    (boundary x y (n + 1)).f i ((extra x y (n + 1)).f i z) +
      (extra x y n).f i ((boundary x y n).f i z) = z := by
  have h := congrArg (fun f => f.f i) (extra_succ x y n)
  rw [← HomologicalComplex.eval_map, Functor.map_add] at h
  exact congrArg (fun f => f z) h

private lemma insert_identity_zero (i : ℤ) (z : (diagonalBarTerm C 0 x y).X i) :
    (boundary x y 0).f i ((extra x y 0).f i z) +
      (extraBase x y).f i ((diagonalAugmentationBar C x y).f i z) = z := by
  have h := congrArg (fun f => f.f i) (extra_zero x y)
  rw [← HomologicalComplex.eval_map, Functor.map_add] at h
  exact congrArg (fun f => f z) h

private lemma contraction : ∃ s : dgHomComplex k y.unop x ⟶ total x y,
    s ≫ aug x y = 𝟙 _ ∧ Nonempty (Homotopy (𝟙 _) (aug x y ≫ s)) := by
  refine ⟨sectionMap x y, ?_, ⟨(Cochain.equivHomotopy _ _).symm ⟨insertHomotopy x y, ?_⟩⟩⟩
  · ext i z
    exact (aug_zero x y i ((extraBase x y).f i z)).trans
      (congrArg (fun f => f.f i z) (extraBase_augmentation x y))
  · apply Cochain.ext
    intro r s e
    obtain rfl : r = s := by omega
    rw [Cochain.add_v, δ_v _ _ (by decide) _ _ _ _ (r - 1) (r + 1) rfl rfl,
      Int.negOnePow_zero, one_smul]
    apply total_cases x y
    · intro z
      rw [plus_apply, plus_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        insertion_d, total_d_apply, diff_zero, insert_put]
      change put x y 0 r r (by simp) z = _ + put x y 0 r r (by simp)
        ((extraBase x y).f r (diagonalAugmentation C x y r (put x y 0 r r (by simp) z)))
      rw [aug_zero, show (-1 : ℤ) ^ (0 + 1 : ℕ) = -1 by decide, neg_one_smul]
      have hz := congrArg (put x y 0 r r (by simp)) (insert_identity_zero x y r z).symm
      rw [map_add] at hz
      exact hz.trans (by abel)
    · intro n z
      rw [plus_apply, plus_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        insertion_d, total_d_apply, diff_succ, map_add, map_zsmul, insert_put, insert_put]
      change put x y (n + 1) _ r rfl z = _ + put x y 0 r r (by simp)
        ((extraBase x y).f r (diagonalAugmentation C x y r (put x y (n + 1) _ r rfl z)))
      rw [aug_succ, map_zero, map_zero, add_zero, pow_succ, mul_neg_one, neg_smul,
        add_add_add_comm, neg_add_cancel, zero_add]
      have hz := congrArg (put x y (n + 1) _ r rfl) (insert_identity x y n _ z).symm
      rw [map_add] at hz
      exact hz

variable (D : EnvelopingModuleModel (diagonal C)) (F : FreeDiagonalSystem C)

private lemma move_action {K K' L L' : Cochains k} (e : K = K') (e' : L = L')
    {p : ℤ} (f : DGHom k p K L) (g : DGHom k p K' L') (h : HEq f g) (z : Elem K') :
    applyC f (run (eqToIso e).inv z) = run (eqToIso e').inv (applyC g z) := by
  subst K' L'
  cases eq_of_heq h
  rfl

private lemma apply_composite {K L M : Cochains k} {p q : ℤ}
    (f : DGHom k p K L) (g : DGHom k q L M) (z : Elem K) :
    applyC (dgComp k f g rfl) z = sign (p * q) (applyC g (applyC f z)) := by
  have e (i : ℤ) (h : z.1 + (p + q) = i) : applyC (dgComp k f g rfl) z =
      ⟨i, (dgComp k f g rfl : Cochain K M (p + q)).v z.1 i h z.2⟩ := by subst i; rfl
  rw [e _ (add_assoc _ _ _).symm, dgComp_v k f g rfl z.1 (z.1 + p) _ rfl rfl]
  rfl

private lemma post_action {x x' y : C} (f : Edge x x') (z : Edge y x) :
    applyC (dgPostcomp k (op y) f.1 f.2) z = sign (z.1 * f.1) (mul z f) :=
  congrArg (Sigma.mk (β := fun i => DGHom k i y x') _) (dgPostcomp_v k y f.2 _ _ rfl z.2)

private lemma diag_action {x x' y y' : C} (f : Edge x x') (g : Edge y' y) (z : Edge y x) :
    applyC (D.module.toEnrichedFunctor.dgMap (f.1 + g.1)
      (X := moduleIndex C C x (op y)) (Y := moduleIndex C C x' (op y')) (pair f g).2)
        (run (diagonalValueIso D x (op y)).inv z) =
    sign (f.1 * g.1 + f.1 * z.1) (run (diagonalValueIso D x' (op y')).inv
      (mul g (mul z f))) := by
  have he := D.action_eq x x' (op y) (op y') f.1 g.1 _ f.2 g.2 rfl
  let e (a b : C) : D.module.toEnrichedFunctor.obj (moduleIndex C C a (op b)) =
      dgHomComplex k b a := by rw [D.value_eq]; rfl
  refine (move_action (e x y) (e x' y') _ _ he z).trans ?_
  change run (diagonalValueIso D x' (op y')).inv
    (applyC (dgComp k (DGFunctor.dgApp k f.1 (op y) ((dgYoneda k).dgMap f.1 f.2))
      ((dgRepresentable k x').dgMap (X := op y) (Y := op y') g.1 g.2) rfl) z) = _
  erw [dgYoneda_dgMap, dgApp_dgPostcompHom k f.2 (op y), apply_composite, post_action, apply_twist,
    rep_action g (mul z f), sign_add, act_sign, mul_comm z.1 f.1]

private lemma aug_natural {x x' y y' : C} {p : ℤ}
    (a : DGHom k p (moduleIndex C C x (op y)) (moduleIndex C C x' (op y')))
    (i j : ℤ) (e : i + p = j) :
    (diagonalAugmentationBar C x (op y) ≫ (diagonalValueIso D x (op y)).inv).f i ≫
      (D.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e =
    (colAction F 0 p a : Cochain _ _ p).v i j e ≫
      (diagonalAugmentationBar C x' (op y') ≫ (diagonalValueIso D x' (op y')).inv).f j := by
  induction a using tensor_induction (x := x) (x' := x') (y := y) (y' := y') with
  | add a b ha hb =>
    rw [map_add, map_add, Cochain.add_v, Cochain.add_v, Preadditive.comp_add, Preadditive.add_comp,
      ha, hb]
  | pure s t h f g =>
    subst p
    let u : Edge x x' := ⟨s, f⟩
    let w : Edge y' y := ⟨t, g⟩
    let b : DGHom k (s + t) (moduleIndex C C x (op y)) (moduleIndex C C x' (op y')) := (pair u w).2
    let ε (c d : C) := diagonalAugmentationBar C c (op d) ≫ (diagonalValueIso D c (op d)).inv
    let U : Cochain (diagonalBarTerm C 0 x (op y))
        (D.module.toEnrichedFunctor.obj (moduleIndex C C x' (op y'))) (s + t) :=
      Cochain.mk fun i j e => (ε x y).f i ≫ (D.module.toEnrichedFunctor.dgMap _ b :
        Cochain _ _ (s + t)).v i j e
    let V : Cochain (diagonalBarTerm C 0 x (op y))
        (D.module.toEnrichedFunctor.obj (moduleIndex C C x' (op y'))) (s + t) :=
      Cochain.mk fun i j e => (colAction F 0 _ b : Cochain _ _ (s + t)).v i j e ≫ (ε x' y').f j
    suffices h : U = V from congrArg (fun z => z.v i j e) h
    apply word_ext F
    rintro ⟨_ | ⟨c, xs⟩, hc⟩ r
    · simp at hc
    have hxs : xs = [] := by simpa using hc
    subst xs
    cases r with
    | cons l r =>
      cases r with
      | last m =>
        let v : PathVertices C 0 := ⟨[c], rfl⟩
        let z := (Route.cons l (.last m)).wordOf
        change applyC (D.module.toEnrichedFunctor.dgMap _ b) (run (ε x y) (run (leg v x y) z)) =
          run (ε x' y') (applyC (colAction F 0 _ b) (run (leg v x y) z))
        unfold ε b z v
        rw [act_comp, act_comp, aug_run, diag_action D u w, on_word F _ _ u w,
          act_sign, act_sign]
        change _ = sign (u.1 * w.1 + u.1 * (l.1 + (m.1 + 0)))
          (run _ (run _ (run _ (Route.cons (mul w l) (.last (mul m u))).wordOf)))
        rw [aug_run, add_zero, mult_assoc l m u, mult_assoc w l (mul m u)]
        rfl

/-- The augmentation at an enveloping index. -/
def augAt (D : EnvelopingModuleModel (diagonal C)) (X : (enveloping C C)ᵒᵖ) :
    totalObj X ⟶ D.module.toEnrichedFunctor.obj X :=
  aug X.unop.1.unop (op X.unop.2) ≫ (diagonalValueIso D X.unop.1.unop (op X.unop.2)).inv

private lemma augAt_zero (r : ℤ) (z) :
    (augAt D (moduleIndex C C x y)).f r (put x y 0 r r (by simp) z) =
      (diagonalAugmentationBar C x y ≫ (diagonalValueIso D x y).inv).f r z :=
  congrArg ((diagonalValueIso D x y).inv.f r) (aug_zero x y r z)

private lemma augAt_succ (n : ℕ) (i r : ℤ) (e : r + ↑(n + 1 : ℕ) = i) (z) :
    (augAt D (moduleIndex C C x y)).f r (put x y (n + 1) i r e z) = 0 :=
  (congrArg ((diagonalValueIso D x y).inv.f r) (aug_succ x y n i r e z)).trans (map_zero _)

/-- For a diagonal model `D` and a free diagonal system `F`, the objectwise augmentation
intertwines the bar and diagonal actions of every degree-`p` arrow from degree `i` to
degree `i + p`. -/
lemma augmentation_natural {X Y : (enveloping C C)ᵒᵖ} (p : ℤ) (a : DGHom k p X Y)
    (i j : ℤ) (e : i + p = j) :
    (augAt D X).f i ≫ (D.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e =
      ((bar F).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫ (augAt D Y).f j := by
  obtain ⟨⟨⟨x⟩, y⟩⟩ := X
  obtain ⟨⟨⟨x'⟩, y'⟩⟩ := Y
  rw [bar_map]
  apply total_cases x (op y)
  · intro z
    erw [ConcreteCategory.comp_apply (g := (augAt D _).f j), ConcreteCategory.comp_apply,
      augAt_zero x (op y) D,
      totalAction_put F 0 p a i i j j (by simp) e (by simp),
      show ((↑(0 : ℕ) : ℤ) * p).negOnePow = 1 by simp, one_smul, augAt_zero x' (op y') D]
    exact congrArg (fun f => f z) (aug_natural D F (x := x) (x' := x') (y := y) (y' := y') a i j e)
  · intro n z
    erw [ConcreteCategory.comp_apply (g := (augAt D _).f j), ConcreteCategory.comp_apply,
      augAt_succ x (op y) D, map_zero,
      totalAction_put F (n + 1) p a _ i (j + ↑(n + 1 : ℕ)) j rfl e rfl, map_zsmul_unit,
      augAt_succ x' (op y') D, smul_zero]

/-- The augmentation takes values in the specified diagonal module. -/
def augmentation (D : EnvelopingModuleModel (diagonal C)) (F : FreeDiagonalSystem C) :
    bar F ⟶ D.module :=
  moduleMap (M := bar F) (N := D.module) (augAt D) (fun p a => augmentation_natural D F p a)

/-- At `(x, y)` the module augmentation is the cochain map `aug x y` followed by the inverse of
the diagonal value isomorphism. -/
lemma component_augmentation : moduleComponent (augmentation D F) (moduleIndex C C x y) =
    aug x y ≫ (diagonalValueIso D x y).inv := by
  rw [augmentation, component_moduleMap]
  rfl

/-- For any diagonal module model `D` and free diagonal system `F`, the bar augmentation is an
objectwise quasi-isomorphism and is surjective in every degree at every object. -/
lemma trivialFibration : IsModuleTrivialFibration (augmentation D F) := by
  intro X
  let x := X.unop.1.unop
  let y := op X.unop.2
  change QuasiIso (moduleComponent (augmentation D F) (moduleIndex C C x y)) ∧
    ∀ i, Function.Surjective ((moduleComponent (augmentation D F) (moduleIndex C C x y)).f i)
  rw [component_augmentation]
  obtain ⟨s, hs, ⟨H⟩⟩ := contraction x y
  let e : HomotopyEquiv (total x y) (dgHomComplex k y.unop x) :=
    ⟨aug x y, s, H.symm, by rw [hs]⟩
  have : QuasiIso (aug x y) := e.quasiIso_hom
  refine ⟨inferInstance, fun i z => ⟨((diagonalValueIso D x y).hom ≫ s).f i z, ?_⟩⟩
  have h : ((diagonalValueIso D x y).hom ≫ s) ≫ (aug x y ≫ (diagonalValueIso D x y).inv) =
      𝟙 _ := by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, Iso.hom_inv_id]
  exact congrArg (fun f => f.f i z) h

end MathlibExt.CategoryTheory.DGBar
