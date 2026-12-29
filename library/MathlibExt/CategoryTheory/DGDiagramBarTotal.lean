/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGDiagramBarFaces
public import MathlibExt.CategoryTheory.DGPrescribedDifferentialLift
import MathlibExt.CategoryTheory.DGModuleStablePart

/-!
# The direct-sum total module of the diagram bar

For a diagram of right DG modules over a field, a length `n` generator in total degree `r`
carries a coefficient in degree `r + n`.
The internal differential and homogeneous action have the signs of this shift. The
remaining differential is the alternating sum of all faces, with identities retained.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels MathlibExt.CategoryTheory.DGModuleCochain
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BasedChain
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open CochainComplex.HomComplex

universe u

namespace MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BarTotal

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

variable {k : Type u} [Field k] {C : DGCat k} {J : Type u} [Category.{u} J]
variable (D : J ⥤ RightModule k C) {i i' j j' : J} {n : ℕ} {x y z : Cᵒᵖ} {p q : ℤ}

/-- The coefficient complex at the starting object. -/
abbrev coeff (i : J) (x : Cᵒᵖ) := (D.obj i).toEnrichedFunctor.obj x

/-- The actual double direct sum in a fixed total degree. -/
abbrev term (j : J) (x : Cᵒᵖ) (r : ℤ) := ModuleCat.of k (BarValues D j x r)

/-- For a based path of length `n` and `s = r + n`, transport a degree-`s` coefficient
along the initial arrow and include it in the path summand of total degree `r`. -/
def via (c : BasedChain i n j) (x : Cᵒᵖ) (s r : ℤ) (h : s = r + n) :
    (coeff D i x).X s ⟶ term D j x r := by
  subst s
  exact (moduleComponent (D.map c.start) x).f _ ≫ ModuleCat.ofHom (includeBar D j x r n c.path)

/-- For a length-`n` path with coefficient degree `s = r + n`, precomposing its initial arrow
transports the degree-`s` coefficient before inclusion in total degree `r`. -/
theorem via_pre (c : BasedChain i n j) (a : i' ⟶ i) (x : Cᵒᵖ) (s r : ℤ) (h : s = r + n) :
    via D (c.pre a) x s r h = (moduleComponent (D.map a) x).f s ≫ via D c x s r h := by
  subst s
  simp only [via, pre, D.map_comp, moduleComponent_comp, HomologicalComplex.comp_f, Category.assoc]

private theorem via_base (c : BarChain J n j) (x : Cᵒᵖ) (r : ℤ) :
    via D (base c) x (r + n) r rfl = ModuleCat.ofHom (includeBar D j x r n c) := by
  have h : moduleComponent (𝟙 (D.obj (c.sequence.obj 0))) x = 𝟙 _ :=
    (moduleEvaluationFunctor x).map_id _
  simp only [via, base, D.map_id, h, HomologicalComplex.id_f, Category.id_comp]

/-- Two linear maps from a total term agree if their restrictions to the summands for every
length and every path agree. -/
theorem hom_ext {x : Cᵒᵖ} {r : ℤ} {A : ModuleCat.{u} k} {f g : term D j x r ⟶ A}
    (h : ∀ (n : ℕ) (c : BarChain J n j),
      via D (base c) x (r + n) r rfl ≫ f = via D (base c) x (r + n) r rfl ≫ g) : f = g := by
  classical
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext k fun n => DirectSum.linearMap_ext k fun c => ?_
  have e := h n c
  rw [via_base] at e
  exact congrArg ModuleCat.Hom.hom e

/-- Define a map from total degree `r` to a fixed module by giving a map into it
from the initial coefficient of every length-`n` path in each degree `s = r + n`. -/
def desc (j : J) (x : Cᵒᵖ) (r : ℤ) {A : ModuleCat.{u} k}
    (f : ∀ (n : ℕ) (c : BarChain J n j) (s : ℤ), s = r + n →
      ((coeff D (c.sequence.obj 0) x).X s ⟶ A)) : term D j x r ⟶ A := by
  classical
  exact ModuleCat.ofHom (DirectSum.toModule k ℕ A fun n =>
    DirectSum.toModule k (BarChain J n j) A fun c => (f n c _ rfl).hom)

/-- Given maps from every path summand into a common module, the induced map restricts on a
length-`n` path in total degree `r` to the specified map in degree `s = r + n`. -/
theorem via_desc (c : BarChain J n j) (x : Cᵒᵖ) (s r : ℤ) (h : s = r + n)
    {A : ModuleCat.{u} k} (f : ∀ (m : ℕ) (d : BarChain J m j) (t : ℤ), t = r + m →
      ((coeff D (d.sequence.obj 0) x).X t ⟶ A)) :
    via D (base c) x s r h ≫ desc D j x r f = f n c s h := by
  subst s
  rw [via_base]
  apply ModuleCat.hom_ext
  ext z
  simp only [desc, ModuleCat.hom_comp, ModuleCat.hom_ofHom, includeBar,
    LinearMap.comp_apply, DirectSum.toModule_lof]

/-- On a length-`n` path with coefficient degree `s = r + n`, map to total degree `r + 1`
by the internal differential with sign `(-1)^n`, adding the alternating sum of faces
when `n` is positive. -/
def differentialTerm (x : Cᵒᵖ) (r : ℤ) : ∀ (n : ℕ) (c : BarChain J n j)
    (s : ℤ), s = r + n → ((coeff D (c.sequence.obj 0) x).X s ⟶ term D j x (r + 1))
  | 0, c, s, h =>
    (coeff D (c.sequence.obj 0) x).d s (s + 1) ≫ via D (base c) x (s + 1) (r + 1) (by omega)
  | n + 1, c, s, h =>
    ((n : ℤ) + 1).negOnePow • ((coeff D (c.sequence.obj 0) x).d s (s + 1) ≫
      via D (base c) x (s + 1) (r + 1) (by omega)) +
      ∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • via D ((base c).face t) x s (r + 1) (by omega)

/-- The sum of the differential maps on the individual paths. -/
def diff (j : J) (x : Cᵒᵖ) (r : ℤ) : term D j x r ⟶ term D j x (r + 1) :=
  desc D j x r (differentialTerm D x r)

private lemma via_diff_zero (c : BasedChain i 0 j) (x : Cᵒᵖ) (s r : ℤ) (h : s = r + (0 : ℕ)) :
    via D c x s r h ≫ diff D j x r = (coeff D i x).d s (s + 1) ≫
      via D c x (s + 1) (r + 1) (by omega) := by
  conv_lhs => rw [← pre_base c, via_pre, Category.assoc, diff, via_desc, differentialTerm]
  rw [← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc, ← via_pre, pre_base]

private lemma via_diff_succ (c : BasedChain i (n + 1) j) (x : Cᵒᵖ) (s r : ℤ)
    (h : s = r + ↑(n + 1)) :
    via D c x s r h ≫ diff D j x r =
      ((n : ℤ) + 1).negOnePow • ((coeff D i x).d s (s + 1) ≫
        via D c x (s + 1) (r + 1) (by omega)) +
      ∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • via D (c.face t) x s (r + 1) (by omega) := by
  conv_lhs => rw [← pre_base c, via_pre, Category.assoc, diff, via_desc, differentialTerm]
  rw [comp_add, Linear.comp_units_smul, ← Category.assoc, HomologicalComplex.Hom.comm,
    Category.assoc, ← via_pre, pre_base, comp_sum]
  simp only [comp_zsmul, ← via_pre, ← face_pre, pre_base]

/-- In the bar of a diagram of right DG modules over a field, consecutive total differentials
compose to zero at every object and degree. -/
lemma diff_sq (j : J) (x : Cᵒᵖ) (r : ℤ) : diff D j x r ≫ diff D j x (r + 1) = 0 := by
  refine hom_ext D fun n c => ?_
  rw [← Category.assoc, comp_zero]
  cases n with
  | zero =>
    rw [via_diff_zero, Category.assoc, via_diff_zero, HomologicalComplex.d_comp_d_assoc, zero_comp]
  | succ n =>
    rw [via_diff_succ, add_comp, Linear.units_smul_comp, Category.assoc, via_diff_succ,
      comp_add, Linear.comp_units_smul, HomologicalComplex.d_comp_d_assoc, zero_comp,
      smul_zero, zero_add, comp_sum, sum_comp]
    cases n with
    | zero =>
      simp only [zsmul_comp, via_diff_zero, comp_zsmul, Nat.cast_zero, zero_add,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_add_cancel]
    | succ n =>
      simp only [zsmul_comp, via_diff_succ, smul_add, Finset.sum_add_distrib]
      have sign : ((↑(n + 1 : ℕ) : ℤ) + 1).negOnePow = -((n : ℤ) + 1).negOnePow := by
        rw [Nat.cast_succ, Int.negOnePow_succ]
      rw [sum_face_face (base c) (fun b => via D b x (r + ↑(n + 2)) (r + 1 + 1) (by omega)),
        add_zero, sign, Units.neg_smul]
      simp only [comp_zsmul, Finset.smul_sum, smul_comm (_ : ℤˣ) (_ : ℤ), neg_add_cancel]

/-- The underlying cochain complex with the alternating face differential. -/
def total (j : J) (x : Cᵒᵖ) : Cochains k :=
  CochainComplex.of (term D j x) (diff D j x) (diff_sq D j x)

/-- On a length-zero path with coefficient degree equal to total degree, the total
differential acts by the coefficient differential. -/
theorem via_d_zero (c : BasedChain i 0 j) (x : Cᵒᵖ) (s r : ℤ) (h : s = r + (0 : ℕ)) :
    via D c x s r h ≫ (total D j x).d r (r + 1) = (coeff D i x).d s (s + 1) ≫
      via D c x (s + 1) (r + 1) (by omega) := by
  unfold total CochainComplex.of
  dsimp only
  rw [CochainComplex.of_d, via_diff_zero]

/-- On a length-`n + 1` path in total degree `r`, the differential on coefficients of degree
`r + (n + 1)` is the internal differential with sign `(-1)^(n+1)` plus the alternating sum of
the faces. -/
theorem via_d_succ (c : BasedChain i (n + 1) j) (x : Cᵒᵖ) (s r : ℤ)
    (h : s = r + ↑(n + 1)) :
    via D c x s r h ≫ (total D j x).d r (r + 1) =
      ((n : ℤ) + 1).negOnePow • ((coeff D i x).d s (s + 1) ≫
        via D c x (s + 1) (r + 1) (by omega)) +
      ∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • via D (c.face t) x s (r + 1) (by omega) := by
  unfold total CochainComplex.of
  dsimp only
  rw [CochainComplex.of_d, via_diff_succ]

/-- The action of a degree-`p` arrow on the coefficient module at `i` from degree `s`
to degree `t`, where `s + p = t`. -/
abbrev action (i : J) (a : DGHom k p x y) (s t : ℤ) (h : s + p = t) :=
  ((D.obj i).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v s t h

/-- For `r + p = r'`, act from total degree `r` to `r'` by the degree-`p` arrow,
multiplying the coefficient action on each length-`n` summand by `(-1)^(p * n)`. -/
def act (j : J) (a : DGHom k p x y) (r r' : ℤ) (h : r + p = r') :
    term D j x r ⟶ term D j y r' :=
  desc D j x r fun n c s hs => (p * n).negOnePow •
    (action D (c.sequence.obj 0) a s (s + p) rfl ≫ via D (base c) y (s + p) r' (by omega))

/-- On a length-`n` path with coefficient degree `s = r + n`, a degree-`p` arrow acts from
`r` to `r + p` by the coefficient action from `s` to `s + p` with sign `(-1)^(p * n)`. -/
theorem via_act (c : BasedChain i n j) (a : DGHom k p x y) (r r' : ℤ) (h : r + p = r')
    (s t : ℤ) (hs : s = r + n) (ht : s + p = t) :
    via D c x s r hs ≫ act D j a r r' h = (p * n).negOnePow •
      (action D i a s t ht ≫ via D c y t r' (by omega)) := by
  subst t
  conv_lhs => rw [← pre_base c, via_pre, Category.assoc, act, via_desc]
  rw [Linear.comp_units_smul, ← Category.assoc, action, ← moduleComponent_dgMap,
    Category.assoc, ← via_pre, pre_base]

/-- In total degrees `r` and `r + p`, the action of a sum of degree-`p` arrows is the sum of
their actions. -/
lemma act_add (j : J) (a b : DGHom k p x y) (r r' : ℤ) (h : r + p = r') :
    act D j (a + b) r r' h = act D j a r r' h + act D j b r r' h := by
  refine hom_ext D fun n c => ?_
  rw [comp_add, via_act D _ (a + b) _ _ _ _ _ rfl rfl,
    via_act D _ a _ _ _ _ _ rfl rfl, via_act D _ b _ _ _ _ _ rfl rfl]
  have e : action D (c.sequence.obj 0) (a + b) (r + ↑n) (r + ↑n + p) rfl =
      action D (c.sequence.obj 0) a _ _ rfl + action D (c.sequence.obj 0) b _ _ rfl := by
    unfold action
    rw [map_add]
    rfl
  rw [e, add_comp, smul_add]

/-- In total degrees `r` and `r + p`, scaling a degree-`p` arrow by a field element scales its
action by that element. -/
lemma act_smul (j : J) (a : DGHom k p x y) (l : k) (r r' : ℤ) (h : r + p = r') :
    act D j (l • a) r r' h = l • act D j a r r' h := by
  refine hom_ext D fun n c => ?_
  rw [Linear.comp_smul, via_act D _ (l • a) _ _ _ _ _ rfl rfl,
    via_act D _ a _ _ _ _ _ rfl rfl]
  have e : action D (c.sequence.obj 0) (l • a) (r + ↑n) (r + ↑n + p) rfl =
      l • action D (c.sequence.obj 0) a _ _ rfl := by
    unfold action
    rw [map_smul]
    rfl
  rw [e, Linear.smul_comp, smul_comm]

/-- The graded action on the total complex, linear in the homogeneous arrow. -/
def actMap (j : J) (x y : Cᵒᵖ) (p : ℤ) :
    DGHom k p x y →ₗ[k] DGHom k p (total D j x) (total D j y) where
  toFun a := (Cochain.mk (act D j a) : Cochain (total D j x) (total D j y) p)
  map_add' a b := Cochain.ext _ _ (act_add D j a b)
  map_smul' l a := Cochain.ext _ _ (act_smul D j a l)

private theorem actMap_v (j : J) (a : DGHom k p x y) (r s : ℤ) (h : r + p = s) :
    (actMap D j x y p a : Cochain _ _ p).v r s h = act D j a r s h := rfl

/-- The action of the DG identity at any object is the identity on its bar complex. -/
lemma actMap_id (j : J) (x : Cᵒᵖ) : actMap D j x x 0 (dgId k x) = dgId k (total D j x) := by
  refine Cochain.ext _ _ fun r s h => ?_
  have hs : s = r := by omega
  subst hs
  rw [actMap_v, dgId_linearHomComplex, Cochain.ofHom_v, HomologicalComplex.id_f]
  refine hom_ext D fun n c => ?_
  rw [via_act D _ _ _ _ _ _ (s + n) rfl (add_zero _), action,
    EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex, Cochain.ofHom_v, HomologicalComplex.id_f,
    zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp]
  exact (Category.comp_id _).symm

/-- For composable homogeneous arrows of degrees `p` and `q`, the action of their composite in
degree `p + q` is the DG composite of their actions. -/
lemma actMap_comp (j : J) (a : DGHom k p x y) (b : DGHom k q y z) {m : ℤ} (h : p + q = m) :
    actMap D j x z m (dgComp k a b h) = dgComp k (actMap D j x y p a) (actMap D j y z q b) h := by
  subst m
  refine Cochain.ext _ _ fun r s hrs => ?_
  rw [actMap_v, dgComp_v k _ _ rfl r (r + p) s rfl (by omega), actMap_v, actMap_v]
  refine hom_ext D fun n c => ?_
  rw [Linear.comp_units_smul, ← Category.assoc, via_act D _ a _ _ _ _ _ rfl rfl,
    Linear.units_smul_comp, Category.assoc, via_act D _ b _ _ _ _ (s + n) _ (by omega),
    via_act D _ (dgComp k a b rfl) _ _ _ _ (s + n) rfl (by omega), action,
    EnrichedFunctor.dgMap_dgComp, dgComp_v k _ _ _ (r + n) (r + n + p) (s + n) rfl (by omega),
    Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, add_mul, Int.negOnePow_add,
    mul_smul, smul_comm (q * n).negOnePow (p * q).negOnePow,
    smul_comm (p * n).negOnePow (p * q).negOnePow]

private lemma action_d (i : J) (a : DGHom k p x y) (s : ℤ) :
    action D i (dgDifferential k p a) s (s + p + 1) (by omega) =
      action D i a s (s + p) rfl ≫ (coeff D i y).d (s + p) (s + p + 1) +
      (p + 1).negOnePow • (coeff D i x).d s (s + 1) ≫
        action D i a (s + 1) (s + p + 1) (by omega) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact MathlibExt.CategoryTheory.PerfectDGModuleModels.StablePart.act_d
    (M := D.obj i) a (i := s) rfl v

private lemma via_act' (c : BasedChain i n j) (a : DGHom k p x y) (r r' : ℤ)
    (h : r + p = r') (s : ℤ) (hs : s = r + n) :
    via D c x s r hs ≫ act D j a r r' h = (p * n).negOnePow •
      (action D i a s (s + p) rfl ≫ via D c y (s + p) r' (by omega)) :=
  via_act D c a r r' h s _ hs rfl

/-- The action on a bar complex takes the DG differential of a homogeneous arrow to the
differential of its action. -/
lemma actMap_d (j : J) (a : DGHom k p x y) :
    actMap D j x y (p + 1) (dgDifferential k p a) = dgDifferential k p (actMap D j x y p a) := by
  refine Cochain.ext _ _ fun r t h => ?_
  obtain rfl : t = r + p + 1 := by omega
  rw [actMap_v, dgDifferential_linearHomComplex,
    δ_v p (p + 1) rfl _ r (r + p + 1) h (r + p) (r + 1) (by omega) rfl, actMap_v, actMap_v]
  refine hom_ext D fun n c => ?_
  let s := r + (n : ℤ)
  rw [via_act D _ _ _ _ _ s (s + p + 1) rfl (by omega), action_d, add_comp,
    Linear.units_smul_comp, comp_add, Linear.comp_units_smul, ← Category.assoc,
    via_act' D _ a, Linear.units_smul_comp,
    Category.assoc _ _ ((total D j y).d (r + p) (r + p + 1)),
    ← Category.assoc (via D (base c) x s r rfl) ((total D j x).d r (r + 1))]
  cases n with
  | zero =>
    rw [via_d_zero, via_d_zero, Category.assoc _ _ (act D j a (r + 1) _ _),
      via_act D _ a _ _ _ (s + 1) (s + p + 1) _ (by omega)]
    simp only [Nat.cast_zero, mul_zero, Int.negOnePow_zero, one_smul, Category.assoc]
    rfl
  | succ n =>
    rw [via_d_succ, via_d_succ, add_comp, Linear.units_smul_comp, sum_comp,
      Category.assoc _ _ (act D j a (r + 1) _ _),
      via_act D _ a _ _ _ (s + 1) (s + p + 1) _ (by omega)]
    simp only [zsmul_comp, via_act', comp_add, Linear.comp_units_smul, comp_sum, comp_zsmul,
      Category.assoc, smul_add, Finset.smul_sum, smul_comm (_ : ℤ) (_ : ℤˣ)]
    dsimp only [s]
    simp only [Nat.cast_succ, add_mul, mul_add, mul_one, one_mul, Int.negOnePow_add,
      Int.negOnePow_one, mul_neg, Units.neg_smul, smul_neg, neg_neg, Finset.sum_neg_distrib]
    simp only [smul_smul, mul_comm, mul_left_comm]
    abel

/-- The right DG module carried by the direct-sum total complex. -/
def bar (j : J) : RightModule k C :=
  ⟨EnrichedFunctor.ofDGMap (total D j) (fun {x y} => actMap D j x y)
    (fun _ => actMap_d D j) (actMap_id D j) (fun a b h => actMap_comp D j a b h)⟩

/-- For a degree-`p` arrow, the action of the bar module from total degree `r` to
`t = r + p` is the signed action on the direct sum. -/
theorem bar_action (j : J) (a : DGHom k p x y) (r t : ℤ) (h : r + p = t) :
    ((bar D j).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r t h = act D j a r t h := by
  simp [bar, actMap_v]

/-- Reindexing a summand only changes the terminal leg. -/
def reindex (a : j ⟶ j') (x : Cᵒᵖ) (r : ℤ) : term D j x r ⟶ term D j' x r :=
  desc D j x r fun _ c s h => via D (base (c.postcompose a)) x s r h

private theorem via_reindex (c : BasedChain i n j) (a : j ⟶ j') (x : Cᵒᵖ) (s r : ℤ)
    (h : s = r + n) :
    via D c x s r h ≫ reindex D a x r = via D (c.post a) x s r h := by
  conv_lhs => rw [← pre_base c, via_pre, Category.assoc, reindex, via_desc]
  rw [← via_pre]
  exact congrArg (fun b : BasedChain i n j' => via D b x s r h) (pre_base (c.post a))

/-- Postcomposing the terminal leg of a path commutes with the action of every degree-`p`
arrow from total degree `r` to degree `r + p`. -/
lemma reindex_natural (a : j ⟶ j') (f : DGHom k p x y) (r s : ℤ) (h : r + p = s) :
    ((bar D j).toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r s h ≫ reindex D a y s =
      reindex D a x r ≫ ((bar D j').toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r s h := by
  rw [bar_action, bar_action]
  refine hom_ext D fun n c => ?_
  rw [← Category.assoc, via_act', Linear.units_smul_comp, Category.assoc, via_reindex,
    ← Category.assoc _ (reindex D a x r), via_reindex, via_act']

/-- For every arrow of the indexing category, reindexing along that arrow commutes with the
total differential in every degree. -/
lemma reindex_comm (a : j ⟶ j') (x : Cᵒᵖ) (r : ℤ) :
    reindex D a x r ≫ (total D j' x).d r (r + 1) = (total D j x).d r (r + 1) ≫
      reindex D a x (r + 1) := by
  refine hom_ext D fun n c => ?_
  rw [← Category.assoc, via_reindex, ← Category.assoc]
  cases n <;> simp only [via_d_zero, via_d_succ, add_comp, Linear.units_smul_comp,
    Category.assoc, sum_comp, zsmul_comp, via_reindex, face_post]

/-- The map of DG modules induced by postcomposition. -/
def map (a : j ⟶ j') : bar D j ⟶ bar D j' :=
  ofMaps (reindex D a) (fun ⦃_ _⦄ _ f => reindex_natural D a f) (reindex_comm D a)

private theorem map_f (a : j ⟶ j') (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (map D a) x).f r = reindex D a x r :=
  ofMaps_f (M := bar D j) (N := bar D j') (reindex D a)
    (fun ⦃_ _⦄ _ f => reindex_natural D a f) (reindex_comm D a) x r

/-- Postcomposition by an identity arrow gives the identity morphism of the bar module. -/
lemma map_id (j : J) : map D (𝟙 j) = 𝟙 (bar D j) := by
  refine map_ext fun x r => ?_
  rw [map_f, show moduleComponent (𝟙 (bar D j)) x = 𝟙 _ from (moduleEvaluationFunctor x).map_id _,
    HomologicalComplex.id_f]
  refine hom_ext D fun n c => ?_
  have e : (base c).post (𝟙 j) = base c := by
    cases c
    simp [post, BarChain.postcompose, base]
  rw [via_reindex, e]
  exact (Category.comp_id _).symm

/-- For two composable arrows of the indexing category, the bar map of their composite is the
composite of their bar maps. -/
lemma map_comp {j'' : J} (a : j ⟶ j') (b : j' ⟶ j'') : map D (a ≫ b) = map D a ≫ map D b := by
  refine map_ext fun x r => ?_
  rw [moduleComponent_comp, HomologicalComplex.comp_f, map_f, map_f, map_f]
  refine hom_ext D fun n c => ?_
  rw [via_reindex, ← Category.assoc, via_reindex, via_reindex]
  have e : (base c).post (a ≫ b) = ((base c).post a).post b := by
    cases c
    simp [post, BarChain.postcompose, base]
  rw [e]

/-- The diagram of actual bar modules, functorial by postcomposition. -/
def diagram : J ⥤ RightModule k C where
  obj := bar D
  map a := map D a
  map_id := map_id D
  map_comp := map_comp D

variable {Q : J ⥤ RightModule k C}

/-- A length of the bar, mapped into a target diagram by homogeneous maps. -/
abbrev Layer (Q : J ⥤ RightModule k C) (n : ℕ) :=
  ∀ (j : J) (c : BarChain J n j), DGHom k (-(n : ℤ)) (D.obj (c.sequence.obj 0)) (Q.obj j)

/-- The differential required at the next length. The degree transport matches the
one in `BarProjectiveDiagramReplacement.cell_boundary`. -/
def boundary (f : Layer D Q n) (c : BarChain J (n + 1) j) :
    DGHom k (-((n + 1 : ℕ) : ℤ) + 1) (D.obj (c.sequence.obj 0)) (Q.obj j) :=
  degreeCast (dgHomComplex k (D.obj (c.sequence.obj 0)) (Q.obj j)) (by omega)
    (∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val •
      dgComp k (moduleCycle (D.map (c.firstMap t))) (f j (c.face t)) (zero_add _))

private lemma component_cast {M N : RightModule k C} (e : p = q) (a : DGHom k p M N)
    (x : Cᵒᵖ) (s r : ℤ) (h : s + q = r) :
    component x s r h (degreeCast (dgHomComplex k M N) e a) =
      component x s r (by omega) a := by subst q; rfl

private theorem component_boundary (f : Layer D Q n) (c : BarChain J (n + 1) j) (x : Cᵒᵖ)
    (s r : ℤ) (h : s + (-((n + 1 : ℕ) : ℤ) + 1) = r) :
    component x s r h (boundary D f c) = ∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val •
      ((moduleComponent (D.map (c.firstMap t)) x).f s ≫
        component x s r (by omega) (f j (c.face t))) := by
  simp only [boundary, component_cast, map_sum, map_zsmul, component_pre]

/-- The degree `-n` cell is the literal summand inclusion in each degree. -/
def cell (n : ℕ) : Layer D (diagram D) n := by
  intro j c
  refine homMk (fun x => Cochain.mk fun s r h => via D (base c) x s r (by omega))
    ((isNatural_iff_v _).2 ?_)
  intro x y p a s t r u h hu hr _
  simp only [Cochain.mk_v]
  change _ = _ • (_ ≫ ((bar D j).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v _ _ _)
  rw [bar_action, via_act D _ _ _ _ _ s t _ h, mul_neg, Int.negOnePow_neg,
    smul_smul, Int.units_mul_self, one_smul]

/-- For a length-`n` path and `s - n = r`, the component of the cell in degrees `s` and `r`
includes its coefficient in the corresponding bar summand. -/
theorem component_cell (c : BarChain J n j) (x : Cᵒᵖ) (s r : ℤ) (h : s + -(n : ℤ) = r) :
    component x s r h (cell D n j c) = via D (base c) x s r (by omega) := by
  erw [component_apply, cell, dgApp_homMk, Cochain.mk_v]

/-- On any degree-`s` coefficient of a length-`n` path, the cell gives its summand inclusion
in total degree `s - n` after identifying the coefficient degrees. -/
theorem cell_eq (c : BarChain J n j) (x : Cᵒᵖ) (s : ℤ)
    (z : (coeff D (c.sequence.obj 0) x).X s) :
    component x s (s - n) (by omega) (cell D n j c) z =
      includeBar D j x (s - n) n c (degreeCast (coeff D (c.sequence.obj 0) x) (by omega) z) := by
  have aux (r : ℤ) (h : s = r + n) : via D (base c) x s r h z =
      includeBar D j x r n c (degreeCast (coeff D (c.sequence.obj 0) x) h z) := by
    subst s
    rw [via_base]
    rfl
  rw [component_cell]
  exact aux _ _

/-- For an arrow out of the target of a path, postcomposing its cell with the induced bar map
gives the cell with the terminal leg postcomposed by that arrow. -/
theorem cell_natural (a : j ⟶ j') (c : BarChain J n j) :
    dgComp k (cell D n j c) (moduleCycle ((diagram D).map a)) (add_zero _) =
      cell D n j' (c.postcompose a) := by
  refine hom_ext_v fun x s r h => ?_
  rw [← component_apply, ← component_apply]
  rw [component_post, component_cell]
  erw [component_cell D (c.postcompose a)]
  change _ ≫ (moduleComponent (map D a) x).f r = _
  rw [map_f, via_reindex]
  rfl

/-- The degree-zero bar cell of every length-zero path is closed. -/
theorem cell_closed (c : BarChain J 0 j) : dgDifferential k 0 (cell D 0 j c) = 0 := by
  refine hom_ext_v fun x s r h => ?_
  rw [← component_apply, ← component_apply]
  obtain rfl : r = s + 1 := by omega
  rw [map_zero, component_apply, dgDifferential_v _ x s _ s (s + 1) h (by omega) rfl,
    ← component_apply, ← component_apply]
  change component x s s _ (cell D 0 j c) ≫ (total D j x).d s (s + 1) + _ = _
  erw [component_cell D c, component_cell D c, via_d_zero,
    show (0 + (1 : ℤ)).negOnePow = -1 from rfl, Units.neg_smul, one_smul, add_neg_cancel]

/-- For each positive-length path, the differential of its cell is the alternating sum of its
face cells with coefficients transported by the first maps. -/
theorem cell_boundary (c : BarChain J (n + 1) j) :
    dgDifferential k _ (cell D (n + 1) j c) = boundary D (cell D n) c := by
  refine hom_ext_v fun x s r h => ?_
  rw [← component_apply, ← component_apply]
  let t := s + -((n + 1 : ℕ) : ℤ)
  have e : r = t + 1 := by dsimp [t]; omega
  subst e
  rw [component_apply, dgDifferential_v _ x s _ t (s + 1) h rfl rfl,
    ← component_apply, ← component_apply, component_boundary]
  change component x s t _ (cell D (n + 1) j c) ≫ (total D j x).d t (t + 1) + _ = _
  have hs : (-((n + 1 : ℕ) : ℤ) + 1).negOnePow = -((n : ℤ) + 1).negOnePow := by
    rw [Int.negOnePow_succ, Int.negOnePow_neg, Nat.cast_succ]
  rw [component_cell, component_cell, via_d_succ, hs, Units.neg_smul]
  erw [add_comm _ (-_ : (coeff D (c.sequence.obj 0) x).X s ⟶ term D j x (t + 1)),
    neg_add_cancel_left]
  simp only [component_cell, face_base, via_pre]

/-- For diagrams of right DG modules over a field, a family of degree-`-n` maps on paths of
length `n`, closed on vertices, with differential the alternating face sum on longer paths
and natural under postcomposition of the terminal arrow. -/
structure Cocone (Q : J ⥤ RightModule k C) where
  part : ∀ n, Layer D Q n
  closed : ∀ j c, dgDifferential k 0 (part 0 j c) = 0
  faces : ∀ n j c, dgDifferential k _ (part (n + 1) j c) = boundary D (part n) c
  natural : ∀ n j j' (a : j ⟶ j') c,
    dgComp k (part n j c) (moduleCycle (Q.map a)) (add_zero _) = part n j' (c.postcompose a)

namespace Cocone

variable {D} (F : Cocone D Q)

/-- The sum of the specified component maps out of the summands in a total degree. -/
def value (j : J) (x : Cᵒᵖ) (r : ℤ) : term D j x r ⟶ (coeff Q j x).X r :=
  desc D j x r fun n c s h => component x s r (by omega) (F.part n j c)

private theorem via_value (c : BarChain J n j) (x : Cᵒᵖ) (s r : ℤ) (h : s = r + n) :
    via D (base c) x s r h ≫ F.value j x r = component x s r (by omega) (F.part n j c) := by
  rw [value, via_desc]

/-- For a bar cocone, evaluation commutes with the action of each degree-`p` arrow from total
degree `r` to degree `r + p`. -/
lemma value_natural (j : J) (a : DGHom k p x y) (r t : ℤ) (h : r + p = t) :
    ((bar D j).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r t h ≫ F.value j y t =
      F.value j x r ≫ ((Q.obj j).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r t h := by
  rw [bar_action]
  refine hom_ext D fun n c => ?_
  rw [← Category.assoc, via_act D _ _ _ _ _ _ (t + n) rfl (by omega), Linear.units_smul_comp,
    Category.assoc, via_value, ← Category.assoc, via_value,
    component_apply, component_apply,
    natural_v (F.part n j c) x y p a (r + n) (t + n) r t (by omega) (by omega)
      (by omega) h, mul_neg, Int.negOnePow_neg, smul_smul, Int.units_mul_self, one_smul]

private lemma on_boundary (c : BarChain J n j) (x : Cᵒᵖ) (s r : ℤ) (h : s + (-(n : ℤ) + 1) = r) :
    component x s r h (dgDifferential k _ (cell D n j c)) ≫ F.value j x r =
      component x s r h (dgDifferential k _ (F.part n j c)) := by
  cases n with
  | zero => erw [cell_closed D c, F.closed j c, map_zero, map_zero, zero_comp]
  | succ n =>
    rw [cell_boundary, F.faces, component_boundary, component_boundary]
    simp only [component_cell, sum_comp, zsmul_comp, Category.assoc, via_value]

/-- For a bar cocone, evaluation intertwines the total differential and the differential of
the target diagram at every object and degree. -/
lemma value_comm (j : J) (x : Cᵒᵖ) (r : ℤ) :
    F.value j x r ≫ (coeff Q j x).d r (r + 1) =
      (total D j x).d r (r + 1) ≫ F.value j x (r + 1) := by
  refine hom_ext D fun n c => ?_
  have e := F.on_boundary c x (r + n) (r + 1) (by omega)
  rw [component_apply, component_apply,
    dgDifferential_v (cell D n j c) x (r + n) _ r (r + n + 1) (by omega) (by omega) rfl,
    dgDifferential_v (F.part n j c) x (r + n) _ r (r + n + 1) (by omega) (by omega) rfl] at e
  simp only [← component_apply, component_cell, add_comp, Linear.units_smul_comp,
    Category.assoc, via_value] at e
  rw [← Category.assoc, via_value]
  exact (add_right_cancel e).symm

/-- The module map on a single bar object. -/
def app (j : J) : bar D j ⟶ Q.obj j :=
  ofMaps (F.value j) (fun ⦃_ _⦄ _ a => F.value_natural j a) (F.value_comm j)

private theorem app_f (j : J) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (F.app j) x).f r = F.value j x r :=
  ofMaps_f (M := bar D j) (N := Q.obj j) (F.value j)
    (fun ⦃_ _⦄ _ a => F.value_natural j a) (F.value_comm j) x r

/-- For a bar cocone and any arrow of the indexing category, the module maps at its endpoints
intertwine the bar map and the target diagram map. -/
lemma app_natural (a : j ⟶ j') : map D a ≫ F.app j' = F.app j ≫ Q.map a := by
  refine map_ext fun x r => ?_
  rw [moduleComponent_comp, moduleComponent_comp, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, app_f, app_f, map_f]
  refine hom_ext D fun n c => ?_
  rw [← Category.assoc, via_reindex, ← Category.assoc _ (F.value j x r), via_value]
  change via D (base (c.postcompose a)) x _ _ _ ≫ _ = _
  rw [via_value, ← component_post, F.natural]
  rfl

/-- Assemble compatible homogeneous maps into one natural transformation out of the bar. -/
def assemble : diagram D ⟶ Q where
  app := F.app
  naturality _ _ := F.app_natural

/-- Given a family of path maps closed on vertices, satisfying the face equations and natural
in the terminal leg, composing each cell with the assembled map recovers its path map. -/
theorem cell_assemble (c : BarChain J n j) :
    dgComp k (cell D n j c) (moduleCycle (F.assemble.app j)) (add_zero _) = F.part n j c := by
  refine hom_ext_v fun x s r h => ?_
  rw [← component_apply, ← component_apply]
  rw [component_post, component_cell]
  change _ ≫ (moduleComponent (F.app j) x).f r = _
  rw [app_f, via_value]

end Cocone

/-- Equality of maps out of the bar can be checked on the homogeneous cells. -/
theorem diagram_ext {f g : diagram D ⟶ Q} (h : ∀ n j (c : BarChain J n j),
    dgComp k (cell D n j c) (moduleCycle (f.app j)) (add_zero _) =
      dgComp k (cell D n j c) (moduleCycle (g.app j)) (add_zero _)) : f = g := by
  refine NatTrans.ext (funext fun j => map_ext fun x r => hom_ext D ?_)
  intro n c
  have e := congrArg (component (M := D.obj (c.sequence.obj 0)) (N := Q.obj j)
    (n := -(n : ℤ)) x (r + n) r (by omega)) (h n j c)
  rw [component_post, component_post, component_cell] at e
  exact e

end

end MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BarTotal
