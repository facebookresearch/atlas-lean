/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
public import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps

/-!
# Coinduced DG modules

Let `c` be an object of a DG category `C` over a commutative ring `k` and let `J` be a cochain
complex of `k`-modules. The right DG module coinduced from `J` at `c` sends `x` to the complex
`Hom_k(C(c, x), J)`, on which morphisms of `C` act by postcomposition in the first variable.
Evaluation at the identity of `c` identifies homogeneous maps from a right DG module `M` to this
module with homogeneous maps from `M(c)` to `J`, compatibly with the differentials.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGCoinducedModule

universe u

variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The right DG module `x ↦ Hom_k(C(c, x), J)` coinduced from the cochain complex `J`. -/
def coinduced (c : C) (J : Cochains k) : RightModule k C :=
  ⟨(EnrichedFunctor.op (V := Cochains k) (cochainCorepresentable c)).comp (Cochains k)
    (dgRepresentable k J)⟩

variable {c : C} {J : Cochains k}

theorem cochainCorepresentable_dgMap {x y : C} {p : ℤ} (a : DGHom k p x y) :
    (cochainCorepresentable c).dgMap p a = dgPostcomp k (op c) p a :=
  EnrichedFunctor.dgMap_ofDGMap _ _ (fun _ f => dgPostcomp_dgDifferential k (op c) f)
    (fun x => dgPostcomp_dgId k (op c) x) (fun f g h => dgPostcomp_dgComp k (op c) f g h) p a

theorem coinduced_dgMap {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) :
    (coinduced c J).toEnrichedFunctor.dgMap p a =
      dgPrecomp k J p (dgPostcomp k (op c) p (a : DGHom k p y.unop x.unop)) := by
  refine (EnrichedFunctor.comp_dgMap _ _ _).trans ?_
  rw [EnrichedFunctor.op_dgMap, cochainCorepresentable_dgMap]
  exact dgRepresentable_dgMap k J _

/-- The action on a coinduced module, in coordinates: up to a Koszul sign, `a` sends `θ` to
`b ↦ θ (b ≫ a)`. -/
theorem coinduced_act_v {x y : Cᵒᵖ} {p i j q l r : ℤ} (a : DGHom k p x y) (h : i + p = j)
    (θ : Fiber (coinduced c J) x i) (hq : q + j = l) (hr : q + p = r) (b : DGHom k q c y.unop) :
    ((act (coinduced c J) a h θ : Cochain (dgHomComplex k c y.unop) J j).v q l hq).hom b =
      (p * i + q * p).negOnePow • ((θ : Cochain (dgHomComplex k c x.unop) J i).v r l
        (by omega)).hom (dgComp k b (a : DGHom k p y.unop x.unop) hr) := by
  let a' : DGHom k p y.unop x.unop := a
  let θ' : DGHom k i (dgHomComplex k c x.unop) J := θ
  have h₁ : act (coinduced c J) a h θ =
      dgComp k (dgPostcomp k (op c) p a') θ' (by omega) := by
    unfold act
    rw [coinduced_dgMap]
    exact dgPrecomp_v k J _ i j h θ
  have h₂ := dgComp_v k (dgPostcomp k (op c) p a') θ' (show p + i = j by omega) q r l hr (by omega)
  rw [h₁]
  refine (congrArg (fun f => f.hom b) h₂).trans ?_
  have h₃ := dgPostcomp_v k c a' q r hr b
  change (p * i).negOnePow • ((θ' : Cochain _ _ i).v r l _).hom
    (((dgPostcomp k (op c) p a' : Cochain _ _ p).v q r hr).hom b) = _
  rw [h₃, map_zsmul_unit, smul_smul, ← Int.negOnePow_add]
  rfl

/-! ### Evaluation at the identity -/

variable {M : RightModule k C} {r : ℤ}

/-- Evaluation at the identity of `c` of a homogeneous map into a module coinduced at `c`. -/
def evalAt (η : DGHom k r M (coinduced c J)) : Cochain (M.toEnrichedFunctor.obj (op c)) J r :=
  Cochain.mk fun _ j h => ModuleCat.ofHom
    (cochainEval k (K := dgHomComplex k c c) (dgId k c) j j (zero_add j) ∘ₗ mapAt η (op c) h)

theorem evalAt_v (η : DGHom k r M (coinduced c J)) {i j : ℤ} (h : i + r = j)
    (m : Fiber M (op c) i) :
    ((evalAt η).v i j h).hom m = ((mapAt η (op c) h m : Cochain (dgHomComplex k c c) J j).v 0 j
      (zero_add j)).hom (dgId k c) :=
  cochainEval_apply k (K := dgHomComplex k c c) _ _ _ _ _

theorem evalAt_sub (η θ : DGHom k r M (coinduced c J)) :
    evalAt (η - θ) = evalAt η - evalAt θ := by
  refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  rw [Cochain.sub_v]
  change ((evalAt (η - θ)).v i j h).hom m = ((evalAt η).v i j h).hom m - ((evalAt θ).v i j h).hom m
  rw [evalAt_v, evalAt_v, evalAt_v, mapAt_sub]
  rfl

/-- Evaluation at the identity commutes with the differentials. -/
theorem evalAt_dgDifferential (η : DGHom k r M (coinduced c J)) :
    evalAt (dgDifferential k r η) = δ r (r + 1) (evalAt η) := by
  refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  obtain rfl : j = i + r + 1 := by omega
  rw [evalAt_v, mapAt_dgDifferential η (op c) h rfl (show i + 1 + r = i + r + 1 by omega),
    δ_v r (r + 1) rfl _ i _ h (i + r) (i + 1) (by omega) rfl]
  let θ : Cochain (dgHomComplex k c c) J (i + r) := mapAt η (op c) rfl m
  have h₁ : ((coinduced c J).toEnrichedFunctor.obj (op c)).d (i + r) (i + r + 1) θ =
      δ (i + r) (i + r + 1) θ := dgDifferential_linearHomComplex k (i + r) θ
  have h₂ : (((δ (i + r) (i + r + 1) θ).v 0 (i + r + 1) (zero_add _)).hom (dgId k c)) =
      J.d (i + r) (i + r + 1) ((θ.v 0 (i + r) (zero_add _)).hom (dgId k c)) := by
    rw [δ_v (i + r) (i + r + 1) rfl θ 0 _ (zero_add _) (i + r) 1 (by omega) rfl]
    have h₃ : (dgHomComplex k c c).d 0 1 (dgId k c) = 0 := dgDifferential_dgId k c
    refine (congrArg (fun v => J.d (i + r) (i + r + 1) ((θ.v 0 (i + r) (zero_add _)).hom (dgId k c))
      + (i + r + 1).negOnePow • (θ.v 1 (i + r + 1) (by omega)).hom v) h₃).trans ?_
    rw [map_zero, smul_zero, add_zero]
  refine (congrArg (fun z : Cochain (dgHomComplex k c c) J (i + r + 1) =>
    (z.v 0 (i + r + 1) (zero_add _)).hom (dgId k c) + (r + 1).negOnePow •
      ((mapAt η (op c) (show i + 1 + r = i + r + 1 by omega)
        ((M.toEnrichedFunctor.obj (op c)).d i (i + 1) m) : Cochain (dgHomComplex k c c) J _).v 0
          (i + r + 1) (zero_add _)).hom (dgId k c)) h₁).trans ?_
  rw [h₂]
  change _ = J.d (i + r) (i + r + 1) (((evalAt η).v i (i + r) rfl).hom m) + (r + 1).negOnePow •
    ((evalAt η).v (i + 1) (i + r + 1) _).hom ((M.toEnrichedFunctor.obj (op c)).d i (i + 1) m)
  rw [evalAt_v, evalAt_v]
  rfl

/-- A homogeneous map into a coinduced module is determined by its evaluation at the identity. -/
theorem mapAt_coinduced_v (η : DGHom k r M (coinduced c J)) {x : Cᵒᵖ} {i j q l n : ℤ}
    (h : i + r = j) (hq : q + j = l) (hn : i + q = n) (m : Fiber M x i) (b : DGHom k q c x.unop) :
    ((mapAt η x h m : Cochain (dgHomComplex k c x.unop) J j).v q l hq).hom b =
      (q * i).negOnePow • ((evalAt η).v n l (by omega)).hom
        (act M (b : DGHom k q x (op c)) hn m) := by
  rw [evalAt_v, mapAt_act η (b : DGHom k q x (op c)) hn (by omega) h (by omega)]
  have h₁ := coinduced_act_v (c := c) (J := J) (y := op c) (b : DGHom k q x (op c))
    (show j + q = l by omega) (mapAt η x h m) (zero_add l) (zero_add q) (dgId k c)
  change _ = (q * i).negOnePow • (q * r).negOnePow • ((act (coinduced c J) (b : DGHom k q x (op c))
    (show j + q = l by omega) (mapAt η x h m) : Cochain (dgHomComplex k c c) J l).v 0 l
      (zero_add l)).hom (dgId k c)
  rw [h₁, dgId_dgComp, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add,
    Int.negOnePow_even _ ⟨q * j, by rw [← h]; ring⟩, one_smul]

theorem ext_evalAt {η θ : DGHom k r M (coinduced c J)} (h : evalAt η = evalAt θ) : η = θ :=
  ext_mapAt fun x i j e m => by
    refine Cochain.ext _ _ fun q l hq => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
    have h₁ := mapAt_coinduced_v η e hq rfl m b
    rw [h] at h₁
    exact h₁.trans (mapAt_coinduced_v θ e hq rfl m b).symm

/-- The action of varying elements `b` of `C(c, x)` on a fixed element of `M(x)`. -/
def actOn {x : Cᵒᵖ} {i q n : ℤ} (h : i + q = n) (m : Fiber M x i) :
    DGHom k q c x.unop →ₗ[k] Fiber M (op c) n where
  toFun b := act M (b : DGHom k q x (op c)) h m
  map_add' _ _ := act_add _ _ _ _
  map_smul' _ _ := act_smul _ _ _ _

/-- The component at `x` of the homogeneous map with evaluation `ψ`: up to a Koszul sign, it sends
`m` to `b ↦ ψ (m · b)`. -/
def ofCochainAt (ψ : Cochain (M.toEnrichedFunctor.obj (op c)) J r) (x : Cᵒᵖ) {i j : ℤ}
    (h : i + r = j) : Fiber M x i →ₗ[k] Fiber (coinduced c J) x j where
  toFun m := (Cochain.mk fun q l hq => ModuleCat.ofHom ((q * i).negOnePow •
    ((ψ.v (i + q) l (by omega)).hom ∘ₗ actOn rfl m)) : Cochain (dgHomComplex k c x.unop) J j)
  map_add' m m' := by
    refine Cochain.ext _ _ fun q l hq => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
    let b' : DGHom k q x (op c) := b
    change (q * i).negOnePow • (ψ.v (i + q) l _).hom (act M b' rfl (m + m')) =
      (q * i).negOnePow • (ψ.v (i + q) l _).hom (act M b' rfl m) +
        (q * i).negOnePow • (ψ.v (i + q) l _).hom (act M b' rfl m')
    rw [map_add, map_add, smul_add]
  map_smul' t m := by
    refine Cochain.ext _ _ fun q l hq => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
    let b' : DGHom k q x (op c) := b
    change (q * i).negOnePow • (ψ.v (i + q) l _).hom (act M b' rfl (t • m)) =
      t • (q * i).negOnePow • (ψ.v (i + q) l _).hom (act M b' rfl m)
    rw [map_smul, map_smul, smul_comm]

theorem ofCochainAt_v (ψ : Cochain (M.toEnrichedFunctor.obj (op c)) J r) {x : Cᵒᵖ}
    {i j q l n : ℤ} (h : i + r = j) (hq : q + j = l) (hn : i + q = n) (m : Fiber M x i)
    (b : DGHom k q c x.unop) :
    ((ofCochainAt ψ x h m : Cochain (dgHomComplex k c x.unop) J j).v q l hq).hom b =
      (q * i).negOnePow • (ψ.v n l (by omega)).hom (act M (b : DGHom k q x (op c)) hn m) := by
  subst hn; rfl

private theorem ofCochainAt_act (ψ : Cochain (M.toEnrichedFunctor.obj (op c)) J r) {x y : Cᵒᵖ}
    {p : ℤ} (a : DGHom k p x y) {i j i' j' : ℤ} (h : i + p = i') (e : i' + r = j') (f : i + r = j)
    (g : j + p = j') (m : Fiber M x i) : ofCochainAt ψ y e (act M a h m) =
      (p * r).negOnePow • act (coinduced c J) a g (ofCochainAt ψ x f m) := by
  refine Cochain.ext _ _ fun q l hq => ModuleCat.hom_ext (LinearMap.ext fun (b :
    DGHom k q c y.unop) => ?_)
  have h₁ := coinduced_act_v (c := c) (J := J) a g (ofCochainAt ψ x f m) hq rfl b
  let u : DGHom k (q + p) c x.unop := dgComp k b (a : DGHom k p y.unop x.unop) rfl
  have h₂ : act M (u : DGHom k (q + p) x (op c)) (show i + (q + p) = i' + q by omega) m =
      act M (b : DGHom k q y (op c)) rfl (act M a h m) :=
    dgMap_dgComp_v_apply x.unop M.toEnrichedFunctor b (a : DGHom k p y.unop x.unop) rfl m i'
      (i' + q) h (by omega)
  refine (ofCochainAt_v ψ e hq rfl _ b).trans
    (Eq.trans ?_ (congrArg (fun z => (p * r).negOnePow • z) h₁).symm)
  rw [ofCochainAt_v ψ f _ (show i + (q + p) = i' + q by omega), h₂, smul_smul, smul_smul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨-(p * r + p * i), by rw [← h, ← f]; ring⟩

/-- The homogeneous map into a coinduced module whose evaluation at the identity is `ψ`. -/
def ofCochain (ψ : Cochain (M.toEnrichedFunctor.obj (op c)) J r) :
    DGHom k r M (coinduced c J) :=
  ofMapAt (fun x _ _ h => ofCochainAt ψ x h) (by exact ofCochainAt_act ψ)

@[simp]
theorem evalAt_ofCochain (ψ : Cochain (M.toEnrichedFunctor.obj (op c)) J r) :
    evalAt (ofCochain ψ) = ψ := by
  refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine (evalAt_v _ h m).trans ?_
  unfold ofCochain
  rw [mapAt_ofMapAt _ (ofCochainAt_act ψ)]
  refine (ofCochainAt_v ψ h (zero_add j) (add_zero i) m _).trans ?_
  rw [← dgId_op, act_id, zero_mul, Int.negOnePow_zero, one_smul]

end MathlibExt.CategoryTheory.DGCoinducedModule
