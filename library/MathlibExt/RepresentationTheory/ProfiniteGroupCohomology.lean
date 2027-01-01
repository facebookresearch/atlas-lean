/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.DiscreteGModules
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Cohomology of a profinite group with discrete coefficients

For a profinite group $G$ and a discrete continuous integer $G$-module $A$, this module
constructs the homogeneous cochain model of the cohomology of $G$ with coefficients in $A$: its
cocycles and its cohomology agree with those of Mathlib's homogeneous cochains
`TopRep.homogeneousCochains`, so with `continuousCohomology`, its degree-zero cohomology is the
invariants of $A$ through `ContinuousCohomology.zeroIso`, and its cochains agree with the
inhomogeneous cochains.
-/

universe u v

@[expose] public noncomputable section

open CategoryTheory
open scoped DiscreteGModules

namespace WantedExt.RepresentationTheory.ProfiniteGroupCohomology

/-- The given discrete continuous module as a topological integer representation. -/
def coefficient (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) : TopRep.{max u v} ℤ G :=
  let M := (Rep.ActionToRep ℤ G).obj A.obj.obj
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  haveI : IsTopologicalAddGroup M := isTopologicalAddGroup_of_discreteTopology
  letI : SMul ℤ M := M.hV2.toSMul
  letI : ContinuousSMul ℤ M := ⟨continuous_of_discreteTopology⟩
  TopRep.of <| ContRepresentation.ofMonoidHom
    { toFun g := ⟨M.ρ g, continuous_of_discreteTopology⟩
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp }

instance (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    DiscreteTopology (coefficient G A) := ⟨rfl⟩

instance (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    Module ℤ (coefficient G A) := (coefficient G A).hV2

/-- Evaluate an iterated continuous function on an ordered tuple. -/
def evaluate (G : ProfiniteGrp.{u}) (V : TopRep.{max u v} ℤ G) :
    (n : ℕ) → TopRep.resolutionX V n → (Fin n → G) → V
  | 0, x, _ => x
  | n + 1, x, t => evaluate G V n (x (t 0)) (fun i => t i.succ)

/-- The tuple of successive prefix products, beginning with the empty product `1`. -/
def prefixProducts (G : ProfiniteGrp.{u}) (n : ℕ) (t : Fin n → G)
    (i : Fin (n + 1)) : G :=
  ((List.ofFn t).take i.val).prod

/-- The finite-tuple homogeneous cochain model, with comparisons preserving its maps. For a
profinite group `G` and a discrete continuous integer `G`-module `A`, its cochains of degree `n`
are the continuous functions `x : Gⁿ⁺¹ → A` that are equivariant,
`x (g t₀, …, g tₙ) = g • x (t₀, …, tₙ)`, that is, the invariants of the action
`(g • x) (t₀, …, tₙ) = g • x (g⁻¹ t₀, …, g⁻¹ tₙ)`. Its differential is the alternating sum of the
coordinate deletions, `(d x) (t₀, …, tₙ₊₁) = ∑ᵢ (-1)ⁱ x (t₀, …, tᵢ₋₁, tᵢ₊₁, …, tₙ₊₁)`, and squares
to zero; its cohomology is the cocycles modulo the coboundaries, with zero coboundaries in degree
zero. Currying identifies the continuous functions on `Gⁿ⁺¹` with Mathlib's iterated continuous
functions, compatibly with the action, and so identifies this complex, its cocycles and its
cohomology with Mathlib's homogeneous cochains, their cocycles and `continuousCohomology`; in
degree zero, Mathlib's isomorphism with the invariants of `A` takes the class of a cocycle `x` to
`x (1)`. Evaluation on the successive prefix products `(1, t₁, t₁ t₂, …, t₁ ⋯ tₙ)` identifies the
cochains of degree `n` with the continuous functions `Gⁿ → A`, the inhomogeneous cochains. -/
structure CohomologyModel (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) where
  /-- The inverse-translation action on continuous homogeneous functions. -/
  action : (n : ℕ) → Representation ℤ G C(Fin (n + 1) → G, coefficient G A)
  action_apply : ∀ (n : ℕ) (g : G) (x : C(Fin (n + 1) → G, coefficient G A))
    (t : Fin (n + 1) → G),
    action n g x t = (coefficient G A).ρ g (x (fun i => g⁻¹ * t i))
  /-- Invariant homogeneous functions are precisely equivariant functions. -/
  invariant_iff : ∀ (n : ℕ) (x : C(Fin (n + 1) → G, coefficient G A)),
    x ∈ (action n).invariants ↔
      ∀ (g : G) (t : Fin (n + 1) → G),
        x (fun i => g * t i) = (coefficient G A).ρ g (x t)
  /-- The homogeneous coboundary. -/
  differential : (n : ℕ) → (action n).invariants →ₗ[ℤ] (action (n + 1)).invariants
  differential_apply : ∀ (n : ℕ) (x : (action n).invariants) (t : Fin (n + 2) → G),
    (differential n x).val t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • x.val (fun j => t (i.succAbove j))
  square_zero : ∀ n : ℕ, (differential (n + 1)).comp (differential n) = 0
  /-- Coboundaries, including the degree-zero convention. -/
  boundaries : (n : ℕ) → Submodule ℤ (action n).invariants
  boundaries_zero : boundaries 0 = ⊥
  boundaries_succ : ∀ n : ℕ, boundaries (n + 1) = LinearMap.range (differential n)
  boundaries_le_cycles : ∀ n : ℕ, boundaries n ≤ LinearMap.ker (differential n)
  /-- Compact-open currying of all homogeneous functions. -/
  curry : (n : ℕ) → C(Fin (n + 1) → G, coefficient G A) ≃L[ℤ]
    TopRep.resolution'X (coefficient G A) n
  curry_apply : ∀ (n : ℕ) (x : C(Fin (n + 1) → G, coefficient G A))
    (t : Fin (n + 1) → G),
    evaluate.{u, v} G (coefficient.{u, v} G A) (n + 1) (curry n x) t = x t
  curry_action : ∀ (n : ℕ) (g : G) (x : C(Fin (n + 1) → G, coefficient G A)),
    curry n (action n g x) = (TopRep.resolution'X (coefficient G A) n).ρ g (curry n x)
  /-- The restriction of currying to invariant functions. -/
  cochainsComparison : (n : ℕ) → (action n).invariants ≃ₗ[ℤ]
    (TopRep.homogeneousCochains (coefficient G A)).X n
  cochainsComparison_apply : ∀ (n : ℕ) (x : (action n).invariants),
    (cochainsComparison n x).val = curry n x.val
  comparison_differential : ∀ (n : ℕ) (x : (action n).invariants),
    cochainsComparison (n + 1) (differential n x) =
      ((TopRep.homogeneousCochains (coefficient G A)).d n (n + 1)).hom
        (cochainsComparison n x)
  /-- Cocycles are the kernels of the homogeneous coboundaries. -/
  cyclesComparison : (n : ℕ) → LinearMap.ker (differential n) ≃ₗ[ℤ]
    ContinuousCohomology.cocycles (coefficient G A) n
  cyclesComparison_apply : ∀ (n : ℕ) (z : LinearMap.ker (differential n)),
    ((TopRep.homogeneousCochains (coefficient G A)).iCycles n).hom
      (cyclesComparison n z) = cochainsComparison n z.val
  /-- Cohomology is cocycles modulo coboundaries and agrees with continuous cohomology. -/
  cohomologyComparison : (n : ℕ) →
    (LinearMap.ker (differential n) ⧸
      (boundaries n).comap (LinearMap.ker (differential n)).subtype) ≃ₗ[ℤ]
        continuousCohomology n (coefficient G A)
  cohomologyComparison_apply : ∀ (n : ℕ) (z : LinearMap.ker (differential n)),
    cohomologyComparison n (Submodule.Quotient.mk z) =
      (ContinuousCohomology.π (coefficient G A) n).hom (cyclesComparison n z)
  /-- Mathlib's degree-zero isomorphism is evaluation at the identity. -/
  zeroComparison_apply : ∀ z : LinearMap.ker (differential 0),
    ((ContinuousCohomology.zeroIso (coefficient G A)).hom.hom
      (cohomologyComparison 0 (Submodule.Quotient.mk z))).val = z.val.val (fun _ => 1)
  /-- Inhomogeneous cochains obtained by evaluating on successive prefix products. -/
  inhomogeneousComparison : (n : ℕ) → (action n).invariants ≃ₗ[ℤ]
    C(Fin n → G, coefficient G A)
  inhomogeneousComparison_apply : ∀ (n : ℕ) (x : (action n).invariants) (t : Fin n → G),
    inhomogeneousComparison n x t = x.val (prefixProducts G n t)

end WantedExt.RepresentationTheory.ProfiniteGroupCohomology

end

noncomputable section Construction

open CategoryTheory
open scoped DiscreteGModules

namespace WantedExt.RepresentationTheory.ProfiniteGroupCohomology

-- Currying identifies `C(Gⁿ, V)` with Mathlib's iterated functions `TopRep.resolutionX V n`,
-- the alternating sum with its differential `TopRep.d`; the kernel and cokernel descriptions of
-- `TopRep.homogeneousCochains` then give the cocycles and the cohomology.

variable {G : ProfiniteGrp.{u}}

-- `Fin.cons` and its inverse `t ↦ (t 0, Fin.tail t)`, as continuous maps.
private def consCM (n : ℕ) : C(G × (Fin n → G), Fin (n + 1) → G) where
  toFun p := Fin.cons p.1 p.2
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => simpa using continuous_fst
    | succ j =>
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd

private def unconsCM (n : ℕ) : C(Fin (n + 1) → G, G × (Fin n → G)) where
  toFun t := (t 0, Fin.tail t)
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

@[simp] private theorem consCM_apply (n : ℕ) (p : G × (Fin n → G)) :
    consCM n p = Fin.cons p.1 p.2 := rfl

@[simp] private theorem unconsCM_apply (n : ℕ) (t : Fin (n + 1) → G) :
    unconsCM n t = (t 0, Fin.tail t) := rfl

variable (V : TopRep.{max u v} ℤ G)

-- Currying `C(Fin n → G, V)` into the `n`-th term of Mathlib's resolution.
private def curryEquiv : (n : ℕ) → C(Fin n → G, V) ≃L[ℤ] TopRep.resolutionX V n
  | 0 =>
    { toFun := fun x => x default
      invFun := fun w => ContinuousMap.const _ w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        ext t
        simp [Subsingleton.elim t default]
      right_inv := fun _ => rfl
      continuous_toFun := continuous_eval_const _
      continuous_invFun := ContinuousMap.continuous_const' }
  | n + 1 =>
    let e := curryEquiv n
    { toFun := fun x =>
        (show C(G, TopRep.resolutionX V n) from
          ((e : C(Fin n → G, V) →L[ℤ] TopRep.resolutionX V n) :
              C(C(Fin n → G, V), TopRep.resolutionX V n)).comp
            (ContinuousMap.curry (x.comp (consCM n))))
      invFun := fun y =>
        (ContinuousMap.uncurry
          ((((e.symm : TopRep.resolutionX V n →L[ℤ] C(Fin n → G, V)) :
              C(TopRep.resolutionX V n, C(Fin n → G, V)))).comp
            (show C(G, TopRep.resolutionX V n) from y))).comp
          (unconsCM n)
      map_add' := fun x y => by
        ext h
        simp [map_add]
      map_smul' := fun c x => by
        ext h
        simp [map_smul]
      left_inv := fun x => by
        ext t
        simp
      right_inv := fun y => by
        ext h
        refine (congrArg e (ContinuousMap.ext fun t => ?_)).trans
          (e.apply_symm_apply ((show C(G, TopRep.resolutionX V n) from y) h))
        simp
      continuous_toFun :=
        (ContinuousMap.continuous_postcomp _).comp
          (ContinuousMap.continuous_curry.comp (ContinuousMap.continuous_precomp (consCM n)))
      continuous_invFun :=
        (ContinuousMap.continuous_precomp (unconsCM n)).comp
          (ContinuousMap.continuous_uncurry.comp (ContinuousMap.continuous_postcomp _)) }

-- The section `t ↦ Fin.cons h t` at `h`.
private def consAt (n : ℕ) (h : G) : C(Fin n → G, Fin (n + 1) → G) where
  toFun t := Fin.cons h t
  continuous_toFun := (consCM n).continuous.comp (continuous_const.prodMk continuous_id)

@[simp] private theorem consAt_apply (n : ℕ) (h : G) (t : Fin n → G) :
    consAt n h t = Fin.cons h t := rfl

-- The `(n + 1)`-st curried map at `h` is the `n`-th applied to the section of `x` at `h`.
private theorem curryEquiv_succ_apply (n : ℕ) (x : C(Fin (n + 1) → G, V)) (h : G) :
    (show C(G, TopRep.resolutionX V n) from curryEquiv V (n + 1) x) h =
      curryEquiv V n (x.comp (consAt n h)) := rfl

private theorem evaluate_curryEquiv : ∀ (n : ℕ) (x : C(Fin n → G, V)) (t : Fin n → G),
    evaluate G V n (curryEquiv V n x) t = x t
  | 0, x, t => by
    simp only [evaluate]
    exact congrArg x (Subsingleton.elim _ _)
  | n + 1, x, t => by
    simp only [evaluate]
    rw [curryEquiv_succ_apply, evaluate_curryEquiv n]
    exact congrArg x (Fin.cons_self_tail t)

-- The action `t ↦ g • x(g⁻¹ t)` on `C(Fin n → G, V)`.
private def act (n : ℕ) (g : G) (x : C(Fin n → G, V)) : C(Fin n → G, V) where
  toFun t := V.ρ g (x (fun i => g⁻¹ * t i))
  continuous_toFun := (map_continuous (V.ρ g)).comp
    (x.continuous.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i)))

private theorem curryEquiv_act : ∀ (n : ℕ) (g : G) (x : C(Fin n → G, V)),
    curryEquiv V n (act V n g x) = (TopRep.resolutionX V n).ρ g (curryEquiv V n x)
  | 0, g, x => by
    change V.ρ g (x _) = V.ρ g (x default)
    exact congrArg (fun t => V.ρ g (x t)) (Subsingleton.elim _ _)
  | n + 1, g, x => by
    apply ContinuousMap.ext
    intro h
    change (show C(G, TopRep.resolutionX V n) from curryEquiv V (n + 1) (act V (n + 1) g x)) h =
      (TopRep.resolutionX V n).ρ g
        ((show C(G, TopRep.resolutionX V n) from curryEquiv V (n + 1) x) (g⁻¹ * h))
    rw [curryEquiv_succ_apply, curryEquiv_succ_apply, ← curryEquiv_act n]
    congr 1
    ext t
    simp only [act, ContinuousMap.comp_apply, ContinuousMap.coe_mk, consAt_apply]
    congr 2
    funext i
    induction i using Fin.cases <;> simp

-- The alternating sum of the coordinate deletions.
private def delta (n : ℕ) (x : C(Fin n → G, V)) : C(Fin (n + 1) → G, V) where
  toFun t := ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • x (fun j => t (i.succAbove j))
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    (x.continuous.comp (continuous_pi fun j => continuous_apply (i.succAbove j))).const_smul
      ((-1 : ℤ) ^ i.val)

private theorem delta_apply (n : ℕ) (x : C(Fin n → G, V)) (t : Fin (n + 1) → G) :
    delta V n x t = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • x (fun j => t (i.succAbove j)) := rfl

-- The section at `h` of the alternating sum.
private theorem delta_comp_consAt (n : ℕ) (x : C(Fin (n + 1) → G, V)) (h : G) :
    (delta V (n + 1) x).comp (consAt (n + 1) h) = x - delta V n (x.comp (consAt n h)) := by
  ext t
  simp only [ContinuousMap.comp_apply, consAt_apply, delta_apply, ContinuousMap.sub_apply]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    refine congrArg (fun v => -((-1 : ℤ) ^ i.val • v)) (congrArg x (funext fun j => ?_))
    induction j using Fin.cases with
    | zero => simp
    | succ k => simp [Fin.succ_succAbove_succ]

private theorem curryEquiv_delta : ∀ (n : ℕ) (x : C(Fin n → G, V)),
    curryEquiv V (n + 1) (delta V n x) = (TopRep.d V n).hom (curryEquiv V n x)
  | 0, x => by
    apply ContinuousMap.ext
    intro h
    change curryEquiv V 0 ((delta V 0 x).comp (consAt 0 h)) =
      ((TopRep.d V 0).hom (curryEquiv V 0 x) : C(G, V)) h
    simp only [TopRep.d_zero]
    change (delta V 0 x) (Fin.cons h default) = x default
    rw [delta_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero,
      one_smul]
    exact congrArg x (Subsingleton.elim _ _)
  | n + 1, x => by
    apply ContinuousMap.ext
    intro h
    change curryEquiv V (n + 1) ((delta V (n + 1) x).comp (consAt (n + 1) h)) =
      ((TopRep.d V (n + 1)).hom (curryEquiv V (n + 1) x) :
        C(G, TopRep.resolutionX V (n + 1))) h
    rw [delta_comp_consAt, map_sub, curryEquiv_delta n, TopRep.hom_d_succ]
    rfl

-- A linear equivalence of quotients as an additive equivalence; stated for arbitrary modules, as
-- finding `Add` on the quotient of the cocycles times out in place.
private def quotAddEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] (P : Submodule ℤ M) (Q : Submodule ℤ N) (e : M ≃ₗ[ℤ] N)
    (h : P.map (e : M →ₗ[ℤ] N) = Q) : (M ⧸ P) ≃+ (N ⧸ Q) :=
  AddEquivClass.toAddEquiv (Submodule.Quotient.equiv P Q e h)

-- The action on `C(Fin n → G, V)` as a representation.
private def actRep (n : ℕ) : Representation ℤ G C(Fin n → G, V) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := act V n g
      map_zero' := ContinuousMap.ext fun _ => map_zero (V.ρ g)
      map_add' := fun _ _ => ContinuousMap.ext fun _ => map_add (V.ρ g) _ _ }
  map_one' := by
    refine LinearMap.ext fun x => ContinuousMap.ext fun t => ?_
    simp [act]
  map_mul' g h := by
    refine LinearMap.ext fun x => ContinuousMap.ext fun t => ?_
    simp [act, mul_assoc]

@[simp] private theorem actRep_apply (n : ℕ) (g : G) (x : C(Fin n → G, V)) :
    actRep V n g x = act V n g x := rfl

private theorem delta_add (n : ℕ) (x y : C(Fin n → G, V)) :
    delta V n (x + y) = delta V n x + delta V n y := by
  ext t
  simp [delta_apply, Finset.sum_add_distrib, smul_add]

private theorem delta_smul (n : ℕ) (c : ℤ) (x : C(Fin n → G, V)) :
    delta V n (c • x) = c • delta V n x := by
  ext t
  simp [delta_apply, Finset.smul_sum, smul_comm c]

private theorem delta_act (n : ℕ) (g : G) (x : C(Fin n → G, V)) :
    delta V n (act V n g x) = act V (n + 1) g (delta V n x) := by
  ext t
  simp [delta_apply, act, map_sum, map_zsmul]

-- The alternating sum on invariant cochains.
private def diffLin (n : ℕ) :
    (actRep V (n + 1)).invariants →ₗ[ℤ] (actRep V (n + 2)).invariants where
  toFun x := ⟨delta V (n + 1) x.1, fun g => by
    rw [actRep_apply, ← delta_act, ← actRep_apply, x.2 g]⟩
  map_add' x y := Subtype.ext (delta_add V (n + 1) x.1 y.1)
  map_smul' c x := Subtype.ext (delta_smul V (n + 1) c x.1)

private theorem delta_delta (n : ℕ) (x : C(Fin n → G, V)) :
    delta V (n + 1) (delta V n x) = 0 := by
  apply EquivLike.injective (curryEquiv V (n + 2))
  rw [curryEquiv_delta, curryEquiv_delta, map_zero]
  exact congrArg (fun f => f.hom (curryEquiv V n x)) (TopRep.d_comp_d.{0, u, v} V n)

-- Zero in degree `0`, the image of the previous differential above.
private def boundariesOf : (n : ℕ) → Submodule ℤ (actRep V (n + 1)).invariants
  | 0 => ⊥
  | n + 1 => LinearMap.range (diffLin V n)

private theorem boundariesOf_le (n : ℕ) : boundariesOf V n ≤ LinearMap.ker (diffLin V n) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨x, rfl⟩
    exact Subtype.ext (delta_delta V (n + 1) x.1)

private theorem curryEquiv_invariant_iff (n : ℕ) (x : C(Fin n → G, V)) :
    (∀ g : G, (TopRep.resolutionX.{0, u, v} V n).ρ g (curryEquiv V n x) = curryEquiv V n x) ↔
      ∀ g : G, actRep V n g x = x :=
  forall_congr' fun g => by rw [actRep_apply, ← curryEquiv_act, EquivLike.apply_eq_iff_eq]

-- Currying restricted to invariant cochains.
private def cochainsEquiv (n : ℕ) :
    (actRep V (n + 1)).invariants ≃ₗ[ℤ] (TopRep.homogeneousCochains V).X n :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun x =>
        ⟨curryEquiv V (n + 1) x.1, (curryEquiv_invariant_iff V (n + 1) x.1).mpr x.2⟩
      invFun := fun y => ⟨EquivLike.inv (curryEquiv V (n + 1)) y.1,
        (curryEquiv_invariant_iff V (n + 1) _).mp (by
          rw [EquivLike.apply_inv_apply]
          exact y.2)⟩
      left_inv := fun x => Subtype.ext (EquivLike.inv_apply_apply (curryEquiv V (n + 1)) x.1)
      right_inv := fun y => Subtype.ext (EquivLike.apply_inv_apply (curryEquiv V (n + 1)) y.1)
      map_add' := fun x y => Subtype.ext (map_add (curryEquiv V (n + 1)) x.1 y.1) }

private theorem cochainsEquiv_diff (n : ℕ) (x : (actRep V (n + 1)).invariants) :
    cochainsEquiv V (n + 1) (diffLin V n x) =
      ((TopRep.homogeneousCochains V).d n (n + 1)).hom (cochainsEquiv V n x) := by
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  exact curryEquiv_delta V (n + 1) x.1

-- The cycles of the homogeneous cochains as the kernel of the differential.
private def cyclesIso (n : ℕ) :
    (TopRep.homogeneousCochains V).cycles n ≅
      TopModuleCat.ker ((TopRep.homogeneousCochains V).d n (n + 1)) :=
  Limits.KernelFork.mapIsoOfIsLimit
    ((TopRep.homogeneousCochains V).cyclesIsKernel n (n + 1) (by simp))
    (TopModuleCat.isLimitKer _) (Iso.refl _)

private theorem cyclesIso_inv_comp (n : ℕ) :
    (cyclesIso V n).inv ≫ (TopRep.homogeneousCochains V).iCycles n = TopModuleCat.kerι _ := by
  simp only [cyclesIso, Limits.KernelFork.mapIsoOfIsLimit_inv]
  exact (Limits.KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)

private theorem cyclesIso_hom_comp (n : ℕ) :
    (cyclesIso V n).hom ≫ TopModuleCat.kerι _ = (TopRep.homogeneousCochains V).iCycles n := by
  simp only [cyclesIso, Limits.KernelFork.mapIsoOfIsLimit_hom]
  exact (Limits.KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)

private theorem cyclesIso_hom_apply (n : ℕ) (c : (TopRep.homogeneousCochains V).cycles n) :
    ((cyclesIso V n).hom.hom c).1 = ((TopRep.homogeneousCochains V).iCycles n).hom c := by
  rw [← cyclesIso_hom_comp V n]
  rfl

private def kerEquiv (n : ℕ) :
    LinearMap.ker (diffLin V n) ≃ₗ[ℤ] ((TopRep.homogeneousCochains V).d n (n + 1)).hom.ker :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun z => ⟨cochainsEquiv V n z.1, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← cochainsEquiv_diff,
          LinearMap.mem_ker.mp z.2, map_zero]⟩
      invFun := fun w => ⟨(cochainsEquiv V n).symm w.1, by
        rw [LinearMap.mem_ker]
        apply (cochainsEquiv V (n + 1)).injective
        rw [cochainsEquiv_diff, LinearEquiv.apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.mp w.2⟩
      left_inv := fun z => Subtype.ext ((cochainsEquiv V n).symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext ((cochainsEquiv V n).apply_symm_apply w.1)
      map_add' := fun z z' => Subtype.ext (map_add (cochainsEquiv V n) z.1 z'.1) }

private def cyclesEquiv (n : ℕ) :
    LinearMap.ker (diffLin V n) ≃ₗ[ℤ] ContinuousCohomology.cocycles V n :=
  ((kerEquiv V n).toAddEquiv.trans
    (AddEquivClass.toAddEquiv (cyclesIso V n).symm.toContinuousLinearEquiv)).toIntLinearEquiv

private theorem cyclesEquiv_apply (n : ℕ) (z : LinearMap.ker (diffLin V n)) :
    ((TopRep.homogeneousCochains V).iCycles n).hom (cyclesEquiv V n z) =
      cochainsEquiv V n z.1 :=
  congrArg (fun f => TopModuleCat.Hom.hom f (kerEquiv V n z)) (cyclesIso_inv_comp V n)

private theorem iCycles_injective (n : ℕ) :
    Function.Injective ((TopRep.homogeneousCochains V).iCycles n).hom := by
  intro a b h
  rw [← cyclesIso_hom_apply, ← cyclesIso_hom_apply] at h
  exact EquivLike.injective (cyclesIso V n).toContinuousLinearEquiv (Subtype.ext h)

-- The cohomology in degree `n + 1` as the cokernel of the map to the cycles.
private def homologyIso (n : ℕ) :
    (TopRep.homogeneousCochains V).homology (n + 1) ≅
      TopModuleCat.coker ((TopRep.homogeneousCochains V).toCycles n (n + 1)) :=
  ((TopRep.homogeneousCochains V).homologyIsCokernel n (n + 1) (by simp)).coconePointUniqueUpToIso
    (TopModuleCat.isColimitCoker _)

private theorem cokerπ_homologyIso_inv (n : ℕ) :
    TopModuleCat.cokerπ _ ≫ (homologyIso V n).inv =
      (TopRep.homogeneousCochains V).homologyπ (n + 1) :=
  Limits.IsColimit.comp_coconePointUniqueUpToIso_inv
    ((TopRep.homogeneousCochains V).homologyIsCokernel n (n + 1) (by simp))
    (TopModuleCat.isColimitCoker _) Limits.WalkingParallelPair.one

private theorem map_boundaries (n : ℕ) :
    ((boundariesOf V (n + 1)).comap (LinearMap.ker (diffLin V (n + 1))).subtype).map
        (cyclesEquiv V (n + 1) : _ →ₗ[ℤ] _) =
      ((TopRep.homogeneousCochains V).toCycles n (n + 1)).hom.range := by
  ext w
  obtain ⟨z, rfl⟩ := (cyclesEquiv V (n + 1)).surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_comap,
    Submodule.coe_subtype]
  change z.1 ∈ LinearMap.range (diffLin V n) ↔ _
  have hi : ∀ σ, ((TopRep.homogeneousCochains V).iCycles (n + 1)).hom
      (((TopRep.homogeneousCochains V).toCycles n (n + 1)).hom σ) =
        ((TopRep.homogeneousCochains V).d n (n + 1)).hom σ := fun σ =>
    congrArg (fun f => TopModuleCat.Hom.hom f σ)
      ((TopRep.homogeneousCochains V).toCycles_i n (n + 1))
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨cochainsEquiv V n x, iCycles_injective V (n + 1) ?_⟩
    change ((TopRep.homogeneousCochains V).iCycles (n + 1)).hom
      (((TopRep.homogeneousCochains V).toCycles n (n + 1)).hom (cochainsEquiv V n x)) = _
    rw [hi, cyclesEquiv_apply, ← cochainsEquiv_diff, hx]
  · rintro ⟨σ, hσ⟩
    change ((TopRep.homogeneousCochains V).toCycles n (n + 1)).hom σ = _ at hσ
    refine ⟨(cochainsEquiv V n).symm σ, (cochainsEquiv V (n + 1)).injective ?_⟩
    rw [cochainsEquiv_diff, LinearEquiv.apply_symm_apply, ← cyclesEquiv_apply, ← hσ, hi]

-- The quotient of the cocycles by the boundaries, compared with the cohomology.
private def cohomologyEquiv : (n : ℕ) →
    (LinearMap.ker (diffLin V n) ⧸
      (boundariesOf V n).comap (LinearMap.ker (diffLin V n)).subtype) ≃ₗ[ℤ]
        continuousCohomology n V
  | 0 => AddEquiv.toIntLinearEquiv
      (((AddEquivClass.toAddEquiv (Submodule.quotEquivOfEqBot _ (by simp [boundariesOf]))).trans
        (AddEquivClass.toAddEquiv (cyclesEquiv V 0))).trans (AddEquivClass.toAddEquiv
          (TopRep.homogeneousCochains V).isoHomologyπ₀.toContinuousLinearEquiv))
  | n + 1 => AddEquiv.toIntLinearEquiv
      ((quotAddEquiv _ _ (cyclesEquiv V (n + 1)) (map_boundaries V n)).trans
        (AddEquivClass.toAddEquiv (homologyIso V n).symm.toContinuousLinearEquiv))

private theorem cohomologyEquiv_apply (n : ℕ) (z : LinearMap.ker (diffLin V n)) :
    cohomologyEquiv V n (Submodule.Quotient.mk z) =
      (ContinuousCohomology.π V n).hom (cyclesEquiv V n z) := by
  cases n with
  | zero => rfl
  | succ n =>
    exact congrArg (fun f => TopModuleCat.Hom.hom f (cyclesEquiv V (n + 1) z))
      (cokerπ_homologyIso_inv V n)

private theorem zeroComparison (z : LinearMap.ker (diffLin V 0)) :
    ((ContinuousCohomology.zeroIso V).hom.hom
      (cohomologyEquiv V 0 (Submodule.Quotient.mk z))).val = z.val.val (fun _ => 1) := by
  rw [cohomologyEquiv_apply]
  have h1 : (TopRep.homogeneousCochains V).isoHomologyπ₀.inv.hom
      ((ContinuousCohomology.π V 0).hom (cyclesEquiv V 0 z)) = cyclesEquiv V 0 z :=
    (TopRep.homogeneousCochains V).isoHomologyπ₀.hom_inv_id_apply _
  have h2 := cyclesIso_hom_apply V 0 (cyclesEquiv V 0 z)
  rw [cyclesEquiv_apply] at h2
  change ((cyclesIso V 0).hom.hom ((TopRep.homogeneousCochains V).isoHomologyπ₀.inv.hom
      ((ContinuousCohomology.π V 0).hom (cyclesEquiv V 0 z)))).val.val 1 = _
  rw [h1, h2]
  change z.val.val (Fin.cons 1 default) = z.val.val (fun _ => 1)
  exact congrArg z.val.val (funext fun i => by refine Fin.cases ?_ (fun j => j.elim0) i; rfl)

omit V

-- `prefixProducts` is Mathlib's `Fin.partialProd`.
private theorem prefixProducts_eq (n : ℕ) (t : Fin n → G) :
    prefixProducts G n t = Fin.partialProd t := rfl

private theorem continuous_prefixProducts (n : ℕ) :
    Continuous (fun t : Fin n → G => prefixProducts G n t) := by
  simp only [prefixProducts_eq]
  refine continuous_pi fun i => ?_
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.partialProd_zero]
    exact continuous_const
  | succ i ih =>
    simp only [Fin.partialProd_succ]
    exact ih.mul (continuous_apply i)

variable (G) in
-- The inverse of evaluation on prefix products, `s ↦ s₀ • y (s₀⁻¹ s₁, …, sₙ₋₁⁻¹ sₙ)`.
private def inhomInv (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) (n : ℕ)
    (y : C(Fin n → G, coefficient G A)) : C(Fin (n + 1) → G, coefficient G A) where
  toFun s := (coefficient G A).ρ (s 0) (y (fun i => (s i.castSucc)⁻¹ * s i.succ))
  continuous_toFun := by
    have hq : Continuous fun s : Fin (n + 1) → G => fun i : Fin n => (s i.castSucc)⁻¹ * s i.succ :=
      continuous_pi fun i => (continuous_apply i.castSucc).inv.mul (continuous_apply i.succ)
    have hp : Continuous fun s : Fin (n + 1) → G =>
        (s 0, y (fun i => (s i.castSucc)⁻¹ * s i.succ)) :=
      (continuous_apply 0).prodMk (y.continuous.comp hq)
    exact (show Continuous fun p : G × coefficient G A => (coefficient G A).ρ p.1 p.2 from
      (Action.isContinuous_def _).mp A.obj.property).comp hp

variable (G) in
-- Evaluation on prefix products.
private def inhomEquiv (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) (n : ℕ) :
    (actRep (coefficient G A) (n + 1)).invariants ≃ₗ[ℤ] C(Fin n → G, coefficient G A) where
  toFun x := ⟨fun t => x.1 (prefixProducts G n t),
    x.1.continuous.comp (continuous_prefixProducts n)⟩
  invFun y := ⟨inhomInv G A n y, fun g => by
      refine ContinuousMap.ext fun s => ?_
      change (coefficient G A).ρ g ((coefficient G A).ρ (g⁻¹ * s 0)
        (y (fun i => (g⁻¹ * s i.castSucc)⁻¹ * (g⁻¹ * s i.succ)))) =
          (coefficient G A).ρ (s 0) (y (fun i => (s i.castSucc)⁻¹ * s i.succ))
      rw [ContRepresentation.apply_apply, mul_inv_cancel_left]
      congr 2
      funext i
      simp [mul_assoc]⟩
  map_add' x x' := rfl
  map_smul' c x := rfl
  left_inv x := by
    apply Subtype.ext
    ext s
    change (coefficient G A).ρ (s 0)
      (x.1 (prefixProducts G n (fun i => (s i.castSucc)⁻¹ * s i.succ))) = x.1 s
    rw [show prefixProducts G n (fun i => (s i.castSucc)⁻¹ * s i.succ) = fun k => (s 0)⁻¹ * s k from
      funext fun k => eq_inv_mul_of_mul_eq (congrFun (Fin.partialProd_left_inv s) k)]
    exact congrArg (fun f : C(Fin (n + 1) → G, coefficient G A) => f s) (x.2 (s 0))
  right_inv y := by
    ext t
    change (coefficient G A).ρ (prefixProducts G n t 0)
      (y (fun i => (prefixProducts G n t i.castSucc)⁻¹ * prefixProducts G n t i.succ)) = y t
    simp [prefixProducts_eq, Fin.partialProd_succ]

variable (G) in
private def model (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    CohomologyModel G A where
  action n := actRep (coefficient G A) (n + 1)
  action_apply _ _ _ _ := rfl
  invariant_iff n x := by
    rw [Representation.mem_invariants]
    constructor
    · intro h g t
      have := congrArg (fun y : C(Fin (n + 1) → G, coefficient G A) => y (fun i => g * t i))
        (h g)
      simpa [act] using this.symm
    · intro h g
      ext t
      simp only [actRep_apply, act, ContinuousMap.coe_mk]
      rw [← h g (fun i => g⁻¹ * t i)]
      simp
  differential n := diffLin (coefficient G A) n
  differential_apply _ _ _ := rfl
  square_zero n := LinearMap.ext fun x => Subtype.ext (delta_delta (coefficient G A) (n + 1) x.1)
  boundaries n := boundariesOf (coefficient G A) n
  boundaries_zero := rfl
  boundaries_succ _ := rfl
  boundaries_le_cycles n := boundariesOf_le (coefficient G A) n
  curry n := curryEquiv (coefficient G A) (n + 1)
  curry_apply n x t := evaluate_curryEquiv (coefficient G A) (n + 1) x t
  curry_action n g x := curryEquiv_act (coefficient G A) (n + 1) g x
  cochainsComparison n := cochainsEquiv (coefficient G A) n
  cochainsComparison_apply _ _ := rfl
  comparison_differential n x := cochainsEquiv_diff (coefficient G A) n x
  cyclesComparison n := cyclesEquiv (coefficient G A) n
  cyclesComparison_apply n z := cyclesEquiv_apply (coefficient G A) n z
  cohomologyComparison n := cohomologyEquiv (coefficient G A) n
  cohomologyComparison_apply n z := cohomologyEquiv_apply (coefficient G A) n z
  zeroComparison_apply z := zeroComparison (coefficient G A) z
  inhomogeneousComparison n := inhomEquiv G A n
  inhomogeneousComparison_apply _ _ _ := rfl

end WantedExt.RepresentationTheory.ProfiniteGroupCohomology

end Construction

noncomputable section

namespace WantedExt.RepresentationTheory.ProfiniteGroupCohomology

/-- **Cohomology of a profinite group with discrete coefficients.** For a profinite group
`G` and a discrete continuous integer `G`-module `A`, construct the homogeneous continuous
cochain model: the inverse-translation action, its equivariant invariants, the alternating
omission coboundary with square zero, and cohomology as its kernel modulo the preceding image
(with zero coboundaries in degree zero). Evaluation at `1` identifies degree-zero cohomology
with `A^G`. Evaluation on successive prefix products identifies homogeneous and inhomogeneous
continuous cochains. Compactness of `G` gives compact-open currying to Mathlib's iterated
continuous functions; this comparison respects the action, differential, cocycles and quotient
maps and identifies the cohomology with `continuousCohomology` over `ℤ` on the same discrete
coefficients.

Sources: Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, second edition, electronic
version 2.3 (May 2020), Chapter I, §2, pp. 12–14, Definition (1.2.2), and Chapter II, §7,
the remark after (2.7.1), p. 137,
https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/;
Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §§1,4,
https://www.jmilne.org/math/CourseNotes/CFT.pdf;
Sharifi, *Group and Galois Cohomology*, Definition 2.2.11,
https://www.math.ucla.edu/~sharifi/groupcoh.pdf. -/
public def profiniteGroupCohomology
    (G : ProfiniteGrp.{u}) (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    CohomologyModel G A :=
  model G A

end WantedExt.RepresentationTheory.ProfiniteGroupCohomology

end
