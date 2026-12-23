/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.ModuleMaps
public import MathlibExt.CategoryTheory.DGModuleStablePart
public import MathlibExt.CategoryTheory.DGModuleCone

/-!
# A contractible summand for factoring maps of DG modules

The path object has terms `(v, w, h)` in degrees `i`, `i`, and `i-1`. Its differential
has last coordinate `v - d h`; a degree-`p` action on that coordinate has sign `(-1)^p`.
The shifted-coordinate construction is adapted from `DGModuleStablePart`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels.StablePart (act_d act_comp)
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension.Path
universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (M N : RightModule k C)

/-- The complex obtained by evaluating a right module at an object. -/
abbrev V (M : RightModule k C) (x : Cᵒᵖ) := M.toEnrichedFunctor.obj x
/-- A term of the mapping path: two values in degree `i` and one in the preceding degree. -/
abbrev T (x : Cᵒᵖ) (i : ℤ) :=
  Fiber M x i × Fiber N x i × (∀ j : {j : ℤ // j + 1 = i}, Fiber M x j.val)

/-- The two unshifted coordinates and the value at the preceding index determine a path term. -/
theorem term_ext {x : Cᵒᵖ} {i l : ℤ} (hl : l + 1 = i) {s t : T M N x i}
    (h₁ : s.1 = t.1) (h₂ : s.2.1 = t.2.1) (h₃ : s.2.2 ⟨l, hl⟩ = t.2.2 ⟨l, hl⟩) : s = t := by
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  funext ⟨j, hj⟩
  obtain rfl : j = l := by omega
  exact h₃

/-- The differential of the path object, including the correction in the last coordinate. -/
def pathD (x : Cᵒᵖ) (i : ℤ) : T M N x i →ₗ[k] T M N x (i + 1) where
  toFun t := ((V M x).d i (i + 1) t.1,
    (V N x).d i (i + 1) t.2.1, fun ⟨j, hj⟩ => by
      have hji : j = i := by omega
      subst j
      exact t.1 - (V M x).d (i - 1) i (t.2.2 ⟨i - 1, by omega⟩))
  map_add' s t := by
    refine term_ext M N (l := i) rfl (map_add _ _ _) (map_add _ _ _) ?_
    dsimp
    simp only [map_add]
    abel
  map_smul' r t := by
    refine term_ext M N (l := i) rfl (map_smul _ _ _) (map_smul _ _ _) ?_
    dsimp
    simp only [map_smul, smul_sub]

/-- The shifted coordinate of the differential is the first coordinate minus the differential of
the shifted one. -/
theorem pathD_last {x : Cᵒᵖ} {i l : ℤ} (t : T M N x i) (hl : l + 1 = i) :
    (pathD M N x i t).2.2 ⟨i, rfl⟩ = t.1 - (V M x).d l i (t.2.2 ⟨l, hl⟩) := by
  obtain rfl : l = i - 1 := by omega
  rfl

/-- The mapping path complex at an object of the indexing DG category. -/
def pathComplex (x : Cᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i => ModuleCat.of k (T M N x i))
    (fun i => ModuleCat.ofHom (pathD M N x i)) (by
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change pathD M N x (i + 1) (pathD M N x i t) = 0
      have dd (U : RightModule k C) (j l m : ℤ) (v : Fiber U x j) :
          (V U x).d l m ((V U x).d j l v) = 0 := by
        rw [← ConcreteCategory.comp_apply, d_comp_d]
        rfl
      refine term_ext M N (l := i + 1) rfl (dd M _ _ _ _) (dd N _ _ _ _) ?_
      rw [pathD_last M N _ (l := i) rfl, pathD_last M N _ (l := i - 1) (by omega)]
      change (V M x).d i (i + 1) t.1 - _ = 0
      rw [map_sub, dd, sub_zero, sub_self])

/-- At consecutive degrees the differential of the path complex is its coordinate differential. -/
theorem path_d (x : Cᵒᵖ) (i : ℤ) : (pathComplex M N x).d i (i + 1) =
    ModuleCat.ofHom (pathD M N x i) :=
  CochainComplex.of_d (fun j => ModuleCat.of k (T M N x j))
    (fun j => ModuleCat.ofHom (pathD M N x j)) i

variable {x y z : Cᵒᵖ} {p q n i j l : ℤ}

/-- The action on one graded term, with the shift sign in the last coordinate. -/
def actionAt (a : DGHom k p x y) (h : i + p = j) :
    T M N x i →ₗ[k] T M N y j where
  toFun t := (act M a h t.1, act N a h t.2.1,
    fun r => p.negOnePow • act M a (show i - 1 + p = r.val by omega) (t.2.2 ⟨i - 1, by omega⟩))
  map_add' t t' := by
    refine term_ext M N (l := j - 1) (by omega) (map_add _ _ _) (map_add _ _ _) ?_
    dsimp
    rw [map_add, smul_add]
  map_smul' c t := by
    refine term_ext M N (l := j - 1) (by omega) (map_smul _ _ _) (map_smul _ _ _) ?_
    dsimp
    rw [map_smul, smul_comm]

/-- The action on the preceding-degree coordinate carries the sign of the acting degree. -/
theorem actionAt_last (a : DGHom k p x y) (h : i + p = j) (t : T M N x i)
    {r : ℤ} (hl : l + 1 = i) (hr : r + 1 = j) :
    (actionAt M N a h t).2.2 ⟨r, hr⟩ =
      p.negOnePow • act M a (show l + p = r by omega) (t.2.2 ⟨l, hl⟩) := by
  obtain rfl : l = i - 1 := by omega
  rfl

/-- Assemble the actions on graded terms into homogeneous cochains. -/
def pathAction (x y : Cᵒᵖ) (p : ℤ) : DGHom k p x y →ₗ[k]
    DGHom k p (pathComplex M N x) (pathComplex M N y) where
  toFun a := Cochain.mk fun _ _ h => ModuleCat.ofHom (actionAt M N a h)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change actionAt M N (a + b) h t = actionAt M N a h t + actionAt M N b h t
    have add (U : RightModule k C) {m n : ℤ} (e : m + p = n) (v : Fiber U x m) :
        act U (a + b) e v = act U a e v + act U b e v :=
      by unfold act; rw [map_add]; rfl
    refine term_ext M N (l := j - 1) (by omega) (add M _ _) (add N _ _) ?_
    dsimp [actionAt]
    rw [add, smul_add]
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change actionAt M N (c • a) h t = c • actionAt M N a h t
    have smul (U : RightModule k C) {m n : ℤ} (e : m + p = n) (v : Fiber U x m) :
        act U (c • a) e v = c • act U a e v :=
      by unfold act; rw [map_smul]; rfl
    refine term_ext M N (l := j - 1) (by omega) (smul M _ _) (smul N _ _) ?_
    dsimp [actionAt]
    rw [smul, smul_comm]

/-- The coordinate action satisfies the differential rule for a homogeneous cochain. -/
theorem actionAt_d (a : DGHom k p x y) (h : i + p = j) (t : T M N x i) :
    actionAt M N (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) t =
      pathD M N y j (actionAt M N a h t) +
        (p + 1).negOnePow • actionAt M N a (show i + 1 + p = j + 1 by omega) (pathD M N x i t) := by
  refine term_ext M N (l := j) rfl (act_d (M := M) a h t.1)
    (act_d (M := N) a h t.2.1) ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, j = r + 1 := ⟨j - 1, by omega⟩
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  rw [actionAt_last M N _ _ _ (l := m) rfl, pathD_last M N _ (l := r) rfl,
    actionAt_last M N _ _ _ (l := m + 1) rfl, actionAt_last M N _ _ _ (l := m) rfl,
    pathD_last M N _ (l := m) rfl, act_d (M := M) a (show m + p = r by omega)]
  change _ = act M a h t.1 - _ + _
  rw [Int.negOnePow_succ]
  rcases Int.units_eq_one_or p.negOnePow with he | he <;>
    simp only [he, neg_neg, Units.neg_smul, one_smul, map_neg, map_sub] <;> abel

/-- The coordinate action respects signed composition of homogeneous cochains. -/
theorem actionAt_comp (a : DGHom k p x y) (b : DGHom k q y z) (e : p + q = n)
    (h : i + p = j) (g : j + q = l) (t : T M N x i) :
    actionAt M N (dgComp k a b e) (show i + n = l by omega) t =
      (p * q).negOnePow • actionAt M N b g (actionAt M N a h t) := by
  refine term_ext M N (l := l - 1) (by omega) (act_comp (M := M) a b e h g t.1)
    (act_comp (M := N) a b e h g t.2.1) ?_
  simp only [Prod.smul_snd, Pi.smul_apply]
  rw [actionAt_last M N (i := i) _ _ _ (l := i - 1) (by omega),
    actionAt_last M N _ _ _ (l := j - 1) (by omega),
    actionAt_last M N (i := i) _ _ _ (l := i - 1) (by omega),
    act_comp (M := M) a b e (show i - 1 + p = j - 1 by omega) (show j - 1 + q = l - 1 by omega)]
  subst n
  rw [Int.negOnePow_add, mul_smul]
  rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
    rcases Int.units_eq_one_or q.negOnePow with hq | hq <;>
    simp only [hp, hq, Units.neg_smul, one_smul, map_neg, smul_neg]

/-- The path complexes with their homogeneous module actions. -/
def pathModule : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (pathComplex M N) (fun {x y} => pathAction M N x y) ?_ ?_ ?_⟩
  · intro x y p a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j h => ?_
    obtain rfl : j = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) h (i + p) (i + 1) (by omega) rfl, path_d M N, path_d M N]
    exact ModuleCat.hom_ext (LinearMap.ext (actionAt_d M N a (i := i) rfl))
  · intro x
    rw [dgId_linearHomComplex]
    apply Cochain.ext₀
    intro i
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change T M N x i at t
    change actionAt M N (dgId k x) (add_zero i) t = t
    have hid (U : RightModule k C) {m : ℤ} (v : Fiber U x m) :
        act U (dgId k x) (add_zero m) v = v := by
      unfold act
      rw [EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
      rfl
    refine term_ext M N (l := i - 1) (by omega) (hid M _) (hid N _) ?_
    rw [actionAt_last M N (i := i) _ _ _ (l := i - 1) (by omega), Int.negOnePow_zero, one_smul, hid]
  · intro x y z p q n a b e
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    exact ModuleCat.hom_ext (LinearMap.ext (actionAt_comp M N a b e (i := i) rfl
      (l := j) (by omega)))

/-- The path module acts on elements by the signed coordinate formula. -/
theorem path_act (a : DGHom k p x y) (h : i + p = j) (t : T M N x i) :
    act (pathModule M N) a h t = actionAt M N a h t := by
  unfold act pathModule
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

end MathlibExt.DGPerfectExtension.Path
