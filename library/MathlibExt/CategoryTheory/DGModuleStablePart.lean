/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGQuasiFunctorModels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cutting down a cofibrant DG module up to homotopy

Let `M` be a cofibrant right DG module and `S` a graded submodule closed under the differential
and the DG action. Suppose `S` is dense: at every object and degree it contains representatives
of all cohomology classes of `M`, and each element of `S` that bounds in `M` also bounds in `S`.
Then `M` admits an endomorphism with image in `S` that is homotopic to the identity in the
DG module Hom complex.
-/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.PerfectDGModuleModels

universe u

variable {k : Type u} [CommRing k]

/-- A cycle represents zero in homology exactly when it is a boundary. -/
public theorem cycle_zero {S : ShortComplex (ModuleCat.{u} k)} {z : S.cycles} :
    S.homologyπ z = 0 ↔ ∃ u : S.X₁, S.f u = S.iCycles z := by
  rw [← (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance |>.eq_iff,
    map_zero, ← ConcreteCategory.comp_apply, S.homology_π_ι, ConcreteCategory.comp_apply,
    S.moduleCat_pOpcycles_eq_zero_iff]
  rfl

/-- The second map of the short complex kills the image of every cycle. -/
public theorem cycle_closed (S : ShortComplex (ModuleCat.{u} k)) (z : S.cycles) :
    S.g (S.iCycles z) = 0 := by
  rw [← ConcreteCategory.comp_apply, S.iCycles_g]
  rfl

/-- A morphism is a quasi-isomorphism if every target cycle lifts to a source cycle and every
source cycle whose image is a boundary is a boundary. -/
public theorem quasiIso_of_lifts {S T : ShortComplex (ModuleCat.{u} k)} (f : S ⟶ T)
    (inj : ∀ (v : S.X₂), S.g v = 0 → ∀ w : T.X₁, T.f w = f.τ₂ v → ∃ u, S.f u = v)
    (surj : ∀ (v : T.X₂), T.g v = 0 → ∃ u, S.g u = 0 ∧ f.τ₂ u = v) :
    ShortComplex.QuasiIso f := by
  have hπ (z : S.cycles) : ShortComplex.homologyMap f (S.homologyπ z) =
      T.homologyπ (ShortComplex.cyclesMap f z) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
  have hi (z : S.cycles) : T.iCycles (ShortComplex.cyclesMap f z) = f.τ₂ (S.iCycles z) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply]
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance x
    rw [hπ, cycle_zero, hi] at hx
    exact cycle_zero.mpr (inj _ (cycle_closed _ z) _ hx.choose_spec)
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance y
    obtain ⟨u, hu, he⟩ := surj _ (cycle_closed _ z)
    let x := S.moduleCatCyclesIso.inv ⟨u, hu⟩
    have e : S.iCycles x = u := by
      unfold x
      rw [← ConcreteCategory.comp_apply, S.moduleCatCyclesIso_inv_iCycles]
      rfl
    refine ⟨S.homologyπ x, (hπ x).trans (congrArg T.homologyπ ?_)⟩
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    rw [hi, e, he]

variable {C : DGCat k} (M : RightModule k C)

/-- Values of a right module in a given degree. -/
public abbrev Fiber (x : Cᵒᵖ) (n : ℤ) := (M.toEnrichedFunctor.obj x).X n

/-- Action of a homogeneous element on one graded piece. -/
public abbrev act {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) {i j : ℤ} (h : i + p = j) :
    Fiber M x i →ₗ[k] Fiber M y j :=
  ((M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h).hom

/-- A submodule closed under the DG action and differential. -/
public structure StablePart where
  piece : ∀ x n, Submodule k (Fiber M x n)
  diff : ∀ {x i j} {v : Fiber M x i}, v ∈ piece x i →
    (M.toEnrichedFunctor.obj x).d i j v ∈ piece x j
  action : ∀ {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (h : i + p = j)
    {v : Fiber M x i}, v ∈ piece x i → act M a h v ∈ piece y j

namespace StablePart

variable {M} (S : StablePart M)

private abbrev V (x : Cᵒᵖ) := M.toEnrichedFunctor.obj x

-- Index the last coordinate by a proof of adjacency, so all its projections are cast-free.
private abbrev PathTerm (x : Cᵒᵖ) (i : ℤ) :=
  Fiber M x i × S.piece x i × (∀ j : {j : ℤ // j + 1 = i}, Fiber M x j.val)

private theorem term_ext {x : Cᵒᵖ} {i l : ℤ} (hl : l + 1 = i) {s t : S.PathTerm x i}
    (h₁ : s.1 = t.1) (h₂ : s.2.1.val = t.2.1.val) (h₃ : s.2.2 ⟨l, hl⟩ = t.2.2 ⟨l, hl⟩) :
    s = t := by
  refine Prod.ext h₁ (Prod.ext (Subtype.ext h₂) ?_)
  funext ⟨j, hj⟩
  obtain rfl : j = l := by omega
  exact h₃

private def pathD (x : Cᵒᵖ) (i : ℤ) : S.PathTerm x i →ₗ[k] S.PathTerm x (i + 1) where
  toFun t := ((V (M := M) x).d i (i + 1) t.1,
    ⟨(V (M := M) x).d i (i + 1) t.2.1, S.diff t.2.1.property⟩, fun ⟨j, hj⟩ => by
      have : j = i := by omega
      subst j
      exact t.1 - t.2.1.val - (V (M := M) x).d (i - 1) i (t.2.2 ⟨i - 1, by omega⟩))
  map_add' s t := by
    refine S.term_ext (l := i) rfl (map_add _ _ _) (map_add _ _ _) ?_
    dsimp
    simp only [map_add]
    abel
  map_smul' r t := by
    refine S.term_ext (l := i) rfl (map_smul _ _ _) (map_smul _ _ _) ?_
    dsimp
    simp only [map_smul, smul_sub]

private theorem pathD_last {x : Cᵒᵖ} {i l : ℤ} (t : S.PathTerm x i) (hl : l + 1 = i) :
    (S.pathD x i t).2.2 ⟨i, rfl⟩ = t.1 - t.2.1.val - (V (M := M) x).d l i (t.2.2 ⟨l, hl⟩) := by
  obtain rfl : l = i - 1 := by omega
  rfl

private def pathComplex (x : Cᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i => ModuleCat.of k (S.PathTerm x i))
    (fun i => ModuleCat.ofHom (S.pathD x i)) (by
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change S.pathD x (i + 1) (S.pathD x i t) = 0
      have dd (j l m : ℤ) (v : Fiber M x j) :
          (V (M := M) x).d l m ((V (M := M) x).d j l v) = 0 := by
        rw [← ConcreteCategory.comp_apply, d_comp_d]
        rfl
      refine S.term_ext (l := i + 1) rfl (dd _ _ _ _) (dd _ _ _ _) ?_
      rw [S.pathD_last _ (l := i) rfl, S.pathD_last _ (l := i - 1) (by omega)]
      change (V (M := M) x).d i (i + 1) t.1 - (V (M := M) x).d i (i + 1) t.2.1 - _ = 0
      rw [map_sub, map_sub, dd, sub_zero, sub_self])

private theorem path_d (x : Cᵒᵖ) (i : ℤ) : (S.pathComplex x).d i (i + 1) =
    ModuleCat.ofHom (S.pathD x i) :=
  CochainComplex.of_d (fun j => ModuleCat.of k (S.PathTerm x j))
    (fun j => ModuleCat.ofHom (S.pathD x j)) i

variable {x y z : Cᵒᵖ} {p q n i j l : ℤ}

private def actionAt (a : DGHom k p x y) (h : i + p = j) :
    S.PathTerm x i →ₗ[k] S.PathTerm y j where
  toFun t := (act M a h t.1, ⟨act M a h t.2.1, S.action a h t.2.1.property⟩,
    fun r => p.negOnePow • act M a (show i - 1 + p = r.val by omega) (t.2.2 ⟨i - 1, by omega⟩))
  map_add' t t' := by
    refine S.term_ext (l := j - 1) (by omega) (map_add _ _ _) (map_add _ _ _) ?_
    dsimp
    rw [map_add, smul_add]
  map_smul' c t := by
    refine S.term_ext (l := j - 1) (by omega) (map_smul _ _ _) (map_smul _ _ _) ?_
    dsimp
    rw [map_smul, smul_comm]

private theorem actionAt_last (a : DGHom k p x y) (h : i + p = j) (t : S.PathTerm x i)
    {r : ℤ} (hl : l + 1 = i) (hr : r + 1 = j) :
    (S.actionAt a h t).2.2 ⟨r, hr⟩ =
      p.negOnePow • act M a (show l + p = r by omega) (t.2.2 ⟨l, hl⟩) := by
  obtain rfl : l = i - 1 := by omega
  rfl

private def pathAction (x y : Cᵒᵖ) (p : ℤ) : DGHom k p x y →ₗ[k]
    DGHom k p (S.pathComplex x) (S.pathComplex y) where
  toFun a := Cochain.mk fun _ _ h => ModuleCat.ofHom (S.actionAt a h)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change S.actionAt (a + b) h t = S.actionAt a h t + S.actionAt b h t
    have add {m n : ℤ} (e : m + p = n) (v : Fiber M x m) :
        act M (a + b) e v = act M a e v + act M b e v :=
      by unfold act; rw [map_add]; rfl
    refine S.term_ext (l := j - 1) (by omega) (add _ _) (add _ _) ?_
    dsimp [actionAt]
    rw [add, smul_add]
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change S.actionAt (c • a) h t = c • S.actionAt a h t
    have smul {m n : ℤ} (e : m + p = n) (v : Fiber M x m) :
        act M (c • a) e v = c • act M a e v :=
      by unfold act; rw [map_smul]; rfl
    refine S.term_ext (l := j - 1) (by omega) (smul _ _) (smul _ _) ?_
    dsimp [actionAt]
    rw [smul, smul_comm]

/-- The differential of a homogeneous morphism acts by the graded commutator of the module
differential with its action. -/
public theorem act_d (a : DGHom k p x y) (h : i + p = j) (v : Fiber M x i) :
    act M (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) v =
      (M.toEnrichedFunctor.obj y).d j (j + 1) (act M a h v) +
      (p + 1).negOnePow • act M a (show i + 1 + p = j + 1 by omega)
        ((M.toEnrichedFunctor.obj x).d i (i + 1) v) := by
  unfold act
  rw [EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
    δ_v _ _ rfl _ i (j + 1) _ j (i + 1) (by omega) rfl]
  rfl

/-- A homogeneous composite acts by the two successive actions with the Koszul sign. -/
public theorem act_comp (a : DGHom k p x y) (b : DGHom k q y z) (e : p + q = n)
    (h : i + p = j) (g : j + q = l) (v : Fiber M x i) :
    act M (dgComp k a b e) (show i + n = l by omega) v =
      (p * q).negOnePow • act M b g (act M a h v) := by
  unfold act
  rw [EnrichedFunctor.dgMap_dgComp, dgComp_v k _ _ e i j l h g]
  rfl

private theorem actionAt_d (a : DGHom k p x y) (h : i + p = j) (t : S.PathTerm x i) :
    S.actionAt (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) t =
      S.pathD y j (S.actionAt a h t) +
        (p + 1).negOnePow • S.actionAt a (show i + 1 + p = j + 1 by omega) (S.pathD x i t) := by
  refine S.term_ext (l := j) rfl (act_d a h t.1) (act_d a h t.2.1.val) ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, j = r + 1 := ⟨j - 1, by omega⟩
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  rw [S.actionAt_last _ _ _ (l := m) rfl, S.pathD_last _ (l := r) rfl,
    S.actionAt_last _ _ _ (l := m + 1) rfl, S.actionAt_last _ _ _ (l := m) rfl,
    S.pathD_last _ (l := m) rfl, act_d a (show m + p = r by omega)]
  change _ = act M a h t.1 - act M a h t.2.1.val - _ + _
  rw [Int.negOnePow_succ]
  rcases Int.units_eq_one_or p.negOnePow with he | he <;>
    simp only [he, neg_neg, Units.neg_smul, one_smul, map_neg, map_sub] <;> abel

private theorem actionAt_comp (a : DGHom k p x y) (b : DGHom k q y z) (e : p + q = n)
    (h : i + p = j) (g : j + q = l) (t : S.PathTerm x i) :
    S.actionAt (dgComp k a b e) (show i + n = l by omega) t =
      (p * q).negOnePow • S.actionAt b g (S.actionAt a h t) := by
  refine S.term_ext (l := l - 1) (by omega) (act_comp a b e h g t.1)
    (act_comp a b e h g t.2.1.val) ?_
  simp only [Prod.smul_snd, Pi.smul_apply]
  rw [S.actionAt_last (i := i) _ _ _ (l := i - 1) (by omega),
    S.actionAt_last _ _ _ (l := j - 1) (by omega),
    S.actionAt_last (i := i) _ _ _ (l := i - 1) (by omega),
    act_comp a b e (show i - 1 + p = j - 1 by omega) (show j - 1 + q = l - 1 by omega)]
  subst n
  rw [Int.negOnePow_add, mul_smul]
  rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
    rcases Int.units_eq_one_or q.negOnePow with hq | hq <;>
    simp only [hp, hq, Units.neg_smul, one_smul, map_neg, smul_neg]

private def pathModule : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap S.pathComplex (fun {x y} => S.pathAction x y) ?_ ?_ ?_⟩
  · intro x y p a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j h => ?_
    obtain rfl : j = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) h (i + p) (i + 1) (by omega) rfl, S.path_d, S.path_d]
    exact ModuleCat.hom_ext (LinearMap.ext (S.actionAt_d a (i := i) rfl))
  · intro x
    rw [dgId_linearHomComplex]
    apply Cochain.ext₀
    intro i
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change S.PathTerm x i at t
    change S.actionAt (dgId k x) (add_zero i) t = t
    have hid {m : ℤ} (v : Fiber M x m) : act M (dgId k x) (add_zero m) v = v := by
      unfold act
      rw [EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
      rfl
    refine S.term_ext (l := i - 1) (by omega) (hid _) (hid _) ?_
    rw [S.actionAt_last (i := i) _ _ _ (l := i - 1) (by omega), Int.negOnePow_zero, one_smul, hid]
  · intro x y z p q n a b e
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    exact ModuleCat.hom_ext (LinearMap.ext (S.actionAt_comp a b e (i := i) rfl
      (l := j) (by omega)))

private theorem path_act (a : DGHom k p x y) (h : i + p = j) (t : S.PathTerm x i) :
    act S.pathModule a h t = S.actionAt a h t := by
  unfold act pathModule
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

private def projAt (x : Cᵒᵖ) : S.pathComplex x ⟶ V (M := M) x :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.fst k _ _)) (by
    intro i
    rw [S.path_d]
    rfl)

private def proj : S.pathModule ⟶ M := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (S.projAt x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    exact congrArg Prod.fst (S.path_act a h t)

private theorem proj_component (x : Cᵒᵖ) : moduleComponent S.proj x = S.projAt x := by
  ext1 i
  change (S.proj.dgApp x : Cochain _ _ 0).v i i _ = _
  unfold proj
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

/-- A stable part of a right DG module is dense if, at every object and degree, it contains
representatives of all cohomology classes and primitives for those of its elements that are
boundaries in the ambient complex. -/
@[expose] public def Dense : Prop :=
  ∀ (x : Cᵒᵖ) (i : ℤ),
    (∀ v : Fiber M x (i + 1), (M.toEnrichedFunctor.obj x).d (i + 1) (i + 1 + 1) v = 0 →
      ∃ u : Fiber M x i, v - (M.toEnrichedFunctor.obj x).d i (i + 1) u ∈ S.piece x (i + 1)) ∧
    (∀ v : Fiber M x i, (M.toEnrichedFunctor.obj x).d i (i + 1) v ∈ S.piece x (i + 1) →
      ∃ u : S.piece x i, (M.toEnrichedFunctor.obj x).d i (i + 1) u =
        (M.toEnrichedFunctor.obj x).d i (i + 1) v)

private theorem proj_quasiIso (hS : S.Dense) (x : Cᵒᵖ) : QuasiIso (S.projAt x) := by
  rw [quasiIso_iff]
  intro n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i + 1 := ⟨n - 1, by omega⟩
  rw [quasiIsoAt_iff' _ i _ (i + 1 + 1) (by simp) (by simp)]
  apply quasiIso_of_lifts
  · intro t ht w hw
    change S.PathTerm x (i + 1) at t
    change (S.pathComplex x).d (i + 1) (i + 1 + 1) t = 0 at ht
    change Fiber M x i at w
    change (V (M := M) x).d i (i + 1) w = t.1 at hw
    rw [path_d] at ht
    have e := congrArg (fun v : S.PathTerm x (i + 1 + 1) => v.2.2 ⟨i + 1, rfl⟩) ht
    change (S.pathD x (i + 1) t).2.2 ⟨i + 1, rfl⟩ = 0 at e
    rw [pathD_last _ _ (l := i) rfl, sub_eq_zero] at e
    have he : (V (M := M) x).d i (i + 1) (w - t.2.2 ⟨i, rfl⟩) = t.2.1.val := by
      rw [map_sub, hw, ← e, sub_sub_cancel]
    obtain ⟨u, hu⟩ := (hS x i).2 _ (he.symm ▸ t.2.1.property)
    replace hu := hu.trans he
    let s : S.PathTerm x i := (t.2.2 ⟨i, rfl⟩ + u.val, u, 0)
    refine ⟨s, ?_⟩
    change (S.pathComplex x).d i (i + 1) s = t
    rw [path_d]
    change S.pathD x i s = t
    refine S.term_ext (l := i) rfl ?_ hu ?_
    · change (V (M := M) x).d i (i + 1) (t.2.2 ⟨i, rfl⟩ + u.val) = _
      rw [map_add, hu, ← e, sub_add_cancel]
    · rw [pathD_last _ _ (l := i - 1) (by omega)]
      simp [s]
  · intro v hv
    change Fiber M x (i + 1) at v
    change (V (M := M) x).d (i + 1) (i + 1 + 1) v = 0 at hv
    obtain ⟨u, hu⟩ := (hS x i).1 v hv
    let s : S.PathTerm x (i + 1) := (v, ⟨_, hu⟩, fun ⟨j, hj⟩ => by
      have : j = i := by omega
      subst j
      exact u)
    refine ⟨s, ?_, rfl⟩
    change (S.pathComplex x).d (i + 1) (i + 1 + 1) s = 0
    rw [path_d]
    change S.pathD x (i + 1) s = 0
    refine S.term_ext (l := i + 1) rfl hv ?_ ?_
    · change (V (M := M) x).d (i + 1) (i + 1 + 1)
        (v - (V (M := M) x).d i (i + 1) u) = 0
      rw [map_sub, ← ConcreteCategory.comp_apply, d_comp_d, hv]
      exact sub_zero _
    · rw [pathD_last _ _ (l := i) rfl]
      change v - (v - (V (M := M) x).d i (i + 1) u) - (V (M := M) x).d i (i + 1) u = 0
      abel

private def lastAt (x : Cᵒᵖ) : DGHom k (-1) (S.pathComplex x) (V (M := M) x) :=
  Cochain.mk fun i j h => ModuleCat.ofHom {
    toFun := fun t : S.PathTerm x i => t.2.2 ⟨j, by omega⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def last : DGHom k (-1) S.pathModule M := by
  refine (DGFunctor.dgHomEquiv k S.pathModule M (-1)).symm
    ⟨S.lastAt, DGFunctor.mem_natTransSubmodule.mpr ?_⟩
  apply (DGFunctor.isNatural_def (F := S.pathModule) (G := M) (η := S.lastAt)).mpr
  intro x y p m a h g
  refine Cochain.ext _ _ fun i j e => ?_
  erw [dgComp_v k _ _ h i (i + p) j rfl (by omega), Cochain.units_smul_v,
    dgComp_v k _ _ g i (i - 1) j (by omega) (by omega)]
  simp only [mul_neg, neg_mul, mul_one, one_mul, Int.negOnePow_neg, smul_smul,
    Int.units_mul_self, one_smul]
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  change S.PathTerm x i at t
  change p.negOnePow • (act S.pathModule a (show i + p = i + p by rfl) t :
    S.PathTerm y (i + p)).2.2 ⟨j, by omega⟩ =
      act M a (show i - 1 + p = j by omega) (t.2.2 ⟨i - 1, by omega⟩)
  rw [S.path_act, S.actionAt_last (i := i) _ _ _ (l := i - 1) (by omega), smul_smul,
    Int.units_mul_self, one_smul]

private theorem d_last (t : S.PathTerm x i) :
    ((DGFunctor.dgApp k 0 x (dgDifferential k (-1) S.last) : Cochain _ _ 0).v i i
      (add_zero i)) t = t.1 - t.2.1.val := by
  erw [DGFunctor.dgApp_dgDifferential k S.last x]
  unfold last
  generalize_proofs
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply, dgDifferential_linearHomComplex,
    δ_v _ _ rfl _ i i _ (i - 1) (i + 1) rfl rfl]
  simp only [show (-1 : ℤ) + 1 = 0 by rfl, Int.negOnePow_zero, one_smul]
  change (V (M := M) x).d (i - 1) i (t.2.2 ⟨i - 1, by omega⟩) +
    ((S.pathComplex x).d i (i + 1) t : S.PathTerm x (i + 1)).2.2 ⟨i, rfl⟩ = _
  rw [S.path_d]
  change _ + (S.pathD x i t).2.2 ⟨i, rfl⟩ = _
  rw [pathD_last _ _ (i := i) (l := i - 1) (by omega), add_sub_cancel]

/-- For a cofibrant module, a dense stable part contains the image of an endomorphism
homotopic to the identity in the DG module Hom complex. -/
public theorem exists_endomorphism (hS : S.Dense) (hM : IsCofibrantModule M) :
    ∃ f : M ⟶ M, (∀ x i (v : Fiber M x i), (moduleComponent f x).f i v ∈ S.piece x i) ∧
      dgId k M - (DGFunctor.homEquivDGCycles k M M f).val ∈ dgBoundaries k M M := by
  have hf : IsModuleTrivialFibration S.proj := by
    intro x
    rw [S.proj_component]
    exact ⟨S.proj_quasiIso hS x, fun _ v => ⟨(v, 0, 0), rfl⟩⟩
  obtain ⟨s, hs⟩ := hM _ _ _ hf (𝟙 M)
  let z := DGFunctor.homEquivDGCycles k M S.pathModule s
  let H := dgComp k z.val S.last (zero_add _)
  let dH : DGHom k 0 M M := dgDifferential k (-1) H
  let g : dgCycles k M M := ⟨dgId k M - dH,
    (dgCycles k M M).sub_mem ((mem_dgCycles k).2 (dgDifferential_dgId k M))
      (dgBoundaries_le_dgCycles k M M ((mem_dgBoundaries k).2 ⟨H, rfl⟩))⟩
  let f := (DGFunctor.homEquivDGCycles k M M).symm g
  have he : (DGFunctor.homEquivDGCycles k M M f).val = dgId k M - dH :=
    congrArg Subtype.val ((DGFunctor.homEquivDGCycles k M M).apply_symm_apply g)
  refine ⟨f, ?_, by rw [he, sub_sub_cancel]; exact (mem_dgBoundaries k).2 ⟨H, rfl⟩⟩
  intro x i v
  let t : S.PathTerm x i := (moduleComponent s x).f i v
  have ht : t.1 = v := by
    have e := congrArg (fun r => moduleComponent r x) hs
    rw [moduleComponent_comp, proj_component, show moduleComponent (𝟙 M) x = 𝟙 _ from
      (moduleEvaluationFunctor x).map_id M] at e
    exact congrArg (fun r : V (M := M) x ⟶ V (M := M) x => r.f i v) e
  have hd : dH = dgComp k z.val (dgDifferential k (-1) S.last)
      (show (0 : ℤ) + (-1 + 1) = 0 by rfl) := by
    unfold dH H
    rw [dgDifferential_dgComp, (mem_dgCycles k).mp z.property, zero_dgComp, zero_add,
      Int.negOnePow_zero, one_smul]
  change ((f.dgApp x : Cochain _ _ 0).v i i (add_zero i)) v ∈ _
  rw [f.dgApp_eq_dgClosedHom, ← DGFunctor.dgApp_homEquivDGCycles_apply, he, hd,
    map_sub, DGFunctor.dgApp_dgId, DGFunctor.dgApp_dgComp, dgId_linearHomComplex,
    Cochain.sub_v, dgComp_v k _ _ _ i i i (add_zero i) (add_zero i)]
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  change v - ((DGFunctor.dgApp k 0 x (dgDifferential k (-1) S.last) : Cochain _ _ 0).v i i
    (add_zero i)) (((DGFunctor.dgApp k 0 x z.val : Cochain _ _ 0).v i i (add_zero i)) v) ∈ _
  unfold z
  rw [DGFunctor.dgApp_homEquivDGCycles_apply, ← s.dgApp_eq_dgClosedHom]
  change v - ((DGFunctor.dgApp k 0 x (dgDifferential k (-1) S.last) : Cochain _ _ 0).v i i
    (add_zero i)) t ∈ _
  rw [S.d_last t, ht, sub_sub_cancel]
  exact t.2.1.property

end StablePart

end MathlibExt.CategoryTheory.PerfectDGModuleModels
