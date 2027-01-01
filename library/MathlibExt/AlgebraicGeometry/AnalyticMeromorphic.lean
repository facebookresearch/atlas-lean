/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticFiniteness
public import MathlibExt.AlgebraicGeometry.AnalyticExtendedFunctions

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.FamilyCohomology

/-!
# Functions with poles along a divisor

Let the complex points of a scheme carry a complex manifold structure. A divisor on them is given by
local equations whose ratios are holomorphic. The functions that are holomorphic outside the divisor
and become holomorphic after multiplication by a power of the local equation form a module, the
union of the line bundles of functions with poles of bounded order. On compact Hausdorff complex
points its cohomology is spanned by countably many classes.
-/

public noncomputable section

universe w

namespace MathlibExt.AlgebraicGeometry.AnalyticMeromorphic

open CategoryTheory TopologicalSpace Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
open LocalFunctions

/-- A divisor, given by local equations. -/
structure Divisor (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d] (J : Type) where
  /-- The open sets on which the equations are defined. -/
  dom : J → Opens (space X)
  /-- The equations. -/
  eqn : J → space X → ℂ
  /-- The complement of the divisor. -/
  reg : Set (space X)
  hol (j : J) : HolOn X d (dom j) (eqn j)
  cover (p : space X) : ∃ j, p ∈ dom j
  dense : Dense reg
  mem_reg (j : J) (p : space X) (hp : p ∈ dom j) : p ∈ reg ↔ eqn j p ≠ 0
  ratio (i j : J) (p : space X) (hi : p ∈ dom i) (hj : p ∈ dom j) :
    ExtendsAt d reg (fun q ↦ eqn i q / eqn j q) p

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] {J : Type}

theorem holOn_pow {N : Set (space X)} {f : space X → ℂ} (h : HolOn X d N f) (n : ℕ) :
    HolOn X d N fun p ↦ f p ^ n :=
  h.pow n

/-- The multiplication by a complex number. -/
def scal {I : Type} (E : LocalFunctions X d I) (r : ℂ) : E.sheaf ⟶ E.sheaf :=
  hom E E (fun _ x i ↦ r * x i) (fun _ ↦ funext fun _ ↦ mul_zero _)
    (fun _ _ _ _ _ _ _ ↦ funext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ _ _ s ↦ funext fun _ ↦ mul_left_comm _ _ _) fun U c hc ↦ by
      obtain ⟨a, ha⟩ := exists_section (U := U) (holOn_const (X := X) (d := d) U r)
      have h₁ : (fun i p ↦ r * c i p) = fun i p ↦ total a p * c i p := by
        funext i p
        by_cases hp : p ∈ U
        · rw [ha p hp]
        · rw [E.support hc i p hp, mul_zero, mul_zero]
      rw [h₁]
      exact E.smul hc a

theorem fam_scal {I : Type} {E : LocalFunctions X d I} (r : ℂ) {U : Opens (space X)}
    (s : E.sheaf.val.obj (op U)) :
    fam ((scal E r).val.app (op U) s) = fun i p ↦ r * fam s i p :=
  fam_hom _ _ _ _ _ s

namespace Divisor

variable (D : Divisor X d J)

/-- The ratio of two equations. -/
def quot (i j : J) : space X → ℂ := ext D.reg fun q ↦ D.eqn i q / D.eqn j q

theorem holOn_quot (i j : J) : HolOn X d (D.dom i ∩ D.dom j) (D.quot i j) :=
  holOn_ext D.dense fun p hp ↦ D.ratio i j p hp.1 hp.2

theorem quot_self (i : J) {p : space X} (hp : p ∈ D.dom i) : D.quot i i p = 1 :=
  ext_eq (d := d) (N := D.dom i) (g := fun _ ↦ 1) D.dense
    (holOn_const (X := X) (d := d) (D.dom i : Set (space X)) 1)
    (fun q hq hq' ↦ div_self ((D.mem_reg i q hq).1 hq')) hp

theorem quot_mul (i j k : J) {p : space X} (hi : p ∈ D.dom i) (hj : p ∈ D.dom j)
    (hk : p ∈ D.dom k) : D.quot i j p * D.quot j k p = D.quot i k p := by
  rw [quot, quot, quot, ← ext_mul D.dense (D.ratio i j p hi hj) (D.ratio j k p hj hk)]
  refine ext_congr D.dense (D.ratio i k p hi hk) hj fun q hq hq' ↦ ?_
  have h := (D.mem_reg j q hq).1 hq'
  rw [div_mul_div_comm, mul_comm (D.eqn j q), mul_div_mul_right _ _ h]

theorem eqn_eq (i j : J) {p : space X} (hi : p ∈ D.dom i) (hj : p ∈ D.dom j) :
    D.eqn i p = D.quot i j p * D.eqn j p := by
  have h₁ : ((D.dom i ⊓ D.dom j : Opens (space X)) : Set (space X)) =
      (D.dom i : Set (space X)) ∩ D.dom j := rfl
  refine eq_of_eq_on_dense (f := D.eqn i) (g := fun q ↦ D.quot i j q * D.eqn j q) D.dense
    (N := D.dom i ⊓ D.dom j) ?_ ?_ (fun q hq hq' ↦ ?_) ⟨hi, hj⟩
  · rw [h₁]
    exact (D.hol i).continuousOn.mono Set.inter_subset_left
  · rw [h₁]
    exact (D.holOn_quot i j).continuousOn.mul ((D.hol j).continuousOn.mono Set.inter_subset_right)
  · rw [quot, ext_of_mem D.dense (D.ratio i j q hq.1 hq.2) hq',
      div_mul_cancel₀ _ ((D.mem_reg j q hq.2).1 hq')]

/-- The line bundle of functions with poles of order at most `n` along the divisor. -/
def cocycle (n : ℕ) : Cocycle X d J where
  dom := D.dom
  g i j p := D.quot i j p ^ n
  hol i j := holOn_pow (D.holOn_quot i j) n
  self i p hp := by rw [D.quot_self i hp, one_pow]
  mul i j k p hi hj hk := by rw [← mul_pow, D.quot_mul i j k hi hj hk]

/-- The functions with poles along the divisor. -/
def mero : LocalFunctions X d Unit where
  pred U c := (∀ p, p ∉ U → c () p = 0) ∧ (∀ p, p ∉ D.reg → c () p = 0) ∧
    ∀ p ∈ U, ∀ j, p ∈ D.dom j → ∃ n : ℕ, ExtendsAt d D.reg (fun q ↦ c () q * D.eqn j q ^ n) p
  support h i p hp := h.1 p hp
  zero U := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun p _ j _ ↦ ⟨0, (extendsAt_const 0).congr (N := ⊤)
    trivial fun q _ _ ↦ by
      change (0 : ℂ) * _ = 0
      rw [zero_mul]⟩⟩
  add {U c c'} h h' := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp j hj ↦ ?_⟩
    · change c () p + c' () p = 0
      rw [h.1 p hp, h'.1 p hp, add_zero]
    · change c () p + c' () p = 0
      rw [h.2.1 p hp, h'.2.1 p hp, add_zero]
    · obtain ⟨n, hn⟩ := h.2.2 p hp j hj
      obtain ⟨m, hm⟩ := h'.2.2 p hp j hj
      have he := extendsAt_of_holOn (Ω := D.reg) hj (D.hol j)
      refine ⟨n + m, ((hn.mul (he.pow m)).add (hm.mul (he.pow n))).congr (N := ⊤) trivial
        fun q _ _ ↦ ?_⟩
      change (c () q + c' () q) * _ = _
      ring
  smul {U c} h a := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp j hj ↦ ?_⟩
    · change total a p * c () p = 0
      rw [h.1 p hp, mul_zero]
    · change total a p * c () p = 0
      rw [h.2.1 p hp, mul_zero]
    obtain ⟨n, hn⟩ := h.2.2 p hp j hj
    exact ⟨n, ((extendsAt_of_holOn (Ω := D.reg) hp (holOn_total a)).mul hn).congr (N := ⊤) trivial
      fun q _ _ ↦ mul_assoc _ _ _⟩
  restr {U V} hV {c} h := by
    refine ⟨fun p hp ↦ cut_of_notMem _ _ hp, fun p hp ↦ ?_, fun p hp j hj ↦ ?_⟩
    · by_cases hpV : p ∈ V
      · rw [cut_of_mem _ _ hpV, h.2.1 p hp]
      · rw [cut_of_notMem _ _ hpV]
    · obtain ⟨n, hn⟩ := h.2.2 p (hV hp) j hj
      exact ⟨n, hn.congr hp fun q hq _ ↦ by rw [cut_of_mem _ _ hq]⟩
  glue {U c} h h' := by
    refine ⟨h (), fun p hp ↦ ?_, fun p hp j hj ↦ ?_⟩
    · by_cases hpU : p ∈ U
      · obtain ⟨V, hpV, -, hV⟩ := h' p hpU
        have h₁ := hV.2.1 p hp
        rwa [cut_of_mem _ _ hpV] at h₁
      · exact h () p hpU
    · obtain ⟨V, hpV, -, hV⟩ := h' p hp
      obtain ⟨n, hn⟩ := hV.2.2 p hpV j hj
      exact ⟨n, hn.congr hpV fun q hq _ ↦ by rw [cut_of_mem _ _ hq]⟩

theorem mero_pred_iff {U : Opens (space X)} {c : Unit → space X → ℂ} : D.mero.pred U c ↔
    (∀ p, p ∉ U → c () p = 0) ∧ (∀ p, p ∉ D.reg → c () p = 0) ∧
      ∀ p ∈ U, ∀ j, p ∈ D.dom j →
        ∃ n : ℕ, ExtendsAt d D.reg (fun q ↦ c () q * D.eqn j q ^ n) p := by
  exact Iff.rfl

/-! ### The union of the line bundles -/

/-- An equation defined near a point. -/
private def idx (p : space X) : J := (D.cover p).choose

private theorem mem_idx (p : space X) : p ∈ D.dom (D.idx p) := (D.cover p).choose_spec

private theorem value_eq {n : ℕ} {U : Opens (space X)} {c : Unit × J → space X → ℂ}
    (h : (D.cocycle n).IsBounded Unit ⊤ U c) {q : space X} (hq : q ∈ U) (hr : q ∈ D.reg) (i j : J)
    (hi : q ∈ D.dom i) (hj : q ∈ D.dom j) :
    c ((), i) q / D.eqn i q ^ n = c ((), j) q / D.eqn j q ^ n := by
  have h₁ : c ((), i) q = D.quot i j q ^ n * c ((), j) q := h.glue () i j q hq hi hj
  have h₂ := (D.mem_reg i q hi).1 hr
  have h₃ := D.eqn_eq i j hi hj
  have h₄ : D.quot i j q ≠ 0 := fun h₀ ↦ h₂ (by rw [h₃, h₀, zero_mul])
  rw [h₁, h₃, mul_pow, mul_div_mul_left _ _ (pow_ne_zero n h₄)]

/-- The value at a point of the function with poles given by the values of a section. -/
private def prFun (n : ℕ) (p : space X) (x : Unit × J → ℂ) : ℂ :=
  open scoped Classical in if p ∈ D.reg then x ((), D.idx p) / D.eqn (D.idx p) p ^ n else 0

private theorem prFun_of_mem (n : ℕ) {p : space X} (hp : p ∈ D.reg) (x : Unit × J → ℂ) :
    D.prFun n p x = x ((), D.idx p) / D.eqn (D.idx p) p ^ n := by
  rw [prFun, ite_eq_left hp]

private theorem prFun_of_notMem (n : ℕ) {p : space X} (hp : p ∉ D.reg) (x : Unit × J → ℂ) :
    D.prFun n p x = 0 := by
  rw [prFun, ite_eq_right hp]

/-- A section of the line bundle of order `n` as a function with poles. -/
def pr (n : ℕ) : (D.cocycle n).bounded Unit ⊤ ⟶ D.mero.sheaf :=
  hom ((D.cocycle n).families Unit ⊤) D.mero (fun p x _ ↦ D.prFun n p x)
    (fun p ↦ funext fun _ ↦ by
      by_cases hr : p ∈ D.reg
      · rw [D.prFun_of_mem n hr]
        exact zero_div _
      · rw [D.prFun_of_notMem n hr]
        rfl)
    (fun U c c' _ _ p _ ↦ funext fun _ ↦ by
      change D.prFun n p _ = D.prFun n p _ + D.prFun n p _
      by_cases hr : p ∈ D.reg
      · rw [D.prFun_of_mem n hr, D.prFun_of_mem n hr, D.prFun_of_mem n hr]
        exact add_div _ _ _
      · rw [D.prFun_of_notMem n hr, D.prFun_of_notMem n hr, D.prFun_of_notMem n hr, add_zero])
    (fun U c _ p _ r ↦ funext fun _ ↦ by
      change D.prFun n p _ = r * D.prFun n p _
      by_cases hr : p ∈ D.reg
      · rw [D.prFun_of_mem n hr, D.prFun_of_mem n hr]
        exact mul_div_assoc _ _ _
      · rw [D.prFun_of_notMem n hr, D.prFun_of_notMem n hr, mul_zero]) fun U c hc ↦ by
      have hb : (D.cocycle n).IsBounded Unit ⊤ U c := (D.cocycle n).families_pred_iff.1 hc
      refine D.mero_pred_iff.2 ⟨fun p hp ↦ ?_, fun p hp ↦ D.prFun_of_notMem n hp _,
        fun p hp j hj ↦ ?_⟩
      · by_cases hr : p ∈ D.reg
        · rw [D.prFun_of_mem n hr, hb.support _ p hp, zero_div]
        · rw [D.prFun_of_notMem n hr]
      · have h₁ : HolOn X d ((U ⊓ D.dom j : Opens (space X)) : Set (space X)) (c ((), j)) :=
          hb.holOn () j
        refine ⟨n, (extendsAt_of_holOn (Ω := D.reg) (N := U ⊓ D.dom j) ⟨hp, hj⟩ h₁).congr
          (N := U ⊓ D.dom j) ⟨hp, hj⟩ fun q hq hr ↦ ?_⟩
        rw [D.prFun_of_mem n hr, D.value_eq hb hq.1 hr _ j (D.mem_idx q) hq.2,
          div_mul_cancel₀ _ (pow_ne_zero n ((D.mem_reg j q hq.2).1 hr))]

theorem fam_pr {n : ℕ} {U : Opens (space X)}
    (t : ((D.cocycle n).bounded Unit ⊤).val.obj (op U)) {q : space X} (hq : q ∈ U) (hr : q ∈ D.reg)
    (j : J) (hj : q ∈ D.dom j) :
    fam ((D.pr n).val.app (op U) t) () q = fam t ((), j) q / D.eqn j q ^ n := by
  have h₁ : fam ((D.pr n).val.app (op U) t) = fun _ p ↦ D.prFun n p fun i ↦ fam t i p :=
    fam_hom (D := (D.cocycle n).families Unit ⊤) (D' := D.mero) _ _ _ _ _ t
  rw [h₁]
  exact (D.prFun_of_mem n hr _).trans
    (D.value_eq ((D.cocycle n).isBounded_fam t) hq hr _ j (D.mem_idx q) hj)

theorem fam_mero_of_notMem {U : Opens (space X)} (t : D.mero.sheaf.val.obj (op U)) {q : space X}
    (hq : q ∉ D.reg) : fam t () q = 0 :=
  (D.mero_pred_iff.1 (fam_pred t)).2.1 q hq

/-- Two sections of the module of functions with poles are equal if they agree outside the
divisor. -/
theorem mero_ext {U : Opens (space X)} {t t' : D.mero.sheaf.val.obj (op U)}
    (h : ∀ q ∈ U, q ∈ D.reg → fam t () q = fam t' () q) : t = t' := by
  refine fam_injective (funext fun ⟨⟩ ↦ funext fun q ↦ ?_)
  by_cases hq : q ∈ U
  · by_cases hr : q ∈ D.reg
    · exact h q hq hr
    · rw [D.fam_mero_of_notMem t hr, D.fam_mero_of_notMem t' hr]
  · rw [D.mero.support (fam_pred t) () q hq, D.mero.support (fam_pred t') () q hq]

/-- The inclusion of the functions with poles of order at most `n` in those with poles of order at
most `m`. -/
def trans {n m : ℕ} (h : n ≤ m) :
    (D.cocycle n).bounded Unit ⊤ ⟶ (D.cocycle m).bounded Unit ⊤ :=
  hom ((D.cocycle n).families Unit ⊤) ((D.cocycle m).families Unit ⊤)
    (fun p x i ↦ D.eqn i.2 p ^ (m - n) * x i) (fun _ ↦ funext fun _ ↦ mul_zero _)
    (fun _ _ _ _ _ _ _ ↦ funext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ _ _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _) fun U c hc ↦ by
      have hb : (D.cocycle n).IsBounded Unit ⊤ U c := (D.cocycle n).families_pred_iff.1 hc
      have h₁ : (D.cocycle m).IsBounded Unit ⊤ U fun i p ↦ D.eqn i.2 p ^ (m - n) * c i p :=
        { support := fun i p hp ↦ by rw [hb.support i p hp, mul_zero]
          support_dom := fun s j p hp ↦ by rw [hb.support_dom s j p hp, mul_zero]
          holOn := fun s j ↦ ((holOn_pow (D.hol j) (m - n)).mono Set.inter_subset_right).mul
            (hb.holOn s j)
          locBdd := fun j ↦ (hb.locBdd j).mul_continuousOn (U.2.inter (D.dom j).2)
            ((holOn_pow (D.hol j) (m - n)).mono Set.inter_subset_right).continuousOn
          glue := fun s i j p hp hi hj ↦ by
            have h₂ : c (s, i) p = D.quot i j p ^ n * c (s, j) p := hb.glue s i j p hp hi hj
            change _ = D.quot i j p ^ m * _
            rw [h₂, D.eqn_eq i j hi hj, mul_pow, ← Nat.sub_add_cancel h, Nat.add_sub_cancel,
              pow_add]
            ring
          mem := fun _ _ _ _ ↦ trivial }
      exact (D.cocycle m).families_pred_iff.2 h₁

theorem fam_trans {n m : ℕ} (h : n ≤ m) {U : Opens (space X)}
    (t : ((D.cocycle n).bounded Unit ⊤).val.obj (op U)) (i : Unit × J) (p : space X) :
    fam ((D.trans h).val.app (op U) t) i p = D.eqn i.2 p ^ (m - n) * fam t i p :=
  congrFun (congrFun (fam_hom (D := (D.cocycle n).families Unit ⊤)
    (D' := (D.cocycle m).families Unit ⊤) _ _ _ _ _ t) i) p

/-- The directed system of the line bundles of functions with poles of bounded order. -/
def system : ℕ ⥤ AnalyticModules X d where
  obj n := (D.cocycle n).bounded Unit ⊤
  map f := D.trans (leOfHom f)
  map_id n := (D.cocycle n).hom_ext_fam _ _ fun U t i p _ ↦ by
    refine (D.fam_trans le_rfl t i p).trans ?_
    rw [Nat.sub_self, pow_zero, one_mul]
    rfl
  map_comp {n m k} f g := (D.cocycle k).hom_ext_fam _ _ fun U t i p _ ↦ by
    refine (D.fam_trans _ t i p).trans (Eq.symm ?_)
    refine (D.fam_trans (leOfHom g) ((D.trans (leOfHom f)).val.app (op U) t) i p).trans ?_
    rw [D.fam_trans, ← mul_assoc, ← pow_add]
    have h₁ := leOfHom f
    have h₂ := leOfHom g
    congr 2
    lia

theorem trans_pr {n m : ℕ} (h : n ≤ m) : D.trans h ≫ D.pr m = D.pr n := by
  ext U t
  refine D.mero_ext (U := U.unop) fun q hq hr ↦ ?_
  obtain ⟨j, hj⟩ := D.cover q
  have h₀ := (D.mem_reg j q hj).1 hr
  refine (D.fam_pr (U := U.unop) ((D.trans h).val.app U t) hq hr j hj).trans ?_
  refine Eq.trans ?_ (D.fam_pr (U := U.unop) t hq hr j hj).symm
  have h₁ := D.fam_trans h (U := U.unop) t ((), j) q
  rw [h₁, div_eq_div_iff (pow_ne_zero _ h₀) (pow_ne_zero _ h₀)]
  have h₂ : D.eqn j q ^ m = D.eqn j q ^ (m - n) * D.eqn j q ^ n := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [h₂]
  ring

theorem pr_injective {n : ℕ} {U : Opens (space X)}
    (t : ((D.cocycle n).bounded Unit ⊤).val.obj (op U)) (h : (D.pr n).val.app (op U) t = 0) :
    t = 0 := by
  have hb := (D.cocycle n).isBounded_fam t
  refine fam_injective (funext fun ⟨⟨⟩, j⟩ ↦ funext fun p ↦ ?_)
  rw [fam_zero]
  change fam t ((), j) p = 0
  by_cases hp : p ∈ U
  · by_cases hj : p ∈ D.dom j
    · refine eq_of_eq_on_dense (f := fam t ((), j)) (g := fun _ ↦ 0) D.dense (N := U ⊓ D.dom j)
        (hb.holOn () j).continuousOn continuousOn_const (fun q hq hr ↦ ?_) ⟨hp, hj⟩
      have h₁ := D.fam_pr t hq.1 hr j hq.2
      rw [h, fam_zero] at h₁
      exact (div_eq_zero_iff.1 h₁.symm).resolve_right
        (pow_ne_zero n ((D.mem_reg j q hq.2).1 hr))
    · exact hb.support_dom () j p hj
  · exact hb.support _ p hp

/-- Near a compact set, a function with poles has poles of bounded order. -/
private theorem exists_bounded_order {U : Opens (space X)} (t : D.mero.sheaf.val.obj (op U))
    {K : Set (space X)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Opens (space X)) (n : ℕ), K ⊆ V ∧ V ≤ U ∧ ∀ m, n ≤ m → ∀ q ∈ V, ∀ j, q ∈ D.dom j →
      ExtendsAt d D.reg (fun q ↦ fam t () q * D.eqn j q ^ m) q := by
  refine hK.induction_on (p := fun s ↦ ∃ (V : Opens (space X)) (n : ℕ), s ⊆ V ∧ V ≤ U ∧
    ∀ m, n ≤ m → ∀ q ∈ V, ∀ j, q ∈ D.dom j →
      ExtendsAt d D.reg (fun q ↦ fam t () q * D.eqn j q ^ m) q) ?_ ?_ ?_ ?_
  · exact ⟨⊥, 0, Set.empty_subset _, bot_le, fun _ _ _ hq ↦ hq.elim⟩
  · rintro s s' hs ⟨V, n, hV, hVU, h⟩
    exact ⟨V, n, hs.trans hV, hVU, h⟩
  · rintro s s' ⟨V, n, hV, hVU, h⟩ ⟨V', n', hV', hVU', h'⟩
    refine ⟨V ⊔ V', max n n', ?_, sup_le hVU hVU', fun m hm q hq j hj ↦ ?_⟩
    · rintro q (hq | hq)
      · exact (le_sup_left : V ≤ V ⊔ V') (hV hq)
      · exact (le_sup_right : V' ≤ V ⊔ V') (hV' hq)
    · rcases Opens.mem_sup.1 hq with hq | hq
      · exact h m ((le_max_left _ _).trans hm) q hq j hj
      · exact h' m ((le_max_right _ _).trans hm) q hq j hj
  · intro p hp
    obtain ⟨j, hj⟩ := D.cover p
    obtain ⟨n, hn⟩ := (D.mero_pred_iff.1 (fam_pred t)).2.2 p (hKU hp) j hj
    obtain ⟨N, hpN, e, he, h⟩ := extendsAt_iff.1 hn
    let V : Opens (space X) := N ⊓ (U ⊓ D.dom j)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (V.2.mem_nhds ⟨hpN, hKU hp, hj⟩), V, n, subset_rfl,
      fun q hq ↦ hq.2.1, fun m hm q hq i hi ↦ ?_⟩
    have h₁ : ExtendsAt d D.reg (fun q ↦ fam t () q * D.eqn j q ^ n) q :=
      extendsAt_iff.2 ⟨N, hq.1, e, he, h⟩
    have h₂ : ExtendsAt d D.reg (D.quot i j) q :=
      extendsAt_of_holOn (N := D.dom i ⊓ D.dom j) ⟨hi, hq.2.2⟩ (D.holOn_quot i j)
    have h₃ : ExtendsAt d D.reg (D.eqn i) q := extendsAt_of_holOn hi (D.hol i)
    refine ((h₁.mul (h₂.pow n)).mul (h₃.pow (m - n))).congr (N := D.dom i ⊓ D.dom j) ⟨hi, hq.2.2⟩
      fun q hq _ ↦ ?_
    have h₄ : D.eqn i q ^ m = (D.quot i j q * D.eqn j q) ^ n * D.eqn i q ^ (m - n) := by
      rw [← D.eqn_eq i j hq.1 hq.2, ← pow_add, Nat.add_sub_cancel' hm]
    rw [h₄]
    ring

private theorem locBdd_unit {N : Set (space X)} (hN : IsOpen N) {f : Unit → space X → ℂ}
    (hf : ContinuousOn (f ()) N) : LocBdd N f := by
  refine locBdd_iff.2 fun p hp ↦ ?_
  have h₁ : ∀ᶠ q in 𝓝 p, ‖f () q‖ < ‖f () p‖ + 1 :=
    (hf.continuousAt (hN.mem_nhds hp)).norm.eventually_lt continuousAt_const (lt_add_one _)
  exact ⟨_, h₁, ‖f () p‖ + 1, fun ⟨⟩ q hq ↦ le_of_lt hq⟩

/-- Near a compact set, a function with poles comes from a line bundle of functions with poles of
bounded order. -/
theorem exists_pr_eq (K : Set (space X)) (hK : IsCompact K) (U : Opens (space X)) (hKU : K ⊆ U)
    (t : D.mero.sheaf.val.obj (op U)) : ∃ (V : Opens (space X)) (_ : K ⊆ V) (h : V ≤ U) (n : ℕ)
      (T : ((D.cocycle n).bounded Unit ⊤).val.obj (op V)),
        (D.pr n).val.app (op V) T = res D.mero.sheaf h t := by
  classical
  obtain ⟨V, n, hKV, hVU, h⟩ := D.exists_bounded_order t hK hKU
  replace h := h n le_rfl
  let f (j : J) : space X → ℂ := ext D.reg fun q ↦ fam t () q * D.eqn j q ^ n
  have hf (j : J) : HolOn X d ((V : Set (space X)) ∩ D.dom j) (f j) :=
    holOn_ext D.dense fun p hp ↦ h p hp.1 j hp.2
  let c (i : Unit × J) (p : space X) : ℂ := if p ∈ V ∧ p ∈ D.dom i.2 then f i.2 p else 0
  have hc (i : Unit × J) (p : space X) (hp : p ∈ V) (hi : p ∈ D.dom i.2) : c i p = f i.2 p :=
    ite_eq_left ⟨hp, hi⟩
  have hc' (j : J) : HolOn X d ((V : Set (space X)) ∩ D.dom j) (c ((), j)) :=
    (hf j).congr fun p hp ↦ hc ((), j) p hp.1 hp.2
  have hb : (D.cocycle n).IsBounded Unit ⊤ V c :=
    { support := fun i p hp ↦ ite_eq_right fun h ↦ hp h.1
      support_dom := fun s j p hp ↦ ite_eq_right fun h ↦ hp h.2
      holOn := fun _ j ↦ hc' j
      locBdd := fun j ↦ locBdd_unit (V.2.inter (D.dom j).2) (hc' j).continuousOn
      glue := fun s i j p hp hi hj ↦ by
        change c (s, i) p = D.quot i j p ^ n * c (s, j) p
        rw [hc (s, i) p hp hi, hc (s, j) p hp hj]
        have hO : ((V ⊓ (D.dom i ⊓ D.dom j) : Opens (space X)) : Set (space X)) =
          (V : Set (space X)) ∩ ((D.dom i : Set (space X)) ∩ D.dom j) := rfl
        refine eq_of_eq_on_dense (f := f i) (g := fun q ↦ D.quot i j q ^ n * f j q) D.dense
          (N := V ⊓ (D.dom i ⊓ D.dom j)) ?_ ?_ (fun q hq hr ↦ ?_) ⟨hp, hi, hj⟩
        · rw [hO]
          exact (hf i).continuousOn.mono fun q hq ↦ ⟨hq.1, hq.2.1⟩
        · rw [hO]
          exact ((holOn_pow (D.holOn_quot i j) n).continuousOn.mono Set.inter_subset_right).mul
            ((hf j).continuousOn.mono fun q hq ↦ ⟨hq.1, hq.2.2⟩)
        · have h₁ : f i q = fam t () q * D.eqn i q ^ n :=
            ext_of_mem D.dense (h q hq.1 i hq.2.1) hr
          have h₂ : f j q = fam t () q * D.eqn j q ^ n :=
            ext_of_mem D.dense (h q hq.1 j hq.2.2) hr
          rw [h₁, h₂, D.eqn_eq i j hq.2.1 hq.2.2]
          ring
      mem := fun _ _ _ _ ↦ trivial }
  refine ⟨V, hKV, hVU, n, Cocycle.ofBounded hb, D.mero_ext fun q hq hr ↦ ?_⟩
  obtain ⟨j, hj⟩ := D.cover q
  rw [D.fam_pr _ hq hr j hj, (D.cocycle n).fam_ofBounded, fam_res, cut_of_mem _ _ hq,
    hc ((), j) q hq hj]
  have h₁ : f j q = fam t () q * D.eqn j q ^ n := ext_of_mem D.dense (h q hq j hj) hr
  rw [h₁, mul_div_cancel_right₀ _ (pow_ne_zero n ((D.mem_reg j q hj).1 hr))]

section Cohomology

variable [T2Space (space X)] [CompactSpace (space X)]

/-- On compact complex points, every cohomology class of the module of functions with poles comes
from a line bundle of functions with poles of bounded order. -/
theorem exists_mapCoh_pr_eq [HasExt.{w} (AnalyticModules X d)] (q : ℕ)
    (ξ : Coh ⊤ D.mero.sheaf q) : ∃ (n : ℕ) (Ξ : Coh ⊤ ((D.cocycle n).bounded Unit ⊤) q),
      mapCoh (D.pr n) Ξ = ξ := by
  obtain ⟨V, hV, h, n, Ξ, hΞ⟩ := (family_cohomology (P := D.system)
    (M := fun _ : Unit ↦ D.mero.sheaf) (pr := fun n _ ↦ D.pr n) (fun h _ ↦ D.trans_pr h)
    (fun x U q hx ↦ by
      obtain ⟨j, hj⟩ := D.cover x
      obtain ⟨L, hL, hLc, hLU, h⟩ := Cocycle.exists_acyclic_neighbourhood_of_hom D.cocycle
        (fun _ ↦ Unit) D.mero.sheaf D.pr D.exists_pr_eq j (O := U ⊓ D.dom j)
        (fun _ ↦ inf_le_right) ⟨hx, hj⟩
      exact ⟨L, hL, hLc, fun p hp ↦ (hLU hp).1, fun _ ↦ h q⟩)
    (fun K hK U hKU t ↦ by
      obtain ⟨V, hKV, h, n, T, hT⟩ := D.exists_pr_eq K hK U hKU (t ())
      exact ⟨V, hKV, h, n, T, fun _ ↦ hT⟩)
    (fun U n T hT ↦ D.pr_injective T (hT ())) q Set.univ isCompact_univ).1 ⊤
      (fun _ _ ↦ trivial) fun _ ↦ ξ
  obtain rfl : V = ⊤ := top_unique fun p _ ↦ hV trivial
  exact ⟨n, Ξ, (hΞ ()).trans (restrict_refl ξ)⟩

omit [T2Space (space X)] [CompactSpace (space X)] in
/-- Multiplication by a constant on a line bundle corresponds to multiplication by the constant on
functions with poles. -/
theorem reindex_pr (n : ℕ) (r : ℂ) (hr hQ) :
    (D.cocycle n).reindex (S := Unit) (S' := Unit) (Q := ⊤) (Q' := ⊤) id (fun _ ↦ r) hr hQ ≫
      D.pr n = D.pr n ≫ scal D.mero r := by
  ext U t
  refine D.mero_ext (U := U.unop) fun q hq hr' ↦ ?_
  obtain ⟨j, hj⟩ := D.cover q
  have h₁ := D.fam_pr (U := U.unop) (((D.cocycle n).reindex (S := Unit) (S' := Unit) (Q := ⊤)
    (Q' := ⊤) id (fun _ ↦ r) hr hQ).val.app U t) hq hr' j hj
  have h₂ := (D.cocycle n).fam_reindex (S := Unit) (S' := Unit) (Q := ⊤) (Q' := ⊤) id
    (fun _ ↦ r) hr hQ (U := U.unop) t () j q
  have h₃ := congrFun (congrFun (fam_scal r (U := U.unop) ((D.pr n).val.app U t)) ()) q
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  have h₄ := D.fam_pr (U := U.unop) t hq hr' j hj
  change _ = r * fam ((D.pr n).val.app (op U.unop) t) () q
  rw [h₂, h₄]
  exact mul_div_assoc _ _ _

/-- On compact complex points, the cohomology of the module of functions with poles is spanned by
countably many classes. -/
theorem exists_countable_span [HasExt.{0} (AnalyticModules X d)] (q : ℕ) :
    ∃ (ι : Type) (_ : Countable ι) (e : ι → Coh ⊤ D.mero.sheaf q), ∀ ξ : Coh ⊤ D.mero.sheaf q,
      ∃ (s : Finset ι) (r : ι → ℂ), ξ = ∑ i ∈ s, mapCoh (scal D.mero (r i)) (e i) := by
  classical
  choose N h hspan using fun n ↦ (D.cocycle n).exists_finite_span D.cover q
  refine ⟨Σ n, Fin (N n), inferInstance, fun i ↦ mapCoh (D.pr i.1) (h i.1 i.2), fun ξ ↦ ?_⟩
  obtain ⟨n, Ξ, rfl⟩ := D.exists_mapCoh_pr_eq q ξ
  obtain ⟨r, hr⟩ := hspan n Ξ
  let r' (i : Σ n, Fin (N n)) : ℂ := if hi : i.1 = n then r (hi ▸ i.2) else 0
  refine ⟨Finset.univ.map ⟨Sigma.mk n, sigma_mk_injective⟩, r', ?_⟩
  have h₁ : mapCoh (D.pr n) Ξ = ∑ i, mapCoh (D.pr n) (mapCoh ((D.cocycle n).reindex (S := Unit)
      (S' := Unit) (Q := ⊤) (Q' := ⊤) id (fun _ ↦ r i) ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial)
        (h n i)) := by
    conv_lhs => rw [hr]
    exact map_sum (AddMonoidHom.mk' (mapCoh (D.pr n)) (mapCoh_add (D.pr n))) _ _
  rw [h₁, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₂ : r' ⟨n, i⟩ = r i := dite_eq_left rfl
  change _ = mapCoh (scal D.mero (r' ⟨n, i⟩)) (mapCoh (D.pr n) (h n i))
  rw [h₂, mapCoh_mapCoh, mapCoh_mapCoh]
  exact congrArg (fun φ ↦ mapCoh φ (h n i)) (D.reindex_pr n (r i) _ _)

end Cohomology

end Divisor

end MathlibExt.AlgebraicGeometry.AnalyticMeromorphic
