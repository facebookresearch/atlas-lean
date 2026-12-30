/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticExtension

/-!
# Sections of the analytic pullback of the functions on an affine open subset

Let `W` be an affine open subset of a separated complex scheme. The sections of the analytic
pullback of the module of functions on `W` are locally combinations of functions on `W` with
holomorphic coefficients, and such a section is determined by its values at the complex points
of `W`.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticExtension

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AffineModuleVanishing
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.AlgebraicGeometry.AnalyticLocalParameters
open MathlibExt.AlgebraicGeometry.AnalyticPullbackSections
open MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open LocalFunctions
open scoped Manifold ContDiff

variable {X : ComplexScheme}

/-! ### Values of regular functions -/

/-- The values of a regular function at the complex points of its domain, extended by zero. -/
def ev {V : X.left.Opens} (a : Γ(X.left, V)) (q : space X) : ℂ :=
  open scoped Classical in if h : ComplexPoints.Mem q V then ComplexPoints.eval a q h else 0

theorem ev_of_mem {V : X.left.Opens} (a : Γ(X.left, V)) {q : space X}
    (h : ComplexPoints.Mem q V) : ev a q = ComplexPoints.eval a q h := by
  rw [ev, dite_eq_left h]

theorem ev_of_notMem {V : X.left.Opens} (a : Γ(X.left, V)) {q : space X}
    (h : ¬ ComplexPoints.Mem q V) : ev a q = 0 := by
  rw [ev, dite_eq_right h]

theorem ev_add {V : X.left.Opens} (a b : Γ(X.left, V)) (q : space X) :
    ev (a + b) q = ev a q + ev b q := by
  by_cases h : ComplexPoints.Mem q V
  · rw [ev_of_mem _ h, ev_of_mem _ h, ev_of_mem _ h]
    exact ComplexPoints.eval_add q h a b
  · rw [ev_of_notMem _ h, ev_of_notMem _ h, ev_of_notMem _ h, add_zero]

theorem ev_mul {V : X.left.Opens} (a b : Γ(X.left, V)) (q : space X) :
    ev (a * b) q = ev a q * ev b q := by
  by_cases h : ComplexPoints.Mem q V
  · rw [ev_of_mem _ h, ev_of_mem _ h, ev_of_mem _ h]
    exact ComplexPoints.eval_mul q h a b
  · rw [ev_of_notMem _ h, ev_of_notMem _ h, ev_of_notMem _ h, mul_zero]

theorem ev_zero {V : X.left.Opens} (q : space X) : ev (0 : Γ(X.left, V)) q = 0 := by
  by_cases h : ComplexPoints.Mem q V
  · rw [ev_of_mem _ h]
    exact ComplexPoints.eval_zero q h
  · rw [ev_of_notMem _ h]

theorem ev_one {V : X.left.Opens} {q : space X} (h : ComplexPoints.Mem q V) :
    ev (1 : Γ(X.left, V)) q = 1 := by
  rw [ev_of_mem _ h]
  exact ComplexPoints.eval_one q h

theorem ev_pow {V : X.left.Opens} (a : Γ(X.left, V)) (n : ℕ) {q : space X}
    (h : ComplexPoints.Mem q V) : ev (a ^ n) q = ev a q ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ev_one h]
  | succ n ih => rw [pow_succ, pow_succ, ev_mul, ih]

theorem ev_map {V V' : X.left.Opens} (h : V' ≤ V) (a : Γ(X.left, V)) {q : space X}
    (hq : ComplexPoints.Mem q V') : ev (X.left.presheaf.map (homOfLE h).op a) q = ev a q := by
  rw [ev_of_mem _ hq, ev_of_mem _ (hq.mono h)]
  exact ComplexPoints.eval_map h a q hq

theorem mem_inf_iff {V V' : X.left.Opens} {q : space X} :
    ComplexPoints.Mem q (V ⊓ V') ↔ ComplexPoints.Mem q V ∧ ComplexPoints.Mem q V' :=
  (ComplexPoints.schemePoint_mem_iff q (V ⊓ V')).symm.trans
    (and_congr (ComplexPoints.schemePoint_mem_iff q V) (ComplexPoints.schemePoint_mem_iff q V'))

theorem ev_ne_zero_iff {V : X.left.Opens} (r : Γ(X.left, V)) {q : space X} :
    ev r q ≠ 0 ↔ ComplexPoints.Mem q (X.left.basicOpen r) := by
  by_cases h : ComplexPoints.Mem q V
  · rw [ev_of_mem _ h]
    exact AnalyticSkyscraper.eval_ne_zero_iff r q h
  · rw [ev_of_notMem _ h]
    exact ⟨fun h' ↦ (h' rfl).elim, fun h' ↦ (h (h'.mono (X.left.basicOpen_le r))).elim⟩

theorem mem_inter_iff {Z : Scheme.{0}} (f : Z ⟶ X.left) [IsOpenImmersion f] {V : X.left.Opens}
    {q : space X} : ComplexPoints.Mem q (inter f V) ↔
      ComplexPoints.Mem q f.opensRange ∧ ComplexPoints.Mem q V := by
  rw [inter_eq]
  exact mem_inf_iff

variable {d : ℕ} [AnalyticManifold X d] [RegularFunctions X d]

theorem ev_eq_total {V : X.left.Opens} (a : Γ(X.left, V)) : ev a = total (regular X d a) := by
  funext q
  by_cases h : ComplexPoints.Mem q V
  · have hq : q ∈ analyticOpen X V := mem_analyticOpen.2 h
    rw [ev_of_mem _ h, total_of_mem _ hq, valueAt_regular]
  · have hq : q ∉ analyticOpen X V := fun hq ↦ h (mem_analyticOpen.1 hq)
    rw [ev_of_notMem _ h, total_of_notMem _ hq]

variable (d) in
theorem holOn_ev {V : X.left.Opens} (a : Γ(X.left, V)) :
    HolOn X d (analyticOpen X V) (ev a) := by
  rw [ev_eq_total (d := d)]
  exact holOn_total _

variable (d) in
/-- A regular function as a holomorphic function on a smaller open set. -/
def regularOn {V : X.left.Opens} {N : Opens (space X)} (h : N ≤ analyticOpen X V) :
    Γ(X.left, V) →+* (holomorphicRingSheaf X d).obj.obj (op N) :=
  ((holomorphicRingSheaf X d).obj.map (homOfLE h).op).hom.comp
    ((forget₂ CommRingCat RingCat).map (RegularFunctions.regularMap.app (op V))).hom

theorem regularOn_apply {V : X.left.Opens} {N : Opens (space X)} (h : N ≤ analyticOpen X V)
    (r : Γ(X.left, V)) : regularOn d h r =
      (holomorphicRingSheaf X d).obj.map (homOfLE h).op (regular X d r) := by
  rw [regular_def]
  exact rfl

theorem total_regularOn {V : X.left.Opens} {N : Opens (space X)} (h : N ≤ analyticOpen X V)
    (r : Γ(X.left, V)) {q : space X} (hq : q ∈ N) : total (regularOn d h r) q = ev r q := by
  rw [regularOn_apply, total_map h _ hq, ev_eq_total (d := d)]

omit [RegularFunctions X d] in
theorem total_mul {N : Opens (space X)} (a b : (holomorphicRingSheaf X d).obj.obj (op N))
    (q : space X) : total (a * b) q = total a q * total b q := by
  by_cases hq : q ∈ N
  · rw [total_of_mem _ hq, total_of_mem _ hq, total_of_mem _ hq, map_mul]
  · rw [total_of_notMem _ hq, total_of_notMem _ hq, zero_mul]

omit [RegularFunctions X d] in
theorem total_add {N : Opens (space X)} (a b : (holomorphicRingSheaf X d).obj.obj (op N))
    (q : space X) : total (a + b) q = total a q + total b q := by
  by_cases hq : q ∈ N
  · rw [total_of_mem _ hq, total_of_mem _ hq, total_of_mem _ hq, map_add]
  · rw [total_of_notMem _ hq, total_of_notMem _ hq, total_of_notMem _ hq, zero_add]

omit [RegularFunctions X d] in
/-- A holomorphic function on an open set is determined by its values. -/
theorem eq_of_total_eq {N : Opens (space X)} {a b : (holomorphicRingSheaf X d).obj.obj (op N)}
    (h : ∀ q ∈ N, total a q = total b q) : a = b := by
  have h₁ : (show C^∞⟮𝓘(ℂ, CoordinateSpace d), N; 𝓘(ℂ), ℂ⟯ from a) =
      (show C^∞⟮𝓘(ℂ, CoordinateSpace d), N; 𝓘(ℂ), ℂ⟯ from b) := by
    ext q
    have h₂ := h q q.2
    rwa [total_of_mem _ q.2, total_of_mem _ q.2, valueAt_apply, valueAt_apply] at h₂
  exact h₁

/-! ### Sections of the analytic pullback -/

variable {Z : Scheme.{0}} {f : Z ⟶ X.left} [IsOpenImmersion f]

variable (d) in
/-- The analytic section given by a function on the image of the open immersion. -/
def gsec (b : Γ(X.left, f.opensRange)) (N : Opens (space X)) :
    ((pullback X d).obj (extFun f)).val.obj (op N) :=
  res _ (show N ≤ analyticOpen X ⊤ from fun _ _ ↦ trivial) (can (glob f b ⊤))

theorem res_gsec (b : Γ(X.left, f.opensRange)) {N N' : Opens (space X)} (h : N' ≤ N) :
    res _ h (gsec d b N) = gsec d b N' := by
  rw [gsec, gsec, res_res]

theorem res_can_glob (b : Γ(X.left, f.opensRange)) {N : Opens (space X)} {V : X.left.Opens}
    (h : N ≤ analyticOpen X V) : res _ h (can (glob f b V)) = gsec d b N := by
  rw [gsec, ← map_glob b (le_top : V ≤ ⊤), can_res, res_res]

theorem regularOn_smul_res {V : X.left.Opens} {N : Opens (space X)} (h : N ≤ analyticOpen X V)
    (r : Γ(X.left, V)) (a : (extFun f).val.obj (op V)) :
    regularOn d h r • res _ h (can (d := d) a) =
      res _ h (can (d := d) ((show X.left.ringCatSheaf.obj.obj (op V) from r) • a)) := by
  rw [can_smul, res_smul', regularOn_apply]

theorem regularOn_smul_gsec {V : X.left.Opens} {N : Opens (space X)} (h : N ≤ analyticOpen X V)
    (r : Γ(X.left, V)) (b : Γ(X.left, f.opensRange)) :
    regularOn d h r • gsec d b N =
      res _ h (can (d := d) ((show X.left.ringCatSheaf.obj.obj (op V) from r) • glob f b V)) := by
  rw [← res_can_glob b h, regularOn_smul_res]

theorem res_can_sum {ι : Type*} (S : Finset ι) {V : X.left.Opens} {N : Opens (space X)}
    (h : N ≤ analyticOpen X V) (a : ι → (extFun f).val.obj (op V)) :
    res _ h (can (d := d) (∑ k ∈ S, a k)) = ∑ k ∈ S, res _ h (can (d := d) (a k)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, can_zero, res_zero]
  | insert k S hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, can_add, res_add, ih]

variable (d f) in
/-- The combinations of functions on the image of the open immersion with holomorphic
coefficients. -/
def gspan (N : Opens (space X)) :
    Submodule ((holomorphicRingSheaf X d).obj.obj (op N))
      (((pullback X d).obj (extFun f)).val.obj (op N)) :=
  Submodule.span _ (Set.range fun b ↦ gsec d b N)

theorem gsec_mem_gspan (b : Γ(X.left, f.opensRange)) (N : Opens (space X)) :
    gsec d b N ∈ gspan d f N :=
  Submodule.subset_span ⟨b, rfl⟩

theorem gspan_induction {N : Opens (space X)}
    {p : ((pullback X d).obj (extFun f)).val.obj (op N) → Prop}
    (hg : ∀ b, p (gsec d b N)) (h₀ : p 0) (hadd : ∀ s t, p s → p t → p (s + t))
    (hsmul : ∀ (c : (holomorphicRingSheaf X d).obj.obj (op N)) s, p s → p (c • s))
    {s : ((pullback X d).obj (extFun f)).val.obj (op N)} (hs : s ∈ gspan d f N) : p s := by
  refine Submodule.span_induction (p := fun s _ ↦ p s) ?_ h₀ (fun s t _ _ ↦ hadd s t)
    (fun c s _ ↦ hsmul c s) hs
  rintro _ ⟨b, rfl⟩
  exact hg b

theorem res_mem_gspan {N N' : Opens (space X)} (h : N' ≤ N)
    {s : ((pullback X d).obj (extFun f)).val.obj (op N)} (hs : s ∈ gspan d f N) :
    res _ h s ∈ gspan d f N' := by
  refine gspan_induction (p := fun s ↦ res _ h s ∈ gspan d f N') (fun b ↦ ?_) ?_
    (fun s t hs ht ↦ ?_) (fun c s hs ↦ ?_) hs
  · rw [res_gsec]
    exact gsec_mem_gspan b N'
  · rw [res_zero]
    exact Submodule.zero_mem _
  · rw [res_add]
    exact Submodule.add_mem _ hs ht
  · rw [res_smul']
    exact Submodule.smul_mem _ _ hs

/-- Every section of the analytic pullback is locally a combination of functions on the image of
the open immersion with holomorphic coefficients. -/
theorem exists_mem_gspan [IsSeparated X.hom] (hf : IsAffineOpen f.opensRange)
    {N : Opens (space X)} (s : ((pullback X d).obj (extFun f)).val.obj (op N)) {p : space X}
    (hp : p ∈ N) :
    ∃ (N' : Opens (space X)) (_ : p ∈ N') (h : N' ≤ N), res _ h s ∈ gspan d f N' := by
  obtain ⟨N₁, hpN₁, hN₁, V₁, h₁, hs⟩ := exists_mem_algSpan s hp
  obtain ⟨V, hV, hpV, hVV₁⟩ := exists_isAffineOpen_mem_and_subset (X := X.left)
    (x := ComplexPoints.schemePoint p) (U := V₁) (h₁ hpN₁)
  have h₂ : N₁ ⊓ analyticOpen X V ≤ analyticOpen X V := inf_le_right
  refine ⟨N₁ ⊓ analyticOpen X V, ⟨hpN₁, hpV⟩, inf_le_left.trans hN₁, ?_⟩
  have h₃ := res_mem_algSpan (h' := h₂) h₁ inf_le_left hVV₁ hs
  rw [res_res, algSpan_def] at h₃
  refine (Submodule.span_le.2 ?_ : _ ≤ gspan d f _) h₃
  rintro _ ⟨a, rfl⟩
  obtain ⟨S, hS⟩ := exists_eq_sum_smul_glob X.hom hf hV a
  change res _ h₂ (can a) ∈ gspan d f _
  rw [hS, res_can_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← regularOn_smul_gsec h₂ k.2 k.1]
  exact Submodule.smul_mem _ _ (gsec_mem_gspan _ _)

/-! ### The function attached to a section -/

theorem ev_fn_map {V V' : X.left.Opens} (h : V' ≤ V) (a : (extFun f).val.obj (op V)) {q : space X}
    (hq : q ∈ analyticOpen X V') : ev (fn ((extFun f).val.map (homOfLE h).op a)) q =
      ev (fn a) q := by
  rw [fn_map]
  by_cases hqW : ComplexPoints.Mem q f.opensRange
  · rw [ev_map _ _ ((mem_inter_iff f).2 ⟨hqW, mem_analyticOpen.1 hq⟩)]
  · rw [ev_of_notMem _ fun h ↦ hqW ((mem_inter_iff f).1 h).1,
      ev_of_notMem _ fun h ↦ hqW ((mem_inter_iff f).1 h).1]

theorem ev_fn_glob {V : X.left.Opens} (b : Γ(X.left, f.opensRange)) {q : space X}
    (hq : q ∈ analyticOpen X V) : ev (fn (glob f b V)) q = ev b q := by
  rw [fn_glob]
  by_cases hqW : ComplexPoints.Mem q f.opensRange
  · rw [ev_map _ _ ((mem_inter_iff f).2 ⟨hqW, mem_analyticOpen.1 hq⟩)]
  · rw [ev_of_notMem _ hqW, ev_of_notMem _ fun h ↦ hqW ((mem_inter_iff f).1 h).1]

theorem ev_fn_smul {V : X.left.Opens} (r : Γ(X.left, V)) (a : (extFun f).val.obj (op V))
    (q : space X) : ev (fn ((show X.left.ringCatSheaf.obj.obj (op V) from r) • a)) q =
      ev r q * ev (fn a) q := by
  rw [fn_smul, ev_mul]
  by_cases hq : ComplexPoints.Mem q (inter f V)
  · rw [ev_map _ _ hq]
  · rw [ev_of_notMem (fn a) hq, mul_zero, mul_zero]

section Function

variable {E : LocalFunctions X d Unit}

theorem pred_ev_fn [IsSeparated X.hom] (hf : IsAffineOpen f.opensRange)
    (hE : ∀ b : Γ(X.left, f.opensRange), E.pred ⊤ fun _ ↦ ev b) {V : X.left.Opens}
    (a : (extFun f).val.obj (op V)) : E.pred (analyticOpen X V) fun _ ↦ ev (fn a) := by
  refine E.glue (fun _ p hp ↦ ev_of_notMem _ fun h ↦ hp (mem_analyticOpen.2
    ((mem_inter_iff f).1 h).2)) fun p hp ↦ ?_
  obtain ⟨V', hV', hpV', hVV'⟩ := exists_isAffineOpen_mem_and_subset (X := X.left)
    (x := ComplexPoints.schemePoint p) (U := V) hp
  have hle : V' ≤ V := hVV'
  refine ⟨analyticOpen X V', hpV', fun q hq ↦ hVV' hq, ?_⟩
  obtain ⟨S, hS⟩ := exists_eq_sum_smul_glob X.hom hf hV' ((extFun f).val.map (homOfLE hle).op a)
  -- The combination of the sections that define the restriction.
  let e (b : Γ(X.left, f.opensRange)) : E.sheaf.val.obj (op (analyticOpen X V')) :=
    res _ le_top (ofFam (fun _ ↦ ev b) (hE b))
  have he (b : Γ(X.left, f.opensRange)) {q : space X} (hq : q ∈ analyticOpen X V') :
      fam (e b) () q = ev b q := by
    rw [fam_res, cut_of_mem _ _ hq, fam_ofFam]
  have hsum (S : Finset (Γ(X.left, f.opensRange) × Γ(X.left, V'))) :
      ∃ t : E.sheaf.val.obj (op (analyticOpen X V')), ∀ q ∈ analyticOpen X V',
        fam t () q = ev (fn (∑ k ∈ S, (show X.left.ringCatSheaf.obj.obj (op V') from k.2) •
          glob f k.1 V')) q := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun q _ ↦ ?_⟩
      rw [Finset.sum_empty, fam_zero, fn_zero, ev_zero]
      rfl
    | insert k S hk ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨regular X d k.2 • e k.1 + t, fun q hq ↦ ?_⟩
      rw [Finset.sum_insert hk, fn_add, ev_add, ← ht q hq, fam_add]
      change fam (regular X d k.2 • e k.1) () q + _ = _
      rw [fam_smul]
      change total (regular X d k.2) q * fam (e k.1) () q + _ = _
      rw [he k.1 hq, ← ev_eq_total, ev_fn_smul, ev_fn_glob _ hq]
  obtain ⟨t, ht⟩ := hsum S
  have h₁ : cut (analyticOpen X V') (fun _ : Unit ↦ ev (fn a)) = fam t := by
    funext ⟨⟩ q
    by_cases hq : q ∈ analyticOpen X V'
    · rw [cut_of_mem _ _ hq, ht q hq, ← hS, ev_fn_map hle _ hq]
    · rw [cut_of_notMem _ _ hq, E.support (fam_pred t) () q hq]
  rw [h₁]
  exact fam_pred t

variable [IsSeparated X.hom] (hf : IsAffineOpen f.opensRange)
  (hE : ∀ b : Γ(X.left, f.opensRange), E.pred ⊤ fun _ ↦ ev b)

/-- The section given by the values of a function on the image of the open immersion. -/
private def valSec {V : X.left.Opens} (a : (extFun f).val.obj (op V)) :
    E.sheaf.val.obj (op (analyticOpen X V)) :=
  ofFam (fun _ ↦ ev (fn a)) (pred_ev_fn hf hE a)

private theorem fam_valSec {V : X.left.Opens} (a : (extFun f).val.obj (op V)) (i : Unit)
    (q : space X) : fam (valSec hf hE a) i q = ev (fn a) q := by
  rw [valSec, fam_ofFam]

private theorem valSec_zero {V : X.left.Opens} :
    valSec hf hE (0 : (extFun f).val.obj (op V)) = 0 :=
  fam_injective (funext fun i ↦ funext fun q ↦ by
    rw [fam_valSec, fn_zero, ev_zero, fam_zero]
    rfl)

private theorem valSec_add {V : X.left.Opens} (a b : (extFun f).val.obj (op V)) :
    valSec hf hE (a + b) = valSec hf hE a + valSec hf hE b :=
  fam_injective (funext fun i ↦ funext fun q ↦ by
    rw [fam_valSec, fn_add, ev_add, fam_add]
    change _ = fam (valSec hf hE a) i q + fam (valSec hf hE b) i q
    rw [fam_valSec, fam_valSec])

private theorem valSec_map {V V' : X.left.Opens} (h : V' ≤ V) (a : (extFun f).val.obj (op V)) :
    valSec hf hE ((extFun f).val.map (homOfLE h).op a) =
      res E.sheaf (show analyticOpen X V' ≤ analyticOpen X V from fun _ hq ↦ h hq)
        (valSec hf hE a) :=
  fam_injective (funext fun i ↦ funext fun q ↦ by
    refine (fam_valSec hf hE _ i q).trans ?_
    rw [fam_res]
    by_cases hq : q ∈ analyticOpen X V'
    · rw [cut_of_mem _ _ hq, fam_valSec, ev_fn_map _ _ hq]
    · rw [cut_of_notMem _ _ hq]
      exact ev_of_notMem _ fun h ↦ hq (mem_analyticOpen.2 ((mem_inter_iff f).1 h).2))

private theorem valSec_smul {V : X.left.Opens} (r : Γ(X.left, V))
    (a : (extFun f).val.obj (op V)) :
    valSec hf hE ((show X.left.ringCatSheaf.obj.obj (op V) from r) • a) =
      regular X d r • valSec hf hE a :=
  fam_injective (funext fun i ↦ funext fun q ↦ by
    rw [fam_smul, fam_valSec, ev_fn_smul, ev_eq_total (d := d)]
    change _ = _ * fam (valSec hf hE a) i q
    rw [fam_valSec])

/-- The morphism that sends a function on the image of the open immersion to its values at the
complex points. -/
private def toValues : extFun f ⟶ (pushforward X d).obj E.sheaf where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun a := (valSec hf hE a : E.sheaf.val.obj (op (analyticOpen X V.unop)))
          map_zero' := valSec_zero hf hE
          map_add' a b := valSec_add hf hE a b }
      naturality V V' i := by
        ext a
        exact valSec_map hf hE i.unop.le a }
    fun V r a ↦ by
      refine (valSec_smul hf hE (V := V.unop) r a).trans ?_
      rw [regular_def]
      rfl

variable (E) in
/-- The morphism that sends a section of the analytic pullback to its values at the complex
points. -/
def valueMap : (pullback X d).obj (extFun f) ⟶ E.sheaf :=
  ((pullbackPushforwardAdjunction X d).homEquiv _ _).symm (toValues hf hE)

theorem fam_valueMap_can {V : X.left.Opens} (a : (extFun f).val.obj (op V)) (i : Unit)
    (q : space X) : fam ((valueMap E hf hE).val.app (op (analyticOpen X V)) (can (d := d) a)) i q =
      ev (fn a) q := by
  have h₂ : (valueMap E hf hE).val.app (op (analyticOpen X V)) (can (d := d) a) =
      valSec hf hE a := homEquiv_symm_app_can _ a
  rw [h₂, fam_valSec]

theorem fam_valueMap_gsec (b : Γ(X.left, f.opensRange)) {N : Opens (space X)} (i : Unit)
    {q : space X} (hq : q ∈ N) :
    fam ((valueMap E hf hE).val.app (op N) (gsec d b N)) i q = ev b q := by
  have hq' : q ∈ analyticOpen X (⊤ : X.left.Opens) := mem_analyticOpen.2 (ComplexPoints.mem_top _)
  rw [gsec, app_res, fam_res, cut_of_mem _ _ hq, fam_valueMap_can, ev_fn_glob _ hq']

theorem fam_valueMap_smul {N : Opens (space X)} (c : (holomorphicRingSheaf X d).obj.obj (op N))
    (s : ((pullback X d).obj (extFun f)).val.obj (op N)) (i : Unit) (q : space X) :
    fam ((valueMap E hf hE).val.app (op N) (c • s)) i q =
      total c q * fam ((valueMap E hf hE).val.app (op N) s) i q := by
  have h₁ : (valueMap E hf hE).val.app (op N) (c • s) =
      c • (valueMap E hf hE).val.app (op N) s :=
    ((valueMap E hf hE).val.app (op N)).hom.map_smul c s
  rw [h₁, fam_smul]

/-! ### A section is determined by its values -/

variable (d) in
/-- Multiplication by a function on the image of the open immersion, on analytic sections. -/
private def act (b : Γ(X.left, f.opensRange)) (N : Opens (space X)) :
    ((pullback X d).obj (extFun f)).val.obj (op N) →ₗ[(holomorphicRingSheaf X d).obj.obj (op N)]
      ((pullback X d).obj (extFun f)).val.obj (op N) :=
  (((pullback X d).map (mulExt f b)).val.app (op N)).hom

omit [IsSeparated X.hom] in
private theorem act_gsec (b b' : Γ(X.left, f.opensRange)) (N : Opens (space X)) :
    act d b N (gsec d b' N) = gsec d (b * b') N := by
  have h₁ : act d b N (gsec d b' N) = res _ (show N ≤ analyticOpen X ⊤ from fun _ _ ↦ trivial)
      (((pullback X d).map (mulExt f b)).val.app _ (can (glob f b' ⊤))) := by
    rw [gsec, ← app_res]
    rfl
  rw [h₁, ← can_map, mulExt_glob, gsec]

include hf in
/-- Multiplied by a power of a regular function that vanishes outside the image of the open
immersion, a combination of functions on the image becomes a multiple of the constant function. -/
private theorem exists_pow_smul_eq {V : X.left.Opens} (hV : IsAffineOpen V)
    {N : Opens (space X)} (h : N ≤ analyticOpen X V) (r : Γ(X.left, V))
    (hr : X.left.basicOpen r ≤ f.opensRange)
    {s : ((pullback X d).obj (extFun f)).val.obj (op N)} (hs : s ∈ gspan d f N) :
    ∃ (n : ℕ) (c : (holomorphicRingSheaf X d).obj.obj (op N)),
      regularOn d h r ^ n • s = c • gsec d 1 N := by
  refine gspan_induction (p := fun s ↦ ∃ (n : ℕ) (c : (holomorphicRingSheaf X d).obj.obj (op N)),
    regularOn d h r ^ n • s = c • gsec d 1 N) (fun b ↦ ?_) ⟨0, 0, by rw [smul_zero, zero_smul]⟩
    ?_ ?_ hs
  · obtain ⟨n, a, hn⟩ := exists_pow_smul_glob X.hom hf hV r hr b
    refine ⟨n, regularOn d h a, ?_⟩
    rw [← map_pow, regularOn_smul_gsec, regularOn_smul_gsec, hn]
  · rintro s t ⟨n, c, hs⟩ ⟨m, c', ht⟩
    refine ⟨n + m, regularOn d h r ^ m * c + regularOn d h r ^ n * c', ?_⟩
    rw [smul_add, add_smul, mul_smul, mul_smul, ← hs, ← ht, smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm m n]
  · rintro c s ⟨n, c', hs⟩
    refine ⟨n, c * c', ?_⟩
    have h₁ : regularOn d h r ^ n * c = c * regularOn d h r ^ n :=
      eq_of_total_eq fun q _ ↦ by rw [total_mul, total_mul, mul_comm]
    rw [smul_smul, h₁, mul_smul, hs, mul_smul]

/-- A section of the analytic pullback is zero if its values are zero. -/
theorem eq_zero_of_valueMap {N : Opens (space X)}
    (s : ((pullback X d).obj (extFun f)).val.obj (op N))
    (hs : ∀ q ∈ N, fam ((valueMap E hf hE).val.app (op N) s) () q = 0) : s = 0 := by
  refine eq_zero_of_locally s fun p hp ↦ ?_
  obtain ⟨N₁, hpN₁, hN₁, hs₁⟩ := exists_mem_gspan hf s hp
  obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X.left)
    (x := ComplexPoints.schemePoint p) (U := ⊤) trivial
  let N' : Opens (space X) := N₁ ⊓ analyticOpen X V
  have h : N' ≤ analyticOpen X V := inf_le_right
  have hN' : N' ≤ N := inf_le_left.trans hN₁
  refine ⟨N', ⟨hpN₁, hpV⟩, hN', ?_⟩
  have hs' : res _ hN' s ∈ gspan d f N' := by
    have h₁ := res_mem_gspan (inf_le_left : N' ≤ N₁) hs₁
    rwa [res_res] at h₁
  have hval : ∀ q ∈ N', fam ((valueMap E hf hE).val.app (op N') (res _ hN' s)) () q = 0 := by
    intro q hq
    rw [app_res, fam_res, cut_of_mem _ _ hq, hs q (hN' hq)]
  generalize res _ hN' s = s' at hs' hval ⊢
  -- The section is annihilated by powers of the functions that vanish outside the image.
  have hann (r : Γ(X.left, V)) (hr : X.left.basicOpen r ≤ f.opensRange) :
      ∃ n : ℕ, regularOn d h r ^ (n + 1) • s' = 0 := by
    obtain ⟨n, c, hc⟩ := exists_pow_smul_eq hf hV h r hr hs'
    refine ⟨n, ?_⟩
    have h₁ : regularOn d h r * c = 0 := eq_of_total_eq fun q hq ↦ by
      have h₀ : total (0 : (holomorphicRingSheaf X d).obj.obj (op N')) q = 0 := by
        rw [total_of_mem _ hq, map_zero]
      rw [total_mul, total_regularOn h r hq, h₀]
      by_cases hqr : ev r q = 0
      · rw [hqr, zero_mul]
      · have hqW : ComplexPoints.Mem q f.opensRange := ((ev_ne_zero_iff r).1 hqr).mono hr
        have h₂ : fam ((valueMap E hf hE).val.app (op N') (regularOn d h r ^ n • s')) () q =
            fam ((valueMap E hf hE).val.app (op N') (c • gsec d 1 N')) () q := by rw [hc]
        rw [fam_valueMap_smul, fam_valueMap_smul, hval q hq, mul_zero,
          fam_valueMap_gsec hf hE _ _ hq, ev_one hqW, mul_one] at h₂
        rw [← h₂, mul_zero]
    rw [pow_succ', mul_smul, hc, smul_smul, h₁, zero_smul]
  let K : Ideal Γ(X.left, V) :=
    { carrier := {r | ∀ b, regularOn d h r • act d b N' s' = 0}
      zero_mem' := fun b ↦ by rw [map_zero, zero_smul]
      add_mem' := fun hr hr' b ↦ by rw [map_add, add_smul, hr b, hr' b, add_zero]
      smul_mem' := fun c r hr b ↦ by rw [smul_eq_mul, map_mul, mul_smul, hr b, smul_zero] }
  have hK : ∀ x ∈ f.opensRange ⊓ V, ∃ r ∈ K, x ∈ X.left.basicOpen r := by
    rintro x ⟨hxW, hxV⟩
    obtain ⟨r, hr, hxr⟩ := hV.exists_basicOpen_le ⟨x, hxW⟩ hxV
    obtain ⟨n, hn⟩ := hann r hr
    refine ⟨r ^ (n + 1), fun b ↦ ?_, by rwa [Scheme.basicOpen_pow _ _ n.succ_pos]⟩
    rw [map_pow, ← map_smul, hn, map_zero]
  obtain ⟨ι, _, r, b, hr, hrb⟩ := exists_sum_eq_one X.hom hf hV K hK
  have hsum : ∑ k, regularOn d h (r k) • act d (b k) N' s' = s' := by
    refine gspan_induction (p := fun t ↦ ∑ k, regularOn d h (r k) • act d (b k) N' t = t)
      (fun b' ↦ ?_) ?_ (fun s t hs ht ↦ ?_) (fun c t ht ↦ ?_) hs'
    · simp only [act_gsec]
      rw [← res_can_glob b' h, ← hrb b', res_can_sum]
      exact Finset.sum_congr rfl fun k _ ↦ regularOn_smul_gsec h (r k) _
    · simp only [map_zero, smul_zero, Finset.sum_const_zero]
    · simp only [map_add, smul_add, Finset.sum_add_distrib]
      rw [hs, ht]
    · have h₁ (k : ι) : regularOn d h (r k) • act d (b k) N' (c • t) =
          c • (regularOn d h (r k) • act d (b k) N' t) := by
        have h₂ : regularOn d h (r k) * c = c * regularOn d h (r k) :=
          eq_of_total_eq fun q _ ↦ by rw [total_mul, total_mul, mul_comm]
        rw [map_smul, smul_smul, smul_smul, h₂]
      simp only [h₁, ← Finset.smul_sum, ht]
  rw [← hsum]
  exact Finset.sum_eq_zero fun k _ ↦ hr k (b k)

end Function

end MathlibExt.AlgebraicGeometry.AnalyticExtension
