/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Poles

/-!
# Elimination of functions from a tower of subsheaves

A `RatSheaf.Tower` is a family of quasi-coherent subsheaves of the function field, indexed by pole
conditions on finitely many functions, whose cohomology is finitely generated over the rings
`polyRing` of the functions not in `D`, and whose members differ by localization when one pole
condition changes.

* `RatSheaf.Tower.step`: suppose that the scheme is quasi-compact and locally Noetherian, that
  intersections of its affine open subsets are affine, and that the base ring of the rings
  `polyRing` is Noetherian. Then a tower for `D` and a nonzero function not in `D` give a tower for
  `D` with this function added.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries TwoChart

universe u

variable {X : Scheme.{u}} [IsIntegral X]

namespace RatSheaf

variable {ι : Type*} [DecidableEq ι] (k : Subring X.functionField) (F : ι → X.functionField)
  (U₀ : X.Opens)

-- A family of subsheaves of the function field indexed by pole conditions, whose cohomology is
-- finitely generated over the rings of the functions not in `D`.
structure Tower (D : Finset ι) (N : (ι → Pole) → RatSheaf X) : Prop where
  stab : ∀ e, polyRing k F D e ≤ (N e).stab
  qc : ∀ e, (N e).QC
  fg : ∀ e n, FG (polyRing k F D e) (N e) (stab e) n
  loc : ∀ e (U : X.Opens), IsAffineOpen U → ∀ hη : genericPoint X ∈ U,
    FGo (polyRing (ev U hη).range F D e) ((N e).sec U)
  le₀ : ∀ e, ∀ j ∉ D, N (Function.update e j .zero) ≤ N (Function.update e j .both)
  le₁ : ∀ e, ∀ j ∉ D, N (Function.update e j .infty) ≤ N (Function.update e j .both)
  l₀ : ∀ e, ∀ j ∉ D, ∀ U : X.Opens, IsAffineOpen U →
    ∀ s ∈ (N (Function.update e j .both)).sec U,
      ∃ n : ℕ, F j ^ n * s ∈ (N (Function.update e j .zero)).sec U
  l₁ : ∀ e, ∀ j ∉ D, ∀ U : X.Opens, IsAffineOpen U →
    ∀ s ∈ (N (Function.update e j .both)).sec U,
      ∃ n : ℕ, (F j)⁻¹ ^ n * s ∈ (N (Function.update e j .infty)).sec U
  ne : ∀ e, ∃ s, s ≠ 0 ∧ s ∈ (N e).sec U₀

namespace Tower

variable {k F U₀} {D : Finset ι} {N : (ι → Pole) → RatSheaf X} (T : Tower k F U₀ D N) {j : ι}
  (hj : j ∉ D) (hF : F j ≠ 0)

include T hj

private theorem mem₀ (e : ι → Pole) : F j ∈ (N (Function.update e j .zero)).stab :=
  T.stab _ (mem_polyRing hj (by rw [Function.update_self]; rfl))

private theorem mem₁ (e : ι → Pole) : (F j)⁻¹ ∈ (N (Function.update e j .infty)).stab :=
  T.stab _ (mem_polyRing hj (by rw [Function.update_self]; rfl))

private theorem mem₂ (e : ι → Pole) : F j ∈ (N (Function.update e j .both)).stab :=
  T.stab _ (mem_polyRing hj (by rw [Function.update_self]; exact Or.inl rfl))

private theorem mem₂' (e : ι → Pole) : (F j)⁻¹ ∈ (N (Function.update e j .both)).stab :=
  T.stab _ (mem_polyRing hj (by rw [Function.update_self]; exact Or.inr rfl))

include hF

private theorem surj_affine (e : ι → Pole) {U : X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint X ∈ U) : ∃ c₀ : ℕ, ∀ c ≥ c₀,
      ∀ s ∈ (N (Function.update e j .both)).sec U,
        ∃ a ∈ (N (Function.update e j .zero)).sec U,
          ∃ b ∈ (N (Function.update e j .infty)).sec U, s = a + F j ^ c * b := by
  refine FGo.exists_bound (A := polyRing (ev U hη).range F (insert j D) e) hF ?_ ?_
    (stab_le_mulStab U (T.mem₀ hj e)) (stab_le_mulStab U (T.mem₁ hj e)) ?_ (T.loc _ U hU hη)
    (T.l₀ e j hj U hU) (T.l₁ e j hj U hU)
  · exact (polyRing_insert_le j _).trans (polyRing_le_mulStab (T.stab _) hη)
  · exact (polyRing_insert_le j _).trans (polyRing_le_mulStab (T.stab _) hη)
  · exact polyRing_le_closure _

-- The surjectivity condition of the two-chart step on stalks.
private theorem surj_st (e : ι → Pole) {U : X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint X ∈ U) :
    ∃ c₀ : ℕ, ∀ c ≥ c₀, ∀ x ∈ U, (N (Function.update e j .both)).st x ≤
      (N (Function.update e j .zero)).st x ⊔
        ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF)).st x := by
  obtain ⟨c₀, hc₀⟩ := T.surj_affine hj hF e hU hη
  refine ⟨c₀, fun c hc x hx s hs ↦ ?_⟩
  obtain ⟨u, hu, h⟩ := (T.qc _).exists_mul_mem hU hx hs
  obtain ⟨a, ha, b, hb, hab⟩ := hc₀ c hc _ h
  -- invert `u` at `x`
  have hv : ∃ v : Γ(X, X.basicOpen u), v * ro (X.basicOpen_le u) u = 1 :=
    (X.toRingedSpace.isUnit_res_basicOpen u).exists_left_inv
  obtain ⟨v, hv⟩ := hv
  have h₂ : ev _ (genericPoint_mem hu) v * ev U (genericPoint_mem hx) u = 1 := by
    have h₃ := congrArg (ev _ (genericPoint_mem hu)) hv
    rwa [map_mul, map_one, ev_ro] at h₃
  have h₄ : s = ev _ (genericPoint_mem hu) v * a +
      F j ^ c * (ev _ (genericPoint_mem hu) v * b) := by
    calc s = (ev _ (genericPoint_mem hu) v * ev U (genericPoint_mem hx) u) * s := by
          rw [h₂, one_mul]
      _ = ev _ (genericPoint_mem hu) v * (a + F j ^ c * b) := by rw [mul_assoc, hab]
      _ = _ := by ring
  rw [h₄]
  exact add_mem (AddSubgroup.mem_sup_left (RatSheaf.smul_mem _ hu v (ha x hx)))
    (AddSubgroup.mem_sup_right ⟨_, RatSheaf.smul_mem _ hu v (hb x hx), rfl⟩)

-- A nonzero section in the intersection.
private theorem exists_ne (hU₀ : IsAffineOpen U₀) (e : ι → Pole) : ∃ c₀ : ℕ, ∀ c ≥ c₀, ∃ s, s ≠ 0 ∧
    s ∈ ((N (Function.update e j .zero)).inf'
      ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF))).sec U₀ := by
  obtain ⟨s, hs₀, hs⟩ := T.ne (Function.update e j .both)
  obtain ⟨n, hn⟩ := T.l₀ e j hj U₀ hU₀ s hs
  obtain ⟨m, hm⟩ := T.l₁ e j hj U₀ hU₀ s hs
  refine ⟨n + m, fun c hc ↦ ⟨F j ^ n * s, mul_ne_zero (pow_ne_zero _ hF) hs₀, ?_⟩⟩
  rw [sec_inf']
  refine ⟨hn, (mem_sec_scale _).2 ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : (F j ^ (n + m + r))⁻¹ * (F j ^ n * s) = (F j)⁻¹ ^ r * ((F j)⁻¹ ^ m * s) := by
    have h₁ : (F j ^ n)⁻¹ * F j ^ n = 1 := inv_mul_cancel₀ (pow_ne_zero _ hF)
    rw [pow_add, pow_add, mul_inv, mul_inv, inv_pow, inv_pow]
    calc _ = ((F j ^ n)⁻¹ * F j ^ n) * ((F j ^ r)⁻¹ * ((F j ^ m)⁻¹ * s)) := by ring
      _ = _ := by rw [h₁, one_mul]
  rw [h]
  exact stab_le_mulStab U₀ (pow_mem (T.mem₁ hj e) r) _ hm

-- The data of the two-chart step.
private theorem stepData (e : ι → Pole) (c : ℕ) : StepData (polyRing k F (insert j D) e) (F j)
    (N (Function.update e j .zero))
    ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF))
    (N (Function.update e j .both)) where
  h₀ := T.le₀ e j hj
  h₁ x s hs := by
    rw [mem_scale] at hs
    have h := (pow_mem (T.mem₂ hj e) c) x _ (T.le₁ e j hj x hs)
    rwa [mul_inv_cancel_left₀ (pow_ne_zero c hF)] at h
  hP₀ := (polyRing_insert_le j _).trans (T.stab _)
  hP₁ := ((polyRing_insert_le j _).trans (T.stab _)).trans (stab_scale _)
  hP₂ := (polyRing_insert_le j _).trans (T.stab _)
  hg := hF
  hg₀ := T.mem₀ hj e
  hg₁ := stab_scale _ (T.mem₁ hj e)
  hg₂ := T.mem₂ hj e
  hg₂' := T.mem₂' hj e
  q₀ := T.qc _
  q₁ := (T.qc _).scale _ _
  q₂ := T.qc _
  l₀ := T.l₀ e j hj
  l₁ U hU s hs := by
    obtain ⟨n, hn⟩ := T.l₁ e j hj U hU s hs
    refine ⟨n, (mem_sec_scale _).2 ?_⟩
    rw [← inv_pow]
    exact stab_le_mulStab U (pow_mem (T.mem₁ hj e) c) _ hn

omit T hj hF in
-- The family obtained by eliminating `F j`.
private def elim (N : (ι → Pole) → RatSheaf X) (F : ι → X.functionField) (j : ι) (hF : F j ≠ 0)
    (c : ℕ) (e : ι → Pole) : RatSheaf X :=
  (N (Function.update e j .zero)).inf'
    ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF))

omit T hj in
private theorem elim_update (c : ℕ) (e : ι → Pole) {i : ι} (hi : i ≠ j) (p : Pole) :
    elim N F j hF c (Function.update e i p) =
      (N (Function.update (Function.update e j .zero) i p)).inf'
        ((N (Function.update (Function.update e j .infty) i p)).scale (F j ^ c)
          (pow_ne_zero c hF)) := by
  rw [elim, Function.update_comm hi, Function.update_comm hi]

private theorem elim_stab (c : ℕ) (e : ι → Pole) :
    polyRing k F (insert j D) e ≤ (elim N F j hF c e).stab :=
  stab_inf' (T.stepData hj hF e c).hP₀ (T.stepData hj hF e c).hP₁

private theorem elim_fg [Finite ι] [IsNoetherianRing k] (hX : AffInf X) [CompactSpace X] (c : ℕ)
    (e : ι → Pole) (h : ∀ x : X, (N (Function.update e j .both)).st x ≤
      (N (Function.update e j .zero)).st x ⊔
        ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF)).st x) (n : ℕ) :
    FG (polyRing k F (insert j D) e) (elim N F j hF c e) (T.elim_stab hj hF c e) n := by
  have : IsNoetherianRing (polyRing k F (insert j D) e) := isNoetherianRing_polyRing
  exact (T.stepData hj hF e c).fg_inf' hX h (T.stab _)
    ((T.stab _).trans (stab_scale _)) (polyRing_le_closure _) (polyRing_le_closure _)
    (T.fg _) (fun n ↦ (T.fg _ n).scale _) n

omit T hj hF [DecidableEq ι] in
private theorem isNoetherianRing_local [Finite ι] [IsLocallyNoetherian X] {D : Finset ι}
    {e : ι → Pole} {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V) :
    IsNoetherianRing (polyRing (ev V hη).range F D e) := by
  have : IsNoetherianRing Γ(X, V) := isNoetherianRing_of_isAffineOpen hV
  have : IsNoetherianRing (ev V hη).range := isNoetherianRing_range _
  exact isNoetherianRing_polyRing

omit hj in
private theorem scale_loc (c : ℕ) (e : ι → Pole) {V : X.Opens} (hV : IsAffineOpen V)
    (hη : genericPoint X ∈ V) : FGo (polyRing (ev V hη).range F D e)
      (((N e).scale (F j ^ c) (pow_ne_zero c hF)).sec V) := by
  rw [sec_scale]
  exact (T.loc _ V hV hη).scale _

private theorem elim_loc [Finite ι] [IsLocallyNoetherian X] (c : ℕ) (e : ι → Pole) {V : X.Opens}
    (hV : IsAffineOpen V) (hη : genericPoint X ∈ V) :
    FGo (polyRing (ev V hη).range F (insert j D) e) ((elim N F j hF c e).sec V) := by
  have := isNoetherianRing_local (F := F) (D := insert j D) (e := e) hV hη
  have S := T.stepData hj hF e c
  have k₀ := T.loc (Function.update e j .zero) V hV hη
  have k₁ := T.scale_loc hF c (Function.update e j .infty) hV hη
  have m₀ := polyRing_le_mulStab S.hP₀ hη
  have m₁ := polyRing_le_mulStab S.hP₁ hη
  have m₂ := polyRing_le_mulStab S.hP₂ hη
  have q₀ := polyRing_le_closure (k := (ev V hη).range) (F := F) (D := D) (e := e) (j := j) .zero
  have q₁ := polyRing_le_closure (k := (ev V hη).range) (F := F) (D := D) (e := e) (j := j) .infty
  have r₀ := stab_le_mulStab V S.hg₀
  have r₁ := stab_le_mulStab V S.hg₁
  have r₂ := stab_le_mulStab V S.hg₂
  have r₂' := stab_le_mulStab V S.hg₂'
  have l₀ := S.l₀ V hV
  have l₁ := S.l₁ V hV
  have t₀ : (N (Function.update e j .zero)).sec V ≤ (N (Function.update e j .both)).sec V :=
    fun s hs x hx ↦ S.h₀ x (hs x hx)
  have t₁ : ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF)).sec V ≤
      (N (Function.update e j .both)).sec V := fun s hs x hx ↦ S.h₁ x (hs x hx)
  rw [elim, sec_inf']
  clear S
  generalize (N (Function.update e j .zero)).sec V = M₀ at *
  generalize ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF)).sec V = M₁ at *
  generalize (N (Function.update e j .both)).sec V = M₂ at *
  exact FGo.inf hF t₀ t₁ m₀ m₁ m₂ r₀ r₁ r₂ r₂' q₀ q₁ k₀ k₁ l₀ l₁

omit hj in
private theorem elim_le₀ (c : ℕ) (e : ι → Pole) (i : ι) (hi : i ∉ insert j D) :
    elim N F j hF c (Function.update e i .zero) ≤ elim N F j hF c (Function.update e i .both) := by
  rw [Finset.mem_insert, not_or] at hi
  rw [elim_update hF c e hi.1, elim_update hF c e hi.1]
  exact inf'_mono (T.le₀ _ i hi.2) (scale_mono _ (T.le₀ _ i hi.2))

omit hj in
private theorem elim_le₁ (c : ℕ) (e : ι → Pole) (i : ι) (hi : i ∉ insert j D) :
    elim N F j hF c (Function.update e i .infty) ≤ elim N F j hF c (Function.update e i .both) := by
  rw [Finset.mem_insert, not_or] at hi
  rw [elim_update hF c e hi.1, elim_update hF c e hi.1]
  exact inf'_mono (T.le₁ _ i hi.2) (scale_mono _ (T.le₁ _ i hi.2))

omit hj in
private theorem elim_l₀ (c : ℕ) (e : ι → Pole) (i : ι) (hi : i ∉ insert j D) (V : X.Opens)
    (hV : IsAffineOpen V) (s : X.functionField)
    (hs : s ∈ (elim N F j hF c (Function.update e i .both)).sec V) :
    ∃ n : ℕ, F i ^ n * s ∈ (elim N F j hF c (Function.update e i .zero)).sec V := by
  rw [Finset.mem_insert, not_or] at hi
  rw [elim_update hF c e hi.1, sec_inf'] at hs
  obtain ⟨n, hn⟩ := T.l₀ _ i hi.2 V hV s hs.1
  obtain ⟨m, hm⟩ := T.l₀ _ i hi.2 V hV _ ((mem_sec_scale _).1 hs.2)
  refine ⟨n + m, ?_⟩
  rw [elim_update hF c e hi.1, sec_inf']
  refine ⟨?_, (mem_sec_scale _).2 ?_⟩
  · rw [add_comm, pow_add, mul_assoc]
    exact stab_le_mulStab V (pow_mem (T.mem₀ hi.2 _) m) _ hn
  · rw [mul_left_comm, pow_add, mul_assoc]
    exact stab_le_mulStab V (pow_mem (T.mem₀ hi.2 _) n) _ hm

omit hj in
private theorem elim_l₁ (c : ℕ) (e : ι → Pole) (i : ι) (hi : i ∉ insert j D) (V : X.Opens)
    (hV : IsAffineOpen V) (s : X.functionField)
    (hs : s ∈ (elim N F j hF c (Function.update e i .both)).sec V) :
    ∃ n : ℕ, (F i)⁻¹ ^ n * s ∈ (elim N F j hF c (Function.update e i .infty)).sec V := by
  rw [Finset.mem_insert, not_or] at hi
  rw [elim_update hF c e hi.1, sec_inf'] at hs
  obtain ⟨n, hn⟩ := T.l₁ _ i hi.2 V hV s hs.1
  obtain ⟨m, hm⟩ := T.l₁ _ i hi.2 V hV _ ((mem_sec_scale _).1 hs.2)
  refine ⟨n + m, ?_⟩
  rw [elim_update hF c e hi.1, sec_inf']
  refine ⟨?_, (mem_sec_scale _).2 ?_⟩
  · rw [add_comm, pow_add, mul_assoc]
    exact stab_le_mulStab V (pow_mem (T.mem₁ hi.2 _) m) _ hn
  · rw [mul_left_comm, pow_add, mul_assoc]
    exact stab_le_mulStab V (pow_mem (T.mem₁ hi.2 _) n) _ hm

-- Elimination of a function from the tower.
theorem step [Finite ι] [IsNoetherianRing k] [IsLocallyNoetherian X] (hX : AffInf X)
    [CompactSpace X] (hU₀ : IsAffineOpen U₀) {I : Type*} [Finite I] (U : I → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hη : ∀ i, genericPoint X ∈ U i) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ N' : (ι → Pole) → RatSheaf X, Tower k F U₀ (insert j D) N' := by
  choose a ha using fun e ↦ T.exists_ne hj hF hU₀ e
  choose b hb using fun (e : ι → Pole) (i : I) ↦ T.surj_st hj hF e (hU i) (hη i)
  obtain ⟨c₁, hc₁⟩ := Finite.exists_le a
  obtain ⟨c₂, hc₂⟩ := Finite.exists_le fun p : (ι → Pole) × I ↦ b p.1 p.2
  let c := max c₁ c₂
  have hb' (e : ι → Pole) (x : X) : (N (Function.update e j .both)).st x ≤
      (N (Function.update e j .zero)).st x ⊔
        ((N (Function.update e j .infty)).scale (F j ^ c) (pow_ne_zero c hF)).st x := by
    obtain ⟨i, hi⟩ := hcov x
    exact hb e i c ((hc₂ (e, i)).trans (le_max_right _ _)) x hi
  exact ⟨elim N F j hF c,
    { stab := T.elim_stab hj hF c
      qc := fun e ↦ (T.qc _).inf' ((T.qc _).scale _ _)
      fg := fun e ↦ T.elim_fg hj hF hX c e (hb' e)
      loc := fun e V hV hη' ↦ T.elim_loc hj hF c e hV hη'
      le₀ := T.elim_le₀ hF c
      le₁ := T.elim_le₁ hF c
      l₀ := T.elim_l₀ hF c
      l₁ := T.elim_l₁ hF c
      ne := fun e ↦ ha e c ((hc₁ e).trans (le_max_left _ _)) }⟩

end Tower

end RatSheaf

end MathlibExt.AlgebraicGeometry.ModulesCohomology
