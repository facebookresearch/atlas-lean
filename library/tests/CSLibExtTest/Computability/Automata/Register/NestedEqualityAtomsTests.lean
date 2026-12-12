/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.NestedEqualityAtoms
import Mathlib.Tactic.FinCases

public section

namespace Cslib.Automata.Register.NestedEqualityAtomsTests

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Structural conditions for `(ℕ × ℕ, =₁, =)` -/

example : Oligomorphic (nestedEqStructure ℕ ℕ) := oligomorphic_nestedEqStructure ℕ ℕ

example : QFOrbitGuards (nestedEqStructure ℕ ℕ) := qfOrbitGuards_nestedEqStructure ℕ ℕ

example : AdmitsWQO (nestedEqStructure ℕ ℕ) := admitsWQO_nestedEqStructure ℕ ℕ

example : ¬SupportIntersection (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ) :=
  not_supportIntersection_nestedEqStructure

example : SupportIntersection (Equiv.Perm ℕ) ℕ := supportIntersection_perm

-- The structural conditions hold for finite components too.
example : Oligomorphic (nestedEqStructure Bool (Fin 3)) := oligomorphic_nestedEqStructure _ _

example : AdmitsWQO (nestedEqStructure Bool (Fin 3)) := admitsWQO_nestedEqStructure _ _

-- WQO in action: any sequence of `Bool`-labeled finite substructures has an embedded pair.
example (seq : ℕ → LabeledSubstructure (ℕ × ℕ) Bool) :
    ∃ i j, i < j ∧ Embeds (G := RelAut (nestedEqStructure ℕ ℕ)) (seq i) (seq j) :=
  admitsWQO_nestedEqStructure ℕ ℕ Bool seq

/-! ### Wreath automorphisms and homogeneity -/

-- Swapping the `=₁`-classes `0` and `1` while swapping second coordinates `3` and `4` in class `0`.
example : RelAut.ofWreath (Equiv.swap 0 1)
    (fun a => if a = 0 then Equiv.swap 3 4 else 1) • ((0 : ℕ), (3 : ℕ)) = (1, 4) := by
  simp [Equiv.swap_apply_left]

-- The wreath decomposition recovers the components of a wreath automorphism.
example (σ : Equiv.Perm ℕ) (τ : ℕ → Equiv.Perm ℕ) :
    RelAut.fstPerm (RelAut.ofWreath σ τ) = σ ∧ RelAut.sndPerm (RelAut.ofWreath σ τ) = τ :=
  ⟨RelAut.fstPerm_ofWreath σ τ, RelAut.sndPerm_ofWreath σ τ⟩

example (π : RelAut (nestedEqStructure ℕ ℕ)) (a b : ℕ) :
    π • (a, b) = (RelAut.fstPerm π a, RelAut.sndPerm π a b) :=
  RelAut.smul_eq_fstPerm_sndPerm π a b

-- Tuples with the same `=`-type and `=₁`-type are related by an automorphism.
example : ∃ π : RelAut (nestedEqStructure ℕ ℕ),
    π • ((0 : ℕ), (0 : ℕ)) = (5, 7) ∧ π • ((0 : ℕ), (1 : ℕ)) = (5, 8) ∧
      π • ((1 : ℕ), (0 : ℕ)) = (6, 7) := by
  obtain ⟨π, hπ⟩ := exists_relAut_smul_eq_of_eq_iff ![((0 : ℕ), (0 : ℕ)), (0, 1), (1, 0)]
    ![((5 : ℕ), (7 : ℕ)), (5, 8), (6, 7)] (by decide) (by decide)
  exact ⟨π, congrFun hπ 0, congrFun hπ 1, congrFun hπ 2⟩

-- No automorphism separates two `=₁`-related pairs into different classes.
example : ¬∃ π : RelAut (nestedEqStructure ℕ ℕ),
    π • ((0 : ℕ), (0 : ℕ)) = (0, 0) ∧ π • ((0 : ℕ), (1 : ℕ)) = (1, 0) := by
  rintro ⟨π, h₀, h₁⟩
  have h := (RelAut.fst_smul_eq_iff π ((0 : ℕ), (0 : ℕ)) ((0 : ℕ), (1 : ℕ))).mpr rfl
  rw [h₀, h₁] at h
  exact absurd h (by decide)

-- The quantifier-free type of `((0, 0), (0, 1))` with input `(1, 0)` holds of
-- `((5, 7), (5, 8))` with input `(6, 7)`, but not with input `(5, 9)`.
example : QFFormula.evalTotal (nestedEqStructure ℕ ℕ) ![((5 : ℕ), (7 : ℕ)), (5, 8)] (6, 7)
    (nestedTypeFormula ![((0 : ℕ), (0 : ℕ)), (0, 1)] (1, 0)) := by
  rw [evalTotal_nestedTypeFormula]
  decide

example : ¬QFFormula.evalTotal (nestedEqStructure ℕ ℕ) ![((5 : ℕ), (7 : ℕ)), (5, 8)] (5, 9)
    (nestedTypeFormula ![((0 : ℕ), (0 : ℕ)), (0, 1)] (1, 0)) := by
  rw [evalTotal_nestedTypeFormula]
  decide

/-! ### Supports of an `=₁`-class -/

-- The class `{p | p.1 = 0}` is supported by `{(0, 1), (2, 3)}`; a subsupport of it has at most
-- as many elements as the support `{(0, 0)}`.
example : ∃ S' ⊆ ({(0, 1), (2, 3)} : Finset (ℕ × ℕ)), S'.card ≤ 1 ∧
    MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ)) (S' : Set (ℕ × ℕ))
      {q : ℕ × ℕ | q.1 = 0} := by
  have hU : MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
      (({(0, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) {q : ℕ × ℕ | q.1 = 0} := fun π hπ =>
    smul_fstClass_of_smul_eq π (0, 0) (hπ (by simp))
  have hS : MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
      (({(0, 1), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) {q : ℕ × ℕ | q.1 = 0} := fun π hπ =>
    smul_fstClass_of_smul_eq π (0, 1) (hπ (by simp))
  exact exists_subsupport_nestedEqStructure _ _ _ hU hS

/-! ### A deterministic register automaton for "the two letters share a class" -/

/-- The data language of two-letter words whose letters lie in the same `=₁`-class. -/
def sameClassPair : Language (Unit × (ℕ × ℕ)) :=
  {w | ∃ x y : ℕ × ℕ, x.1 = y.1 ∧ w = [((), x), ((), y)]}

/-- The guard "the input lies in the `=₁`-class of register `0`". -/
def sameClassGuard : QFFormula NestedEqSig 1 := .rel .eqFst ![none, some 0]

/-- A one-register deterministic automaton over `(ℕ × ℕ, =₁, =)`: state `0` stores the first
letter, state `1` compares the second letter with it, accepting state `2` is left by any further
letter, and `3` is a rejecting sink. -/
def sameClassDRA : RegisterAutomaton (nestedEqStructure ℕ ℕ) Unit (Fin 4) 1 where
  init := {0}
  accept := {2}
  rules :=
    { ⟨0, (), .top, some 0, 1⟩,
      ⟨1, (), sameClassGuard, none, 2⟩,
      ⟨1, (), .neg sameClassGuard, none, 3⟩,
      ⟨2, (), .top, none, 3⟩,
      ⟨3, (), .top, none, 3⟩ }
  rules_finite := by
    refine (Set.finite_singleton _).union ((Set.finite_singleton _).union
      ((Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))))

theorem sameClassDRA_isDeterministic : sameClassDRA.IsDeterministic := by
  refine ⟨⟨0, rfl, fun _ h => h⟩, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hsrc _ hsat
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (cases hsrc; done)
    | (obtain ⟨reg, x, h⟩ := hsat; simp [QFFormula.evalTotal] at h)

private theorem step_zero {c' : Config (Fin 4) (ℕ × ℕ) 1} {p : Unit × (ℕ × ℕ)}
    (h : sameClassDRA.Step (Config.init 0) p c') : c' = ⟨1, fun _ => some p.2⟩ := by
  obtain ⟨t, ht, hsrc, -, hdst, -, hreg⟩ := h
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · refine Config.ext hdst.symm (hreg.trans (funext fun i => ?_))
    rw [Fin.eq_zero i]
    rfl
  all_goals simp [Config.init] at hsrc

private theorem step_one {x : ℕ × ℕ} {c' : Config (Fin 4) (ℕ × ℕ) 1} {p : Unit × (ℕ × ℕ)}
    (h : sameClassDRA.Step ⟨1, fun _ => some x⟩ p c') :
    c' = ⟨if p.2.1 = x.1 then 2 else 3, fun _ => some x⟩ := by
  obtain ⟨t, ht, hsrc, -, hdst, hg, hreg⟩ := h
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simp at hsrc
  · have hx : p.2.1 = x.1 := hg.2
    exact Config.ext (by simp only [hx, ↓reduceIte]; exact hdst.symm) hreg
  · have hx : ¬p.2.1 = x.1 := hg.2
    exact Config.ext (by simp only [hx, ↓reduceIte]; exact hdst.symm) hreg
  all_goals simp at hsrc

private theorem step_two_three {c c' : Config (Fin 4) (ℕ × ℕ) 1} {p : Unit × (ℕ × ℕ)}
    (h : sameClassDRA.Step c p c') (hc : c.state = 2 ∨ c.state = 3) : c'.state = 3 := by
  obtain ⟨t, ht, hsrc, -, hdst, -, -⟩ := h
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> rcases hc with hc | hc <;>
    first | exact hdst.symm | (have h := hsrc.trans hc; simp at h)

private theorem run_two_three {c c' : Config (Fin 4) (ℕ × ℕ) 1} {p : Unit × (ℕ × ℕ)}
    {w : List (Unit × (ℕ × ℕ))} (h : sameClassDRA.Run c (p :: w) c')
    (hc : c.state = 2 ∨ c.state = 3) : c'.state = 3 := by
  induction w generalizing c p with
  | nil =>
    cases h with
    | cons hs hr =>
      cases hr
      exact step_two_three hs hc
  | cons q w ih =>
    cases h with
    | cons hs hr => exact ih hr (Or.inr (step_two_three hs hc))

/-- The automaton recognizes `sameClassPair`. -/
theorem sameClassDRA_language : sameClassDRA.language = sameClassPair := by
  ext w
  constructor
  · rintro ⟨c, ⟨q₀, hq₀, hrun⟩, hacc⟩
    have hq : q₀ = 0 := hq₀
    subst hq
    have hacc' : c.state = 2 := hacc
    cases w with
    | nil =>
      cases hrun
      simp [Config.init] at hacc'
    | cons p w =>
      cases hrun with
      | cons hs₁ hr₁ =>
        obtain rfl := step_zero hs₁
        cases w with
        | nil =>
          cases hr₁
          simp at hacc'
        | cons q w =>
          cases hr₁ with
          | cons hs₂ hr₂ =>
            obtain rfl := step_one hs₂
            cases w with
            | nil =>
              cases hr₂
              by_cases hpq : q.2.1 = p.2.1
              · exact ⟨p.2, q.2, hpq.symm, rfl⟩
              · simp [hpq] at hacc'
            | cons r w =>
              have h3 := run_two_three hr₂ (by by_cases hpq : q.2.1 = p.2.1 <;> simp [hpq])
              rw [hacc'] at h3
              exact absurd h3 (by decide)
  · rintro ⟨x, y, hxy, rfl⟩
    let c₁ : Config (Fin 4) (ℕ × ℕ) 1 := ⟨1, fun _ => some x⟩
    let c₂ : Config (Fin 4) (ℕ × ℕ) 1 := ⟨2, fun _ => some x⟩
    have h₁ : sameClassDRA.Step (Config.init 0) ((), x) c₁ :=
      ⟨⟨0, (), .top, some 0, 1⟩, Or.inl rfl, rfl, rfl, rfl,
        ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩,
        funext fun i => by rw [Fin.eq_zero i]; rfl⟩
    have h₂ : sameClassDRA.Step c₁ ((), y) c₂ :=
      ⟨⟨1, (), sameClassGuard, none, 2⟩, Or.inr (Or.inl rfl), rfl, rfl, rfl,
        ⟨fun i _ => by rw [Fin.eq_zero i]; rfl, hxy.symm⟩, rfl⟩
    exact ⟨c₂, ⟨0, rfl, .cons h₁ (.cons h₂ (.nil c₂))⟩, rfl⟩

/-- `sameClassPair` is recognized by a deterministic register automaton. -/
theorem isDRARecognizable_sameClassPair :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) sameClassPair :=
  sameClassDRA_language ▸ isDRARecognizable_of_finite Nat.zero_lt_one _ sameClassDRA_isDeterministic

theorem sameClassPair_equivariant :
    IsEquivariantLang (RelAut (nestedEqStructure ℕ ℕ)) sameClassPair :=
  sameClassDRA_language ▸ sameClassDRA.language_equivariant

-- Theorem 3, forward direction: the Myhill–Nerode quotient of `sameClassPair` is orbit-finite.
example : ∃ hL : IsEquivariantLang (RelAut (nestedEqStructure ℕ ℕ)) sameClassPair,
    OrbitFinite (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ)
      (Set.univ : Set (DataNerodeClass sameClassPair hL)) :=
  orbitFinite_nerodeClass_of_dra_nestedEq isDRARecognizable_sameClassPair

/-! ### A Nerode class without a least support -/

/-- The Nerode class, with respect to `sameClassPair`, of the one-letter word `[((), p)]`. -/
def sameClassNerode (p : ℕ × ℕ) : DataNerodeClass sameClassPair sameClassPair_equivariant :=
  DataNerodeClass.mkClass [((), p)]

private theorem mem_sameClassPair_cons (p : ℕ × ℕ) (w : List (Unit × (ℕ × ℕ))) :
    ((), p) :: w ∈ sameClassPair ↔ ∃ y : ℕ × ℕ, p.1 = y.1 ∧ w = [((), y)] := by
  constructor
  · rintro ⟨x, y, hxy, h⟩
    simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨y, hxy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨p, y, hy, rfl⟩

private theorem sameClassNerode_eq_iff (p p' : ℕ × ℕ) :
    sameClassNerode p = sameClassNerode p' ↔ p.1 = p'.1 := by
  rw [sameClassNerode, sameClassNerode, DataNerodeClass.mkClass_eq_iff]
  constructor
  · intro h
    have hw := congrArg (fun L => [((), p)] ∈ L) h
    simp only [Language.mem_leftQuotient, List.singleton_append,
      mem_sameClassPair_cons] at hw
    obtain ⟨y, hy, hy'⟩ := hw.mp ⟨p, rfl, rfl⟩
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hy'
    rw [hy']
    exact hy.symm
  · intro h
    change sameClassPair.leftQuotient _ = sameClassPair.leftQuotient _
    ext w
    simp only [Language.mem_leftQuotient, List.singleton_append, mem_sameClassPair_cons, h]

-- The Nerode classes of `[(0, 0)]` and `[(0, 1)]` coincide.
example : sameClassNerode (0, 0) = sameClassNerode (0, 1) :=
  (sameClassNerode_eq_iff _ _).mpr rfl

private theorem sameClassNerode_supports (p : ℕ × ℕ) :
    MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
      (({p} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (sameClassNerode p) := by
  have h := DataNerodeClass.supports_wordAtoms (hL := sameClassPair_equivariant) [((), p)]
  have hw : wordAtoms [((), p)] = {p} := rfl
  rwa [hw] at h

-- The Nerode class of `[(0, 0)]` has no least support, although `sameClassPair` is
-- DRA-recognizable: it is supported by `{(0, 0)}` and by `{(0, 1)}` but not by `∅`.
example : ¬∃ T : Finset (ℕ × ℕ),
    MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ)) (T : Set (ℕ × ℕ)) (sameClassNerode (0, 0)) ∧
      ∀ T' : Finset (ℕ × ℕ), MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
        (T' : Set (ℕ × ℕ)) (sameClassNerode (0, 0)) → T ⊆ T' := by
  rintro ⟨T, hT, hleast⟩
  have h₀ := hleast _ (sameClassNerode_supports (0, 0))
  have h₁ := hleast _ (((sameClassNerode_eq_iff (0, 0) (0, 1)).mpr rfl) ▸
    sameClassNerode_supports (0, 1))
  have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
    have e₀ := Finset.mem_singleton.mp (h₀ ha)
    have e₁ := Finset.mem_singleton.mp (h₁ ha)
    rw [e₀] at e₁
    exact absurd e₁ (by decide)
  subst hT0
  let π : RelAut (nestedEqStructure ℕ ℕ) := RelAut.ofWreath (Equiv.swap 0 1) fun _ => 1
  have hfix : π • sameClassNerode (0, 0) = sameClassNerode (0, 0) :=
    hT π fun a ha => absurd ha (by simp)
  have hmove : π • sameClassNerode (0, 0) = sameClassNerode (1, 0) := by
    change DataNerodeClass.mkClass (actWord π [((), ((0 : ℕ), (0 : ℕ)))]) = _
    simp [π, actWord, actLetter, sameClassNerode]
  rw [hmove, sameClassNerode_eq_iff] at hfix
  exact absurd hfix (by decide)

-- Nevertheless, every support contains a support no larger than `{(0, 0)}`.
example : ∃ S' ⊆ ({(0, 1)} : Finset (ℕ × ℕ)), S'.card ≤ 1 ∧
    MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ)) (S' : Set (ℕ × ℕ))
      (sameClassNerode (0, 0)) :=
  exists_subsupport_nestedEqStructure _ {(0, 0)} {(0, 1)} (sameClassNerode_supports (0, 0))
    (((sameClassNerode_eq_iff (0, 0) (0, 1)).mpr rfl) ▸ sameClassNerode_supports (0, 1))

-- The quotient is nonetheless orbit-finite and the language DRA-recognizable: least supports are
-- not needed for deterministic recognizability.
example : IsDRARecognizable (nestedEqStructure ℕ ℕ) sameClassPair :=
  isDRARecognizable_sameClassPair

end Cslib.Automata.Register.NestedEqualityAtomsTests

end
