/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Arithmetic
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-! # Single-TC normal form for FO + TC via Immerman-Szelepcsenyi inductive counting -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Standard endpoint tuples (`0̄` and `max̄`) and standard single-TC reachability.

def minTuple (n a : ℕ) (hn : 0 < n) : Fin a → Fin n :=
  fun _ => ⟨0, hn⟩

def maxTuple (n a : ℕ) (hn : 0 < n) : Fin a → Fin n :=
  fun _ => ⟨n - 1, by omega⟩

theorem minTuple_ne_maxTuple {n a : ℕ} (h2 : 2 ≤ n) (ha : 0 < a) :
    minTuple n a (by omega) ≠ maxTuple n a (by omega) := by
  intro h
  have := congrArg (fun f : Fin a → Fin n => (f ⟨0, ha⟩).val) h
  simp only [minTuple, maxTuple] at this
  omega

def StdReach (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1) (a : ℕ) (ψ : TCFO) : Prop :=
  Relation.ReflTransGen
    (fun s t : Fin a → Fin G.1 => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
    (minTuple G.1 a (by omega))
    (maxTuple G.1 a (by omega))

def HasSingleTC (φ : TCFO) : Prop :=
  ∃ (a : ℕ) (ψ : TCFO), 0 < a ∧ IsFO ψ ∧
    ∀ (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1),
      tcEval G ρ (tcBase G) φ ↔ StdReach G h2 ρ a ψ

-- Positive `TC` fragment (negation only inside pure first-order subformulas).

inductive PosTC : TCFO → Prop where
  | fo {φ : TCFO} : IsFO φ → PosTC φ
  | and {φ ψ : TCFO} : PosTC φ → PosTC ψ → PosTC (.and φ ψ)
  | or {φ ψ : TCFO} : PosTC φ → PosTC ψ → PosTC (.or φ ψ)
  | exists {φ : TCFO} : PosTC φ → PosTC (.exists φ)
  | tc {φ : TCFO} {xs ys : List ℕ} : PosTC φ → PosTC (.tc φ xs ys)

theorem posTC_rename {f : ℕ → ℕ} {φ : TCFO} (h : PosTC φ) : PosTC (rename f φ) := by
  induction h generalizing f with
  | fo hfo => exact .fo (isFO_rename hfo)
  | and _ _ ih1 ih2 => exact .and (ih1 (f := f)) (ih2 (f := f))
  | or _ _ ih1 ih2 => exact .or (ih1 (f := f)) (ih2 (f := f))
  | «exists» _ ih => exact .exists (ih (f := liftVar 1 f))
  | tc _ ih => exact .tc (ih (f := liftVar _ f))

theorem posTC_existsN {k : ℕ} {φ : TCFO} (h : PosTC φ) : PosTC (existsN k φ) := by
  induction k with
  | zero => exact h
  | succ k ih => exact .exists ih

theorem posTC_tcTuples {a : ℕ} {φ : TCFO} {xs ys : Fin a → ℕ} (h : PosTC φ) :
    PosTC (tcTuples φ xs ys) :=
  .tc h

-- Closure of `HasSingleTC` under pure FO, conjunction, disjunction, existential, and positive `TC`.

private theorem fin_add_one_eq_iff {n : ℕ} (hn : 0 < n) (x : Fin n) :
    x.val + 1 = n ↔ x.val = n - 1 := by omega

theorem hasSingleTC_fo {φ : TCFO} (hfo : IsFO φ) : HasSingleTC φ := by
  let ψ : TCFO := .and (isMinF 0) (.and (isMaxF 1) (shift 2 φ))
  refine ⟨1, ψ, by omega, ⟨isFO_isMinF 0, isFO_isMaxF 1, isFO_shift hfo⟩, fun G h2 ρ => ?_⟩
  have hstep : ∀ s t : Fin 1 → Fin G.1,
      tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ ↔
        s = minTuple G.1 1 (by omega) ∧ t = maxTuple G.1 1 (by omega) ∧
        tcEval G ρ (tcBase G) φ := by
    intro s t
    have hsh : tcEval G (tcBodyEnv s t ρ) (tcBase G) (shift 2 φ) ↔ tcEval G ρ (tcBase G) φ := by
      rw [tcEval_shift]
      have hcomp : (fun j => tcBodyEnv s t ρ (j + 2)) = ρ := funext fun j => by
        rw [Nat.add_comm]; exact tcBodyEnv_outer s t ρ j
      rw [hcomp]
    simp only [ψ, tcEval_and, tcEval_isMinF, tcEval_isMaxF, fin_add_one_eq_iff (by omega : 0 < G.1),
      hsh]
    have h0 : tcBodyEnv s t ρ 0 = s 0 := tcBodyEnv_left s t ρ 0
    have h1 : tcBodyEnv s t ρ 1 = t 0 := tcBodyEnv_right s t ρ 0
    rw [h0, h1]
    constructor
    · rintro ⟨hs, ht, hφ⟩
      exact ⟨funext fun i => Fin.ext (by rw [Fin.eq_zero i]; exact hs),
        funext fun i => Fin.ext (by rw [Fin.eq_zero i]; exact ht), hφ⟩
    · rintro ⟨rfl, rfl, hφ⟩
      exact ⟨rfl, rfl, hφ⟩
  constructor
  · intro hφ
    exact Relation.ReflTransGen.single ((hstep _ _).mpr ⟨rfl, rfl, hφ⟩)
  · intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨u, hst, _⟩
    · exact absurd heq (minTuple_ne_maxTuple h2 (by omega : 0 < 1))
    · exact ((hstep _ _).mp hst).2.2

-- Helper to characterize `minTuple` / `maxTuple` coordinatewise.
private theorem eq_minTuple_iff {n a : ℕ} (hn : 0 < n) (v : Fin a → Fin n) :
    v = minTuple n a hn ↔ ∀ i : Fin a, (v i).val = 0 :=
  ⟨fun h i => by rw [h]; rfl, fun h => funext fun i => Fin.ext (h i)⟩

private theorem tupleVal_maxTuple {n a : ℕ} (hn : 0 < n) :
    tupleVal (maxTuple n a hn) + 1 = n ^ a := by
  induction a with
  | zero => simp [tupleVal]
  | succ a ih =>
    have hstep : tupleVal (maxTuple n (a + 1) hn) = (n - 1) * n ^ a + tupleVal (maxTuple n a hn) :=
      rfl
    rw [hstep, Nat.pow_succ']
    have hsub : (n - 1) * n ^ a + n ^ a = n * n ^ a := by
      have : (n - 1) + 1 = n := by omega
      calc (n - 1) * n ^ a + n ^ a = ((n - 1) + 1) * n ^ a := by rw [Nat.add_one_mul]
        _ = n * n ^ a := by rw [this]
    omega

private theorem tcEval_tupleMaxF_eq_maxTuple {a : ℕ} (G : TCOrderedGraph) (hn : 0 < G.1)
    (ρ : ℕ → Fin G.1) (xs : Fin a → ℕ) :
    tcEval G ρ (tcBase G) (tupleMaxF xs) ↔ ρ ∘ xs = maxTuple G.1 a hn := by
  rw [tcEval_tupleMaxF, ← tupleVal_maxTuple (a := a) hn]
  constructor
  · intro h; exact tupleVal_injective (by omega)
  · intro h; rw [h]

private theorem tcEval_tupleMinF_eq_minTuple {a : ℕ} (G : TCOrderedGraph) (hn : 0 < G.1)
    (ρ : ℕ → Fin G.1) (xs : Fin a → ℕ) :
    tcEval G ρ (tcBase G) (tupleMinF xs) ↔ ρ ∘ xs = minTuple G.1 a hn := by
  rw [tcEval_tupleMinF, tupleVal_eq_zero_iff, eq_minTuple_iff hn]

-- Conjunction collapse: sequential two-phase composition on `1 + a₁ + a₂` variables.
theorem hasSingleTC_and {φ₁ φ₂ : TCFO} (h1 : HasSingleTC φ₁) (h2 : HasSingleTC φ₂) :
    HasSingleTC (.and φ₁ φ₂) := by
  obtain ⟨a₁, ψ₁, ha₁, hfo₁, hev₁⟩ := h1
  obtain ⟨a₂, ψ₂, ha₂, hfo₂, hev₂⟩ := h2
  let A := 1 + a₁ + a₂
  let ren₁ : ℕ → ℕ := fun x =>
    if x < a₁ then 1 + x
    else if x < 2 * a₁ then A + 1 + (x - a₁)
    else 2 * A + (x - 2 * a₁)
  let ren₂ : ℕ → ℕ := fun x =>
    if x < a₂ then 1 + a₁ + x
    else if x < 2 * a₂ then A + 1 + a₁ + (x - a₂)
    else 2 * A + (x - 2 * a₂)
  let step₁ : TCFO :=
    .and (isMinF 0) (.and (isMinF A)
      (.and (tupleMinF (fun i : Fin a₂ => 1 + a₁ + i.val))
      (.and (tupleMinF (fun i : Fin a₂ => A + 1 + a₁ + i.val))
        (rename ren₁ ψ₁))))
  let switch : TCFO :=
    .and (isMinF 0) (.and (isMaxF A)
      (.and (tupleMaxF (fun i : Fin a₁ => 1 + i.val))
      (.and (tupleMaxF (fun i : Fin a₁ => A + 1 + i.val))
      (.and (tupleMinF (fun i : Fin a₂ => 1 + a₁ + i.val))
        (tupleMinF (fun i : Fin a₂ => A + 1 + a₁ + i.val))))))
  let step₂ : TCFO :=
    .and (isMaxF 0) (.and (isMaxF A)
      (.and (tupleMaxF (fun i : Fin a₁ => 1 + i.val))
      (.and (tupleMaxF (fun i : Fin a₁ => A + 1 + i.val))
        (rename ren₂ ψ₂))))
  let ψ : TCFO := .or step₁ (.or switch step₂)
  have hfo : IsFO ψ :=
    ⟨⟨isFO_isMinF _, isFO_isMinF _, isFO_tupleMinF _, isFO_tupleMinF _, isFO_rename hfo₁⟩,
     ⟨isFO_isMinF _, isFO_isMaxF _, isFO_tupleMaxF _, isFO_tupleMaxF _, isFO_tupleMinF _,
       isFO_tupleMinF _⟩,
     ⟨isFO_isMaxF _, isFO_isMaxF _, isFO_tupleMaxF _, isFO_tupleMaxF _, isFO_rename hfo₂⟩⟩
  refine ⟨A, ψ, by omega, hfo, fun G h2G ρ => ?_⟩
  rw [tcEval_and, hev₁ G h2G ρ, hev₂ G h2G ρ]
  let p₁ : (Fin A → Fin G.1) → Fin a₁ → Fin G.1 := fun v i => v ⟨1 + i.val, by omega⟩
  let p₂ : (Fin A → Fin G.1) → Fin a₂ → Fin G.1 := fun v i => v ⟨1 + a₁ + i.val, by omega⟩
  let mk : Fin G.1 → (Fin a₁ → Fin G.1) → (Fin a₂ → Fin G.1) → Fin A → Fin G.1 :=
    fun tag u₁ u₂ i =>
      if h0 : i.val = 0 then tag
      else if h1' : i.val < 1 + a₁ then u₁ ⟨i.val - 1, by omega⟩
      else u₂ ⟨i.val - (1 + a₁), by omega⟩
  have hmk0 : ∀ tag u₁ u₂, mk tag u₁ u₂ ⟨0, by omega⟩ = tag := fun _ _ _ => by simp [mk]
  have hmk1 : ∀ tag u₁ u₂, p₁ (mk tag u₁ u₂) = u₁ := fun tag u₁ u₂ => funext fun i => by
    simp only [p₁, mk, show ¬ (1 + i.val = 0) by omega, ↓reduceDIte,
      show 1 + i.val < 1 + a₁ by omega, Nat.add_sub_cancel_left]
  have hmk2 : ∀ tag u₁ u₂, p₂ (mk tag u₁ u₂) = u₂ := fun tag u₁ u₂ => funext fun i => by
    simp only [p₂, mk, show ¬ (1 + a₁ + i.val = 0) by omega, ↓reduceDIte,
      show ¬ (1 + a₁ + i.val < 1 + a₁) by omega, Nat.add_sub_cancel_left]
  have hstep : ∀ s t : Fin A → Fin G.1,
      tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ ↔
        ((s ⟨0, by omega⟩).val = 0 ∧ (t ⟨0, by omega⟩).val = 0 ∧
          p₂ s = minTuple G.1 a₂ (by omega) ∧ p₂ t = minTuple G.1 a₂ (by omega) ∧
          tcEval G (tcBodyEnv (p₁ s) (p₁ t) ρ) (tcBase G) ψ₁) ∨
        ((s ⟨0, by omega⟩).val = 0 ∧ (t ⟨0, by omega⟩).val = G.1 - 1 ∧
          p₁ s = maxTuple G.1 a₁ (by omega) ∧ p₁ t = maxTuple G.1 a₁ (by omega) ∧
          p₂ s = minTuple G.1 a₂ (by omega) ∧ p₂ t = minTuple G.1 a₂ (by omega)) ∨
        ((s ⟨0, by omega⟩).val = G.1 - 1 ∧ (t ⟨0, by omega⟩).val = G.1 - 1 ∧
          p₁ s = maxTuple G.1 a₁ (by omega) ∧ p₁ t = maxTuple G.1 a₁ (by omega) ∧
          tcEval G (tcBodyEnv (p₂ s) (p₂ t) ρ) (tcBase G) ψ₂) := by
    intro s t
    have hren1 : tcBodyEnv s t ρ ∘ ren₁ = tcBodyEnv (p₁ s) (p₁ t) ρ := funext fun x => by
      simp only [Function.comp_apply, ren₁]
      by_cases hx1 : x < a₁
      · rw [ite_eq_left hx1]
        have := tcBodyEnv_left s t ρ ⟨1 + x, by omega⟩
        have h' := tcBodyEnv_left (p₁ s) (p₁ t) ρ ⟨x, hx1⟩
        exact this.trans h'.symm
      · rw [ite_eq_right hx1]
        by_cases hx2 : x < 2 * a₁
        · rw [ite_eq_left hx2]
          have h1' : tcBodyEnv s t ρ (A + (1 + (x - a₁))) = t ⟨1 + (x - a₁), by omega⟩ :=
            tcBodyEnv_right s t ρ ⟨1 + (x - a₁), by omega⟩
          have h2' : tcBodyEnv (p₁ s) (p₁ t) ρ (a₁ + (x - a₁)) = p₁ t ⟨x - a₁, by omega⟩ :=
            tcBodyEnv_right (p₁ s) (p₁ t) ρ ⟨x - a₁, by omega⟩
          rw [show a₁ + (x - a₁) = x by omega] at h2'
          rw [show A + 1 + (x - a₁) = A + (1 + (x - a₁)) by omega, h1', h2']
        · rw [ite_eq_right hx2]
          have h2' := tcBodyEnv_outer (p₁ s) (p₁ t) ρ (x - 2 * a₁)
          rw [show 2 * a₁ + (x - 2 * a₁) = x by omega] at h2'
          rw [tcBodyEnv_outer, h2']
    have hren2 : tcBodyEnv s t ρ ∘ ren₂ = tcBodyEnv (p₂ s) (p₂ t) ρ := funext fun x => by
      simp only [Function.comp_apply, ren₂]
      by_cases hx1 : x < a₂
      · rw [ite_eq_left hx1]
        have := tcBodyEnv_left s t ρ ⟨1 + a₁ + x, by omega⟩
        have h' := tcBodyEnv_left (p₂ s) (p₂ t) ρ ⟨x, hx1⟩
        exact this.trans h'.symm
      · rw [ite_eq_right hx1]
        by_cases hx2 : x < 2 * a₂
        · rw [ite_eq_left hx2]
          have h1' : tcBodyEnv s t ρ (A + (1 + a₁ + (x - a₂))) =
              t ⟨1 + a₁ + (x - a₂), by omega⟩ :=
            tcBodyEnv_right s t ρ ⟨1 + a₁ + (x - a₂), by omega⟩
          have h2' : tcBodyEnv (p₂ s) (p₂ t) ρ (a₂ + (x - a₂)) = p₂ t ⟨x - a₂, by omega⟩ :=
            tcBodyEnv_right (p₂ s) (p₂ t) ρ ⟨x - a₂, by omega⟩
          rw [show a₂ + (x - a₂) = x by omega] at h2'
          rw [show A + 1 + a₁ + (x - a₂) = A + (1 + a₁ + (x - a₂)) by omega, h1', h2']
        · rw [ite_eq_right hx2]
          have h2' := tcBodyEnv_outer (p₂ s) (p₂ t) ρ (x - 2 * a₂)
          rw [show 2 * a₂ + (x - 2 * a₂) = x by omega] at h2'
          rw [tcBodyEnv_outer, h2']
    have hs0 : tcBodyEnv s t ρ 0 = s ⟨0, by omega⟩ := tcBodyEnv_left s t ρ ⟨0, by omega⟩
    have ht0 : tcBodyEnv s t ρ A = t ⟨0, by omega⟩ := by
      simpa using tcBodyEnv_right s t ρ ⟨0, by omega⟩
    have hp1s : (tcBodyEnv s t ρ ∘ fun i : Fin a₁ => 1 + i.val) = p₁ s :=
      funext fun i => tcBodyEnv_left s t ρ ⟨1 + i.val, by omega⟩
    have hp1t : (tcBodyEnv s t ρ ∘ fun i : Fin a₁ => A + 1 + i.val) = p₁ t :=
      funext fun i => by
        simp only [Function.comp_apply, show A + 1 + i.val = A + (1 + i.val) by omega]
        exact tcBodyEnv_right s t ρ ⟨1 + i.val, by omega⟩
    have hp2s : (tcBodyEnv s t ρ ∘ fun i : Fin a₂ => 1 + a₁ + i.val) = p₂ s :=
      funext fun i => tcBodyEnv_left s t ρ ⟨1 + a₁ + i.val, by omega⟩
    have hp2t : (tcBodyEnv s t ρ ∘ fun i : Fin a₂ => A + 1 + a₁ + i.val) = p₂ t :=
      funext fun i => by
        simp only [Function.comp_apply, show A + 1 + a₁ + i.val = A + (1 + a₁ + i.val) by omega]
        exact tcBodyEnv_right s t ρ ⟨1 + a₁ + i.val, by omega⟩
    simp only [ψ, step₁, switch, step₂, tcEval_or, tcEval_and, tcEval_isMinF, tcEval_isMaxF,
      fin_add_one_eq_iff (by omega : 0 < G.1), tcEval_tupleMinF_eq_minTuple G (by omega),
      tcEval_tupleMaxF_eq_maxTuple G (by omega), tcEval_rename, hren1, hren2,
      hs0, ht0, hp1s, hp1t, hp2s, hp2t]
  constructor
  · rintro ⟨hr1, hr2⟩
    have hphase1 : ∀ u : Fin a₁ → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₁)
          (minTuple G.1 a₁ (by omega)) u →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
          (minTuple G.1 A (by omega))
          (mk ⟨0, by omega⟩ u (minTuple G.1 a₂ (by omega))) := by
      intro u hr
      induction hr with
      | refl =>
        have : minTuple G.1 A (by omega) =
            mk ⟨0, by omega⟩ (minTuple G.1 a₁ (by omega)) (minTuple G.1 a₂ (by omega)) := by
          funext i; simp only [minTuple, mk]; split_ifs <;> rfl
        rw [this]
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ((hstep _ _).mpr (Or.inl ?_))
        exact ⟨by simp [mk], by simp [mk], hmk2 _ _ _, hmk2 _ _ _, by rwa [hmk1, hmk1]⟩
    have hsw : tcEval G (tcBodyEnv
        (mk ⟨0, by omega⟩ (maxTuple G.1 a₁ (by omega)) (minTuple G.1 a₂ (by omega)))
        (mk ⟨G.1 - 1, by omega⟩ (maxTuple G.1 a₁ (by omega)) (minTuple G.1 a₂ (by omega))) ρ)
        (tcBase G) ψ := by
      rw [hstep]; right; left
      exact ⟨by simp [mk], by simp [mk], hmk1 _ _ _, hmk1 _ _ _, hmk2 _ _ _, hmk2 _ _ _⟩
    have hphase2 : ∀ u : Fin a₂ → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₂)
          (minTuple G.1 a₂ (by omega)) u →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
          (mk ⟨G.1 - 1, by omega⟩ (maxTuple G.1 a₁ (by omega)) (minTuple G.1 a₂ (by omega)))
          (mk ⟨G.1 - 1, by omega⟩ (maxTuple G.1 a₁ (by omega)) u) := by
      intro u hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ((hstep _ _).mpr (Or.inr (Or.inr ?_)))
        exact ⟨by simp [mk], by simp [mk], hmk1 _ _ _, hmk1 _ _ _, by rwa [hmk2, hmk2]⟩
    have hend : mk ⟨G.1 - 1, by omega⟩ (maxTuple G.1 a₁ (by omega)) (maxTuple G.1 a₂ (by omega)) =
        maxTuple G.1 A (by omega) := by
      funext i; simp only [maxTuple, mk]; split_ifs <;> rfl
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.tail (hphase1 _ hr1) hsw)
      (hend ▸ hphase2 _ hr2)
  · intro hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
          (minTuple G.1 A (by omega)) v →
        ((v ⟨0, by omega⟩).val = 0 ∧
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₁)
            (minTuple G.1 a₁ (by omega)) (p₁ v)) ∨
        ((v ⟨0, by omega⟩).val = G.1 - 1 ∧
          StdReach G h2G ρ a₁ ψ₁ ∧
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₂)
            (minTuple G.1 a₂ (by omega)) (p₂ v)) := by
      intro v hr
      induction hr with
      | refl =>
        left
        exact ⟨rfl, by
          have : p₁ (minTuple G.1 A (by omega)) = minTuple G.1 a₁ (by omega) := rfl
          rw [this]⟩
      | tail _ hst ih =>
        rcases (hstep _ _).mp hst with
          ⟨hs0, ht0, _, _, h1'⟩ | ⟨hs0, ht0, hs1, _, _, ht2⟩ | ⟨hs0, ht0, _, _, h2'⟩
        · rcases ih with ⟨_, hr1⟩ | ⟨hbad, _, _⟩
          · exact Or.inl ⟨ht0, Relation.ReflTransGen.tail hr1 h1'⟩
          · omega
        · rcases ih with ⟨_, hr1⟩ | ⟨hbad, _, _⟩
          · refine Or.inr ⟨ht0, ?_, by rw [ht2]⟩
            unfold StdReach; rwa [← hs1]
          · omega
        · rcases ih with ⟨hbad, _⟩ | ⟨_, hr1, hr2⟩
          · omega
          · exact Or.inr ⟨ht0, hr1, Relation.ReflTransGen.tail hr2 h2'⟩
    rcases hinv _ hreach with ⟨hbad, _⟩ | ⟨_, hr1, hr2⟩
    · simp only [maxTuple] at hbad; omega
    · exact ⟨hr1, hr2⟩

-- Disjunction collapse: 2-bit tag branching on `2 + a₁ + a₂` variables.
theorem hasSingleTC_or {φ₁ φ₂ : TCFO} (h1 : HasSingleTC φ₁) (h2 : HasSingleTC φ₂) :
    HasSingleTC (.or φ₁ φ₂) := by
  obtain ⟨a₁, ψ₁, ha₁, hfo₁, hev₁⟩ := h1
  obtain ⟨a₂, ψ₂, ha₂, hfo₂, hev₂⟩ := h2
  let A := 2 + a₁ + a₂
  let ren₁ : ℕ → ℕ := fun x =>
    if x < a₁ then 2 + x
    else if x < 2 * a₁ then A + 2 + (x - a₁)
    else 2 * A + (x - 2 * a₁)
  let ren₂ : ℕ → ℕ := fun x =>
    if x < a₂ then 2 + a₁ + x
    else if x < 2 * a₂ then A + 2 + a₁ + (x - a₂)
    else 2 * A + (x - 2 * a₂)
  let enter₁ : TCFO :=
    .and (isMinF 0) (.and (isMinF 1)
      (.and (isMinF A) (.and (isMaxF (A + 1))
        (tupleMinF (fun i : Fin a₁ => A + 2 + i.val)))))
  let enter₂ : TCFO :=
    .and (isMinF 0) (.and (isMinF 1)
      (.and (isMaxF A) (.and (isMinF (A + 1))
        (tupleMinF (fun i : Fin a₂ => A + 2 + a₁ + i.val)))))
  let step₁ : TCFO :=
    .and (isMinF 0) (.and (isMaxF 1)
      (.and (isMinF A) (.and (isMaxF (A + 1)) (rename ren₁ ψ₁))))
  let step₂ : TCFO :=
    .and (isMaxF 0) (.and (isMinF 1)
      (.and (isMaxF A) (.and (isMinF (A + 1)) (rename ren₂ ψ₂))))
  let exit₁ : TCFO :=
    .and (isMinF 0) (.and (isMaxF 1)
      (.and (tupleMaxF (fun i : Fin a₁ => 2 + i.val))
        (tupleMaxF (fun i : Fin A => A + i.val))))
  let exit₂ : TCFO :=
    .and (isMaxF 0) (.and (isMinF 1)
      (.and (tupleMaxF (fun i : Fin a₂ => 2 + a₁ + i.val))
        (tupleMaxF (fun i : Fin A => A + i.val))))
  let ψ : TCFO :=
    .or enter₁ (.or enter₂ (.or step₁ (.or step₂ (.or exit₁ exit₂))))
  have hfo : IsFO ψ :=
    ⟨⟨isFO_isMinF _, isFO_isMinF _, isFO_isMinF _, isFO_isMaxF _, isFO_tupleMinF _⟩,
     ⟨isFO_isMinF _, isFO_isMinF _, isFO_isMaxF _, isFO_isMinF _, isFO_tupleMinF _⟩,
     ⟨isFO_isMinF _, isFO_isMaxF _, isFO_isMinF _, isFO_isMaxF _, isFO_rename hfo₁⟩,
     ⟨isFO_isMaxF _, isFO_isMinF _, isFO_isMaxF _, isFO_isMinF _, isFO_rename hfo₂⟩,
     ⟨isFO_isMinF _, isFO_isMaxF _, isFO_tupleMaxF _, isFO_tupleMaxF _⟩,
     ⟨isFO_isMaxF _, isFO_isMinF _, isFO_tupleMaxF _, isFO_tupleMaxF _⟩⟩
  refine ⟨A, ψ, by omega, hfo, fun G h2G ρ => ?_⟩
  rw [tcEval_or, hev₁ G h2G ρ, hev₂ G h2G ρ]
  let p₁ : (Fin A → Fin G.1) → Fin a₁ → Fin G.1 := fun v i => v ⟨2 + i.val, by omega⟩
  let p₂ : (Fin A → Fin G.1) → Fin a₂ → Fin G.1 := fun v i => v ⟨2 + a₁ + i.val, by omega⟩
  let mk : Fin G.1 → Fin G.1 → (Fin a₁ → Fin G.1) → (Fin a₂ → Fin G.1) → Fin A → Fin G.1 :=
    fun b0 b1 u₁ u₂ i =>
      if h0 : i.val = 0 then b0
      else if h1' : i.val = 1 then b1
      else if h2' : i.val < 2 + a₁ then u₁ ⟨i.val - 2, by omega⟩
      else u₂ ⟨i.val - (2 + a₁), by omega⟩
  have hmk0 : ∀ b0 b1 u₁ u₂, mk b0 b1 u₁ u₂ ⟨0, by omega⟩ = b0 := fun _ _ _ _ => by simp [mk]
  have hmk1 : ∀ b0 b1 u₁ u₂, mk b0 b1 u₁ u₂ ⟨1, by omega⟩ = b1 := fun _ _ _ _ => by simp [mk]
  have hmkp1 : ∀ b0 b1 u₁ u₂, p₁ (mk b0 b1 u₁ u₂) = u₁ := fun b0 b1 u₁ u₂ => funext fun i => by
    simp only [p₁, mk, show ¬ (2 + i.val = 0) by omega, show ¬ (2 + i.val = 1) by omega,
      ↓reduceDIte, show 2 + i.val < 2 + a₁ by omega, Nat.add_sub_cancel_left]
  have hmkp2 : ∀ b0 b1 u₁ u₂, p₂ (mk b0 b1 u₁ u₂) = u₂ := fun b0 b1 u₁ u₂ => funext fun i => by
    simp only [p₂, mk, show ¬ (2 + a₁ + i.val = 0) by omega, show ¬ (2 + a₁ + i.val = 1) by omega,
      ↓reduceDIte, show ¬ (2 + a₁ + i.val < 2 + a₁) by omega, Nat.add_sub_cancel_left]
  have hstep : ∀ s t : Fin A → Fin G.1,
      tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ ↔
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = 0 ∧
          (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
          p₁ t = minTuple G.1 a₁ (by omega)) ∨
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = 0 ∧
          (t ⟨0, by omega⟩).val = G.1 - 1 ∧ (t ⟨1, by omega⟩).val = 0 ∧
          p₂ t = minTuple G.1 a₂ (by omega)) ∨
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
          (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
          tcEval G (tcBodyEnv (p₁ s) (p₁ t) ρ) (tcBase G) ψ₁) ∨
        ((s ⟨0, by omega⟩).val = G.1 - 1 ∧ (s ⟨1, by omega⟩).val = 0 ∧
          (t ⟨0, by omega⟩).val = G.1 - 1 ∧ (t ⟨1, by omega⟩).val = 0 ∧
          tcEval G (tcBodyEnv (p₂ s) (p₂ t) ρ) (tcBase G) ψ₂) ∨
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
          p₁ s = maxTuple G.1 a₁ (by omega) ∧ t = maxTuple G.1 A (by omega)) ∨
        ((s ⟨0, by omega⟩).val = G.1 - 1 ∧ (s ⟨1, by omega⟩).val = 0 ∧
          p₂ s = maxTuple G.1 a₂ (by omega) ∧ t = maxTuple G.1 A (by omega)) := by
    intro s t
    have hren1 : tcBodyEnv s t ρ ∘ ren₁ = tcBodyEnv (p₁ s) (p₁ t) ρ := funext fun x => by
      simp only [Function.comp_apply, ren₁]
      by_cases hx1 : x < a₁
      · rw [ite_eq_left hx1]
        exact (tcBodyEnv_left s t ρ ⟨2 + x, by omega⟩).trans
          (tcBodyEnv_left (p₁ s) (p₁ t) ρ ⟨x, hx1⟩).symm
      · rw [ite_eq_right hx1]
        by_cases hx2 : x < 2 * a₁
        · rw [ite_eq_left hx2]
          have h1' : tcBodyEnv s t ρ (A + (2 + (x - a₁))) = t ⟨2 + (x - a₁), by omega⟩ :=
            tcBodyEnv_right s t ρ ⟨2 + (x - a₁), by omega⟩
          have h2' : tcBodyEnv (p₁ s) (p₁ t) ρ (a₁ + (x - a₁)) = p₁ t ⟨x - a₁, by omega⟩ :=
            tcBodyEnv_right (p₁ s) (p₁ t) ρ ⟨x - a₁, by omega⟩
          rw [show a₁ + (x - a₁) = x by omega] at h2'
          rw [show A + 2 + (x - a₁) = A + (2 + (x - a₁)) by omega, h1', h2']
        · rw [ite_eq_right hx2]
          have h2' := tcBodyEnv_outer (p₁ s) (p₁ t) ρ (x - 2 * a₁)
          rw [show 2 * a₁ + (x - 2 * a₁) = x by omega] at h2'
          rw [tcBodyEnv_outer, h2']
    have hren2 : tcBodyEnv s t ρ ∘ ren₂ = tcBodyEnv (p₂ s) (p₂ t) ρ := funext fun x => by
      simp only [Function.comp_apply, ren₂]
      by_cases hx1 : x < a₂
      · rw [ite_eq_left hx1]
        exact (tcBodyEnv_left s t ρ ⟨2 + a₁ + x, by omega⟩).trans
          (tcBodyEnv_left (p₂ s) (p₂ t) ρ ⟨x, hx1⟩).symm
      · rw [ite_eq_right hx1]
        by_cases hx2 : x < 2 * a₂
        · rw [ite_eq_left hx2]
          have h1' : tcBodyEnv s t ρ (A + (2 + a₁ + (x - a₂))) =
              t ⟨2 + a₁ + (x - a₂), by omega⟩ :=
            tcBodyEnv_right s t ρ ⟨2 + a₁ + (x - a₂), by omega⟩
          have h2' : tcBodyEnv (p₂ s) (p₂ t) ρ (a₂ + (x - a₂)) = p₂ t ⟨x - a₂, by omega⟩ :=
            tcBodyEnv_right (p₂ s) (p₂ t) ρ ⟨x - a₂, by omega⟩
          rw [show a₂ + (x - a₂) = x by omega] at h2'
          rw [show A + 2 + a₁ + (x - a₂) = A + (2 + a₁ + (x - a₂)) by omega, h1', h2']
        · rw [ite_eq_right hx2]
          have h2' := tcBodyEnv_outer (p₂ s) (p₂ t) ρ (x - 2 * a₂)
          rw [show 2 * a₂ + (x - 2 * a₂) = x by omega] at h2'
          rw [tcBodyEnv_outer, h2']
    have hs0 : tcBodyEnv s t ρ 0 = s ⟨0, by omega⟩ := tcBodyEnv_left s t ρ ⟨0, by omega⟩
    have hs1 : tcBodyEnv s t ρ 1 = s ⟨1, by omega⟩ := tcBodyEnv_left s t ρ ⟨1, by omega⟩
    have ht0 : tcBodyEnv s t ρ A = t ⟨0, by omega⟩ := by
      simpa using tcBodyEnv_right s t ρ ⟨0, by omega⟩
    have ht1 : tcBodyEnv s t ρ (A + 1) = t ⟨1, by omega⟩ := tcBodyEnv_right s t ρ ⟨1, by omega⟩
    have hp1s : (tcBodyEnv s t ρ ∘ fun i : Fin a₁ => 2 + i.val) = p₁ s :=
      funext fun i => tcBodyEnv_left s t ρ ⟨2 + i.val, by omega⟩
    have hp1t : (tcBodyEnv s t ρ ∘ fun i : Fin a₁ => A + 2 + i.val) = p₁ t :=
      funext fun i => by
        simp only [Function.comp_apply, show A + 2 + i.val = A + (2 + i.val) by omega]
        exact tcBodyEnv_right s t ρ ⟨2 + i.val, by omega⟩
    have hp2s : (tcBodyEnv s t ρ ∘ fun i : Fin a₂ => 2 + a₁ + i.val) = p₂ s :=
      funext fun i => tcBodyEnv_left s t ρ ⟨2 + a₁ + i.val, by omega⟩
    have hp2t : (tcBodyEnv s t ρ ∘ fun i : Fin a₂ => A + 2 + a₁ + i.val) = p₂ t :=
      funext fun i => by
        simp only [Function.comp_apply, show A + 2 + a₁ + i.val = A + (2 + a₁ + i.val) by omega]
        exact tcBodyEnv_right s t ρ ⟨2 + a₁ + i.val, by omega⟩
    have htAll : (tcBodyEnv s t ρ ∘ fun i : Fin A => A + i.val) = t :=
      funext fun i => tcBodyEnv_right s t ρ i
    simp only [ψ, enter₁, enter₂, step₁, step₂, exit₁, exit₂, tcEval_or, tcEval_and,
      tcEval_isMinF, tcEval_isMaxF, fin_add_one_eq_iff (by omega : 0 < G.1),
      tcEval_tupleMinF_eq_minTuple G (by omega), tcEval_tupleMaxF_eq_maxTuple G (by omega),
      tcEval_rename, hren1, hren2, hs0, hs1, ht0, ht1, hp1s, hp1t, hp2s, hp2t, htAll]
  constructor
  · rintro (hr1 | hr2)
    · have hent : tcEval G (tcBodyEnv (minTuple G.1 A (by omega))
          (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ (minTuple G.1 a₁ (by omega))
            (minTuple G.1 a₂ (by omega))) ρ) (tcBase G) ψ := by
        rw [hstep]; left
        exact ⟨rfl, rfl, by simp [mk], by simp [mk], hmkp1 _ _ _ _⟩
      have hwalk : ∀ u : Fin a₁ → Fin G.1,
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₁)
            (minTuple G.1 a₁ (by omega)) u →
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
            (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ (minTuple G.1 a₁ (by omega))
              (minTuple G.1 a₂ (by omega)))
            (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ u (minTuple G.1 a₂ (by omega))) := by
        intro u hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih =>
          refine Relation.ReflTransGen.tail ih ((hstep _ _).mpr (Or.inr (Or.inr (Or.inl ?_))))
          exact ⟨by simp [mk], by simp [mk], by simp [mk], by simp [mk], by rwa [hmkp1, hmkp1]⟩
      have hex : tcEval G (tcBodyEnv
          (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ (maxTuple G.1 a₁ (by omega))
            (minTuple G.1 a₂ (by omega)))
          (maxTuple G.1 A (by omega)) ρ) (tcBase G) ψ := by
        rw [hstep]; right; right; right; right; left
        exact ⟨by simp [mk], by simp [mk], hmkp1 _ _ _ _, rfl⟩
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head hent (hwalk _ hr1)) hex
    · have hent : tcEval G (tcBodyEnv (minTuple G.1 A (by omega))
          (mk ⟨G.1 - 1, by omega⟩ ⟨0, by omega⟩ (minTuple G.1 a₁ (by omega))
            (minTuple G.1 a₂ (by omega))) ρ) (tcBase G) ψ := by
        rw [hstep]; right; left
        exact ⟨rfl, rfl, by simp [mk], by simp [mk], hmkp2 _ _ _ _⟩
      have hwalk : ∀ u : Fin a₂ → Fin G.1,
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₂)
            (minTuple G.1 a₂ (by omega)) u →
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
            (mk ⟨G.1 - 1, by omega⟩ ⟨0, by omega⟩ (minTuple G.1 a₁ (by omega))
              (minTuple G.1 a₂ (by omega)))
            (mk ⟨G.1 - 1, by omega⟩ ⟨0, by omega⟩ (minTuple G.1 a₁ (by omega)) u) := by
        intro u hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih =>
          refine Relation.ReflTransGen.tail ih
            ((hstep _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
          exact ⟨by simp [mk], by simp [mk], by simp [mk], by simp [mk], by rwa [hmkp2, hmkp2]⟩
      have hex : tcEval G (tcBodyEnv
          (mk ⟨G.1 - 1, by omega⟩ ⟨0, by omega⟩ (minTuple G.1 a₁ (by omega))
            (maxTuple G.1 a₂ (by omega)))
          (maxTuple G.1 A (by omega)) ρ) (tcBase G) ψ := by
        rw [hstep]; right; right; right; right; right
        exact ⟨by simp [mk], by simp [mk], hmkp2 _ _ _ _, rfl⟩
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head hent (hwalk _ hr2)) hex
  · intro hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
          (minTuple G.1 A (by omega)) v →
        ((v ⟨0, by omega⟩).val = 0 ∧ (v ⟨1, by omega⟩).val = 0) ∨
        ((v ⟨0, by omega⟩).val = 0 ∧ (v ⟨1, by omega⟩).val = G.1 - 1 ∧
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₁)
            (minTuple G.1 a₁ (by omega)) (p₁ v)) ∨
        ((v ⟨0, by omega⟩).val = G.1 - 1 ∧ (v ⟨1, by omega⟩).val = 0 ∧
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ₂)
            (minTuple G.1 a₂ (by omega)) (p₂ v)) ∨
        (StdReach G h2G ρ a₁ ψ₁ ∨ StdReach G h2G ρ a₂ ψ₂) := by
      intro v hr
      induction hr with
      | refl => exact Or.inl ⟨rfl, rfl⟩
      | tail _ hst ih =>
        rcases ih with ⟨hs0, hs1⟩ | ⟨hs0, hs1, hr1⟩ | ⟨hs0, hs1, hr2⟩ | hdone
        · rcases (hstep _ _).mp hst with
            ⟨_, _, ht0, ht1, hp1⟩ | ⟨_, _, ht0, ht1, hp2⟩ |
            ⟨_, hbad, _, _, _⟩ | ⟨hbad, _, _, _, _⟩ |
            ⟨_, hbad, _, _⟩ | ⟨hbad, _, _, _⟩
          · exact Or.inr (Or.inl ⟨ht0, ht1, by rw [hp1]⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨ht0, ht1, by rw [hp2]⟩))
          · omega
          · omega
          · omega
          · omega
        · rcases (hstep _ _).mp hst with
            ⟨_, hbad, _, _, _⟩ | ⟨_, hbad, _, _, _⟩ |
            ⟨_, _, ht0, ht1, h1'⟩ | ⟨hbad, _, _, _, _⟩ |
            ⟨_, _, hmax, _⟩ | ⟨hbad, _, _, _⟩
          · omega
          · omega
          · exact Or.inr (Or.inl ⟨ht0, ht1, Relation.ReflTransGen.tail hr1 h1'⟩)
          · omega
          · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            unfold StdReach; rwa [← hmax]
          · omega
        · rcases (hstep _ _).mp hst with
            ⟨hbad, _, _, _, _⟩ | ⟨hbad, _, _, _, _⟩ |
            ⟨hbad, _, _, _, _⟩ | ⟨_, _, ht0, ht1, h2'⟩ |
            ⟨hbad, _, _, _⟩ | ⟨_, _, hmax, _⟩
          · omega
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨ht0, ht1, Relation.ReflTransGen.tail hr2 h2'⟩))
          · omega
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            unfold StdReach; rwa [← hmax]
        · exact Or.inr (Or.inr (Or.inr hdone))
    rcases hinv _ hreach with ⟨hbad, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hbad, _⟩ | hdone
    · simp only [maxTuple] at hbad; omega
    · simp only [maxTuple] at hbad; omega
    · simp only [maxTuple] at hbad; omega
    · exact hdone

-- Existential collapse: store the witnessed domain element inside the `TC` tuple.
theorem hasSingleTC_exists {φ : TCFO} (h : HasSingleTC φ) : HasSingleTC (.exists φ) := by
  obtain ⟨a, ψ₀, ha, hfo₀, hev⟩ := h
  let A := 2 + 1 + a
  let ren : ℕ → ℕ := fun x =>
    if x < a then 3 + x
    else if x < 2 * a then A + 3 + (x - a)
    else if x = 2 * a then 2
    else 2 * A + (x - (2 * a + 1))
  let enter : TCFO :=
    .and (isMinF 0) (.and (isMinF 1)
      (.and (isMinF A) (.and (isMaxF (A + 1))
        (tupleMinF (fun i : Fin a => A + 3 + i.val)))))
  let step : TCFO :=
    .and (isMinF 0) (.and (isMaxF 1)
      (.and (isMinF A) (.and (isMaxF (A + 1))
        (.and (.eq 2 (A + 2)) (rename ren ψ₀)))))
  let exit : TCFO :=
    .and (isMinF 0) (.and (isMaxF 1)
      (.and (tupleMaxF (fun i : Fin a => 3 + i.val))
        (tupleMaxF (fun i : Fin A => A + i.val))))
  let ψ : TCFO := .or enter (.or step exit)
  have hfo : IsFO ψ :=
    ⟨⟨isFO_isMinF _, isFO_isMinF _, isFO_isMinF _, isFO_isMaxF _, isFO_tupleMinF _⟩,
     ⟨isFO_isMinF _, isFO_isMaxF _, isFO_isMinF _, isFO_isMaxF _, trivial, isFO_rename hfo₀⟩,
     ⟨isFO_isMinF _, isFO_isMaxF _, isFO_tupleMaxF _, isFO_tupleMaxF _⟩⟩
  refine ⟨A, ψ, by omega, hfo, fun G h2G ρ => ?_⟩
  rw [tcEval_exists]
  simp only [hev G h2G]
  let pW : (Fin A → Fin G.1) → Fin a → Fin G.1 := fun v i => v ⟨3 + i.val, by omega⟩
  let mk : Fin G.1 → Fin G.1 → Fin G.1 → (Fin a → Fin G.1) → Fin A → Fin G.1 :=
    fun b0 b1 x w i =>
      if h0 : i.val = 0 then b0
      else if h1' : i.val = 1 then b1
      else if h2' : i.val = 2 then x
      else w ⟨i.val - 3, by omega⟩
  have hmk0 : ∀ b0 b1 x w, mk b0 b1 x w ⟨0, by omega⟩ = b0 := fun _ _ _ _ => by simp [mk]
  have hmk1 : ∀ b0 b1 x w, mk b0 b1 x w ⟨1, by omega⟩ = b1 := fun _ _ _ _ => by simp [mk]
  have hmk2 : ∀ b0 b1 x w, mk b0 b1 x w ⟨2, by omega⟩ = x := fun _ _ _ _ => by simp [mk]
  have hmkW : ∀ b0 b1 x w, pW (mk b0 b1 x w) = w := fun b0 b1 x w => funext fun i => by
    simp only [pW, mk, show ¬ (3 + i.val = 0) by omega, show ¬ (3 + i.val = 1) by omega,
      show ¬ (3 + i.val = 2) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hstep : ∀ s t : Fin A → Fin G.1,
      tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ ↔
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = 0 ∧
          (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
          pW t = minTuple G.1 a (by omega)) ∨
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
          (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
          s ⟨2, by omega⟩ = t ⟨2, by omega⟩ ∧
          tcEval G (tcBodyEnv (pW s) (pW t) (consEnv (s ⟨2, by omega⟩) ρ)) (tcBase G) ψ₀) ∨
        ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
          pW s = maxTuple G.1 a (by omega) ∧ t = maxTuple G.1 A (by omega)) := by
    intro s t
    have hren : tcBodyEnv s t ρ ∘ ren =
        tcBodyEnv (pW s) (pW t) (consEnv (s ⟨2, by omega⟩) ρ) := funext fun x => by
      simp only [Function.comp_apply, ren]
      by_cases hx1 : x < a
      · rw [ite_eq_left hx1]
        exact (tcBodyEnv_left s t ρ ⟨3 + x, by omega⟩).trans
          (tcBodyEnv_left (pW s) (pW t) _ ⟨x, hx1⟩).symm
      · rw [ite_eq_right hx1]
        by_cases hx2 : x < 2 * a
        · rw [ite_eq_left hx2]
          have h1' : tcBodyEnv s t ρ (A + (3 + (x - a))) = t ⟨3 + (x - a), by omega⟩ :=
            tcBodyEnv_right s t ρ ⟨3 + (x - a), by omega⟩
          have h2' : tcBodyEnv (pW s) (pW t) (consEnv (s ⟨2, by omega⟩) ρ) (a + (x - a)) =
              pW t ⟨x - a, by omega⟩ :=
            tcBodyEnv_right (pW s) (pW t) _ ⟨x - a, by omega⟩
          rw [show a + (x - a) = x by omega] at h2'
          rw [show A + 3 + (x - a) = A + (3 + (x - a)) by omega, h1', h2']
        · rw [ite_eq_right hx2]
          by_cases hx3 : x = 2 * a
          · rw [ite_eq_left hx3, hx3]
            have h1' : tcBodyEnv s t ρ 2 = s ⟨2, by omega⟩ := tcBodyEnv_left s t ρ ⟨2, by omega⟩
            have h2' : tcBodyEnv (pW s) (pW t) (consEnv (s ⟨2, by omega⟩) ρ) (2 * a + 0) =
                consEnv (s ⟨2, by omega⟩) ρ 0 := tcBodyEnv_outer _ _ _ 0
            rw [h1']; simpa using h2'.symm
          · rw [ite_eq_right hx3]
            have h2' := tcBodyEnv_outer (pW s) (pW t) (consEnv (s ⟨2, by omega⟩) ρ)
              (x - (2 * a + 1) + 1)
            rw [show 2 * a + (x - (2 * a + 1) + 1) = x by omega, consEnv_succ] at h2'
            rw [tcBodyEnv_outer, h2']
    have hs0 : tcBodyEnv s t ρ 0 = s ⟨0, by omega⟩ := tcBodyEnv_left s t ρ ⟨0, by omega⟩
    have hs1 : tcBodyEnv s t ρ 1 = s ⟨1, by omega⟩ := tcBodyEnv_left s t ρ ⟨1, by omega⟩
    have hs2 : tcBodyEnv s t ρ 2 = s ⟨2, by omega⟩ := tcBodyEnv_left s t ρ ⟨2, by omega⟩
    have ht0 : tcBodyEnv s t ρ A = t ⟨0, by omega⟩ := by
      simpa using tcBodyEnv_right s t ρ ⟨0, by omega⟩
    have ht1 : tcBodyEnv s t ρ (A + 1) = t ⟨1, by omega⟩ := tcBodyEnv_right s t ρ ⟨1, by omega⟩
    have ht2 : tcBodyEnv s t ρ (A + 2) = t ⟨2, by omega⟩ := tcBodyEnv_right s t ρ ⟨2, by omega⟩
    have hpWs : (tcBodyEnv s t ρ ∘ fun i : Fin a => 3 + i.val) = pW s :=
      funext fun i => tcBodyEnv_left s t ρ ⟨3 + i.val, by omega⟩
    have hpWt : (tcBodyEnv s t ρ ∘ fun i : Fin a => A + 3 + i.val) = pW t :=
      funext fun i => by
        simp only [Function.comp_apply, show A + 3 + i.val = A + (3 + i.val) by omega]
        exact tcBodyEnv_right s t ρ ⟨3 + i.val, by omega⟩
    have htAll : (tcBodyEnv s t ρ ∘ fun i : Fin A => A + i.val) = t :=
      funext fun i => tcBodyEnv_right s t ρ i
    simp only [ψ, enter, step, exit, tcEval_or, tcEval_and, tcEval_isMinF, tcEval_isMaxF,
      fin_add_one_eq_iff (by omega : 0 < G.1), tcEval_eq,
      tcEval_tupleMinF_eq_minTuple G (by omega), tcEval_tupleMaxF_eq_maxTuple G (by omega),
      tcEval_rename, hren, hs0, hs1, hs2, ht0, ht1, ht2, hpWs, hpWt, htAll]
  constructor
  · rintro ⟨x, hr⟩
    have hent : tcEval G (tcBodyEnv (minTuple G.1 A (by omega))
        (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ x (minTuple G.1 a (by omega))) ρ)
        (tcBase G) ψ := by
      rw [hstep]; left; exact ⟨rfl, rfl, by simp [mk], by simp [mk], hmkW _ _ _ _⟩
    have hwalk : ∀ w : Fin a → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv x ρ)) (tcBase G) ψ₀)
          (minTuple G.1 a (by omega)) w →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
          (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ x (minTuple G.1 a (by omega)))
          (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ x w) := by
      intro w hw
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ((hstep _ _).mpr (Or.inr (Or.inl ?_)))
        exact ⟨by simp [mk], by simp [mk], by simp [mk], by simp [mk],
          (hmk2 _ _ _ _).trans (hmk2 _ _ _ _).symm, by rwa [hmkW, hmkW, hmk2]⟩
    have hex : tcEval G (tcBodyEnv
        (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ x (maxTuple G.1 a (by omega)))
        (maxTuple G.1 A (by omega)) ρ) (tcBase G) ψ := by
      rw [hstep]; right; right; exact ⟨by simp [mk], by simp [mk], hmkW _ _ _ _, rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head hent (hwalk _ hr)) hex
  · intro hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
          (minTuple G.1 A (by omega)) v →
        ((v ⟨0, by omega⟩).val = 0 ∧ (v ⟨1, by omega⟩).val = 0) ∨
        ((v ⟨0, by omega⟩).val = 0 ∧ (v ⟨1, by omega⟩).val = G.1 - 1 ∧
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t (consEnv (v ⟨2, by omega⟩) ρ)) (tcBase G) ψ₀)
            (minTuple G.1 a (by omega)) (pW v)) ∨
        (∃ x : Fin G.1, StdReach G h2G (consEnv x ρ) a ψ₀) := by
      intro v hr
      induction hr with
      | refl => exact Or.inl ⟨rfl, rfl⟩
      | @tail b _ _ hst ih =>
        rcases ih with ⟨hs0, hs1⟩ | ⟨hs0, hs1, hrw⟩ | hdone
        · rcases (hstep _ _).mp hst with
            ⟨_, _, ht0, ht1, hpw⟩ | ⟨_, hbad, _, _, _, _⟩ | ⟨_, hbad, _, _⟩
          · exact Or.inr (Or.inl ⟨ht0, ht1, by rw [hpw]⟩)
          · omega
          · omega
        · rcases (hstep _ _).mp hst with
            ⟨_, hbad, _, _, _⟩ | ⟨_, _, ht0, ht1, hx, hstep'⟩ | ⟨_, _, hmax, _⟩
          · omega
          · refine Or.inr (Or.inl ⟨ht0, ht1, ?_⟩)
            rw [← hx]
            exact Relation.ReflTransGen.tail hrw hstep'
          · refine Or.inr (Or.inr ⟨b ⟨2, by omega⟩, ?_⟩)
            unfold StdReach; rwa [← hmax]
        · exact Or.inr (Or.inr hdone)
    rcases hinv _ hreach with ⟨hbad, _⟩ | ⟨hbad, _, _⟩ | hdone
    · simp only [maxTuple] at hbad; omega
    · simp only [maxTuple] at hbad; omega
    · exact hdone

-- Nested `TC` collapse: 4-rule simulation of outer `.tc φ xs ys` with inner `ψ₀`.
theorem hasSingleTC_tc {φ : TCFO} (h : HasSingleTC φ) (xs ys : List ℕ) :
    HasSingleTC (.tc φ xs ys) := by
  by_cases hlen : xs.length = ys.length
  · obtain ⟨a, ψ₀, ha, hfo₀, hev⟩ := h
    let k := xs.length
    let A := 2 + k + k + a
    let ren : ℕ → ℕ := fun x =>
      if x < a then 2 + k + k + x
      else if x < 2 * a then A + 2 + k + k + (x - a)
      else if x < 2 * a + k then 2 + (x - 2 * a)
      else if x < 2 * a + 2 * k then 2 + k + (x - (2 * a + k))
      else 2 * A + (x - (2 * a + 2 * k))
    let u0Var : Fin k → ℕ := fun i => 2 * A + xs.getD i.val 0
    let v0Var : Fin k → ℕ := fun i => 2 * A + ys.getD i.val 0
    let directZero : TCFO :=
      .and (isMinF 0) (.and (isMinF 1)
        (.and (tupleEqF u0Var v0Var) (tupleMaxF (fun i : Fin A => A + i.val))))
    let enter : TCFO :=
      .and (isMinF 0) (.and (isMinF 1)
        (.and (isMinF A) (.and (isMaxF (A + 1))
          (.and (tupleEqF (fun i : Fin k => A + 2 + i.val) u0Var)
            (tupleMinF (fun i : Fin a => A + 2 + k + k + i.val))))))
    let innerStep : TCFO :=
      .and (isMinF 0) (.and (isMaxF 1)
        (.and (isMinF A) (.and (isMaxF (A + 1))
          (.and (tupleEqF (fun i : Fin k => 2 + i.val) (fun i : Fin k => A + 2 + i.val))
          (.and (tupleEqF (fun i : Fin k => 2 + k + i.val) (fun i : Fin k => A + 2 + k + i.val))
            (rename ren ψ₀))))))
    let outerAdvance : TCFO :=
      .and (isMinF 0) (.and (isMaxF 1)
        (.and (isMinF A) (.and (isMaxF (A + 1))
          (.and (tupleMaxF (fun i : Fin a => 2 + k + k + i.val))
          (.and (tupleEqF (fun i : Fin k => 2 + k + i.val) (fun i : Fin k => A + 2 + i.val))
            (tupleMinF (fun i : Fin a => A + 2 + k + k + i.val)))))))
    let exit : TCFO :=
      .and (isMinF 0) (.and (isMaxF 1)
        (.and (tupleMaxF (fun i : Fin a => 2 + k + k + i.val))
        (.and (tupleEqF (fun i : Fin k => 2 + k + i.val) v0Var)
          (tupleMaxF (fun i : Fin A => A + i.val)))))
    let ψ : TCFO :=
      .or directZero (.or enter (.or innerStep (.or outerAdvance exit)))
    have hfo : IsFO ψ :=
      ⟨⟨isFO_isMinF _, isFO_isMinF _, isFO_tupleEqF _ _, isFO_tupleMaxF _⟩,
       ⟨isFO_isMinF _, isFO_isMinF _, isFO_isMinF _, isFO_isMaxF _, isFO_tupleEqF _ _,
         isFO_tupleMinF _⟩,
       ⟨isFO_isMinF _, isFO_isMaxF _, isFO_isMinF _, isFO_isMaxF _, isFO_tupleEqF _ _,
         isFO_tupleEqF _ _, isFO_rename hfo₀⟩,
       ⟨isFO_isMinF _, isFO_isMaxF _, isFO_isMinF _, isFO_isMaxF _, isFO_tupleMaxF _,
         isFO_tupleEqF _ _, isFO_tupleMinF _⟩,
       ⟨isFO_isMinF _, isFO_isMaxF _, isFO_tupleMaxF _, isFO_tupleEqF _ _, isFO_tupleMaxF _⟩⟩
    refine ⟨A, ψ, by omega, hfo, fun G h2G ρ => ?_⟩
    have htc : tcEval G ρ (tcBase G) (.tc φ xs ys) ↔
        Relation.ReflTransGen
          (fun u v : Fin k → Fin G.1 => StdReach G h2G (tcBodyEnv u v ρ) a ψ₀)
          (fun i => ρ (xs.getD i.val 0)) (fun i => ρ (ys.getD i.val 0)) := by
      simp only [tcEval, dite_eq_left hlen]
      have hbody : (fun s t : Fin k → Fin G.1 =>
          tcEval G (fun j =>
            if hj : j < k then s ⟨j, hj⟩
            else if hj2 : j < 2 * k then t ⟨j - k, by omega⟩
            else ρ (j - 2 * k)) (tcBase G) φ) =
          (fun u v : Fin k → Fin G.1 => StdReach G h2G (tcBodyEnv u v ρ) a ψ₀) := by
        funext u v
        exact propext (hev G h2G (tcBodyEnv u v ρ))
      rw [hbody]
    rw [htc]
    let pU : (Fin A → Fin G.1) → Fin k → Fin G.1 := fun z i => z ⟨2 + i.val, by omega⟩
    let pV : (Fin A → Fin G.1) → Fin k → Fin G.1 := fun z i => z ⟨2 + k + i.val, by omega⟩
    let pW : (Fin A → Fin G.1) → Fin a → Fin G.1 := fun z i => z ⟨2 + k + k + i.val, by omega⟩
    let u0 : Fin k → Fin G.1 := fun i => ρ (xs.getD i.val 0)
    let v0 : Fin k → Fin G.1 := fun i => ρ (ys.getD i.val 0)
    let mk : Fin G.1 → Fin G.1 → (Fin k → Fin G.1) → (Fin k → Fin G.1) →
        (Fin a → Fin G.1) → Fin A → Fin G.1 :=
      fun b0 b1 u v w i =>
        if h0 : i.val = 0 then b0
        else if h1' : i.val = 1 then b1
        else if h2' : i.val < 2 + k then u ⟨i.val - 2, by omega⟩
        else if h3' : i.val < 2 + k + k then v ⟨i.val - (2 + k), by omega⟩
        else w ⟨i.val - (2 + k + k), by omega⟩
    have hmk0 : ∀ b0 b1 u v w, mk b0 b1 u v w ⟨0, by omega⟩ = b0 := fun _ _ _ _ _ => by simp [mk]
    have hmk1 : ∀ b0 b1 u v w, mk b0 b1 u v w ⟨1, by omega⟩ = b1 := fun _ _ _ _ _ => by simp [mk]
    have hmkU : ∀ b0 b1 u v w, pU (mk b0 b1 u v w) = u := fun b0 b1 u v w => funext fun i => by
      simp only [pU, mk, show ¬ (2 + i.val = 0) by omega, show ¬ (2 + i.val = 1) by omega,
        ↓reduceDIte, show 2 + i.val < 2 + k by omega, Nat.add_sub_cancel_left]
    have hmkV : ∀ b0 b1 u v w, pV (mk b0 b1 u v w) = v := fun b0 b1 u v w => funext fun i => by
      simp only [pV, mk, show ¬ (2 + k + i.val = 0) by omega, show ¬ (2 + k + i.val = 1) by omega,
        ↓reduceDIte, show ¬ (2 + k + i.val < 2 + k) by omega,
        show 2 + k + i.val < 2 + k + k by omega, Nat.add_sub_cancel_left]
    have hmkW : ∀ b0 b1 u v w, pW (mk b0 b1 u v w) = w := fun b0 b1 u v w => funext fun i => by
      simp only [pW, mk, show ¬ (2 + k + k + i.val = 0) by omega,
        show ¬ (2 + k + k + i.val = 1) by omega, ↓reduceDIte,
        show ¬ (2 + k + k + i.val < 2 + k) by omega,
        show ¬ (2 + k + k + i.val < 2 + k + k) by omega, Nat.add_sub_cancel_left]
    have hstep : ∀ s t : Fin A → Fin G.1,
        tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ ↔
          ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = 0 ∧
            u0 = v0 ∧ t = maxTuple G.1 A (by omega)) ∨
          ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = 0 ∧
            (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
            pU t = u0 ∧ pW t = minTuple G.1 a (by omega)) ∨
          ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
            (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
            pU s = pU t ∧ pV s = pV t ∧
            tcEval G (tcBodyEnv (pW s) (pW t) (tcBodyEnv (pU s) (pV s) ρ)) (tcBase G) ψ₀) ∨
          ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
            (t ⟨0, by omega⟩).val = 0 ∧ (t ⟨1, by omega⟩).val = G.1 - 1 ∧
            pW s = maxTuple G.1 a (by omega) ∧ pV s = pU t ∧
            pW t = minTuple G.1 a (by omega)) ∨
          ((s ⟨0, by omega⟩).val = 0 ∧ (s ⟨1, by omega⟩).val = G.1 - 1 ∧
            pW s = maxTuple G.1 a (by omega) ∧ pV s = v0 ∧
            t = maxTuple G.1 A (by omega)) := by
      intro s t
      have hren : tcBodyEnv s t ρ ∘ ren =
          tcBodyEnv (pW s) (pW t) (tcBodyEnv (pU s) (pV s) ρ) := funext fun x => by
        simp only [Function.comp_apply, ren]
        by_cases hx1 : x < a
        · rw [ite_eq_left hx1]
          exact (tcBodyEnv_left s t ρ ⟨2 + k + k + x, by omega⟩).trans
            (tcBodyEnv_left (pW s) (pW t) _ ⟨x, hx1⟩).symm
        · rw [ite_eq_right hx1]
          by_cases hx2 : x < 2 * a
          · rw [ite_eq_left hx2]
            have h1' : tcBodyEnv s t ρ (A + (2 + k + k + (x - a))) =
                t ⟨2 + k + k + (x - a), by omega⟩ :=
              tcBodyEnv_right s t ρ ⟨2 + k + k + (x - a), by omega⟩
            have h2' : tcBodyEnv (pW s) (pW t) (tcBodyEnv (pU s) (pV s) ρ) (a + (x - a)) =
                pW t ⟨x - a, by omega⟩ := tcBodyEnv_right (pW s) (pW t) _ ⟨x - a, by omega⟩
            rw [show a + (x - a) = x by omega] at h2'
            rw [show A + 2 + k + k + (x - a) = A + (2 + k + k + (x - a)) by omega, h1', h2']
          · rw [ite_eq_right hx2]
            by_cases hx3 : x < 2 * a + k
            · rw [ite_eq_left hx3]
              have h1' := tcBodyEnv_left s t ρ ⟨2 + (x - 2 * a), by omega⟩
              have h2' : tcBodyEnv (pW s) (pW t) (tcBodyEnv (pU s) (pV s) ρ) (2 * a + (x - 2 * a)) =
                  tcBodyEnv (pU s) (pV s) ρ (x - 2 * a) := tcBodyEnv_outer _ _ _ _
              have h3' := tcBodyEnv_left (pU s) (pV s) ρ ⟨x - 2 * a, by omega⟩
              rw [show 2 * a + (x - 2 * a) = x by omega] at h2'
              rw [h1', h2', h3']
            · rw [ite_eq_right hx3]
              by_cases hx4 : x < 2 * a + 2 * k
              · rw [ite_eq_left hx4]
                have h1' := tcBodyEnv_left s t ρ ⟨2 + k + (x - (2 * a + k)), by omega⟩
                have h2' : tcBodyEnv (pW s) (pW t) (tcBodyEnv (pU s) (pV s) ρ)
                    (2 * a + (k + (x - (2 * a + k)))) =
                    tcBodyEnv (pU s) (pV s) ρ (k + (x - (2 * a + k))) := tcBodyEnv_outer _ _ _ _
                have h3' := tcBodyEnv_right (pU s) (pV s) ρ ⟨x - (2 * a + k), by omega⟩
                rw [show 2 * a + (k + (x - (2 * a + k))) = x by omega] at h2'
                rw [h1', h2', h3']
              · rw [ite_eq_right hx4]
                have h2' := tcBodyEnv_outer (pW s) (pW t) (tcBodyEnv (pU s) (pV s) ρ)
                  (2 * k + (x - (2 * a + 2 * k)))
                rw [show 2 * a + (2 * k + (x - (2 * a + 2 * k))) = x by omega,
                  tcBodyEnv_outer] at h2'
                rw [tcBodyEnv_outer, h2']
      have hs0 : tcBodyEnv s t ρ 0 = s ⟨0, by omega⟩ := tcBodyEnv_left s t ρ ⟨0, by omega⟩
      have hs1 : tcBodyEnv s t ρ 1 = s ⟨1, by omega⟩ := tcBodyEnv_left s t ρ ⟨1, by omega⟩
      have ht0 : tcBodyEnv s t ρ A = t ⟨0, by omega⟩ := by
        simpa using tcBodyEnv_right s t ρ ⟨0, by omega⟩
      have ht1 : tcBodyEnv s t ρ (A + 1) = t ⟨1, by omega⟩ := tcBodyEnv_right s t ρ ⟨1, by omega⟩
      have hu0' : tcBodyEnv s t ρ ∘ u0Var = u0 := funext fun i => tcBodyEnv_outer s t ρ _
      have hv0' : tcBodyEnv s t ρ ∘ v0Var = v0 := funext fun i => tcBodyEnv_outer s t ρ _
      have hpUs : (tcBodyEnv s t ρ ∘ fun i : Fin k => 2 + i.val) = pU s :=
        funext fun i => tcBodyEnv_left s t ρ ⟨2 + i.val, by omega⟩
      have hpUt : (tcBodyEnv s t ρ ∘ fun i : Fin k => A + 2 + i.val) = pU t :=
        funext fun i => by
          simp only [Function.comp_apply, show A + 2 + i.val = A + (2 + i.val) by omega]
          exact tcBodyEnv_right s t ρ ⟨2 + i.val, by omega⟩
      have hpVs : (tcBodyEnv s t ρ ∘ fun i : Fin k => 2 + k + i.val) = pV s :=
        funext fun i => tcBodyEnv_left s t ρ ⟨2 + k + i.val, by omega⟩
      have hpVt : (tcBodyEnv s t ρ ∘ fun i : Fin k => A + 2 + k + i.val) = pV t :=
        funext fun i => by
          simp only [Function.comp_apply, show A + 2 + k + i.val = A + (2 + k + i.val) by omega]
          exact tcBodyEnv_right s t ρ ⟨2 + k + i.val, by omega⟩
      have hpWs : (tcBodyEnv s t ρ ∘ fun i : Fin a => 2 + k + k + i.val) = pW s :=
        funext fun i => tcBodyEnv_left s t ρ ⟨2 + k + k + i.val, by omega⟩
      have hpWt : (tcBodyEnv s t ρ ∘ fun i : Fin a => A + 2 + k + k + i.val) = pW t :=
        funext fun i => by
          simp only [Function.comp_apply,
            show A + 2 + k + k + i.val = A + (2 + k + k + i.val) by omega]
          exact tcBodyEnv_right s t ρ ⟨2 + k + k + i.val, by omega⟩
      have htAll : (tcBodyEnv s t ρ ∘ fun i : Fin A => A + i.val) = t :=
        funext fun i => tcBodyEnv_right s t ρ i
      simp only [ψ, directZero, enter, innerStep, outerAdvance, exit, tcEval_or, tcEval_and,
        tcEval_isMinF, tcEval_isMaxF, fin_add_one_eq_iff (by omega : 0 < G.1), tcEval_tupleEqF,
        tcEval_tupleMinF_eq_minTuple G (by omega), tcEval_tupleMaxF_eq_maxTuple G (by omega),
        tcEval_rename, hren, hs0, hs1, ht0, ht1, hu0', hv0', hpUs, hpUt, hpVs, hpVt, hpWs, hpWt,
        htAll, tupleVal_injective.eq_iff]
    constructor
    · intro houter
      have hinner : ∀ u v : Fin k → Fin G.1,
          StdReach G h2G (tcBodyEnv u v ρ) a ψ₀ →
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
            (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ u v (minTuple G.1 a (by omega)))
            (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ u v (maxTuple G.1 a (by omega))) := by
        intro u v hr
        have hgo : ∀ w : Fin a → Fin G.1,
            Relation.ReflTransGen
              (fun s t => tcEval G (tcBodyEnv s t (tcBodyEnv u v ρ)) (tcBase G) ψ₀)
              (minTuple G.1 a (by omega)) w →
            Relation.ReflTransGen
              (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
              (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ u v (minTuple G.1 a (by omega)))
              (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ u v w) := by
          intro w hw
          induction hw with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hst ih =>
            refine Relation.ReflTransGen.tail ih ((hstep _ _).mpr (Or.inr (Or.inr (Or.inl ?_))))
            exact ⟨by simp [mk], by simp [mk], by simp [mk], by simp [mk],
              (hmkU _ _ _ _ _).trans (hmkU _ _ _ _ _).symm,
              (hmkV _ _ _ _ _).trans (hmkV _ _ _ _ _).symm, by rwa [hmkW, hmkW, hmkU, hmkV]⟩
        exact hgo _ hr
      have hbuild : ∀ v : Fin k → Fin G.1,
          Relation.ReflTransGen
            (fun u w : Fin k → Fin G.1 => StdReach G h2G (tcBodyEnv u w ρ) a ψ₀) u0 v →
          v = u0 ∨ ∃ u : Fin k → Fin G.1,
            Relation.ReflTransGen
              (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
              (minTuple G.1 A (by omega))
              (mk ⟨0, by omega⟩ ⟨G.1 - 1, by omega⟩ u v (maxTuple G.1 a (by omega))) := by
        intro v hr
        induction hr with
        | refl => exact Or.inl rfl
        | @tail mid v' _ hmidv ih =>
          right
          rcases ih with rfl | ⟨uPrev, hprev⟩
          · refine ⟨u0, Relation.ReflTransGen.head ?_ (hinner u0 v' hmidv)⟩
            rw [hstep]; right; left
            exact ⟨rfl, rfl, by simp [mk], by simp [mk], hmkU _ _ _ _ _, hmkW _ _ _ _ _⟩
          · refine ⟨mid, Relation.ReflTransGen.trans (Relation.ReflTransGen.tail hprev ?_)
              (hinner mid v' hmidv)⟩
            rw [hstep]; right; right; right; left
            exact ⟨by simp [mk], by simp [mk], by simp [mk], by simp [mk],
              hmkW _ _ _ _ _, (hmkV _ _ _ _ _).trans (hmkU _ _ _ _ _).symm, hmkW _ _ _ _ _⟩
      rcases hbuild v0 houter with hEq | ⟨uLast, hlast⟩
      · refine Relation.ReflTransGen.single ((hstep _ _).mpr (Or.inl ?_))
        exact ⟨rfl, rfl, hEq.symm, rfl⟩
      · refine Relation.ReflTransGen.tail hlast
          ((hstep _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
        exact ⟨by simp [mk], by simp [mk], hmkW _ _ _ _ _, hmkV _ _ _ _ _, rfl⟩
    · intro hreach
      have hinv : ∀ z : Fin A → Fin G.1,
          Relation.ReflTransGen
            (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
            (minTuple G.1 A (by omega)) z →
          ((z ⟨0, by omega⟩).val = 0 ∧ (z ⟨1, by omega⟩).val = 0) ∨
          ((z ⟨0, by omega⟩).val = 0 ∧ (z ⟨1, by omega⟩).val = G.1 - 1 ∧
            Relation.ReflTransGen
              (fun u w : Fin k → Fin G.1 => StdReach G h2G (tcBodyEnv u w ρ) a ψ₀) u0 (pU z) ∧
            Relation.ReflTransGen
              (fun s t => tcEval G (tcBodyEnv s t (tcBodyEnv (pU z) (pV z) ρ)) (tcBase G) ψ₀)
              (minTuple G.1 a (by omega)) (pW z)) ∨
          Relation.ReflTransGen
            (fun u w : Fin k → Fin G.1 => StdReach G h2G (tcBodyEnv u w ρ) a ψ₀) u0 v0 := by
        intro z hr
        induction hr with
        | refl => exact Or.inl ⟨rfl, rfl⟩
        | tail _ hst ih =>
          rcases ih with ⟨hs0, hs1⟩ | ⟨hs0, hs1, houter, hinner⟩ | hdone
          · rcases (hstep _ _).mp hst with
              ⟨_, _, heq, _⟩ | ⟨_, _, ht0, ht1, hpu, hpw⟩ |
              ⟨_, hbad, _, _, _, _, _⟩ | ⟨_, hbad, _, _, _, _, _⟩ | ⟨_, hbad, _, _, _⟩
            · exact Or.inr (Or.inr (heq ▸ Relation.ReflTransGen.refl))
            · exact Or.inr (Or.inl ⟨ht0, ht1, by rw [hpu], by rw [hpw]⟩)
            · omega
            · omega
            · omega
          · rcases (hstep _ _).mp hst with
              ⟨_, hbad, _, _⟩ | ⟨_, hbad, _, _, _, _⟩ |
              ⟨_, _, ht0, ht1, hu, hv, hstep'⟩ | ⟨_, _, ht0, ht1, hmax, hvu, hmin⟩ |
              ⟨_, _, hmax, hv, _⟩
            · omega
            · omega
            · refine Or.inr (Or.inl ⟨ht0, ht1, hu ▸ houter, ?_⟩)
              rw [← hu, ← hv]
              exact Relation.ReflTransGen.tail hinner hstep'
            · refine Or.inr (Or.inl ⟨ht0, ht1, ?_, by rw [hmin]⟩)
              rw [← hvu]
              refine Relation.ReflTransGen.tail houter ?_
              unfold StdReach; rwa [← hmax]
            · refine Or.inr (Or.inr ?_)
              rw [← hv]
              refine Relation.ReflTransGen.tail houter ?_
              unfold StdReach; rwa [← hmax]
          · exact Or.inr (Or.inr hdone)
      rcases hinv _ hreach with ⟨hbad, _⟩ | ⟨hbad, _, _, _⟩ | hdone
      · simp only [maxTuple] at hbad; omega
      · simp only [maxTuple] at hbad; omega
      · exact hdone
  · refine ⟨1, ff, by omega, isFO_ff, fun G h2G ρ => ?_⟩
    simp only [tcEval, dite_eq_right hlen, false_iff]
    intro hr
    rcases Relation.ReflTransGen.cases_head hr with heq | ⟨u, hst, _⟩
    · exact minTuple_ne_maxTuple h2G (by omega : 0 < 1) heq
    · exact (tcEval_ff G _ _).mp hst

theorem hasSingleTC_of_posTC {φ : TCFO} (h : PosTC φ) : HasSingleTC φ := by
  induction h with
  | fo hfo => exact hasSingleTC_fo hfo
  | and _ _ ih1 ih2 => exact hasSingleTC_and ih1 ih2
  | or _ _ ih1 ih2 => exact hasSingleTC_or ih1 ih2
  | «exists» _ ih => exact hasSingleTC_exists ih
  | tc _ ih => exact hasSingleTC_tc ih _ _

-- Bounded-length reachability helpers via `Relation.RelatesWithinSteps` from cslib.

private theorem relatesWithinSteps_succ_iff {α : Type*} {E : α → α → Prop} {d : ℕ} {s t : α} :
    Relation.RelatesWithinSteps E s t (d + 1) ↔
      Relation.RelatesWithinSteps E s t d ∨ ∃ u, Relation.RelatesWithinSteps E s u d ∧ E u t := by
  constructor
  · rintro ⟨m, hm, hstep⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact Or.inl ⟨m, Nat.lt_succ_iff.mp hlt, hstep⟩
    · cases hstep with
      | tail u _ _ hpre hut => exact Or.inr ⟨u, ⟨d, le_refl d, hpre⟩, hut⟩
  · rintro (hstay | ⟨u, hu, hut⟩)
    · exact hstay.mono (Nat.le_succ d)
    · exact hu.trans (Relation.RelatesWithinSteps.single hut)

theorem relatesWithinSteps_card_of_reflTransGen {α : Type*} [Fintype α] {E : α → α → Prop}
    {s t : α} (h : Relation.ReflTransGen E s t) :
    Relation.RelatesWithinSteps E s t (Fintype.card α) := by
  obtain ⟨n, hstep, hlt⟩ := h.relatesInSteps_lt_encard
  have hle : (n : ℕ∞) ≤ (Fintype.card α : ℕ∞) := by
    calc (n : ℕ∞) ≤ {x | Relation.ReflTransGen E s x}.encard := le_of_lt hlt
      _ ≤ ENat.card α := Set.encard_le_card
      _ = (Fintype.card α : ℕ∞) := ENat.card_eq_coe_fintype_card
  exact ⟨n, Nat.cast_le.mp hle, hstep⟩

-- Tuple cardinality helpers for `(a + 1)`-tuples encoding values `0 .. n ^ a`.

theorem tupleVal_fin_succ {n a : ℕ} (v : Fin (a + 1) → Fin n) :
    tupleVal v = (v 0).val * n ^ a + tupleVal (fun i : Fin a => v i.succ) := rfl

theorem tupleVal_lt_pow_iff {n a : ℕ} (v : Fin (a + 1) → Fin n) :
    tupleVal v < n ^ a ↔ (v 0).val = 0 := by
  rw [tupleVal_fin_succ]
  have hlt := tupleVal_lt (fun i : Fin a => v i.succ)
  constructor
  · intro h
    by_contra hne
    have : n ^ a ≤ (v 0).val * n ^ a := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  · intro h0; rw [h0, Nat.zero_mul, Nat.zero_add]; exact hlt

-- General `PosTC` counting sweeps over `Fin a → Fin n` (`cardGeF` and `cardEqF`).

section CountingSweeps

-- Prefix cardinality helper for `Fin a → Fin n`.
open Classical in
noncomputable def prefixCard {n a : ℕ} (pred : (Fin a → Fin n) → Prop) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin a → Fin n => tupleVal u < k ∧ pred u).card

private theorem prefixCard_zero {n a : ℕ} (pred : (Fin a → Fin n) → Prop) :
    prefixCard pred 0 = 0 := by
  unfold prefixCard
  simp

open Classical in
private theorem prefixCard_pow {n a : ℕ} (pred : (Fin a → Fin n) → Prop) :
    prefixCard pred (n ^ a) = (Finset.univ.filter fun u : Fin a → Fin n => pred u).card := by
  unfold prefixCard
  congr 1; ext u; simp [tupleVal_lt u]

open Classical in
private theorem prefixCard_succ {n a : ℕ} (hn : 0 < n) (pred : (Fin a → Fin n) → Prop)
    {k : ℕ} (hk : k < n ^ a) :
    prefixCard pred (k + 1) =
      prefixCard pred k + if pred (ofNatTuple hn a k) then 1 else 0 := by
  unfold prefixCard
  set S := Finset.univ.filter fun u : Fin a → Fin n => tupleVal u < k ∧ pred u
  set S' := Finset.univ.filter fun u : Fin a → Fin n => tupleVal u < k + 1 ∧ pred u
  have hval : tupleVal (ofNatTuple hn a k) = k := tupleVal_ofNatTuple hn a k hk
  by_cases hp : pred (ofNatTuple hn a k)
  · rw [ite_eq_left hp]
    have hnot : ofNatTuple hn a k ∉ S := by simp [S, hval]
    have heq : S' = insert (ofNatTuple hn a k) S := by
      ext u
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hpu⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
        · exact Or.inr ⟨hlt', hpu⟩
        · exact Or.inl (tupleVal_injective (heq'.trans hval.symm))
      · rintro (rfl | ⟨hlt, hpu⟩)
        · exact ⟨by omega, hp⟩
        · exact ⟨by omega, hpu⟩
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right hp, Nat.add_zero]
    congr 1; ext u
    simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hpu⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
      · exact ⟨hlt', hpu⟩
      · exfalso
        have : u = ofNatTuple hn a k := tupleVal_injective (heq'.trans hval.symm)
        exact hp (this ▸ hpu)
    · rintro ⟨hlt, hpu⟩; exact ⟨by omega, hpu⟩

private theorem prefixCard_le_pow {n a : ℕ} (pred : (Fin a → Fin n) → Prop) (k : ℕ) :
    prefixCard pred k ≤ n ^ a := by
  classical
  unfold prefixCard
  calc (Finset.univ.filter fun u : Fin a → Fin n => tupleVal u < k ∧ pred u).card
      ≤ (Finset.univ : Finset (Fin a → Fin n)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = n ^ a := by simp

private theorem powTuple_eq_ofNatTuple {n a : ℕ} (h2 : 2 ≤ n) (ρ : ℕ → Fin n) :
    (fun i : Fin (a + 1) =>
      consEnv (⟨0, by omega⟩ : Fin n) (consEnv (⟨1, by omega⟩ : Fin n) ρ)
        (if i.val = 0 then 1 else 0)) =
      ofNatTuple (by omega : 0 < n) (a + 1) (n ^ a) := by
  apply tupleVal_injective
  have hlt : n ^ a < n ^ (a + 1) := Nat.pow_lt_pow_right h2 (Nat.lt_succ_self a)
  rw [tupleVal_ofNatTuple _ (a + 1) _ hlt, tupleVal_fin_succ]
  have htail : tupleVal (fun i : Fin a =>
      consEnv (⟨0, by omega⟩ : Fin n) (consEnv (⟨1, by omega⟩ : Fin n) ρ)
        (if i.succ.val = 0 then 1 else 0)) = 0 := by
    rw [tupleVal_eq_zero_iff]; intro i; simp
  rw [htail, Nat.add_zero]; simp

-- Lower-bound sweep: `tupleVal countVars ≤ |{u : Fin a → Fin n | P(u, ρ)}|`.
-- `P` uses vars `0..a-1` for `u` and `a + j` for outer `ρ j`.
def cardGeStepF (a : ℕ) (P : TCFO) : TCFO :=
  let A := (a + 1) + (a + 1)
  let renP : ℕ → ℕ := fun x =>
    if x < a then 1 + x
    else 2 * A + 2 + (x - a)
  .and (isMinF 0)
    (.and (tupleSuccF (fun i : Fin (a + 1) => i.val) (fun i : Fin (a + 1) => A + i.val))
      (.or
        (tupleEqF (fun i : Fin (a + 1) => (a + 1) + i.val)
          (fun i : Fin (a + 1) => A + (a + 1) + i.val))
        (.and
          (tupleSuccF (fun i : Fin (a + 1) => (a + 1) + i.val)
            (fun i : Fin (a + 1) => A + (a + 1) + i.val))
          (rename renP P))))

def cardGeF (a : ℕ) (P : TCFO) (countVars : Fin (a + 1) → ℕ) : TCFO :=
  let A := (a + 1) + (a + 1)
  .exists (.exists (.and (isMinF 0) (.and (isConstF 1 1)
    (tcTuples (a := A) (cardGeStepF a P)
      (Fin.append (fun _ : Fin (a + 1) => 0) (fun _ : Fin (a + 1) => 0))
      (Fin.append (fun i : Fin (a + 1) => if i.val = 0 then 1 else 0)
        (fun i : Fin (a + 1) => countVars i + 2))))))

theorem posTC_cardGeF {a : ℕ} {P : TCFO} (hP : PosTC P) (countVars : Fin (a + 1) → ℕ) :
    PosTC (cardGeF a P countVars) :=
  .exists (.exists (.and (.fo (isFO_isMinF _)) (.and (.fo (isFO_isConstF _ _))
    (posTC_tcTuples (.and (.fo (isFO_isMinF _)) (.and (.fo (isFO_tupleSuccF _ _))
      (.or (.fo (isFO_tupleEqF _ _))
        (.and (.fo (isFO_tupleSuccF _ _)) (posTC_rename hP)))))))))

theorem tcEval_cardGeF {a : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (P : TCFO) (countVars : Fin (a + 1) → ℕ) :
    tcEval G ρ (tcBase G) (cardGeF a P countVars) ↔
      tupleVal (ρ ∘ countVars) ≤
        prefixCard (fun u : Fin a → Fin G.1 =>
          tcEval G (extendEnv u ρ) (tcBase G) P) (G.1 ^ a) := by
  let A := (a + 1) + (a + 1)
  let pred : (Fin a → Fin G.1) → Prop := fun u => tcEval G (extendEnv u ρ) (tcBase G) P
  have hpowLt : G.1 ^ a < G.1 ^ (a + 1) := Nat.pow_lt_pow_right h2 (Nat.lt_succ_self a)
  have hstep : ∀ (z0 z1 : Fin G.1) (s t : Fin A → Fin G.1),
      tcEval G (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) (tcBase G) (cardGeStepF a P) ↔
        tupleVal (s ∘ Fin.castAdd (a + 1)) < G.1 ^ a ∧
        tupleVal (t ∘ Fin.castAdd (a + 1)) = tupleVal (s ∘ Fin.castAdd (a + 1)) + 1 ∧
        (tupleVal (t ∘ Fin.natAdd (a + 1)) = tupleVal (s ∘ Fin.natAdd (a + 1)) ∨
          (tupleVal (t ∘ Fin.natAdd (a + 1)) = tupleVal (s ∘ Fin.natAdd (a + 1)) + 1 ∧
            pred (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ))) := by
    intro z0 z1 s t
    let renP : ℕ → ℕ := fun x => if x < a then 1 + x else 2 * A + 2 + (x - a)
    have hren : tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ renP =
        extendEnv (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) ρ := funext fun x => by
      simp only [Function.comp_apply, renP]
      by_cases hx : x < a
      · rw [ite_eq_left hx]
        have h1 := tcBodyEnv_left s t (consEnv z0 (consEnv z1 ρ)) ⟨1 + x, by omega⟩
        have h2' := extendEnv_lt (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) ρ ⟨x, hx⟩
        have hidx : (⟨1 + x, by omega⟩ : Fin A) = Fin.castAdd (a + 1) (⟨x, hx⟩ : Fin a).succ :=
          Fin.ext (by simp; omega)
        exact h1.trans ((congrArg s hidx).trans h2'.symm)
      · rw [ite_eq_right hx]
        have h1 : tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) (2 * A + (2 + (x - a))) =
            consEnv z0 (consEnv z1 ρ) (2 + (x - a)) := tcBodyEnv_outer _ _ _ _
        have h2' := extendEnv_add (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) ρ (x - a)
        rw [show (x - a) + a = x by omega] at h2'
        rw [show 2 * A + 2 + (x - a) = 2 * A + (2 + (x - a)) by omega, h1,
          show 2 + (x - a) = ((x - a) + 1) + 1 by omega, consEnv_succ, consEnv_succ]
        exact h2'.symm
    have h0 : tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) 0 = (s ∘ Fin.castAdd (a + 1)) 0 :=
      tcBodyEnv_left s t _ ⟨0, by omega⟩
    have hsu : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ fun i : Fin (a + 1) => i.val) =
        s ∘ Fin.castAdd (a + 1) :=
      funext fun i => tcBodyEnv_left s t _ (Fin.castAdd (a + 1) i)
    have htu : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ fun i : Fin (a + 1) => A + i.val) =
        t ∘ Fin.castAdd (a + 1) :=
      funext fun i => tcBodyEnv_right s t _ (Fin.castAdd (a + 1) i)
    have hsc : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
        fun i : Fin (a + 1) => (a + 1) + i.val) = s ∘ Fin.natAdd (a + 1) :=
      funext fun i => tcBodyEnv_left s t _ (Fin.natAdd (a + 1) i)
    have htc : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
        fun i : Fin (a + 1) => A + (a + 1) + i.val) = t ∘ Fin.natAdd (a + 1) :=
      funext fun i => by
        simp only [Function.comp_apply, show A + (a + 1) + i.val = A + ((a + 1) + i.val) by omega]
        exact tcBodyEnv_right s t _ (Fin.natAdd (a + 1) i)
    dsimp only [A, renP] at hren htu htc
    simp only [cardGeStepF, tcEval_and, tcEval_or, tcEval_isMinF, tcEval_tupleSuccF,
      tcEval_tupleEqF, tcEval_rename, hren, h0, hsu, htu, hsc, htc, ← tupleVal_lt_pow_iff, pred]
    refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr eq_comm Iff.rfl))
  have hL : ∀ u v : Fin (a + 1) → Fin G.1, Fin.append u v ∘ Fin.castAdd (a + 1) = u :=
    fun u v => funext (Fin.append_left u v)
  have hR : ∀ u v : Fin (a + 1) → Fin G.1, Fin.append u v ∘ Fin.natAdd (a + 1) = v :=
    fun u v => funext (Fin.append_right u v)
  have hstartEnd : ∀ (z0 z1 : Fin G.1) (hz0 : z0.val = 0) (hz1 : z1.val = 1),
      (fun i : Fin A => consEnv z0 (consEnv z1 ρ)
        (Fin.append (fun _ : Fin (a + 1) => 0) (fun _ : Fin (a + 1) => 0) i)) =
        Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 (a + 1) (by omega)) ∧
      (fun i : Fin A => consEnv z0 (consEnv z1 ρ)
        (Fin.append (fun j : Fin (a + 1) => if j.val = 0 then 1 else 0)
          (fun j : Fin (a + 1) => countVars j + 2) i)) =
        Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) (G.1 ^ a)) (ρ ∘ countVars) := by
    intro z0 z1 hz0 hz1
    have h0' : z0 = ⟨0, by omega⟩ := Fin.ext hz0
    have h1' : z1 = ⟨1, by omega⟩ := Fin.ext hz1
    rw [h0', h1']
    constructor
    · funext i
      exact Fin.addCases
        (fun _ => by simp only [Fin.append_left]; rfl)
        (fun _ => by simp only [Fin.append_right]; rfl) i
    · funext i
      exact Fin.addCases
        (fun j => by simp only [Fin.append_left]; exact congrFun (powTuple_eq_ofNatTuple h2 ρ) j)
        (fun j => by
          simp only [Fin.append_right, show countVars j + 2 = (countVars j + 1) + 1 by omega,
            consEnv_succ, Function.comp_apply]) i
  simp only [cardGeF, tcEval_exists, tcEval_and, tcEval_isMinF, tcEval_isConstF, tcEval_tcTuples,
    consEnv_zero, consEnv_succ]
  constructor
  · rintro ⟨z1, z0, hz0, hz1, hreach⟩
    obtain ⟨hS, hE⟩ := hstartEnd z0 z1 hz0 hz1
    rw [hS, hE] at hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) (tcBase G)
            (cardGeStepF a P))
          (Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 (a + 1) (by omega))) v →
        tupleVal (v ∘ Fin.natAdd (a + 1)) ≤
          prefixCard pred (tupleVal (v ∘ Fin.castAdd (a + 1))) := by
      intro v hr
      induction hr with
      | refl =>
        rw [hL, hR]
        have hz : tupleVal (minTuple G.1 (a + 1) (by omega)) = 0 :=
          (tupleVal_eq_zero_iff _).mpr fun _ => rfl
        rw [hz, prefixCard_zero]
      | @tail s t _ hst ih =>
        obtain ⟨hult, husucc, hc⟩ := (hstep z0 z1 s t).mp hst
        rw [husucc, prefixCard_succ (by omega) pred hult]
        have hbot : (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) =
            ofNatTuple (by omega : 0 < G.1) a (tupleVal (s ∘ Fin.castAdd (a + 1))) := by
          apply tupleVal_injective
          rw [tupleVal_ofNatTuple _ a _ hult]
          have h0' := (tupleVal_lt_pow_iff (s ∘ Fin.castAdd (a + 1))).mp hult
          have hfs := tupleVal_fin_succ (s ∘ Fin.castAdd (a + 1))
          rw [h0', Nat.zero_mul, Nat.zero_add] at hfs
          exact hfs.symm
        rcases hc with hstay | ⟨hinc, hpred⟩
        · omega
        · rw [hbot] at hpred; rw [ite_eq_left hpred]; omega
    have hres := hinv _ hreach
    rw [hL, hR, tupleVal_ofNatTuple _ (a + 1) _ hpowLt] at hres
    exact hres
  · intro hle
    refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, rfl, rfl, ?_⟩
    obtain ⟨hS, hE⟩ := hstartEnd ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    rw [hS, hE]
    have hbuild : ∀ k ≤ G.1 ^ a, ∀ c ≤ prefixCard pred k,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv ⟨0, by omega⟩ (consEnv ⟨1, by omega⟩ ρ)))
            (tcBase G) (cardGeStepF a P))
          (Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 (a + 1) (by omega)))
          (Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) k)
            (ofNatTuple (by omega : 0 < G.1) (a + 1) c)) := by
      intro k hk
      induction k with
      | zero =>
        intro c hc
        rw [prefixCard_zero] at hc
        have hc0 : c = 0 := by omega
        subst hc0
        have hz : ofNatTuple (by omega : 0 < G.1) (a + 1) 0 = minTuple G.1 (a + 1) (by omega) :=
          tupleVal_injective (by
            rw [tupleVal_ofNatTuple _ _ _ (Nat.pow_pos (by omega))]
            exact ((tupleVal_eq_zero_iff _).mpr fun _ => rfl).symm)
        rw [hz]
      | succ k ih =>
        intro c hc
        have hklt : k < G.1 ^ a := by omega
        have hcle : prefixCard pred k ≤ G.1 ^ a := prefixCard_le_pow pred k
        rw [prefixCard_succ (by omega) pred hklt] at hc
        by_cases hc1 : c ≤ prefixCard pred k
        · refine Relation.ReflTransGen.tail (ih (by omega) c hc1) ((hstep _ _ _ _).mpr ?_)
          rw [hL, hR, hL, hR,
            tupleVal_ofNatTuple _ (a + 1) k (lt_trans hklt hpowLt),
            tupleVal_ofNatTuple _ (a + 1) (k + 1) (lt_of_le_of_lt hk hpowLt),
            tupleVal_ofNatTuple _ (a + 1) c (lt_of_le_of_lt (le_trans hc1 hcle) hpowLt)]
          exact ⟨hklt, rfl, Or.inl rfl⟩
        · have hpred : pred (ofNatTuple (by omega : 0 < G.1) a k) := by
            by_contra hn; rw [ite_eq_right hn] at hc; omega
          have hceq : c = prefixCard pred k + 1 := by rw [ite_eq_left hpred] at hc; omega
          refine Relation.ReflTransGen.tail (ih (by omega) (prefixCard pred k) le_rfl)
            ((hstep _ _ _ _).mpr ?_)
          have hclt : c < G.1 ^ (a + 1) := by
            have hle' := prefixCard_le_pow pred (k + 1)
            rw [prefixCard_succ (by omega) pred hklt, ite_eq_left hpred] at hle'
            omega
          rw [hL, hR, hL, hR,
            tupleVal_ofNatTuple _ (a + 1) k (lt_trans hklt hpowLt),
            tupleVal_ofNatTuple _ (a + 1) (k + 1) (lt_of_le_of_lt hk hpowLt),
            tupleVal_ofNatTuple _ (a + 1) (prefixCard pred k) (lt_of_le_of_lt hcle hpowLt),
            tupleVal_ofNatTuple _ (a + 1) c hclt]
          refine ⟨hklt, rfl, Or.inr ⟨hceq, ?_⟩⟩
          have hbot : (fun i : Fin a =>
              ofNatTuple (by omega : 0 < G.1) (a + 1) k i.succ) =
              ofNatTuple (by omega : 0 < G.1) a k := by
            apply tupleVal_injective
            rw [tupleVal_ofNatTuple _ a _ hklt]
            have h0' := (tupleVal_lt_pow_iff (ofNatTuple (by omega : 0 < G.1) (a + 1) k)).mp
              (by rw [tupleVal_ofNatTuple _ (a + 1) _ (lt_trans hklt hpowLt)]; exact hklt)
            have hfs := tupleVal_fin_succ (ofNatTuple (by omega : 0 < G.1) (a + 1) k)
            rw [tupleVal_ofNatTuple _ (a + 1) _ (lt_trans hklt hpowLt), h0',
              Nat.zero_mul, Nat.zero_add] at hfs
            exact hfs.symm
          rw [hbot]; exact hpred
    have hfin := hbuild (G.1 ^ a) le_rfl (tupleVal (ρ ∘ countVars)) hle
    have hcEq : ofNatTuple (by omega : 0 < G.1) (a + 1) (tupleVal (ρ ∘ countVars)) =
        ρ ∘ countVars := tupleVal_injective (tupleVal_ofNatTuple _ _ _ (tupleVal_lt _))
    rwa [hcEq] at hfin

-- Exact-count sweep given complementary `PosTC` witnesses `P` and `Q` (`Q ↔ ¬ P`).
def cardEqStepF (a : ℕ) (P Q : TCFO) : TCFO :=
  let A := (a + 1) + (a + 1)
  let renPQ : ℕ → ℕ := fun x =>
    if x < a then 1 + x
    else 2 * A + 2 + (x - a)
  .and (isMinF 0)
    (.and (tupleSuccF (fun i : Fin (a + 1) => i.val) (fun i : Fin (a + 1) => A + i.val))
      (.or
        (.and
          (tupleEqF (fun i : Fin (a + 1) => (a + 1) + i.val)
            (fun i : Fin (a + 1) => A + (a + 1) + i.val))
          (rename renPQ Q))
        (.and
          (tupleSuccF (fun i : Fin (a + 1) => (a + 1) + i.val)
            (fun i : Fin (a + 1) => A + (a + 1) + i.val))
          (rename renPQ P))))

def cardEqF (a : ℕ) (P Q : TCFO) (countVars : Fin (a + 1) → ℕ) : TCFO :=
  let A := (a + 1) + (a + 1)
  .exists (.exists (.and (isMinF 0) (.and (isConstF 1 1)
    (tcTuples (a := A) (cardEqStepF a P Q)
      (Fin.append (fun _ : Fin (a + 1) => 0) (fun _ : Fin (a + 1) => 0))
      (Fin.append (fun i : Fin (a + 1) => if i.val = 0 then 1 else 0)
        (fun i : Fin (a + 1) => countVars i + 2))))))

theorem posTC_cardEqF {a : ℕ} {P Q : TCFO} (hP : PosTC P) (hQ : PosTC Q)
    (countVars : Fin (a + 1) → ℕ) : PosTC (cardEqF a P Q countVars) :=
  .exists (.exists (.and (.fo (isFO_isMinF _)) (.and (.fo (isFO_isConstF _ _))
    (posTC_tcTuples (.and (.fo (isFO_isMinF _)) (.and (.fo (isFO_tupleSuccF _ _))
      (.or
        (.and (.fo (isFO_tupleEqF _ _)) (posTC_rename hQ))
        (.and (.fo (isFO_tupleSuccF _ _)) (posTC_rename hP)))))))))

theorem tcEval_cardEqF {a : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (P Q : TCFO) (countVars : Fin (a + 1) → ℕ)
    (hcompl : ∀ u : Fin a → Fin G.1,
      tcEval G (extendEnv u ρ) (tcBase G) Q ↔ ¬ tcEval G (extendEnv u ρ) (tcBase G) P) :
    tcEval G ρ (tcBase G) (cardEqF a P Q countVars) ↔
      tupleVal (ρ ∘ countVars) =
        prefixCard (fun u : Fin a → Fin G.1 =>
          tcEval G (extendEnv u ρ) (tcBase G) P) (G.1 ^ a) := by
  let A := (a + 1) + (a + 1)
  let pred : (Fin a → Fin G.1) → Prop := fun u => tcEval G (extendEnv u ρ) (tcBase G) P
  have hpowLt : G.1 ^ a < G.1 ^ (a + 1) := Nat.pow_lt_pow_right h2 (Nat.lt_succ_self a)
  have hstep : ∀ (z0 z1 : Fin G.1) (s t : Fin A → Fin G.1),
      tcEval G (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) (tcBase G) (cardEqStepF a P Q) ↔
        tupleVal (s ∘ Fin.castAdd (a + 1)) < G.1 ^ a ∧
        tupleVal (t ∘ Fin.castAdd (a + 1)) = tupleVal (s ∘ Fin.castAdd (a + 1)) + 1 ∧
        ((tupleVal (t ∘ Fin.natAdd (a + 1)) = tupleVal (s ∘ Fin.natAdd (a + 1)) ∧
            ¬ pred (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ)) ∨
          (tupleVal (t ∘ Fin.natAdd (a + 1)) = tupleVal (s ∘ Fin.natAdd (a + 1)) + 1 ∧
            pred (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ))) := by
    intro z0 z1 s t
    let renPQ : ℕ → ℕ := fun x => if x < a then 1 + x else 2 * A + 2 + (x - a)
    have hren : tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ renPQ =
        extendEnv (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) ρ := funext fun x => by
      simp only [Function.comp_apply, renPQ]
      by_cases hx : x < a
      · rw [ite_eq_left hx]
        have h1 := tcBodyEnv_left s t (consEnv z0 (consEnv z1 ρ)) ⟨1 + x, by omega⟩
        have h2' := extendEnv_lt (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) ρ ⟨x, hx⟩
        have hidx : (⟨1 + x, by omega⟩ : Fin A) = Fin.castAdd (a + 1) (⟨x, hx⟩ : Fin a).succ :=
          Fin.ext (by simp; omega)
        exact h1.trans ((congrArg s hidx).trans h2'.symm)
      · rw [ite_eq_right hx]
        have h1 : tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) (2 * A + (2 + (x - a))) =
            consEnv z0 (consEnv z1 ρ) (2 + (x - a)) := tcBodyEnv_outer _ _ _ _
        have h2' := extendEnv_add (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) ρ (x - a)
        rw [show (x - a) + a = x by omega] at h2'
        rw [show 2 * A + 2 + (x - a) = 2 * A + (2 + (x - a)) by omega, h1,
          show 2 + (x - a) = ((x - a) + 1) + 1 by omega, consEnv_succ, consEnv_succ]
        exact h2'.symm
    have h0 : tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) 0 = (s ∘ Fin.castAdd (a + 1)) 0 :=
      tcBodyEnv_left s t _ ⟨0, by omega⟩
    have hsu : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ fun i : Fin (a + 1) => i.val) =
        s ∘ Fin.castAdd (a + 1) :=
      funext fun i => tcBodyEnv_left s t _ (Fin.castAdd (a + 1) i)
    have htu : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ fun i : Fin (a + 1) => A + i.val) =
        t ∘ Fin.castAdd (a + 1) :=
      funext fun i => tcBodyEnv_right s t _ (Fin.castAdd (a + 1) i)
    have hsc : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
        fun i : Fin (a + 1) => (a + 1) + i.val) = s ∘ Fin.natAdd (a + 1) :=
      funext fun i => tcBodyEnv_left s t _ (Fin.natAdd (a + 1) i)
    have htc : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
        fun i : Fin (a + 1) => A + (a + 1) + i.val) = t ∘ Fin.natAdd (a + 1) :=
      funext fun i => by
        simp only [Function.comp_apply, show A + (a + 1) + i.val = A + ((a + 1) + i.val) by omega]
        exact tcBodyEnv_right s t _ (Fin.natAdd (a + 1) i)
    dsimp only [A, renPQ] at hren htu htc
    simp only [cardEqStepF, tcEval_and, tcEval_or, tcEval_isMinF, tcEval_tupleSuccF,
      tcEval_tupleEqF, tcEval_rename, hren, hcompl, h0, hsu, htu, hsc, htc,
      ← tupleVal_lt_pow_iff, pred]
    refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr (and_congr eq_comm Iff.rfl) Iff.rfl))
  have hL : ∀ u v : Fin (a + 1) → Fin G.1, Fin.append u v ∘ Fin.castAdd (a + 1) = u :=
    fun u v => funext (Fin.append_left u v)
  have hR : ∀ u v : Fin (a + 1) → Fin G.1, Fin.append u v ∘ Fin.natAdd (a + 1) = v :=
    fun u v => funext (Fin.append_right u v)
  have hstartEnd : ∀ (z0 z1 : Fin G.1) (hz0 : z0.val = 0) (hz1 : z1.val = 1),
      (fun i : Fin A => consEnv z0 (consEnv z1 ρ)
        (Fin.append (fun _ : Fin (a + 1) => 0) (fun _ : Fin (a + 1) => 0) i)) =
        Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 (a + 1) (by omega)) ∧
      (fun i : Fin A => consEnv z0 (consEnv z1 ρ)
        (Fin.append (fun j : Fin (a + 1) => if j.val = 0 then 1 else 0)
          (fun j : Fin (a + 1) => countVars j + 2) i)) =
        Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) (G.1 ^ a)) (ρ ∘ countVars) := by
    intro z0 z1 hz0 hz1
    have h0' : z0 = ⟨0, by omega⟩ := Fin.ext hz0
    have h1' : z1 = ⟨1, by omega⟩ := Fin.ext hz1
    rw [h0', h1']
    constructor
    · funext i
      exact Fin.addCases
        (fun _ => by simp only [Fin.append_left]; rfl)
        (fun _ => by simp only [Fin.append_right]; rfl) i
    · funext i
      exact Fin.addCases
        (fun j => by simp only [Fin.append_left]; exact congrFun (powTuple_eq_ofNatTuple h2 ρ) j)
        (fun j => by
          simp only [Fin.append_right, show countVars j + 2 = (countVars j + 1) + 1 by omega,
            consEnv_succ, Function.comp_apply]) i
  simp only [cardEqF, tcEval_exists, tcEval_and, tcEval_isMinF, tcEval_isConstF, tcEval_tcTuples,
    consEnv_zero, consEnv_succ]
  constructor
  · rintro ⟨z1, z0, hz0, hz1, hreach⟩
    obtain ⟨hS, hE⟩ := hstartEnd z0 z1 hz0 hz1
    rw [hS, hE] at hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) (tcBase G)
            (cardEqStepF a P Q))
          (Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 (a + 1) (by omega))) v →
        tupleVal (v ∘ Fin.natAdd (a + 1)) =
          prefixCard pred (tupleVal (v ∘ Fin.castAdd (a + 1))) := by
      intro v hr
      induction hr with
      | refl =>
        rw [hL, hR]
        have hz : tupleVal (minTuple G.1 (a + 1) (by omega)) = 0 :=
          (tupleVal_eq_zero_iff _).mpr fun _ => rfl
        rw [hz, prefixCard_zero]
      | @tail s t _ hst ih =>
        obtain ⟨hult, husucc, hc⟩ := (hstep z0 z1 s t).mp hst
        rw [husucc, prefixCard_succ (by omega) pred hult]
        have hbot : (fun i : Fin a => (s ∘ Fin.castAdd (a + 1)) i.succ) =
            ofNatTuple (by omega : 0 < G.1) a (tupleVal (s ∘ Fin.castAdd (a + 1))) := by
          apply tupleVal_injective
          rw [tupleVal_ofNatTuple _ a _ hult]
          have h0' := (tupleVal_lt_pow_iff (s ∘ Fin.castAdd (a + 1))).mp hult
          have hfs := tupleVal_fin_succ (s ∘ Fin.castAdd (a + 1))
          rw [h0', Nat.zero_mul, Nat.zero_add] at hfs
          exact hfs.symm
        rcases hc with ⟨hstay, hnp⟩ | ⟨hinc, hp⟩
        · rw [hbot] at hnp; rw [ite_eq_right hnp]; omega
        · rw [hbot] at hp; rw [ite_eq_left hp]; omega
    have hres := hinv _ hreach
    rw [hL, hR, tupleVal_ofNatTuple _ (a + 1) _ hpowLt] at hres
    exact hres
  · intro heq
    refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, rfl, rfl, ?_⟩
    obtain ⟨hS, hE⟩ := hstartEnd ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    rw [hS, hE]
    have hbuild : ∀ k ≤ G.1 ^ a,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv ⟨0, by omega⟩ (consEnv ⟨1, by omega⟩ ρ)))
            (tcBase G) (cardEqStepF a P Q))
          (Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 (a + 1) (by omega)))
          (Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) k)
            (ofNatTuple (by omega : 0 < G.1) (a + 1) (prefixCard pred k))) := by
      intro k hk
      induction k with
      | zero =>
        rw [prefixCard_zero]
        have hz : ofNatTuple (by omega : 0 < G.1) (a + 1) 0 = minTuple G.1 (a + 1) (by omega) :=
          tupleVal_injective (by
            rw [tupleVal_ofNatTuple _ _ _ (Nat.pow_pos (by omega))]
            exact ((tupleVal_eq_zero_iff _).mpr fun _ => rfl).symm)
        rw [hz]
      | succ k ih =>
        have hklt : k < G.1 ^ a := by omega
        refine Relation.ReflTransGen.tail (ih (by omega)) ((hstep _ _ _ _).mpr ?_)
        rw [hL, hR, hL, hR,
          tupleVal_ofNatTuple _ (a + 1) k (lt_trans hklt hpowLt),
          tupleVal_ofNatTuple _ (a + 1) (k + 1) (lt_of_le_of_lt hk hpowLt),
          tupleVal_ofNatTuple _ (a + 1) (prefixCard pred k)
            (lt_of_le_of_lt (prefixCard_le_pow pred k) hpowLt),
          tupleVal_ofNatTuple _ (a + 1) (prefixCard pred (k + 1))
            (lt_of_le_of_lt (prefixCard_le_pow pred (k + 1)) hpowLt)]
        have hbot : (fun i : Fin a =>
            ofNatTuple (by omega : 0 < G.1) (a + 1) k i.succ) =
            ofNatTuple (by omega : 0 < G.1) a k := by
          apply tupleVal_injective
          rw [tupleVal_ofNatTuple _ a _ hklt]
          have h0' := (tupleVal_lt_pow_iff (ofNatTuple (by omega : 0 < G.1) (a + 1) k)).mp
            (by rw [tupleVal_ofNatTuple _ (a + 1) _ (lt_trans hklt hpowLt)]; exact hklt)
          have hfs := tupleVal_fin_succ (ofNatTuple (by omega : 0 < G.1) (a + 1) k)
          rw [tupleVal_ofNatTuple _ (a + 1) _ (lt_trans hklt hpowLt), h0',
            Nat.zero_mul, Nat.zero_add] at hfs
          exact hfs.symm
        rw [prefixCard_succ (by omega) pred hklt, hbot]
        by_cases hp : pred (ofNatTuple (by omega : 0 < G.1) a k)
        · exact ⟨hklt, rfl, Or.inr ⟨by rw [ite_eq_left hp], hp⟩⟩
        · exact ⟨hklt, rfl, Or.inl ⟨by rw [ite_eq_right hp]; omega, hp⟩⟩
    have hfin := hbuild (G.1 ^ a) le_rfl
    have hcEq : ofNatTuple (by omega : 0 < G.1) (a + 1) (prefixCard pred (G.1 ^ a)) =
        ρ ∘ countVars := tupleVal_injective (by
      rw [← heq, tupleVal_ofNatTuple _ _ _ (tupleVal_lt _)])
    rwa [hcEq] at hfin

end CountingSweeps

-- Immerman-Szelepcsenyi inductive counting in `PosTC`, proving `HasSingleTC.not`.

section InductiveCounting

def reachLeStepF (a : ℕ) (ψ : TCFO) : TCFO :=
  let A := (a + 1) + a
  let renψ : ℕ → ℕ := fun x =>
    if x < a then (a + 1) + x
    else if x < 2 * a then A + (a + 1) + (x - a)
    else 2 * A + 1 + (x - 2 * a)
  .and (tupleSuccF (fun i : Fin (a + 1) => i.val) (fun i : Fin (a + 1) => A + i.val))
    (.or
      (tupleEqF (fun i : Fin a => (a + 1) + i.val) (fun i : Fin a => A + (a + 1) + i.val))
      (rename renψ ψ))

-- `reachLeF a ψ dVars vVars`: `RelatesWithinSteps (E_ψ) 0̄ vVars (tupleVal dVars)`.
def reachLeF (a : ℕ) (ψ : TCFO) (dVars : Fin (a + 1) → ℕ) (vVars : Fin a → ℕ) : TCFO :=
  let A := (a + 1) + a
  .exists (.and (isMinF 0)
    (tcTuples (a := A) (reachLeStepF a ψ)
      (Fin.append (fun _ : Fin (a + 1) => 0) (fun _ : Fin a => 0))
      (Fin.append (fun i : Fin (a + 1) => dVars i + 1) (fun i : Fin a => vVars i + 1))))

theorem posTC_reachLeF {a : ℕ} {ψ : TCFO} (hfo : IsFO ψ)
    (dVars : Fin (a + 1) → ℕ) (vVars : Fin a → ℕ) :
    PosTC (reachLeF a ψ dVars vVars) :=
  .exists (.and (.fo (isFO_isMinF _))
    (posTC_tcTuples (.and (.fo (isFO_tupleSuccF _ _))
      (.or (.fo (isFO_tupleEqF _ _)) (.fo (isFO_rename hfo))))))

theorem tcEval_reachLeF {a : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (ψ : TCFO) (dVars : Fin (a + 1) → ℕ) (vVars : Fin a → ℕ) :
    tcEval G ρ (tcBase G) (reachLeF a ψ dVars vVars) ↔
      Relation.RelatesWithinSteps
        (fun s t : Fin a → Fin G.1 => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
        (minTuple G.1 a (by omega)) (ρ ∘ vVars) (tupleVal (ρ ∘ dVars)) := by
  let A := (a + 1) + a
  let E : (Fin a → Fin G.1) → (Fin a → Fin G.1) → Prop :=
    fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ
  have hstep : ∀ (z0 : Fin G.1) (s t : Fin A → Fin G.1),
      tcEval G (tcBodyEnv s t (consEnv z0 ρ)) (tcBase G) (reachLeStepF a ψ) ↔
        tupleVal (t ∘ Fin.castAdd a) = tupleVal (s ∘ Fin.castAdd a) + 1 ∧
        (s ∘ Fin.natAdd (a + 1) = t ∘ Fin.natAdd (a + 1) ∨
          E (s ∘ Fin.natAdd (a + 1)) (t ∘ Fin.natAdd (a + 1))) := by
    intro z0 s t
    let renψ : ℕ → ℕ := fun x =>
      if x < a then (a + 1) + x
      else if x < 2 * a then A + (a + 1) + (x - a)
      else 2 * A + 1 + (x - 2 * a)
    have hren : tcBodyEnv s t (consEnv z0 ρ) ∘ renψ =
        tcBodyEnv (s ∘ Fin.natAdd (a + 1)) (t ∘ Fin.natAdd (a + 1)) ρ := funext fun x => by
      simp only [Function.comp_apply, renψ]
      by_cases hx1 : x < a
      · rw [ite_eq_left hx1]
        have h1' := tcBodyEnv_left s t (consEnv z0 ρ) (Fin.natAdd (a + 1) ⟨x, hx1⟩)
        have h2' := tcBodyEnv_left (s ∘ Fin.natAdd (a + 1)) (t ∘ Fin.natAdd (a + 1)) ρ ⟨x, hx1⟩
        exact h1'.trans h2'.symm
      · rw [ite_eq_right hx1]
        by_cases hx2 : x < 2 * a
        · rw [ite_eq_left hx2]
          have h1' : tcBodyEnv s t (consEnv z0 ρ) (A + ((a + 1) + (x - a))) =
              t (Fin.natAdd (a + 1) ⟨x - a, by omega⟩) :=
            tcBodyEnv_right s t _ (Fin.natAdd (a + 1) ⟨x - a, by omega⟩)
          have h2' : tcBodyEnv (s ∘ Fin.natAdd (a + 1)) (t ∘ Fin.natAdd (a + 1)) ρ (a + (x - a)) =
              t (Fin.natAdd (a + 1) ⟨x - a, by omega⟩) :=
            tcBodyEnv_right (s ∘ Fin.natAdd (a + 1)) (t ∘ Fin.natAdd (a + 1)) ρ ⟨x - a, by omega⟩
          rw [show a + (x - a) = x by omega] at h2'
          rw [show A + (a + 1) + (x - a) = A + ((a + 1) + (x - a)) by omega, h1', h2']
        · rw [ite_eq_right hx2]
          have h1' : tcBodyEnv s t (consEnv z0 ρ) (2 * A + ((x - 2 * a) + 1)) =
              consEnv z0 ρ ((x - 2 * a) + 1) := tcBodyEnv_outer _ _ _ _
          have h2' := tcBodyEnv_outer (s ∘ Fin.natAdd (a + 1)) (t ∘ Fin.natAdd (a + 1)) ρ
            (x - 2 * a)
          rw [show 2 * a + (x - 2 * a) = x by omega] at h2'
          rw [show 2 * A + 1 + (x - 2 * a) = 2 * A + ((x - 2 * a) + 1) by omega, h1',
            consEnv_succ, h2']
    have hsd : (tcBodyEnv s t (consEnv z0 ρ) ∘ fun i : Fin (a + 1) => i.val) =
        s ∘ Fin.castAdd a := funext fun i => tcBodyEnv_left s t _ (Fin.castAdd a i)
    have htd : (tcBodyEnv s t (consEnv z0 ρ) ∘ fun i : Fin (a + 1) => A + i.val) =
        t ∘ Fin.castAdd a := funext fun i => tcBodyEnv_right s t _ (Fin.castAdd a i)
    have hsv : (tcBodyEnv s t (consEnv z0 ρ) ∘ fun i : Fin a => (a + 1) + i.val) =
        s ∘ Fin.natAdd (a + 1) := funext fun i => tcBodyEnv_left s t _ (Fin.natAdd (a + 1) i)
    have htv : (tcBodyEnv s t (consEnv z0 ρ) ∘ fun i : Fin a => A + (a + 1) + i.val) =
        t ∘ Fin.natAdd (a + 1) := funext fun i => by
      simp only [Function.comp_apply, show A + (a + 1) + i.val = A + ((a + 1) + i.val) by omega]
      exact tcBodyEnv_right s t _ (Fin.natAdd (a + 1) i)
    dsimp only [A, renψ] at hren htd htv
    simp only [reachLeStepF, tcEval_and, tcEval_or, tcEval_tupleSuccF, tcEval_tupleEqF,
      tcEval_rename, hren, hsd, htd, hsv, htv, tupleVal_injective.eq_iff, E]
  have hL : ∀ (u : Fin (a + 1) → Fin G.1) (v : Fin a → Fin G.1),
      Fin.append u v ∘ Fin.castAdd a = u := fun u v => funext (Fin.append_left u v)
  have hR : ∀ (u : Fin (a + 1) → Fin G.1) (v : Fin a → Fin G.1),
      Fin.append u v ∘ Fin.natAdd (a + 1) = v := fun u v => funext (Fin.append_right u v)
  have hSE : ∀ (z0 : Fin G.1) (hz0 : z0.val = 0),
      (fun i : Fin A => consEnv z0 ρ
        (Fin.append (fun _ : Fin (a + 1) => 0) (fun _ : Fin a => 0) i)) =
        Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 a (by omega)) ∧
      (fun i : Fin A => consEnv z0 ρ
        (Fin.append (fun j : Fin (a + 1) => dVars j + 1) (fun j : Fin a => vVars j + 1) i)) =
        Fin.append (ρ ∘ dVars) (ρ ∘ vVars) := by
    intro z0 hz0
    have h0' : z0 = ⟨0, by omega⟩ := Fin.ext hz0
    rw [h0']
    constructor
    · funext i; exact Fin.addCases (fun _ => by simp [minTuple]) (fun _ => by simp [minTuple]) i
    · funext i; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  simp only [reachLeF, tcEval_exists, tcEval_and, tcEval_isMinF, tcEval_tcTuples, consEnv_zero]
  constructor
  · rintro ⟨z0, hz0, hreach⟩
    obtain ⟨hS, hE⟩ := hSE z0 hz0
    rw [hS, hE] at hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv z0 ρ)) (tcBase G) (reachLeStepF a ψ))
          (Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 a (by omega))) v →
        Relation.RelatesWithinSteps E (minTuple G.1 a (by omega))
          (v ∘ Fin.natAdd (a + 1)) (tupleVal (v ∘ Fin.castAdd a)) := by
      intro v hr
      induction hr with
      | refl =>
        rw [hL, hR]
        have hz : tupleVal (minTuple G.1 (a + 1) (by omega)) = 0 :=
          (tupleVal_eq_zero_iff _).mpr fun _ => rfl
        rw [hz]; exact Relation.RelatesWithinSteps.refl _
      | tail _ hst ih =>
        obtain ⟨hd, hv⟩ := (hstep z0 _ _).mp hst
        rw [hd, relatesWithinSteps_succ_iff]
        rcases hv with heq | hedge
        · exact Or.inl (heq ▸ ih)
        · exact Or.inr ⟨_, ih, hedge⟩
    have hres := hinv _ hreach
    rwa [hL, hR] at hres
  · intro hrl
    refine ⟨⟨0, by omega⟩, rfl, ?_⟩
    obtain ⟨hS, hE⟩ := hSE ⟨0, by omega⟩ rfl
    rw [hS, hE]
    have hbuild : ∀ (d : ℕ) (hd : d < G.1 ^ (a + 1)) (v : Fin a → Fin G.1),
        Relation.RelatesWithinSteps E (minTuple G.1 a (by omega)) v d →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv ⟨0, by omega⟩ ρ)) (tcBase G)
            (reachLeStepF a ψ))
          (Fin.append (minTuple G.1 (a + 1) (by omega)) (minTuple G.1 a (by omega)))
          (Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) d) v) := by
      intro d
      induction d with
      | zero =>
        intro hd v hv
        have hv' : v = minTuple G.1 a (by omega) := (Relation.RelatesWithinSteps.zero hv).symm
        subst hv'
        have hz : ofNatTuple (by omega : 0 < G.1) (a + 1) 0 = minTuple G.1 (a + 1) (by omega) :=
          tupleVal_injective (by
            rw [tupleVal_ofNatTuple _ _ _ hd]
            exact ((tupleVal_eq_zero_iff _).mpr fun _ => rfl).symm)
        rw [hz]
      | succ d ih =>
        intro hd v hv
        rcases relatesWithinSteps_succ_iff.mp hv with hstay | ⟨u, hu, huv⟩
        · refine Relation.ReflTransGen.tail (ih (by omega) v hstay) ((hstep _ _ _).mpr ?_)
          rw [hL, hR, hL, hR,
            tupleVal_ofNatTuple _ (a + 1) d (by omega),
            tupleVal_ofNatTuple _ (a + 1) (d + 1) hd]
          exact ⟨rfl, Or.inl rfl⟩
        · refine Relation.ReflTransGen.tail (ih (by omega) u hu) ((hstep _ _ _).mpr ?_)
          rw [hL, hR, hL, hR,
            tupleVal_ofNatTuple _ (a + 1) d (by omega),
            tupleVal_ofNatTuple _ (a + 1) (d + 1) hd]
          exact ⟨rfl, Or.inr huv⟩
    have hfin := hbuild (tupleVal (ρ ∘ dVars)) (tupleVal_lt _) (ρ ∘ vVars) hrl
    have hdEq : ofNatTuple (by omega : 0 < G.1) (a + 1) (tupleVal (ρ ∘ dVars)) = ρ ∘ dVars :=
      tupleVal_injective (tupleVal_ofNatTuple _ _ _ (tupleVal_lt _))
    rwa [hdEq] at hfin

-- Subset-cardinality certificate directly on `prefixCard`.
open Classical in
private theorem prefixCard_le_iff_forall {n a : ℕ} (R F : (Fin a → Fin n) → Prop) :
    prefixCard R (n ^ a) ≤ prefixCard (fun u => R u ∧ F u) (n ^ a) ↔
    ∀ u, R u → F u := by
  rw [prefixCard_pow, prefixCard_pow]
  constructor
  · intro hle u hu
    have hsub : (Finset.univ.filter fun x : Fin a → Fin n => R x ∧ F x) ⊆
        Finset.univ.filter R := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    have hle' : (Finset.univ.filter R).card ≤
        (Finset.univ.filter fun x : Fin a → Fin n => R x ∧ F x).card := by convert hle
    have heq := Finset.eq_of_subset_of_card_le hsub hle'
    have hmem : u ∈ Finset.univ.filter (fun x : Fin a → Fin n => R x ∧ F x) := by
      rw [heq]; simp [hu]
    exact (Finset.mem_filter.mp hmem).2.2
  · intro hall
    apply le_of_eq
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h, hall u h⟩, fun h => h.1⟩

-- Exact reachability count at distance `d`: `reachCard = |{u | RelatesWithinSteps E 0̄ u d}|`.
noncomputable def reachCard (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (a : ℕ) (ψ : TCFO) (d : ℕ) : ℕ :=
  prefixCard (fun u : Fin a → Fin G.1 =>
    Relation.RelatesWithinSteps (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
      (minTuple G.1 a (by omega)) u d) (G.1 ^ a)

private theorem reachCard_zero (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (a : ℕ) (ψ : TCFO) : reachCard G h2 ρ a ψ 0 = 1 := by
  classical
  unfold reachCard
  rw [prefixCard_pow]
  have hfilt : (Finset.univ.filter fun u : Fin a → Fin G.1 =>
      Relation.RelatesWithinSteps (fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ)
        (minTuple G.1 a (by omega)) u 0) = {minTuple G.1 a (by omega)} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton, Relation.RelatesWithinSteps.zero_iff]
    exact ⟨fun h => h.2.symm, fun h => ⟨Finset.mem_univ _, h.symm⟩⟩
  rw [hfilt, Finset.card_singleton]

-- Shift only variables `≥ m` by `k`, leaving bound variables `< m` fixed.
def shiftOuter (m k : ℕ) (φ : TCFO) : TCFO :=
  rename (liftVar m (· + k)) φ

theorem isFO_shiftOuter {m k : ℕ} {φ : TCFO} (h : IsFO φ) : IsFO (shiftOuter m k φ) :=
  isFO_rename h

private theorem tcBodyEnv_comp_shiftOuter {a k : ℕ} {α : Type*}
    (s t : Fin a → α) (ρ : ℕ → α) :
    tcBodyEnv s t ρ ∘ liftVar (2 * a) (· + k) = tcBodyEnv s t (fun j => ρ (j + k)) := by
  funext x
  simp only [Function.comp_apply, liftVar]
  by_cases hx : x < 2 * a
  · rw [ite_eq_left hx]
    by_cases hx1 : x < a
    · exact (tcBodyEnv_left s t ρ ⟨x, hx1⟩).trans (tcBodyEnv_left s t _ ⟨x, hx1⟩).symm
    · have h1 := tcBodyEnv_right s t ρ ⟨x - a, by omega⟩
      have h2 := tcBodyEnv_right s t (fun j => ρ (j + k)) ⟨x - a, by omega⟩
      rw [show a + (x - a) = x by omega] at h1 h2
      exact h1.trans h2.symm
  · rw [ite_eq_right hx]
    have h1 := tcBodyEnv_outer s t ρ (x - 2 * a + k)
    have h2 := tcBodyEnv_outer s t (fun j => ρ (j + k)) (x - 2 * a)
    rw [show 2 * a + (x - 2 * a) = x by omega] at h2
    rw [show x - 2 * a + k + 2 * a = 2 * a + (x - 2 * a + k) by omega, h1, h2]

-- `nextCountF a ψ dVars nVars nextVars`:
-- given `tupleVal nVars = reachCard d`, holds iff `tupleVal nextVars = reachCard (d + 1)`.
def nextCountF (a : ℕ) (ψ : TCFO) (dVars nVars nextVars : Fin (a + 1) → ℕ) : TCFO :=
  let renψU : ℕ → ℕ := fun x =>
    if x < a then x
    else if x < 2 * a then a + (x - a)
    else 2 * a + (x - 2 * a)
  let yesP : TCFO :=
    existsN a (.and
      (reachLeF a (shiftOuter (2 * a) (2 * a) ψ) (fun i => dVars i + 2 * a) (fun i => i.val))
      (.or (tupleEqF (fun i : Fin a => i.val) (fun i : Fin a => a + i.val))
        (rename renψU ψ)))
  let noBody : TCFO :=
    .and
      (reachLeF a (shiftOuter (2 * a) (2 * a) ψ) (fun i => dVars i + 2 * a) (fun i => i.val))
      (.and (.not (tupleEqF (fun i : Fin a => i.val) (fun i : Fin a => a + i.val)))
        (.not (rename renψU ψ)))
  let noQ : TCFO := cardGeF a noBody (fun i => nVars i + a)
  cardEqF a yesP noQ nextVars

theorem posTC_nextCountF {a : ℕ} {ψ : TCFO} (hfo : IsFO ψ)
    (dVars nVars nextVars : Fin (a + 1) → ℕ) :
    PosTC (nextCountF a ψ dVars nVars nextVars) := by
  unfold nextCountF
  apply posTC_cardEqF
  · exact posTC_existsN (.and (posTC_reachLeF (isFO_shiftOuter hfo) _ _)
      (.or (.fo (isFO_tupleEqF _ _)) (.fo (isFO_rename hfo))))
  · apply posTC_cardGeF
    exact .and (posTC_reachLeF (isFO_shiftOuter hfo) _ _)
      (.and (.fo (show IsFO (.not _) from isFO_tupleEqF _ _))
        (.fo (show IsFO (.not _) from isFO_rename hfo)))

theorem tcEval_nextCountF {a : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (ψ : TCFO) (dVars nVars nextVars : Fin (a + 1) → ℕ)
    (hNd : tupleVal (ρ ∘ nVars) = reachCard G h2 ρ a ψ (tupleVal (ρ ∘ dVars))) :
    tcEval G ρ (tcBase G) (nextCountF a ψ dVars nVars nextVars) ↔
      tupleVal (ρ ∘ nextVars) = reachCard G h2 ρ a ψ (tupleVal (ρ ∘ dVars) + 1) := by
  let E : (Fin a → Fin G.1) → (Fin a → Fin G.1) → Prop :=
    fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ
  let d := tupleVal (ρ ∘ dVars)
  let renψU : ℕ → ℕ := fun x =>
    if x < a then x
    else if x < 2 * a then a + (x - a)
    else 2 * a + (x - 2 * a)
  have hrenEnv : ∀ (u w : Fin a → Fin G.1),
      extendEnv u (extendEnv w ρ) ∘ renψU = tcBodyEnv u w ρ := fun u w => funext fun x => by
    simp only [Function.comp_apply, renψU]
    by_cases hx1 : x < a
    · rw [ite_eq_left hx1]
      exact (extendEnv_lt u _ ⟨x, hx1⟩).trans (tcBodyEnv_left u w ρ ⟨x, hx1⟩).symm
    · rw [ite_eq_right hx1]
      by_cases hx2 : x < 2 * a
      · rw [ite_eq_left hx2]
        have h1 : extendEnv u (extendEnv w ρ) (a + (x - a)) = extendEnv w ρ (x - a) :=
          extendEnv_add_left u _ (x - a)
        have h2' := extendEnv_lt w ρ ⟨x - a, by omega⟩
        have h3' := tcBodyEnv_right u w ρ ⟨x - a, by omega⟩
        rw [show a + (x - a) = x by omega] at h3'
        rw [h1, h2', h3']
      · rw [ite_eq_right hx2]
        have h3' := tcBodyEnv_outer u w ρ (x - 2 * a)
        rw [show 2 * a + (x - 2 * a) = x by omega] at h3'
        rw [show 2 * a + (x - 2 * a) = a + (a + (x - 2 * a)) by omega,
          extendEnv_add_left, extendEnv_add_left, h3']
  have hshiftStep : ∀ (u w : Fin a → Fin G.1),
      (fun s t : Fin a → Fin G.1 =>
        tcEval G (tcBodyEnv s t (extendEnv u (extendEnv w ρ))) (tcBase G)
          (shiftOuter (2 * a) (2 * a) ψ)) = E := fun u w => by
    funext s t
    simp only [shiftOuter, tcEval_rename, tcBodyEnv_comp_shiftOuter]
    have houter : (fun j => extendEnv u (extendEnv w ρ) (j + 2 * a)) = ρ := funext fun j => by
      rw [show j + 2 * a = (j + a) + a by omega, extendEnv_add, extendEnv_add]
    rw [houter]
  have hdComp : ∀ (u w : Fin a → Fin G.1),
      (extendEnv u (extendEnv w ρ) ∘ fun i : Fin (a + 1) => dVars i + 2 * a) = ρ ∘ dVars :=
    fun u w => funext fun i => by
      simp only [Function.comp_apply, show dVars i + 2 * a = (dVars i + a) + a by omega,
        extendEnv_add]
  have huComp : ∀ (u w : Fin a → Fin G.1),
      (extendEnv u (extendEnv w ρ) ∘ fun i : Fin a => i.val) = u :=
    fun u w => funext fun i => extendEnv_lt u _ i
  have hwComp : ∀ (u w : Fin a → Fin G.1),
      (extendEnv u (extendEnv w ρ) ∘ fun i : Fin a => a + i.val) = w :=
    fun u w => funext fun i => by
      simp only [Function.comp_apply, extendEnv_add_left, extendEnv_lt]
  have hyes : ∀ w : Fin a → Fin G.1,
      tcEval G (extendEnv w ρ) (tcBase G)
        (existsN a (.and
          (reachLeF a (shiftOuter (2 * a) (2 * a) ψ) (fun i => dVars i + 2 * a) (fun i => i.val))
          (.or (tupleEqF (fun i : Fin a => i.val) (fun i : Fin a => a + i.val))
            (rename renψU ψ)))) ↔
      Relation.RelatesWithinSteps E (minTuple G.1 a (by omega)) w (d + 1) := fun w => by
    simp only [tcEval_existsN, tcEval_and, tcEval_or, tcEval_reachLeF G h2, hshiftStep,
      hdComp, huComp, hwComp, tcEval_tupleEqF, tupleVal_injective.eq_iff, tcEval_rename, hrenEnv]
    rw [relatesWithinSteps_succ_iff]
    constructor
    · rintro ⟨u, hu, rfl | hedge⟩
      · exact Or.inl hu
      · exact Or.inr ⟨u, hu, hedge⟩
    · rintro (hstay | ⟨u, hu, hedge⟩)
      · exact ⟨w, hstay, Or.inl rfl⟩
      · exact ⟨u, hu, Or.inr hedge⟩
  have hno : ∀ w : Fin a → Fin G.1,
      tcEval G (extendEnv w ρ) (tcBase G)
        (cardGeF a
          (.and
            (reachLeF a (shiftOuter (2 * a) (2 * a) ψ) (fun i => dVars i + 2 * a) (fun i => i.val))
            (.and (.not (tupleEqF (fun i : Fin a => i.val) (fun i : Fin a => a + i.val)))
              (.not (rename renψU ψ))))
          (fun i => nVars i + a)) ↔
      ¬ Relation.RelatesWithinSteps E (minTuple G.1 a (by omega)) w (d + 1) := fun w => by
    rw [tcEval_cardGeF G h2]
    have hnComp : (extendEnv w ρ ∘ fun i : Fin (a + 1) => nVars i + a) = ρ ∘ nVars :=
      funext fun i => extendEnv_add w ρ (nVars i)
    rw [hnComp, hNd]
    have hpred : (fun u : Fin a → Fin G.1 =>
        tcEval G (extendEnv u (extendEnv w ρ)) (tcBase G)
          (.and
            (reachLeF a (shiftOuter (2 * a) (2 * a) ψ) (fun i => dVars i + 2 * a) (fun i => i.val))
            (.and (.not (tupleEqF (fun i : Fin a => i.val) (fun i : Fin a => a + i.val)))
              (.not (rename renψU ψ))))) =
        (fun u => Relation.RelatesWithinSteps E (minTuple G.1 a (by omega)) u d ∧
          (u ≠ w ∧ ¬ E u w)) := by
      funext u
      exact propext (by
        simp only [tcEval_and, tcEval_not, tcEval_reachLeF G h2, hshiftStep, hdComp, huComp,
          hwComp, tcEval_tupleEqF, tupleVal_injective.eq_iff, tcEval_rename, hrenEnv]; rfl)
    rw [hpred]
    unfold reachCard
    dsimp only [E, d]
    rw [prefixCard_le_iff_forall, relatesWithinSteps_succ_iff]
    constructor
    · intro hall hrl
      rcases hrl with hstay | ⟨u, hu, hedge⟩
      · exact (hall w hstay).1 rfl
      · exact (hall u hu).2 hedge
    · intro hnot u hu
      exact ⟨fun heq => hnot (Or.inl (heq ▸ hu)), fun hedge => hnot (Or.inr ⟨u, hu, hedge⟩)⟩
  unfold nextCountF
  rw [tcEval_cardEqF G h2 ρ _ _ nextVars (fun w => (hno w).trans (not_congr (hyes w)).symm)]
  have hpeq : (fun u : Fin a → Fin G.1 =>
      tcEval G (extendEnv u ρ) (tcBase G)
        (existsN a (.and
          (reachLeF a (shiftOuter (2 * a) (2 * a) ψ) (fun i => dVars i + 2 * a) (fun i => i.val))
          (.or (tupleEqF (fun i : Fin a => i.val) (fun i : Fin a => a + i.val))
            (rename renψU ψ))))) =
      (fun u => Relation.RelatesWithinSteps E (minTuple G.1 a (by omega)) u (d + 1)) :=
    funext fun u => propext (hyes u)
  rw [hpeq]
  rfl

-- `countReachF a ψ dVars nVars`: `tupleVal nVars = reachCard (tupleVal dVars)`.
def countReachStepF (a : ℕ) (ψ : TCFO) : TCFO :=
  let A := (a + 1) + (a + 1)
  .and (tupleSuccF (fun i : Fin (a + 1) => i.val) (fun i : Fin (a + 1) => A + i.val))
    (nextCountF a (shiftOuter (2 * a) (2 * A + 2) ψ)
      (fun i : Fin (a + 1) => i.val)
      (fun i : Fin (a + 1) => (a + 1) + i.val)
      (fun i : Fin (a + 1) => A + (a + 1) + i.val))

def countReachF (a : ℕ) (ψ : TCFO) (dVars nVars : Fin (a + 1) → ℕ) : TCFO :=
  let A := (a + 1) + (a + 1)
  .exists (.exists (.and (isMinF 0) (.and (isConstF 1 1)
    (tcTuples (a := A) (countReachStepF a ψ)
      (Fin.append (fun _ : Fin (a + 1) => 0) (fun i : Fin (a + 1) => if i.val = a then 1 else 0))
      (Fin.append (fun i : Fin (a + 1) => dVars i + 2) (fun i : Fin (a + 1) => nVars i + 2))))))

theorem posTC_countReachF {a : ℕ} {ψ : TCFO} (hfo : IsFO ψ)
    (dVars nVars : Fin (a + 1) → ℕ) : PosTC (countReachF a ψ dVars nVars) :=
  .exists (.exists (.and (.fo (isFO_isMinF _)) (.and (.fo (isFO_isConstF _ _))
    (posTC_tcTuples (.and (.fo (isFO_tupleSuccF _ _))
      (posTC_nextCountF (isFO_shiftOuter hfo) _ _ _))))))

theorem tcEval_countReachF {a : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (ψ : TCFO) (dVars nVars : Fin (a + 1) → ℕ) :
    tcEval G ρ (tcBase G) (countReachF a ψ dVars nVars) ↔
      tupleVal (ρ ∘ nVars) = reachCard G h2 ρ a ψ (tupleVal (ρ ∘ dVars)) := by
  let A := (a + 1) + (a + 1)
  have hpowLt : G.1 ^ a < G.1 ^ (a + 1) := Nat.pow_lt_pow_right h2 (Nat.lt_succ_self a)
  have h1lt : 1 < G.1 ^ (a + 1) := by
    have : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ (a + 1) ≤ G.1 ^ (a + 1) := Nat.pow_le_pow_left h2 _
    omega
  have hL : ∀ u v : Fin (a + 1) → Fin G.1, Fin.append u v ∘ Fin.castAdd (a + 1) = u :=
    fun u v => funext (Fin.append_left u v)
  have hR : ∀ u v : Fin (a + 1) → Fin G.1, Fin.append u v ∘ Fin.natAdd (a + 1) = v :=
    fun u v => funext (Fin.append_right u v)
  have honeTuple : (fun i : Fin (a + 1) =>
      consEnv (⟨0, by omega⟩ : Fin G.1) (consEnv (⟨1, by omega⟩ : Fin G.1) ρ)
        (if i.val = a then 1 else 0)) =
      ofNatTuple (by omega : 0 < G.1) (a + 1) 1 := by
    apply tupleVal_injective
    rw [tupleVal_ofNatTuple _ (a + 1) 1 h1lt]
    have hgen : ∀ m : ℕ,
        tupleVal (fun i : Fin (m + 1) =>
          (if i.val = m then ⟨1, by omega⟩ else ⟨0, by omega⟩ : Fin G.1)) = 1 := by
      intro m
      induction m with
      | zero => rw [tupleVal_one]; simp
      | succ m ih =>
        rw [tupleVal_fin_succ]
        have h0 : (if (0 : Fin (m + 2)).val = m + 1 then (⟨1, by omega⟩ : Fin G.1)
            else ⟨0, by omega⟩).val = 0 := by simp
        rw [h0, Nat.zero_mul, Nat.zero_add]
        simpa using ih
    convert hgen a using 2
    funext i; split_ifs <;> rfl
  have hSE : ∀ (z0 z1 : Fin G.1) (hz0 : z0.val = 0) (hz1 : z1.val = 1),
      (fun i : Fin A => consEnv z0 (consEnv z1 ρ)
        (Fin.append (fun _ : Fin (a + 1) => 0)
          (fun j : Fin (a + 1) => if j.val = a then 1 else 0) i)) =
        Fin.append (minTuple G.1 (a + 1) (by omega)) (ofNatTuple (by omega : 0 < G.1) (a + 1) 1) ∧
      (fun i : Fin A => consEnv z0 (consEnv z1 ρ)
        (Fin.append (fun j : Fin (a + 1) => dVars j + 2)
          (fun j : Fin (a + 1) => nVars j + 2) i)) =
        Fin.append (ρ ∘ dVars) (ρ ∘ nVars) := by
    intro z0 z1 hz0 hz1
    have h0' : z0 = ⟨0, by omega⟩ := Fin.ext hz0
    have h1' : z1 = ⟨1, by omega⟩ := Fin.ext hz1
    rw [h0', h1']
    constructor
    · funext i
      exact Fin.addCases
        (fun _ => by simp only [Fin.append_left]; rfl)
        (fun j => by simp only [Fin.append_right]; exact congrFun honeTuple j) i
    · funext i
      exact Fin.addCases
        (fun j => by
          simp only [Fin.append_left, show dVars j + 2 = (dVars j + 1) + 1 by omega,
            consEnv_succ, Function.comp_apply])
        (fun j => by
          simp only [Fin.append_right, show nVars j + 2 = (nVars j + 1) + 1 by omega,
            consEnv_succ, Function.comp_apply]) i
  have hstepCard : ∀ (z0 z1 : Fin G.1) (s t : Fin A → Fin G.1) (d : ℕ),
      reachCard G h2 (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) a
          (shiftOuter (2 * a) (2 * A + 2) ψ) d =
        reachCard G h2 ρ a ψ d := by
    intro z0 z1 s t d
    unfold reachCard
    congr 1; funext u
    have hEeq : (fun x y : Fin a → Fin G.1 =>
        tcEval G (tcBodyEnv x y (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)))) (tcBase G)
          (shiftOuter (2 * a) (2 * A + 2) ψ)) =
        (fun x y => tcEval G (tcBodyEnv x y ρ) (tcBase G) ψ) := by
      funext x y
      simp only [shiftOuter, tcEval_rename, tcBodyEnv_comp_shiftOuter]
      have houter : (fun j => tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) (j + (2 * A + 2))) = ρ :=
        funext fun j => by
          rw [show j + (2 * A + 2) = 2 * A + (j + 2) by omega, tcBodyEnv_outer,
            show j + 2 = (j + 1) + 1 by omega, consEnv_succ, consEnv_succ]
      rw [houter]
    rw [hEeq]
  have hstepIff : ∀ (z0 z1 : Fin G.1) (s t : Fin A → Fin G.1),
      tupleVal (s ∘ Fin.natAdd (a + 1)) =
          reachCard G h2 ρ a ψ (tupleVal (s ∘ Fin.castAdd (a + 1))) →
      (tcEval G (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) (tcBase G) (countReachStepF a ψ) ↔
        tupleVal (t ∘ Fin.castAdd (a + 1)) = tupleVal (s ∘ Fin.castAdd (a + 1)) + 1 ∧
        tupleVal (t ∘ Fin.natAdd (a + 1)) =
          reachCard G h2 ρ a ψ (tupleVal (s ∘ Fin.castAdd (a + 1)) + 1)) := by
    intro z0 z1 s t hNd
    have hsd : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ fun i : Fin (a + 1) => i.val) =
        s ∘ Fin.castAdd (a + 1) := funext fun i => tcBodyEnv_left s t _ (Fin.castAdd (a + 1) i)
    have htd : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘ fun i : Fin (a + 1) => A + i.val) =
        t ∘ Fin.castAdd (a + 1) := funext fun i => tcBodyEnv_right s t _ (Fin.castAdd (a + 1) i)
    have hsn : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
        fun i : Fin (a + 1) => (a + 1) + i.val) = s ∘ Fin.natAdd (a + 1) :=
      funext fun i => tcBodyEnv_left s t _ (Fin.natAdd (a + 1) i)
    have htn : (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
        fun i : Fin (a + 1) => A + (a + 1) + i.val) = t ∘ Fin.natAdd (a + 1) :=
      funext fun i => by
        simp only [Function.comp_apply, show A + (a + 1) + i.val = A + ((a + 1) + i.val) by omega]
        exact tcBodyEnv_right s t _ (Fin.natAdd (a + 1) i)
    have hNd' : tupleVal (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
          fun i : Fin (a + 1) => (a + 1) + i.val) =
        reachCard G h2 (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) a
          (shiftOuter (2 * a) (2 * ((a + 1) + (a + 1)) + 2) ψ)
          (tupleVal (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ)) ∘
            fun i : Fin (a + 1) => i.val)) := by
      rw [hsn, hsd, hstepCard]; exact hNd
    dsimp only [A] at htd htn hstepCard
    simp only [countReachStepF, tcEval_and, tcEval_tupleSuccF,
      tcEval_nextCountF G h2 _ _ _ _ _ hNd', hsd, htd, htn, hstepCard]
  simp only [countReachF, tcEval_exists, tcEval_and, tcEval_isMinF, tcEval_isConstF,
    tcEval_tcTuples, consEnv_zero, consEnv_succ]
  constructor
  · rintro ⟨z1, z0, hz0, hz1, hreach⟩
    obtain ⟨hS, hE⟩ := hSE z0 z1 hz0 hz1
    rw [hS, hE] at hreach
    have hinv : ∀ v : Fin A → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv z0 (consEnv z1 ρ))) (tcBase G)
            (countReachStepF a ψ))
          (Fin.append (minTuple G.1 (a + 1) (by omega))
            (ofNatTuple (by omega : 0 < G.1) (a + 1) 1)) v →
        tupleVal (v ∘ Fin.natAdd (a + 1)) =
          reachCard G h2 ρ a ψ (tupleVal (v ∘ Fin.castAdd (a + 1))) := by
      intro v hr
      induction hr with
      | refl =>
        rw [hL, hR]
        have hz : tupleVal (minTuple G.1 (a + 1) (by omega)) = 0 :=
          (tupleVal_eq_zero_iff _).mpr fun _ => rfl
        rw [hz, reachCard_zero, tupleVal_ofNatTuple _ _ 1 h1lt]
      | tail _ hst ih =>
        obtain ⟨hd, hn⟩ := (hstepIff z0 z1 _ _ ih).mp hst
        rw [hd, hn]
    have hres := hinv _ hreach
    rwa [hL, hR] at hres
  · intro heq
    refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, rfl, rfl, ?_⟩
    obtain ⟨hS, hE⟩ := hSE ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    rw [hS, hE]
    have hcardLt : ∀ d, reachCard G h2 ρ a ψ d < G.1 ^ (a + 1) := fun d =>
      lt_of_le_of_lt (prefixCard_le_pow _ _) hpowLt
    have hbuild : ∀ (d : ℕ) (hd : d < G.1 ^ (a + 1)),
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv ⟨0, by omega⟩ (consEnv ⟨1, by omega⟩ ρ)))
            (tcBase G) (countReachStepF a ψ))
          (Fin.append (minTuple G.1 (a + 1) (by omega))
            (ofNatTuple (by omega : 0 < G.1) (a + 1) 1))
          (Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) d)
            (ofNatTuple (by omega : 0 < G.1) (a + 1) (reachCard G h2 ρ a ψ d))) := by
      intro d
      induction d with
      | zero =>
        intro hd
        rw [reachCard_zero]
        have hz : ofNatTuple (by omega : 0 < G.1) (a + 1) 0 = minTuple G.1 (a + 1) (by omega) :=
          tupleVal_injective (by
            rw [tupleVal_ofNatTuple _ _ _ hd]
            exact ((tupleVal_eq_zero_iff _).mpr fun _ => rfl).symm)
        rw [hz]
      | succ d ih =>
        intro hd
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        have hNd : tupleVal (Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) d)
              (ofNatTuple (by omega : 0 < G.1) (a + 1) (reachCard G h2 ρ a ψ d)) ∘
              Fin.natAdd (a + 1)) =
            reachCard G h2 ρ a ψ (tupleVal (Fin.append (ofNatTuple (by omega : 0 < G.1) (a + 1) d)
              (ofNatTuple (by omega : 0 < G.1) (a + 1) (reachCard G h2 ρ a ψ d)) ∘
              Fin.castAdd (a + 1))) := by
          rw [hL, hR, tupleVal_ofNatTuple _ (a + 1) d (by omega),
            tupleVal_ofNatTuple _ (a + 1) _ (hcardLt d)]
        rw [hstepIff _ _ _ _ hNd]
        simp only [hL, hR,
          tupleVal_ofNatTuple (n := G.1) (by omega) (a + 1) d (by omega),
          tupleVal_ofNatTuple (n := G.1) (by omega) (a + 1) (d + 1) hd,
          tupleVal_ofNatTuple (n := G.1) (by omega) (a + 1) _ (hcardLt (d + 1))]
        exact ⟨trivial, trivial⟩
    have hfin := hbuild (tupleVal (ρ ∘ dVars)) (tupleVal_lt _)
    have hdEq : ofNatTuple (by omega : 0 < G.1) (a + 1) (tupleVal (ρ ∘ dVars)) = ρ ∘ dVars :=
      tupleVal_injective (tupleVal_ofNatTuple _ _ _ (tupleVal_lt _))
    have hnEq : ofNatTuple (by omega : 0 < G.1) (a + 1)
        (reachCard G h2 ρ a ψ (tupleVal (ρ ∘ dVars))) = ρ ∘ nVars :=
      tupleVal_injective (by rw [← heq, tupleVal_ofNatTuple _ _ _ (tupleVal_lt _)])
    rwa [hdEq, hnEq] at hfin

-- Negation of `StdReach G h2 ρ a ψ` expressed in `PosTC`, hence collapsing to `HasSingleTC`.
def negStdReachF (a : ℕ) (ψ : TCFO) : TCFO :=
  let dPow : Fin (a + 1) → ℕ := fun i => if i.val = 0 then a + 2 else a + 1
  let nVars : Fin (a + 1) → ℕ := fun i => i.val
  let body : TCFO :=
    .and
      (reachLeF a (shiftOuter (2 * a) (2 * a + 3) ψ) (fun i => dPow i + a) (fun i => i.val))
      (.not (tupleMaxF (fun i : Fin a => i.val)))
  .exists (.exists (.and (isMinF 0) (.and (isConstF 1 1)
    (existsN (a + 1) (.and
      (countReachF a (shiftOuter (2 * a) (a + 3) ψ) dPow nVars)
      (cardGeF a body nVars))))))

theorem posTC_negStdReachF {a : ℕ} {ψ : TCFO} (hfo : IsFO ψ) : PosTC (negStdReachF a ψ) := by
  unfold negStdReachF
  refine .exists (.exists (.and (.fo (isFO_isMinF _)) (.and (.fo (isFO_isConstF _ _))
    (posTC_existsN (.and (posTC_countReachF (isFO_shiftOuter hfo) _ _) ?_)))))
  apply posTC_cardGeF
  exact .and (posTC_reachLeF (isFO_shiftOuter hfo) _ _)
    (.fo (show IsFO (.not _) from isFO_tupleMaxF _))

theorem tcEval_negStdReachF {a : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (ψ : TCFO) :
    tcEval G ρ (tcBase G) (negStdReachF a ψ) ↔ ¬ StdReach G h2 ρ a ψ := by
  let E : (Fin a → Fin G.1) → (Fin a → Fin G.1) → Prop :=
    fun s t => tcEval G (tcBodyEnv s t ρ) (tcBase G) ψ
  have hpowLt : G.1 ^ a < G.1 ^ (a + 1) := Nat.pow_lt_pow_right h2 (Nat.lt_succ_self a)
  let baseEnv : ℕ → Fin G.1 :=
    consEnv (⟨0, by omega⟩ : Fin G.1) (consEnv (⟨1, by omega⟩ : Fin G.1) ρ)
  have hpowVal : ∀ (v : Fin (a + 1) → Fin G.1),
      tupleVal (extendEnv v baseEnv ∘
        fun i : Fin (a + 1) => if i.val = 0 then a + 2 else a + 1) = G.1 ^ a := fun v => by
    rw [tupleVal_fin_succ]
    have h0 : (extendEnv v baseEnv (a + 2)).val = 1 := by
      have := extendEnv_add v baseEnv 1
      rw [show 1 + (a + 1) = a + 2 by omega] at this
      rw [this]; rfl
    have htail : tupleVal (fun i : Fin a =>
        extendEnv v baseEnv (if i.succ.val = 0 then a + 2 else a + 1)) = 0 := by
      rw [tupleVal_eq_zero_iff]
      intro i
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
      have := extendEnv_add v baseEnv 0
      rw [Nat.zero_add] at this
      rw [this]; rfl
    change (extendEnv v baseEnv (a + 2)).val * G.1 ^ a +
      tupleVal (fun i : Fin a => extendEnv v baseEnv (if i.succ.val = 0 then a + 2 else a + 1)) =
      G.1 ^ a
    rw [h0, htail, Nat.one_mul, Nat.add_zero]
  have hcardEq : ∀ (v : Fin (a + 1) → Fin G.1),
      reachCard G h2 (extendEnv v baseEnv) a (shiftOuter (2 * a) (a + 3) ψ) (G.1 ^ a) =
        reachCard G h2 ρ a ψ (G.1 ^ a) := fun v => by
    unfold reachCard
    congr 1; funext u
    have hEeq : (fun x y : Fin a → Fin G.1 =>
        tcEval G (tcBodyEnv x y (extendEnv v baseEnv))
          (tcBase G) (shiftOuter (2 * a) (a + 3) ψ)) = E := by
      funext x y
      simp only [shiftOuter, tcEval_rename, tcBodyEnv_comp_shiftOuter]
      have houter : (fun j => extendEnv v baseEnv (j + (a + 3))) = ρ := funext fun j => by
        have h1 := extendEnv_add v baseEnv (j + 2)
        rw [show j + 2 + (a + 1) = j + (a + 3) by omega] at h1
        rw [h1]; rfl
      rw [houter]
    rw [hEeq]
  have hbodyEq : ∀ (v : Fin (a + 1) → Fin G.1),
      (fun u : Fin a → Fin G.1 =>
        tcEval G (extendEnv u (extendEnv v baseEnv)) (tcBase G)
          (.and
            (reachLeF a (shiftOuter (2 * a) (2 * a + 3) ψ)
              (fun i => (if i.val = 0 then a + 2 else a + 1) + a) (fun i => i.val))
            (.not (tupleMaxF (fun i : Fin a => i.val))))) =
      (fun u => Relation.RelatesWithinSteps E (minTuple G.1 a (by omega)) u (G.1 ^ a) ∧
        u ≠ maxTuple G.1 a (by omega)) := fun v => by
    funext u
    have hEeq : (fun x y : Fin a → Fin G.1 =>
        tcEval G (tcBodyEnv x y (extendEnv u (extendEnv v baseEnv)))
          (tcBase G) (shiftOuter (2 * a) (2 * a + 3) ψ)) = E := by
      funext x y
      simp only [shiftOuter, tcEval_rename, tcBodyEnv_comp_shiftOuter]
      have houter : (fun j => extendEnv u (extendEnv v baseEnv) (j + (2 * a + 3))) = ρ :=
        funext fun j => by
          have h1 := extendEnv_add u (extendEnv v baseEnv) (j + (a + 3))
          rw [show j + (a + 3) + a = j + (2 * a + 3) by omega] at h1
          have h2' := extendEnv_add v baseEnv (j + 2)
          rw [show j + 2 + (a + 1) = j + (a + 3) by omega] at h2'
          rw [h1, h2']; rfl
      rw [houter]
    have hdComp : (extendEnv u (extendEnv v baseEnv) ∘
        fun i : Fin (a + 1) => (if i.val = 0 then a + 2 else a + 1) + a) =
        (extendEnv v baseEnv ∘ fun i : Fin (a + 1) => if i.val = 0 then a + 2 else a + 1) :=
      funext fun i => extendEnv_add u _ _
    have huComp : (extendEnv u (extendEnv v baseEnv) ∘ fun i : Fin a => i.val) = u :=
      funext fun i => extendEnv_lt u _ i
    exact propext (by
      simp only [tcEval_and, tcEval_not, tcEval_reachLeF G h2, hEeq, hdComp, hpowVal, huComp,
        tcEval_tupleMaxF_eq_maxTuple G (by omega)])
  have hreachEquiv : StdReach G h2 ρ a ψ ↔
      Relation.RelatesWithinSteps E (minTuple G.1 a (by omega))
        (maxTuple G.1 a (by omega)) (G.1 ^ a) := by
    constructor
    · intro hr
      have hc := relatesWithinSteps_card_of_reflTransGen hr
      simpa using hc
    · rintro ⟨_, _, hstep⟩
      exact hstep.reflTransGen
  rw [hreachEquiv]
  simp only [negStdReachF, tcEval_exists, tcEval_and, tcEval_isMinF, tcEval_isConstF,
    tcEval_existsN, consEnv_zero, consEnv_succ]
  constructor
  · rintro ⟨z1, z0, hz0, hz1, v, hcnt, hge⟩
    have h0' : z0 = ⟨0, by omega⟩ := Fin.ext hz0
    have h1' : z1 = ⟨1, by omega⟩ := Fin.ext hz1
    rw [h0', h1'] at hcnt hge
    change tcEval G (extendEnv v baseEnv) (tcBase G) _ at hcnt hge
    rw [tcEval_countReachF G h2, hpowVal, hcardEq] at hcnt
    rw [tcEval_cardGeF G h2, hbodyEq] at hge
    have hvComp : (extendEnv v baseEnv ∘ fun i : Fin (a + 1) => i.val) = v :=
      funext fun i => extendEnv_lt v _ i
    rw [hvComp] at hcnt hge
    rw [hcnt] at hge
    unfold reachCard at hge
    dsimp only [E] at hge
    rw [prefixCard_le_iff_forall] at hge
    intro hmax
    exact hge (maxTuple G.1 a (by omega)) hmax rfl
  · intro hnot
    have hcardLt : reachCard G h2 ρ a ψ (G.1 ^ a) < G.1 ^ (a + 1) :=
      lt_of_le_of_lt (prefixCard_le_pow _ _) hpowLt
    let v := ofNatTuple (by omega : 0 < G.1) (a + 1) (reachCard G h2 ρ a ψ (G.1 ^ a))
    refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, rfl, rfl, v, ?_, ?_⟩
    · change tcEval G (extendEnv v baseEnv) (tcBase G) _
      rw [tcEval_countReachF G h2, hpowVal, hcardEq]
      have hvComp : (extendEnv v baseEnv ∘ fun i : Fin (a + 1) => i.val) = v :=
        funext fun i => extendEnv_lt v _ i
      rw [hvComp, tupleVal_ofNatTuple _ (a + 1) _ hcardLt]
    · change tcEval G (extendEnv v baseEnv) (tcBase G) _
      rw [tcEval_cardGeF G h2, hbodyEq]
      have hvComp : (extendEnv v baseEnv ∘ fun i : Fin (a + 1) => i.val) = v :=
        funext fun i => extendEnv_lt v _ i
      rw [hvComp, tupleVal_ofNatTuple _ (a + 1) _ hcardLt]
      unfold reachCard
      dsimp only [E]
      rw [prefixCard_le_iff_forall]
      intro u hu heq
      exact hnot (heq ▸ hu)

theorem hasSingleTC_not {φ : TCFO} (h : HasSingleTC φ) : HasSingleTC (.not φ) := by
  obtain ⟨a, ψ, -, hfo, hev⟩ := h
  obtain ⟨a', ψ', ha', hfo', hev'⟩ := hasSingleTC_of_posTC (posTC_negStdReachF (a := a) hfo)
  refine ⟨a', ψ', ha', hfo', fun G h2 ρ => ?_⟩
  rw [tcEval_not, hev G h2 ρ, ← tcEval_negStdReachF G h2 ρ ψ, hev' G h2 ρ]

end InductiveCounting

-- Every `TCFO` formula admits an equivalent single-`TC` formula over an `IsFO` body on `2 ≤ G.1`.

theorem hasSingleTC_of_tcfo (φ : TCFO) : HasSingleTC φ := by
  induction φ with
  | eq a b => exact hasSingleTC_fo trivial
  | rel i args => exact hasSingleTC_fo trivial
  | not _ ih => exact hasSingleTC_not ih
  | and _ _ ih1 ih2 => exact hasSingleTC_and ih1 ih2
  | or _ _ ih1 ih2 => exact hasSingleTC_or ih1 ih2
  | «exists» _ ih => exact hasSingleTC_exists ih
  | tc _ xs ys ih => exact hasSingleTC_tc ih xs ys

theorem exists_normal_form (φ : TCFO) :
    ∃ (a : ℕ) (ψ : TCFO), 0 < a ∧ IsFO ψ ∧
      ∀ (G : TCOrderedGraph) (h2 : 2 ≤ G.1),
        tcSat G (by omega) φ ↔
          StdReach G h2 (fun _ => ⟨0, by omega⟩) a ψ := by
  obtain ⟨a, ψ, ha, hfo, hev⟩ := hasSingleTC_of_tcfo φ
  exact ⟨a, ψ, ha, hfo, fun G h2 => hev G h2 (fun _ => ⟨0, by omega⟩)⟩

end Cslib.Complexity.FOTC.Internal
