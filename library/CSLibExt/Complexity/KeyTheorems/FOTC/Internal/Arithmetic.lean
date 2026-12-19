/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTCDefs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

/-! # First-order combinators and base-n tuple arithmetic for FO + TC -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Pure first-order fragment (no transitive-closure operator).
def IsFO : TCFO → Prop
  | .eq _ _ => True
  | .rel _ _ => True
  | .not φ => IsFO φ
  | .and φ ψ => IsFO φ ∧ IsFO ψ
  | .or φ ψ => IsFO φ ∧ IsFO ψ
  | .exists φ => IsFO φ
  | .tc _ _ _ => False

-- De Bruijn environment helpers.
def consEnv {α : Type*} (a : α) (ρ : ℕ → α) : ℕ → α :=
  fun j => match j with | 0 => a | j + 1 => ρ j

def extendEnv {α : Type*} {d : ℕ} (v : Fin d → α) (ρ : ℕ → α) (j : ℕ) : α :=
  if h : j < d then v ⟨j, h⟩ else ρ (j - d)

def tcBodyEnv {α : Type*} {a : ℕ} (s t : Fin a → α) (ρ : ℕ → α) (j : ℕ) : α :=
  if hj : j < a then s ⟨j, hj⟩
  else if hj2 : j < 2 * a then t ⟨j - a, by omega⟩
  else ρ (j - 2 * a)

@[simp] theorem consEnv_zero {α : Type*} (a : α) (ρ : ℕ → α) : consEnv a ρ 0 = a := rfl
@[simp] theorem consEnv_succ {α : Type*} (a : α) (ρ : ℕ → α) (j : ℕ) :
    consEnv a ρ (j + 1) = ρ j := rfl

@[simp] theorem tcEval_eq (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (a b : ℕ) :
    tcEval G ρ S (.eq a b) = (ρ a = ρ b) := rfl

@[simp] theorem tcEval_rel (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (i : ℕ) (args : List ℕ) :
    tcEval G ρ S (.rel i args) = S i (args.map ρ) := rfl

@[simp] theorem tcEval_not (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ : TCFO) :
    tcEval G ρ S (.not φ) = ¬ tcEval G ρ S φ := rfl

@[simp] theorem tcEval_and (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ ψ : TCFO) :
    tcEval G ρ S (.and φ ψ) = (tcEval G ρ S φ ∧ tcEval G ρ S ψ) := rfl

@[simp] theorem tcEval_or (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ ψ : TCFO) :
    tcEval G ρ S (.or φ ψ) = (tcEval G ρ S φ ∨ tcEval G ρ S ψ) := rfl

@[simp] theorem tcEval_exists (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ : TCFO) :
    tcEval G ρ S (.exists φ) = (∃ a : Fin G.1, tcEval G (consEnv a ρ) S φ) := rfl

private theorem tcEval_tc_aux (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (body : TCFO) (lxs lys : List ℕ)
    {a : ℕ} (hx : lxs.length = a) (hy : lys.length = a) :
    tcEval G ρ S (.tc body lxs lys) ↔
      Relation.ReflTransGen
        (fun s t : Fin a → Fin G.1 => tcEval G (tcBodyEnv s t ρ) S body)
        (fun i => ρ (lxs.getD i.val 0)) (fun i => ρ (lys.getD i.val 0)) := by
  subst hx
  rw [tcEval, dite_eq_left hy.symm]
  rfl

@[simp] theorem extendEnv_lt {α : Type*} {d : ℕ} (v : Fin d → α) (ρ : ℕ → α) (i : Fin d) :
    extendEnv v ρ i.val = v i := by simp [extendEnv, i.isLt]

@[simp] theorem extendEnv_add {α : Type*} {d : ℕ} (v : Fin d → α) (ρ : ℕ → α) (j : ℕ) :
    extendEnv v ρ (j + d) = ρ j := by simp [extendEnv]

@[simp] theorem extendEnv_add_left {α : Type*} {d : ℕ} (v : Fin d → α) (ρ : ℕ → α) (j : ℕ) :
    extendEnv v ρ (d + j) = ρ j := by simp [extendEnv]

@[simp] theorem tcBodyEnv_left {α : Type*} {a : ℕ} (s t : Fin a → α) (ρ : ℕ → α) (i : Fin a) :
    tcBodyEnv s t ρ i.val = s i := by simp [tcBodyEnv, i.isLt]

@[simp] theorem tcBodyEnv_right {α : Type*} {a : ℕ} (s t : Fin a → α) (ρ : ℕ → α) (i : Fin a) :
    tcBodyEnv s t ρ (a + i.val) = t i := by
  simp only [tcBodyEnv, show ¬(a + i.val < a) by omega, ↓reduceDIte,
    show a + i.val < 2 * a by omega]
  congr 1; apply Fin.ext; simp

@[simp] theorem tcBodyEnv_outer {α : Type*} {a : ℕ} (s t : Fin a → α) (ρ : ℕ → α) (j : ℕ) :
    tcBodyEnv s t ρ (2 * a + j) = ρ j := by
  simp only [tcBodyEnv, show ¬(2 * a + j < a) by omega, ↓reduceDIte,
    show ¬(2 * a + j < 2 * a) by omega]
  congr 1; omega

-- Lift a variable renaming across `k` bound de Bruijn indices.
def liftVar (k : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < k then j else f (j - k) + k

-- Simultaneous variable renaming on `TCFO`.
def rename (f : ℕ → ℕ) : TCFO → TCFO
  | .eq a b => .eq (f a) (f b)
  | .rel i args => .rel i (args.map f)
  | .not φ => .not (rename f φ)
  | .and φ ψ => .and (rename f φ) (rename f ψ)
  | .or φ ψ => .or (rename f φ) (rename f ψ)
  | .exists φ => .exists (rename (liftVar 1 f) φ)
  | .tc φ xs ys => .tc (rename (liftVar (2 * xs.length) f) φ) (xs.map f) (ys.map f)

-- Shift all free variables upward by `k`.
def shift (k : ℕ) (φ : TCFO) : TCFO :=
  rename (· + k) φ

theorem isFO_rename {f : ℕ → ℕ} {φ : TCFO} (h : IsFO φ) : IsFO (rename f φ) := by
  induction φ generalizing f with
  | eq _ _ => trivial
  | rel _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | «exists» _ ih => exact ih h
  | tc _ _ _ => exact h

theorem isFO_shift {k : ℕ} {φ : TCFO} (h : IsFO φ) : IsFO (shift k φ) :=
  isFO_rename h

private theorem consEnv_comp_liftVar {α : Type*} (a : α) (ρ : ℕ → α) (f : ℕ → ℕ) :
    consEnv a ρ ∘ liftVar 1 f = consEnv a (ρ ∘ f) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => simp [consEnv, liftVar]

private theorem tcBodyEnv_comp_liftVar {α : Type*} {a : ℕ}
    (s t : Fin a → α) (ρ : ℕ → α) (f : ℕ → ℕ) :
    tcBodyEnv s t ρ ∘ liftVar (2 * a) f = tcBodyEnv s t (ρ ∘ f) := by
  funext j
  simp only [Function.comp_apply, liftVar, tcBodyEnv]
  split_ifs <;> try omega
  · rfl
  · rfl
  · congr 1; omega

theorem tcEval_rename (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (f : ℕ → ℕ) (φ : TCFO) :
    tcEval G ρ S (rename f φ) ↔ tcEval G (ρ ∘ f) S φ := by
  induction φ generalizing ρ f with
  | eq a b => rfl
  | rel i args => simp [rename, tcEval, List.map_map]
  | not φ ih => simp [rename, tcEval, ih]
  | and φ ψ ih₁ ih₂ => simp [rename, tcEval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [rename, tcEval, ih₁, ih₂]
  | «exists» φ ih =>
    simp only [rename, tcEval_exists]
    exact exists_congr fun a => by rw [ih, consEnv_comp_liftVar]
  | tc φ xs ys ih =>
    by_cases hlen : xs.length = ys.length
    · rw [rename,
        tcEval_tc_aux G ρ S _ _ _ (List.length_map ..) (hlen ▸ List.length_map ..),
        tcEval_tc_aux G (ρ ∘ f) S _ _ _ rfl hlen.symm]
      have hrel :
          (fun s t : Fin xs.length → Fin G.1 =>
            tcEval G (tcBodyEnv s t ρ) S (rename (liftVar (2 * xs.length) f) φ)) =
          (fun s t : Fin xs.length → Fin G.1 =>
            tcEval G (tcBodyEnv s t (ρ ∘ f)) S φ) := by
        funext s t
        exact propext (by rw [ih, tcBodyEnv_comp_liftVar])
      have hs : (fun i : Fin xs.length => ρ ((xs.map f).getD i.val 0)) =
          (fun i : Fin xs.length => (ρ ∘ f) (xs.getD i.val 0)) := by
        funext i; simp [List.getD_eq_getElem?_getD, i.isLt]
      have ht : (fun i : Fin xs.length => ρ ((ys.map f).getD i.val 0)) =
          (fun i : Fin xs.length => (ρ ∘ f) (ys.getD i.val 0)) := by
        funext i
        have hi : i.val < ys.length := hlen ▸ i.isLt
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hrel, hs, ht]
    · simp [rename, tcEval, hlen]

theorem tcEval_shift (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (k : ℕ) (φ : TCFO) :
    tcEval G ρ S (shift k φ) ↔ tcEval G (fun j => ρ (j + k)) S φ :=
  tcEval_rename G ρ S (· + k) φ

-- All free variables of `φ` are strictly below `m`.
def FreeBelow : ℕ → TCFO → Prop
  | m, .eq a b => a < m ∧ b < m
  | m, .rel _ args => ∀ a ∈ args, a < m
  | m, .not φ => FreeBelow m φ
  | m, .and φ ψ => FreeBelow m φ ∧ FreeBelow m ψ
  | m, .or φ ψ => FreeBelow m φ ∧ FreeBelow m ψ
  | m, .exists φ => FreeBelow (m + 1) φ
  | m, .tc φ xs ys =>
      (∀ a ∈ xs, a < m) ∧ (∀ a ∈ ys, a < m) ∧ FreeBelow (m + 2 * xs.length) φ

theorem tcEval_congr_below {G : TCOrderedGraph} {ρ₁ ρ₂ : ℕ → Fin G.1}
    {S : ℕ → List (Fin G.1) → Prop} {m : ℕ} {φ : TCFO}
    (hfb : FreeBelow m φ) (hρ : ∀ j < m, ρ₁ j = ρ₂ j) :
    tcEval G ρ₁ S φ ↔ tcEval G ρ₂ S φ := by
  induction φ generalizing m ρ₁ ρ₂ with
  | eq a b => simp only [tcEval]; rw [hρ a hfb.1, hρ b hfb.2]
  | rel i args =>
    simp only [tcEval]
    rw [List.map_congr_left fun a ha => hρ a (hfb a ha)]
  | not φ ih => exact not_congr (ih hfb hρ)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hfb.1 hρ) (ih₂ hfb.2 hρ)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hfb.1 hρ) (ih₂ hfb.2 hρ)
  | «exists» φ ih =>
    simp only [tcEval_exists]
    refine exists_congr fun a => ih hfb fun j hj => ?_
    cases j with
    | zero => rfl
    | succ j => exact hρ j (by omega)
  | tc φ xs ys ih =>
    simp only [tcEval]
    split_ifs with hlen
    · have hrel :
          (fun s t : Fin xs.length → Fin G.1 => tcEval G (tcBodyEnv s t ρ₁) S φ) =
          (fun s t : Fin xs.length → Fin G.1 => tcEval G (tcBodyEnv s t ρ₂) S φ) := by
        funext s t
        refine propext (ih hfb.2.2 fun j hj => ?_)
        simp only [tcBodyEnv]
        split_ifs
        · rfl
        · rfl
        · exact hρ (j - 2 * xs.length) (by omega)
      have hs : (fun i : Fin xs.length => ρ₁ (xs.getD i.val 0)) =
          (fun i : Fin xs.length => ρ₂ (xs.getD i.val 0)) := by
        funext i
        simpa [List.getD_eq_getElem?_getD, i.isLt] using hρ xs[i.val] (hfb.1 _ (List.getElem_mem _))
      have ht : (fun i : Fin xs.length => ρ₁ (ys.getD i.val 0)) =
          (fun i : Fin xs.length => ρ₂ (ys.getD i.val 0)) := by
        funext i
        have hi : i.val < ys.length := hlen ▸ i.isLt
        simpa [List.getD_eq_getElem?_getD, hi] using hρ ys[i.val] (hfb.2.1 _ (List.getElem_mem hi))
      change Relation.ReflTransGen
          (fun s t : Fin xs.length → Fin G.1 => tcEval G (tcBodyEnv s t ρ₁) S φ)
          (fun i => ρ₁ (xs.getD i.val 0)) (fun i => ρ₁ (ys.getD i.val 0)) ↔
        Relation.ReflTransGen
          (fun s t : Fin xs.length → Fin G.1 => tcEval G (tcBodyEnv s t ρ₂) S φ)
          (fun i => ρ₂ (xs.getD i.val 0)) (fun i => ρ₂ (ys.getD i.val 0))
      rw [hrel, hs, ht]
    · rfl

-- Derived propositional and quantifier combinators.
def tt : TCFO := .eq 0 0
def ff : TCFO := .not tt
def imp (φ ψ : TCFO) : TCFO := .or (.not φ) ψ
def iffF (φ ψ : TCFO) : TCFO := .and (imp φ ψ) (imp ψ φ)
def all (φ : TCFO) : TCFO := .not (.exists (.not φ))

def bigAnd : List TCFO → TCFO
  | [] => tt
  | φ :: fs => .and φ (bigAnd fs)

def bigOr : List TCFO → TCFO
  | [] => ff
  | φ :: fs => .or φ (bigOr fs)

def existsN : ℕ → TCFO → TCFO
  | 0, φ => φ
  | k + 1, φ => .exists (existsN k φ)

def forallN : ℕ → TCFO → TCFO
  | 0, φ => φ
  | k + 1, φ => all (forallN k φ)

-- Transitive closure applied to `Fin a → ℕ` tuples of outer variables.
def tcTuples {a : ℕ} (body : TCFO) (xs ys : Fin a → ℕ) : TCFO :=
  .tc body (List.ofFn xs) (List.ofFn ys)

@[simp] theorem isFO_tt : IsFO tt := trivial
@[simp] theorem isFO_ff : IsFO ff := trivial
@[simp] theorem isFO_imp {φ ψ : TCFO} : IsFO (imp φ ψ) ↔ IsFO φ ∧ IsFO ψ := Iff.rfl
@[simp] theorem isFO_iffF {φ ψ : TCFO} :
    IsFO (iffF φ ψ) ↔ (IsFO φ ∧ IsFO ψ) ∧ (IsFO ψ ∧ IsFO φ) := Iff.rfl
@[simp] theorem isFO_all {φ : TCFO} : IsFO (all φ) ↔ IsFO φ := Iff.rfl

theorem isFO_bigAnd {fs : List TCFO} (h : ∀ φ ∈ fs, IsFO φ) : IsFO (bigAnd fs) := by
  induction fs with
  | nil => trivial
  | cons φ fs ih => exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem isFO_bigOr {fs : List TCFO} (h : ∀ φ ∈ fs, IsFO φ) : IsFO (bigOr fs) := by
  induction fs with
  | nil => trivial
  | cons φ fs ih => exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem isFO_existsN {k : ℕ} {φ : TCFO} (h : IsFO φ) : IsFO (existsN k φ) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih

theorem isFO_forallN {k : ℕ} {φ : TCFO} (h : IsFO φ) : IsFO (forallN k φ) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih

@[simp] theorem tcEval_tt (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) : tcEval G ρ S tt ↔ True := by simp [tt]

@[simp] theorem tcEval_ff (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) : tcEval G ρ S ff ↔ False := by simp [ff, tt]

@[simp] theorem tcEval_imp (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ ψ : TCFO) :
    tcEval G ρ S (imp φ ψ) ↔ (tcEval G ρ S φ → tcEval G ρ S ψ) :=
  imp_iff_not_or.symm

@[simp] theorem tcEval_iffF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ ψ : TCFO) :
    tcEval G ρ S (iffF φ ψ) ↔ (tcEval G ρ S φ ↔ tcEval G ρ S ψ) := by
  exact (and_congr imp_iff_not_or.symm imp_iff_not_or.symm).trans iff_iff_implies_and_implies.symm

@[simp] theorem tcEval_all (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (φ : TCFO) :
    tcEval G ρ S (all φ) ↔ ∀ a : Fin G.1, tcEval G (consEnv a ρ) S φ :=
  not_exists.trans (forall_congr' fun _ => not_not)

theorem tcEval_bigAnd (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (fs : List TCFO) :
    tcEval G ρ S (bigAnd fs) ↔ ∀ φ ∈ fs, tcEval G ρ S φ := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ fs ih => simp [bigAnd, ih]

theorem tcEval_bigOr (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (fs : List TCFO) :
    tcEval G ρ S (bigOr fs) ↔ ∃ φ ∈ fs, tcEval G ρ S φ := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ fs ih => simp [bigOr, ih]

private theorem extendEnv_snoc {α : Type*} {d : ℕ} (v : Fin d → α) (a : α) (ρ : ℕ → α) :
    extendEnv v (consEnv a ρ) = extendEnv (Fin.snoc v a) ρ := by
  funext j
  simp only [extendEnv]
  by_cases h : j < d
  · simp [h, show j < d + 1 by omega, Fin.snoc]
  · by_cases h1 : j < d + 1
    · have hj : j = d := by omega
      subst hj; simp [Fin.snoc]
    · have hsub : j - d = (j - (d + 1)) + 1 := by omega
      simp [h, h1, hsub]

theorem tcEval_existsN (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (d : ℕ) (φ : TCFO) :
    tcEval G ρ S (existsN d φ) ↔ ∃ v : Fin d → Fin G.1, tcEval G (extendEnv v ρ) S φ := by
  induction d generalizing ρ with
  | zero =>
    have h0 : ∀ v : Fin 0 → Fin G.1, extendEnv v ρ = ρ := fun v => by funext j; simp [extendEnv]
    simp [existsN, h0]
  | succ d ih =>
    simp only [existsN, tcEval_exists, ih]
    constructor
    · rintro ⟨a, v, hv⟩
      rw [extendEnv_snoc] at hv
      exact ⟨Fin.snoc v a, hv⟩
    · rintro ⟨v, hv⟩
      refine ⟨v (Fin.last d), Fin.init v, ?_⟩
      rwa [extendEnv_snoc, Fin.snoc_init_self]

theorem tcEval_forallN (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (d : ℕ) (φ : TCFO) :
    tcEval G ρ S (forallN d φ) ↔ ∀ v : Fin d → Fin G.1, tcEval G (extendEnv v ρ) S φ := by
  induction d generalizing ρ with
  | zero =>
    have h0 : ∀ v : Fin 0 → Fin G.1, extendEnv v ρ = ρ := fun v => by funext j; simp [extendEnv]
    simp [forallN, h0]
  | succ d ih =>
    simp only [forallN, tcEval_all, ih]
    constructor
    · intro h v
      have hv := h (v (Fin.last d)) (Fin.init v)
      rwa [extendEnv_snoc, Fin.snoc_init_self] at hv
    · intro h a v
      rw [extendEnv_snoc]
      exact h (Fin.snoc v a)

theorem tcEval_tcTuples {a : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) (body : TCFO) (xs ys : Fin a → ℕ) :
    tcEval G ρ S (tcTuples body xs ys) ↔
      Relation.ReflTransGen
        (fun s t : Fin a → Fin G.1 => tcEval G (tcBodyEnv s t ρ) S body)
        (fun i => ρ (xs i)) (fun i => ρ (ys i)) := by
  rw [tcTuples, tcEval_tc_aux G ρ S body _ _ List.length_ofFn List.length_ofFn]
  have hs : (fun i : Fin a => ρ ((List.ofFn xs).getD i.val 0)) = (fun i => ρ (xs i)) := by
    funext i; simp [List.getD_eq_getElem?_getD, i.isLt]
  have ht : (fun i : Fin a => ρ ((List.ofFn ys).getD i.val 0)) = (fun i => ρ (ys i)) := by
    funext i; simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hs, ht]

-- First-order order and edge primitives on `Fin G.1`.
def ltF (x y : ℕ) : TCFO := .rel 0 [x, y]
def edgeF (x y : ℕ) : TCFO := .rel 1 [x, y]
def leF (x y : ℕ) : TCFO := .or (ltF x y) (.eq x y)
def isMinF (x : ℕ) : TCFO := all (.not (ltF 0 (x + 1)))
def isMaxF (x : ℕ) : TCFO := all (.not (ltF (x + 1) 0))
def isSuccF (x y : ℕ) : TCFO :=
  .and (ltF x y) (all (.not (.and (ltF (x + 1) 0) (ltF 0 (y + 1)))))

def isConstF : ℕ → ℕ → TCFO
  | 0, x => isMinF x
  | k + 1, x => .exists (.and (isConstF k 0) (isSuccF 0 (x + 1)))

@[simp] theorem isFO_ltF (x y : ℕ) : IsFO (ltF x y) := trivial
@[simp] theorem isFO_edgeF (x y : ℕ) : IsFO (edgeF x y) := trivial
@[simp] theorem isFO_leF (x y : ℕ) : IsFO (leF x y) := ⟨trivial, trivial⟩
@[simp] theorem isFO_isMinF (x : ℕ) : IsFO (isMinF x) := trivial
@[simp] theorem isFO_isMaxF (x : ℕ) : IsFO (isMaxF x) := trivial
@[simp] theorem isFO_isSuccF (x y : ℕ) : IsFO (isSuccF x y) := ⟨trivial, ⟨trivial, trivial⟩⟩

theorem isFO_isConstF (k x : ℕ) : IsFO (isConstF k x) := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih => exact ⟨ih 0, isFO_isSuccF 0 (x + 1)⟩

@[simp] theorem tcEval_ltF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x y : ℕ) :
    tcEval G ρ (tcBase G) (ltF x y) ↔ (ρ x).val < (ρ y).val := Iff.rfl

@[simp] theorem tcEval_edgeF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x y : ℕ) :
    tcEval G ρ (tcBase G) (edgeF x y) ↔ tcEdge G (ρ x) (ρ y) := Iff.rfl

@[simp] theorem tcEval_leF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x y : ℕ) :
    tcEval G ρ (tcBase G) (leF x y) ↔ (ρ x).val ≤ (ρ y).val := by
  simp only [leF, tcEval, tcEval_ltF, Fin.ext_iff]
  omega

@[simp] theorem tcEval_isMinF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x : ℕ) :
    tcEval G ρ (tcBase G) (isMinF x) ↔ (ρ x).val = 0 := by
  simp only [isMinF, tcEval_all, tcEval, tcEval_ltF, consEnv_zero, consEnv_succ]
  constructor
  · intro h
    by_contra hne
    exact h ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ x).isLt⟩ (Nat.pos_of_ne_zero hne)
  · intro h a; omega

@[simp] theorem tcEval_isMaxF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x : ℕ) :
    tcEval G ρ (tcBase G) (isMaxF x) ↔ (ρ x).val + 1 = G.1 := by
  simp only [isMaxF, tcEval_all, tcEval, tcEval_ltF, consEnv_zero, consEnv_succ]
  constructor
  · intro h
    by_contra hne
    exact h ⟨(ρ x).val + 1, Nat.lt_of_le_of_ne (ρ x).isLt hne⟩ (Nat.lt_succ_self _)
  · intro h a; have := a.isLt; omega

@[simp] theorem tcEval_isSuccF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x y : ℕ) :
    tcEval G ρ (tcBase G) (isSuccF x y) ↔ (ρ y).val = (ρ x).val + 1 := by
  simp only [isSuccF, tcEval, tcEval_all, tcEval_ltF, consEnv_zero, consEnv_succ]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt' : (ρ x).val + 1 < (ρ y).val := by omega
    exact hno ⟨(ρ x).val + 1, lt_trans hlt' (ρ y).isLt⟩ ⟨Nat.lt_succ_self _, hlt'⟩
  · intro h; refine ⟨by omega, fun a _ => by omega⟩

@[simp] theorem tcEval_isConstF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (k x : ℕ) :
    tcEval G ρ (tcBase G) (isConstF k x) ↔ (ρ x).val = k := by
  induction k generalizing ρ x with
  | zero => exact tcEval_isMinF G ρ x
  | succ k ih =>
    simp only [isConstF, tcEval_exists, tcEval, ih, tcEval_isSuccF, consEnv_zero, consEnv_succ]
    constructor
    · rintro ⟨a, rfl, h⟩; exact h
    · intro hx
      have hk : k < G.1 := by have := (ρ x).isLt; omega
      exact ⟨⟨k, hk⟩, rfl, hx⟩

-- Base-n value of a `d`-tuple (most-significant digit at index `0`).
def tupleVal {n : ℕ} : {d : ℕ} → (Fin d → Fin n) → ℕ
  | 0, _ => 0
  | d + 1, v => (v 0).val * n ^ d + tupleVal (fun i : Fin d => v i.succ)

theorem tupleVal_lt {n d : ℕ} (v : Fin d → Fin n) : tupleVal v < n ^ d := by
  induction d with
  | zero => simp [tupleVal]
  | succ d ih =>
    simp only [tupleVal]
    have h0 : (v 0).val + 1 ≤ n := (v 0).isLt
    have htail : tupleVal (fun i : Fin d => v i.succ) < n ^ d := ih _
    calc (v 0).val * n ^ d + tupleVal (fun i : Fin d => v i.succ)
        < (v 0).val * n ^ d + n ^ d := Nat.add_lt_add_left htail _
      _ = ((v 0).val + 1) * n ^ d := by rw [Nat.add_one_mul]
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ h0
      _ = n ^ (d + 1) := by rw [Nat.pow_succ']

theorem tupleVal_injective {n d : ℕ} : Function.Injective (tupleVal (n := n) (d := d)) := by
  induction d with
  | zero => intro u v _; funext i; exact i.elim0
  | succ d ih =>
    intro u v huv
    simp only [tupleVal] at huv
    have hu := tupleVal_lt (fun i : Fin d => u i.succ)
    have hv := tupleVal_lt (fun i : Fin d => v i.succ)
    have h0 : (u 0).val = (v 0).val := by
      rcases lt_trichotomy (u 0).val (v 0).val with hlt | heq | hgt
      · exfalso
        have h1 : ((u 0).val + 1) * n ^ d ≤ (v 0).val * n ^ d := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_one_mul] at h1; omega
      · exact heq
      · exfalso
        have h1 : ((v 0).val + 1) * n ^ d ≤ (u 0).val * n ^ d := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_one_mul] at h1; omega
    have htail : (fun i : Fin d => u i.succ) = (fun i : Fin d => v i.succ) :=
      ih (by rw [h0] at huv; omega)
    funext i
    exact Fin.cases (Fin.ext h0) (fun j => congrFun htail j) i

theorem tupleVal_eq_zero_iff {n d : ℕ} (v : Fin d → Fin n) :
    tupleVal v = 0 ↔ ∀ i, (v i).val = 0 := by
  induction d with
  | zero => simp [tupleVal]
  | succ d ih =>
    have hpow : 0 < n ^ d := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (v 0).isLt)
    simp only [tupleVal, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih]
    constructor
    · rintro ⟨h0 | hpow0, htail⟩ i
      · exact Fin.cases h0 htail i
      · omega
    · intro h; exact ⟨Or.inl (h 0), fun i => h i.succ⟩

theorem tupleVal_eq_max_iff {n d : ℕ} (v : Fin d → Fin n) :
    tupleVal v + 1 = n ^ d ↔ ∀ i, (v i).val + 1 = n := by
  induction d with
  | zero => simp [tupleVal]
  | succ d ih =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (v 0).isLt
    have htail := tupleVal_lt (fun i : Fin d => v i.succ)
    have h0le : (v 0).val + 1 ≤ n := (v 0).isLt
    simp only [tupleVal, Nat.pow_succ']
    constructor
    · intro h
      have h0eq : (v 0).val + 1 = n := by
        by_contra hne
        have h1 : (v 0).val * n ^ d + n ^ d ≤ (n - 1) * n ^ d := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have h2 : (n - 1) * n ^ d + n ^ d = n * n ^ d := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
        have hpow : 0 < n ^ d := Nat.pow_pos hn
        omega
      have hmul : (v 0).val * n ^ d + n ^ d = n * n ^ d := by rw [← Nat.add_one_mul, h0eq]
      intro i
      exact Fin.cases h0eq ((ih _).mp (by omega)) i
    · intro h
      have h0eq := h 0
      have htaileq := (ih _).mpr (fun i => h i.succ)
      have hmul : (v 0).val * n ^ d + n ^ d = n * n ^ d := by rw [← Nat.add_one_mul, h0eq]
      omega

theorem tupleVal_lt_iff {n d : ℕ} (u v : Fin d → Fin n) :
    tupleVal u < tupleVal v ↔
      ∃ i : Fin d, (∀ j : Fin d, j < i → u j = v j) ∧ (u i).val < (v i).val := by
  induction d with
  | zero => simp [tupleVal]
  | succ d ih =>
    simp only [tupleVal]
    have hu := tupleVal_lt (fun i : Fin d => u i.succ)
    have hv := tupleVal_lt (fun i : Fin d => v i.succ)
    constructor
    · intro hlt
      rcases lt_trichotomy (u 0).val (v 0).val with h0 | h0 | h0
      · exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, h0⟩
      · rw [h0] at hlt
        obtain ⟨i, hi, hlti⟩ := (ih (fun j => u j.succ) (fun j => v j.succ)).mp (by omega)
        refine ⟨i.succ, fun j hj => ?_, hlti⟩
        exact Fin.cases (fun _ => Fin.ext h0) (fun k hk => hi k (Fin.succ_lt_succ_iff.mp hk)) j hj
      · exfalso
        have h1 : ((v 0).val + 1) * n ^ d ≤ (u 0).val * n ^ d := Nat.mul_le_mul_right _ h0
        rw [Nat.add_one_mul] at h1; omega
    · rintro ⟨i, hi, hlti⟩
      refine Fin.cases (fun hlt0 _ => ?_) (fun k hlt' hk => ?_) i hlti hi
      · have h1 : ((u 0).val + 1) * n ^ d ≤ (v 0).val * n ^ d := Nat.mul_le_mul_right _ hlt0
        rw [Nat.add_one_mul] at h1; omega
      · have h0 : u 0 = v 0 := hk 0 (Fin.succ_pos k)
        have htail : tupleVal (fun j : Fin d => u j.succ) <
            tupleVal (fun j : Fin d => v j.succ) :=
          (ih _ _).mpr ⟨k, fun j hj => hk j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt'⟩
        rw [h0]; omega

theorem tupleVal_succ_iff {n d : ℕ} (u v : Fin d → Fin n) :
    tupleVal v = tupleVal u + 1 ↔
      ∃ i : Fin d,
        (∀ j : Fin d, j < i → u j = v j) ∧
        (v i).val = (u i).val + 1 ∧
        (∀ j : Fin d, i < j → (u j).val + 1 = n ∧ (v j).val = 0) := by
  induction d with
  | zero => simp [tupleVal]
  | succ d ih =>
    simp only [tupleVal]
    have hu := tupleVal_lt (fun i : Fin d => u i.succ)
    have hv := tupleVal_lt (fun i : Fin d => v i.succ)
    constructor
    · intro h
      by_cases hmax : tupleVal (fun i : Fin d => u i.succ) + 1 = n ^ d
      · have hv0 : (v 0).val = (u 0).val + 1 := by
          have hsum : (u 0).val * n ^ d + n ^ d = ((u 0).val + 1) * n ^ d := by rw [Nat.add_one_mul]
          have heq : (v 0).val * n ^ d + tupleVal (fun i : Fin d => v i.succ) =
              ((u 0).val + 1) * n ^ d := by omega
          rcases lt_trichotomy (v 0).val ((u 0).val + 1) with hlt | heq0 | hgt
          · exfalso
            have h1 : ((v 0).val + 1) * n ^ d ≤ ((u 0).val + 1) * n ^ d :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_one_mul] at h1; omega
          · exact heq0
          · exfalso
            have h1 : (((u 0).val + 1) + 1) * n ^ d ≤ (v 0).val * n ^ d :=
              Nat.mul_le_mul_right _ hgt
            rw [Nat.add_one_mul] at h1
            have hpow : 0 < n ^ d := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (u 0).isLt)
            omega
        have hvtail : tupleVal (fun i : Fin d => v i.succ) = 0 := by
          rw [hv0, Nat.add_one_mul] at h; omega
        refine ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, hv0, fun j hj => ?_⟩
        refine Fin.cases (fun h0 => (lt_irrefl _ h0).elim) (fun k _ => ?_) j hj
        exact ⟨(tupleVal_eq_max_iff _).mp hmax k, (tupleVal_eq_zero_iff _).mp hvtail k⟩
      · have hlt : tupleVal (fun i : Fin d => u i.succ) + 1 < n ^ d := by omega
        have hv0 : (v 0).val = (u 0).val := by
          rcases lt_trichotomy (v 0).val (u 0).val with h1 | h1 | h1
          · exfalso
            have h2 : ((v 0).val + 1) * n ^ d ≤ (u 0).val * n ^ d := Nat.mul_le_mul_right _ h1
            rw [Nat.add_one_mul] at h2; omega
          · exact h1
          · exfalso
            have h2 : ((u 0).val + 1) * n ^ d ≤ (v 0).val * n ^ d := Nat.mul_le_mul_right _ h1
            rw [Nat.add_one_mul] at h2; omega
        have htail : tupleVal (fun i : Fin d => v i.succ) =
            tupleVal (fun i : Fin d => u i.succ) + 1 := by rw [hv0] at h; omega
        obtain ⟨k, hlt_k, heq_k, hgt_k⟩ := (ih _ _).mp htail
        refine ⟨k.succ, fun j hj => ?_, heq_k, fun j hj => ?_⟩
        · exact Fin.cases (fun _ => Fin.ext hv0.symm)
            (fun m hm => hlt_k m (Fin.succ_lt_succ_iff.mp hm)) j hj
        · exact Fin.cases (fun h0 => (Fin.not_lt_zero _ h0).elim)
            (fun m hm => hgt_k m (Fin.succ_lt_succ_iff.mp hm)) j hj
    · rintro ⟨i, hlt, heq, hgt⟩
      refine Fin.cases (fun heq0 hgt0 _ => ?_) (fun k heqk hgtk hltk => ?_) i heq hgt hlt
      · have hmax : tupleVal (fun j : Fin d => u j.succ) + 1 = n ^ d :=
          (tupleVal_eq_max_iff _).mpr fun j => (hgt0 j.succ (Fin.succ_pos j)).1
        have hzero : tupleVal (fun j : Fin d => v j.succ) = 0 :=
          (tupleVal_eq_zero_iff _).mpr fun j => (hgt0 j.succ (Fin.succ_pos j)).2
        rw [heq0, hzero, Nat.add_one_mul]; omega
      · have h0 : u 0 = v 0 := hltk 0 (Fin.succ_pos k)
        have htail : tupleVal (fun j : Fin d => v j.succ) =
            tupleVal (fun j : Fin d => u j.succ) + 1 :=
          (ih _ _).mpr ⟨k, fun j hj => hltk j.succ (Fin.succ_lt_succ_iff.mpr hj), heqk,
            fun j hj => hgtk j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
        rw [h0, htail]; omega

-- Construct the base-n `d`-tuple encoding `m` (exact inverse on `m < n ^ d`).
def ofNatTuple {n : ℕ} (hn : 0 < n) : (d : ℕ) → ℕ → (Fin d → Fin n)
  | 0, _ => Fin.elim0
  | d + 1, m =>
      Fin.cons ⟨(m / n ^ d) % n, Nat.mod_lt _ hn⟩ (ofNatTuple hn d (m % n ^ d))

theorem tupleVal_ofNatTuple {n : ℕ} (hn : 0 < n) (d m : ℕ) (hm : m < n ^ d) :
    tupleVal (ofNatTuple hn d m) = m := by
  induction d generalizing m with
  | zero => simp only [Nat.pow_zero] at hm; simp [tupleVal]; omega
  | succ d ih =>
    simp only [ofNatTuple, tupleVal, Fin.cons_zero, Fin.cons_succ]
    have hpow : 0 < n ^ d := Nat.pow_pos hn
    have hdiv : m / n ^ d < n := by
      rw [Nat.div_lt_iff_lt_mul hpow, ← Nat.pow_succ']
      exact hm
    rw [Nat.mod_eq_of_lt hdiv, ih (m % n ^ d) (Nat.mod_lt _ hpow), Nat.mul_comm, Nat.div_add_mod]

theorem tupleVal_one {n : ℕ} (v : Fin 1 → Fin n) : tupleVal v = (v 0).val := by simp [tupleVal]
theorem tupleVal_two {n : ℕ} (v : Fin 2 → Fin n) : tupleVal v = (v 0).val * n + (v 1).val := by
  simp [tupleVal]
theorem tupleVal_three {n : ℕ} (v : Fin 3 → Fin n) :
    tupleVal v = (v 0).val * n ^ 2 + (v 1).val * n + (v 2).val := by
  simp [tupleVal, Nat.add_assoc]

-- First-order formulas on base-n `d`-tuples.
def tupleEqF {d : ℕ} (xs ys : Fin d → ℕ) : TCFO :=
  bigAnd (List.ofFn fun i => .eq (xs i) (ys i))

def tupleMinF {d : ℕ} (xs : Fin d → ℕ) : TCFO :=
  bigAnd (List.ofFn fun i => isMinF (xs i))

def tupleMaxF {d : ℕ} (xs : Fin d → ℕ) : TCFO :=
  bigAnd (List.ofFn fun i => isMaxF (xs i))

def tupleLtF {d : ℕ} (xs ys : Fin d → ℕ) : TCFO :=
  bigOr (List.ofFn fun i : Fin d =>
    .and (bigAnd (List.ofFn fun j : Fin i.val => .eq (xs ⟨j.val, by omega⟩) (ys ⟨j.val, by omega⟩)))
      (ltF (xs i) (ys i)))

def tupleLeF {d : ℕ} (xs ys : Fin d → ℕ) : TCFO :=
  .or (tupleLtF xs ys) (tupleEqF xs ys)

def tupleSuccF {d : ℕ} (xs ys : Fin d → ℕ) : TCFO :=
  bigOr (List.ofFn fun i : Fin d =>
    .and (bigAnd (List.ofFn fun j : Fin i.val => .eq (xs ⟨j.val, by omega⟩) (ys ⟨j.val, by omega⟩)))
      (.and (isSuccF (xs i) (ys i))
        (bigAnd (List.ofFn fun j : Fin (d - 1 - i.val) =>
          .and (isMaxF (xs ⟨i.val + 1 + j.val, by omega⟩))
            (isMinF (ys ⟨i.val + 1 + j.val, by omega⟩))))))

theorem isFO_tupleEqF {d : ℕ} (xs ys : Fin d → ℕ) : IsFO (tupleEqF xs ys) :=
  isFO_bigAnd fun _ h => by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h; trivial

theorem isFO_tupleMinF {d : ℕ} (xs : Fin d → ℕ) : IsFO (tupleMinF xs) :=
  isFO_bigAnd fun _ h => by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h; exact isFO_isMinF _

theorem isFO_tupleMaxF {d : ℕ} (xs : Fin d → ℕ) : IsFO (tupleMaxF xs) :=
  isFO_bigAnd fun _ h => by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h; exact isFO_isMaxF _

theorem isFO_tupleLtF {d : ℕ} (xs ys : Fin d → ℕ) : IsFO (tupleLtF xs ys) :=
  isFO_bigOr fun _ h => by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
    refine ⟨isFO_bigAnd fun _ hj => ?_, isFO_ltF _ _⟩
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hj; trivial

theorem isFO_tupleLeF {d : ℕ} (xs ys : Fin d → ℕ) : IsFO (tupleLeF xs ys) :=
  ⟨isFO_tupleLtF xs ys, isFO_tupleEqF xs ys⟩

theorem isFO_tupleSuccF {d : ℕ} (xs ys : Fin d → ℕ) : IsFO (tupleSuccF xs ys) :=
  isFO_bigOr fun _ h => by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
    refine ⟨isFO_bigAnd fun _ hj => ?_, isFO_isSuccF _ _, isFO_bigAnd fun _ hj => ?_⟩
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hj; trivial
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hj; exact ⟨isFO_isMaxF _, isFO_isMinF _⟩

theorem tcEval_tupleEqF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (xs ys : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleEqF xs ys) ↔ tupleVal (ρ ∘ xs) = tupleVal (ρ ∘ ys) := by
  simp only [tupleEqF, tcEval_bigAnd, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    tcEval]
  exact ⟨fun h => congrArg tupleVal (funext h), fun h i => congrFun (tupleVal_injective h) i⟩

theorem tcEval_tupleMinF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (xs : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleMinF xs) ↔ tupleVal (ρ ∘ xs) = 0 := by
  simp [tupleMinF, tcEval_bigAnd, tupleVal_eq_zero_iff]

theorem tcEval_tupleMaxF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (xs : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleMaxF xs) ↔ tupleVal (ρ ∘ xs) + 1 = G.1 ^ d := by
  simp [tupleMaxF, tcEval_bigAnd, tupleVal_eq_max_iff]

theorem tcEval_tupleLtF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (xs ys : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleLtF xs ys) ↔ tupleVal (ρ ∘ xs) < tupleVal (ρ ∘ ys) := by
  rw [tupleVal_lt_iff]
  simp only [tupleLtF, tcEval_bigOr, List.mem_ofFn, exists_exists_eq_and, tcEval, tcEval_bigAnd,
    forall_exists_index, forall_apply_eq_imp_iff, tcEval_ltF]
  refine exists_congr fun i => and_congr ?_ Iff.rfl
  exact ⟨fun h j hj => h ⟨j.val, hj⟩, fun h j => h ⟨j.val, by omega⟩ j.isLt⟩

theorem tcEval_tupleLeF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (xs ys : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleLeF xs ys) ↔ tupleVal (ρ ∘ xs) ≤ tupleVal (ρ ∘ ys) := by
  simp only [tupleLeF, tcEval, tcEval_tupleLtF, tcEval_tupleEqF]; omega

theorem tcEval_tupleSuccF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (xs ys : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleSuccF xs ys) ↔ tupleVal (ρ ∘ ys) = tupleVal (ρ ∘ xs) + 1 := by
  rw [tupleVal_succ_iff]
  simp only [tupleSuccF, tcEval_bigOr, List.mem_ofFn, exists_exists_eq_and, tcEval, tcEval_bigAnd,
    forall_exists_index, forall_apply_eq_imp_iff, tcEval_isSuccF, tcEval_isMaxF, tcEval_isMinF]
  refine exists_congr fun i => and_congr ?_ (and_congr Iff.rfl ?_)
  · exact ⟨fun h j hj => h ⟨j.val, hj⟩, fun h j => h ⟨j.val, by omega⟩ j.isLt⟩
  · constructor
    · intro h j hj
      have := h ⟨j.val - (i.val + 1), by omega⟩
      have hidx : (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin d) = j :=
        Fin.ext (by simp; omega)
      simpa [hidx] using this
    · intro h j
      exact h ⟨i.val + 1 + j.val, by omega⟩ (by simp [Fin.lt_def]; omega)

private theorem map_fin_append {α β : Type*} {m n : ℕ} (f : α → β)
    (u : Fin m → α) (v : Fin n → α) :
    (fun i => f (Fin.append u v i)) = Fin.append (f ∘ u) (f ∘ v) := by
  funext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i

-- FO + TC addition on `d`-tuples: `tupleVal xs + tupleVal ys = tupleVal zs`.
def tupleAddF {d : ℕ} (xs ys zs : Fin d → ℕ) : TCFO :=
  existsN d (.and
    (tupleMinF (fun i : Fin d => i.val))
    (tcTuples (a := d + d)
      (.and
        (tupleSuccF (fun i : Fin d => i.val) (fun i : Fin d => d + d + i.val))
        (tupleSuccF (fun i : Fin d => d + i.val) (fun i : Fin d => d + d + d + i.val)))
      (Fin.append (fun i : Fin d => i.val) (fun i : Fin d => ys i + d))
      (Fin.append (fun i : Fin d => xs i + d) (fun i : Fin d => zs i + d))))

theorem tcEval_tupleAddF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (xs ys zs : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleAddF xs ys zs) ↔
      tupleVal (ρ ∘ xs) + tupleVal (ρ ∘ ys) = tupleVal (ρ ∘ zs) := by
  simp only [tupleAddF, tcEval_existsN, tcEval, tcEval_tupleMinF, tcEval_tcTuples]
  have hstep : ∀ (ρ' : ℕ → Fin G.1) (s t : Fin (d + d) → Fin G.1),
      tcEval G (tcBodyEnv s t ρ') (tcBase G)
        (.and
          (tupleSuccF (fun i : Fin d => i.val) (fun i : Fin d => d + d + i.val))
          (tupleSuccF (fun i : Fin d => d + i.val) (fun i : Fin d => d + d + d + i.val))) ↔
        tupleVal (t ∘ Fin.castAdd d) = tupleVal (s ∘ Fin.castAdd d) + 1 ∧
        tupleVal (t ∘ Fin.natAdd d) = tupleVal (s ∘ Fin.natAdd d) + 1 := by
    intro ρ' s t
    simp only [tcEval, tcEval_tupleSuccF]
    have h1 : (tcBodyEnv s t ρ' ∘ fun i : Fin d => i.val) = s ∘ Fin.castAdd d := by
      funext i; exact tcBodyEnv_left s t ρ' (Fin.castAdd d i)
    have h2 : (tcBodyEnv s t ρ' ∘ fun i : Fin d => d + d + i.val) = t ∘ Fin.castAdd d := by
      funext i; exact tcBodyEnv_right s t ρ' (Fin.castAdd d i)
    have h3 : (tcBodyEnv s t ρ' ∘ fun i : Fin d => d + i.val) = s ∘ Fin.natAdd d := by
      funext i; exact tcBodyEnv_left s t ρ' (Fin.natAdd d i)
    have h4 : (tcBodyEnv s t ρ' ∘ fun i : Fin d => d + d + d + i.val) = t ∘ Fin.natAdd d := by
      funext i
      simp only [Function.comp_apply, show d + d + d + i.val = (d + d) + (d + i.val) by omega]
      exact tcBodyEnv_right s t ρ' (Fin.natAdd d i)
    rw [h1, h2, h3, h4]
  constructor
  · rintro ⟨z0, hz0, hreach⟩
    have hz0' : tupleVal z0 = 0 := by
      have : (extendEnv z0 ρ ∘ fun i : Fin d => i.val) = z0 := funext fun i => extendEnv_lt z0 ρ i
      rwa [this] at hz0
    rw [map_fin_append, map_fin_append] at hreach
    have h1 : (extendEnv z0 ρ ∘ fun i : Fin d => i.val) = z0 := funext fun i => extendEnv_lt z0 ρ i
    have h2 : (extendEnv z0 ρ ∘ fun i : Fin d => ys i + d) = ρ ∘ ys :=
      funext fun i => extendEnv_add z0 ρ (ys i)
    have h3 : (extendEnv z0 ρ ∘ fun i : Fin d => xs i + d) = ρ ∘ xs :=
      funext fun i => extendEnv_add z0 ρ (xs i)
    have h4 : (extendEnv z0 ρ ∘ fun i : Fin d => zs i + d) = ρ ∘ zs :=
      funext fun i => extendEnv_add z0 ρ (zs i)
    rw [h1, h2, h3, h4] at hreach
    have hinv : ∀ u v : Fin (d + d) → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (extendEnv z0 ρ)) (tcBase G)
            (.and
              (tupleSuccF (fun i : Fin d => i.val) (fun i : Fin d => d + d + i.val))
              (tupleSuccF (fun i : Fin d => d + i.val) (fun i : Fin d => d + d + d + i.val))))
          u v →
        tupleVal (v ∘ Fin.natAdd d) + tupleVal (u ∘ Fin.castAdd d) =
          tupleVal (v ∘ Fin.castAdd d) + tupleVal (u ∘ Fin.natAdd d) := by
      intro u v hr
      induction hr with
      | refl => omega
      | tail _ hst ih => obtain ⟨hl, hr'⟩ := (hstep _ _ _).mp hst; omega
    have hres := hinv _ _ hreach
    have hL : ∀ a b : Fin d → Fin G.1, Fin.append a b ∘ Fin.castAdd d = a :=
      fun a b => funext (Fin.append_left a b)
    have hR : ∀ a b : Fin d → Fin G.1, Fin.append a b ∘ Fin.natAdd d = b :=
      fun a b => funext (Fin.append_right a b)
    simp only [hL, hR] at hres
    omega
  · intro heq
    cases d with
    | zero =>
      refine ⟨Fin.elim0, by simp [tupleVal], ?_⟩
      have heq0 : (fun i : Fin (0 + 0) => extendEnv Fin.elim0 ρ
          (Fin.append (fun j : Fin 0 => j.val) (fun j : Fin 0 => ys j + 0) i)) =
          (fun i : Fin (0 + 0) => extendEnv Fin.elim0 ρ
          (Fin.append (fun j : Fin 0 => xs j + 0) (fun j : Fin 0 => zs j + 0) i)) :=
        funext fun i => i.elim0
      rw [heq0]
    | succ d' =>
      have hn : 0 < G.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ (xs 0)).isLt
      let z0 : Fin (d' + 1) → Fin G.1 := fun _ => ⟨0, hn⟩
      refine ⟨z0, ?_, ?_⟩
      · have : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => i.val) = z0 :=
          funext fun i => extendEnv_lt z0 ρ i
        rw [this, tupleVal_eq_zero_iff]; intro _; rfl
      · rw [map_fin_append, map_fin_append]
        have h1 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => i.val) = z0 :=
          funext fun i => extendEnv_lt z0 ρ i
        have h2 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => ys i + (d' + 1)) = ρ ∘ ys :=
          funext fun i => extendEnv_add z0 ρ (ys i)
        have h3 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => xs i + (d' + 1)) = ρ ∘ xs :=
          funext fun i => extendEnv_add z0 ρ (xs i)
        have h4 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => zs i + (d' + 1)) = ρ ∘ zs :=
          funext fun i => extendEnv_add z0 ρ (zs i)
        rw [h1, h2, h3, h4]
        have hstepBuild : ∀ k ≤ tupleVal (ρ ∘ xs),
            Relation.ReflTransGen
              (fun s t => tcEval G (tcBodyEnv s t (extendEnv z0 ρ)) (tcBase G)
                (.and
                  (tupleSuccF (fun i : Fin (d' + 1) => i.val)
                    (fun i : Fin (d' + 1) => (d' + 1) + (d' + 1) + i.val))
                  (tupleSuccF (fun i : Fin (d' + 1) => (d' + 1) + i.val)
                    (fun i : Fin (d' + 1) => (d' + 1) + (d' + 1) + (d' + 1) + i.val))))
              (Fin.append z0 (ρ ∘ ys))
              (Fin.append (ofNatTuple hn (d' + 1) k)
                (ofNatTuple hn (d' + 1) (k + tupleVal (ρ ∘ ys)))) := by
          intro k hk
          induction k with
          | zero =>
            have hz : ofNatTuple hn (d' + 1) 0 = z0 := tupleVal_injective (by
              rw [tupleVal_ofNatTuple hn (d' + 1) 0 (Nat.pow_pos hn)]
              exact ((tupleVal_eq_zero_iff z0).mpr fun _ => rfl).symm)
            have hy : ofNatTuple hn (d' + 1) (0 + tupleVal (ρ ∘ ys)) = ρ ∘ ys :=
              tupleVal_injective (by
                rw [Nat.zero_add, tupleVal_ofNatTuple hn (d' + 1) _ (tupleVal_lt _)])
            rw [hz, hy]
          | succ k ih =>
            have hxk : k + 1 < G.1 ^ (d' + 1) := lt_of_le_of_lt hk (tupleVal_lt (ρ ∘ xs))
            have hzk : k + 1 + tupleVal (ρ ∘ ys) < G.1 ^ (d' + 1) := by
              have := tupleVal_lt (ρ ∘ zs); omega
            refine Relation.ReflTransGen.tail (ih (by omega)) ?_
            rw [hstep]
            have hL : ∀ a b : Fin (d' + 1) → Fin G.1, Fin.append a b ∘ Fin.castAdd (d' + 1) = a :=
              fun a b => funext (Fin.append_left a b)
            have hR : ∀ a b : Fin (d' + 1) → Fin G.1, Fin.append a b ∘ Fin.natAdd (d' + 1) = b :=
              fun a b => funext (Fin.append_right a b)
            simp only [hL, hR,
              tupleVal_ofNatTuple hn (d' + 1) k (by omega),
              tupleVal_ofNatTuple hn (d' + 1) (k + 1) hxk,
              tupleVal_ofNatTuple hn (d' + 1) (k + tupleVal (ρ ∘ ys)) (by omega),
              tupleVal_ofNatTuple hn (d' + 1) (k + 1 + tupleVal (ρ ∘ ys)) hzk]
            exact ⟨trivial, by omega⟩
        have hfinal := hstepBuild (tupleVal (ρ ∘ xs)) le_rfl
        have hx : ofNatTuple hn (d' + 1) (tupleVal (ρ ∘ xs)) = ρ ∘ xs :=
          tupleVal_injective (tupleVal_ofNatTuple hn _ _ (tupleVal_lt _))
        have hz : ofNatTuple hn (d' + 1) (tupleVal (ρ ∘ xs) + tupleVal (ρ ∘ ys)) = ρ ∘ zs :=
          tupleVal_injective (by rw [heq, tupleVal_ofNatTuple hn _ _ (tupleVal_lt _)])
        rwa [hx, hz] at hfinal

-- FO + TC multiplication on `d`-tuples: `tupleVal xs * tupleVal ys = tupleVal zs`.
def tupleMulF {d : ℕ} (xs ys zs : Fin d → ℕ) : TCFO :=
  existsN d (.and
    (tupleMinF (fun i : Fin d => i.val))
    (tcTuples (a := d + d)
      (.and
        (tupleSuccF (fun i : Fin d => i.val) (fun i : Fin d => d + d + i.val))
        (tupleAddF
          (fun i : Fin d => d + i.val)
          (fun i : Fin d => 2 * (d + d) + (ys i + d))
          (fun i : Fin d => d + d + d + i.val)))
      (Fin.append (fun i : Fin d => i.val) (fun i : Fin d => i.val))
      (Fin.append (fun i : Fin d => xs i + d) (fun i : Fin d => zs i + d))))

theorem tcEval_tupleMulF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (xs ys zs : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleMulF xs ys zs) ↔
      tupleVal (ρ ∘ xs) * tupleVal (ρ ∘ ys) = tupleVal (ρ ∘ zs) := by
  simp only [tupleMulF, tcEval_existsN, tcEval, tcEval_tupleMinF, tcEval_tcTuples]
  have hstep : ∀ (z0 : Fin d → Fin G.1) (s t : Fin (d + d) → Fin G.1),
      tcEval G (tcBodyEnv s t (extendEnv z0 ρ)) (tcBase G)
        (.and
          (tupleSuccF (fun i : Fin d => i.val) (fun i : Fin d => d + d + i.val))
          (tupleAddF
            (fun i : Fin d => d + i.val)
            (fun i : Fin d => 2 * (d + d) + (ys i + d))
            (fun i : Fin d => d + d + d + i.val))) ↔
        tupleVal (t ∘ Fin.castAdd d) = tupleVal (s ∘ Fin.castAdd d) + 1 ∧
        tupleVal (s ∘ Fin.natAdd d) + tupleVal (ρ ∘ ys) = tupleVal (t ∘ Fin.natAdd d) := by
    intro z0 s t
    simp only [tcEval, tcEval_tupleSuccF, tcEval_tupleAddF]
    have h1 : (tcBodyEnv s t (extendEnv z0 ρ) ∘ fun i : Fin d => i.val) = s ∘ Fin.castAdd d :=
      funext fun i => tcBodyEnv_left s t _ (Fin.castAdd d i)
    have h2 : (tcBodyEnv s t (extendEnv z0 ρ) ∘ fun i : Fin d => d + d + i.val) =
        t ∘ Fin.castAdd d :=
      funext fun i => tcBodyEnv_right s t _ (Fin.castAdd d i)
    have h3 : (tcBodyEnv s t (extendEnv z0 ρ) ∘ fun i : Fin d => d + i.val) = s ∘ Fin.natAdd d :=
      funext fun i => tcBodyEnv_left s t _ (Fin.natAdd d i)
    have h4 : (tcBodyEnv s t (extendEnv z0 ρ) ∘ fun i : Fin d => d + d + d + i.val) =
        t ∘ Fin.natAdd d := funext fun i => by
      simp only [Function.comp_apply, show d + d + d + i.val = (d + d) + (d + i.val) by omega]
      exact tcBodyEnv_right s t (extendEnv z0 ρ) (Fin.natAdd d i)
    have h5 : (tcBodyEnv s t (extendEnv z0 ρ) ∘ fun i : Fin d => 2 * (d + d) + (ys i + d)) =
        ρ ∘ ys := funext fun i => by
      simp only [Function.comp_apply, tcBodyEnv_outer, extendEnv_add]
    rw [h1, h2, h3, h4, h5]
  constructor
  · rintro ⟨z0, hz0, hreach⟩
    have hz0' : tupleVal z0 = 0 := by
      have : (extendEnv z0 ρ ∘ fun i : Fin d => i.val) = z0 := funext fun i => extendEnv_lt z0 ρ i
      rwa [this] at hz0
    rw [map_fin_append, map_fin_append] at hreach
    have h1 : (extendEnv z0 ρ ∘ fun i : Fin d => i.val) = z0 := funext fun i => extendEnv_lt z0 ρ i
    have h3 : (extendEnv z0 ρ ∘ fun i : Fin d => xs i + d) = ρ ∘ xs :=
      funext fun i => extendEnv_add z0 ρ (xs i)
    have h4 : (extendEnv z0 ρ ∘ fun i : Fin d => zs i + d) = ρ ∘ zs :=
      funext fun i => extendEnv_add z0 ρ (zs i)
    rw [h1, h3, h4] at hreach
    have hL : ∀ a b : Fin d → Fin G.1, Fin.append a b ∘ Fin.castAdd d = a :=
      fun a b => funext (Fin.append_left a b)
    have hR : ∀ a b : Fin d → Fin G.1, Fin.append a b ∘ Fin.natAdd d = b :=
      fun a b => funext (Fin.append_right a b)
    have hinv : ∀ v : Fin (d + d) → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (extendEnv z0 ρ)) (tcBase G)
            (.and
              (tupleSuccF (fun i : Fin d => i.val) (fun i : Fin d => d + d + i.val))
              (tupleAddF
                (fun i : Fin d => d + i.val)
                (fun i : Fin d => 2 * (d + d) + (ys i + d))
                (fun i : Fin d => d + d + d + i.val))))
          (Fin.append z0 z0) v →
        tupleVal (v ∘ Fin.natAdd d) = tupleVal (v ∘ Fin.castAdd d) * tupleVal (ρ ∘ ys) := by
      intro v hr
      induction hr with
      | refl => simp [hL, hR, hz0']
      | tail _ hst ih =>
        obtain ⟨hl, hr'⟩ := (hstep _ _ _).mp hst
        rw [← hr', ih, hl, Nat.add_one_mul]
    have hres := hinv _ hreach
    simp only [hL, hR] at hres
    exact hres.symm
  · intro heq
    cases d with
    | zero =>
      refine ⟨Fin.elim0, by simp [tupleVal], ?_⟩
      have heq0 : (fun i : Fin (0 + 0) => extendEnv Fin.elim0 ρ
          (Fin.append (fun j : Fin 0 => j.val) (fun j : Fin 0 => j.val) i)) =
          (fun i : Fin (0 + 0) => extendEnv Fin.elim0 ρ
          (Fin.append (fun j : Fin 0 => xs j + 0) (fun j : Fin 0 => zs j + 0) i)) :=
        funext fun i => i.elim0
      rw [heq0]
    | succ d' =>
      have hn : 0 < G.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ (xs 0)).isLt
      let z0 : Fin (d' + 1) → Fin G.1 := fun _ => ⟨0, hn⟩
      refine ⟨z0, ?_, ?_⟩
      · have : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => i.val) = z0 :=
          funext fun i => extendEnv_lt z0 ρ i
        rw [this, tupleVal_eq_zero_iff]; intro _; rfl
      · rw [map_fin_append, map_fin_append]
        have h1 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => i.val) = z0 :=
          funext fun i => extendEnv_lt z0 ρ i
        have h3 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => xs i + (d' + 1)) = ρ ∘ xs :=
          funext fun i => extendEnv_add z0 ρ (xs i)
        have h4 : (extendEnv z0 ρ ∘ fun i : Fin (d' + 1) => zs i + (d' + 1)) = ρ ∘ zs :=
          funext fun i => extendEnv_add z0 ρ (zs i)
        rw [h1, h3, h4]
        have hstepBuild : ∀ k ≤ tupleVal (ρ ∘ xs),
            Relation.ReflTransGen
              (fun s t => tcEval G (tcBodyEnv s t (extendEnv z0 ρ)) (tcBase G)
                (.and
                  (tupleSuccF (fun i : Fin (d' + 1) => i.val)
                    (fun i : Fin (d' + 1) => (d' + 1) + (d' + 1) + i.val))
                  (tupleAddF
                    (fun i : Fin (d' + 1) => (d' + 1) + i.val)
                    (fun i : Fin (d' + 1) => 2 * ((d' + 1) + (d' + 1)) + (ys i + (d' + 1)))
                    (fun i : Fin (d' + 1) => (d' + 1) + (d' + 1) + (d' + 1) + i.val))))
              (Fin.append z0 z0)
              (Fin.append (ofNatTuple hn (d' + 1) k)
                (ofNatTuple hn (d' + 1) (k * tupleVal (ρ ∘ ys)))) := by
          intro k hk
          induction k with
          | zero =>
            have hz : ofNatTuple hn (d' + 1) 0 = z0 := tupleVal_injective (by
              rw [tupleVal_ofNatTuple hn (d' + 1) 0 (Nat.pow_pos hn)]
              exact ((tupleVal_eq_zero_iff z0).mpr fun _ => rfl).symm)
            rw [Nat.zero_mul, hz]
          | succ k ih =>
            have hxk : k + 1 < G.1 ^ (d' + 1) := lt_of_le_of_lt hk (tupleVal_lt (ρ ∘ xs))
            have hzk : (k + 1) * tupleVal (ρ ∘ ys) < G.1 ^ (d' + 1) :=
              lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (heq ▸ tupleVal_lt (ρ ∘ zs))
            have hzk0 : k * tupleVal (ρ ∘ ys) < G.1 ^ (d' + 1) :=
              lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hzk
            refine Relation.ReflTransGen.tail (ih (by omega)) ?_
            rw [hstep]
            have hL : ∀ a b : Fin (d' + 1) → Fin G.1, Fin.append a b ∘ Fin.castAdd (d' + 1) = a :=
              fun a b => funext (Fin.append_left a b)
            have hR : ∀ a b : Fin (d' + 1) → Fin G.1, Fin.append a b ∘ Fin.natAdd (d' + 1) = b :=
              fun a b => funext (Fin.append_right a b)
            simp only [hL, hR,
              tupleVal_ofNatTuple hn (d' + 1) k (by omega),
              tupleVal_ofNatTuple hn (d' + 1) (k + 1) hxk,
              tupleVal_ofNatTuple hn (d' + 1) (k * tupleVal (ρ ∘ ys)) hzk0,
              tupleVal_ofNatTuple hn (d' + 1) ((k + 1) * tupleVal (ρ ∘ ys)) hzk]
            exact ⟨trivial, (Nat.add_one_mul k _).symm⟩
        have hfinal := hstepBuild (tupleVal (ρ ∘ xs)) le_rfl
        have hx : ofNatTuple hn (d' + 1) (tupleVal (ρ ∘ xs)) = ρ ∘ xs :=
          tupleVal_injective (tupleVal_ofNatTuple hn _ _ (tupleVal_lt _))
        have hz : ofNatTuple hn (d' + 1) (tupleVal (ρ ∘ xs) * tupleVal (ρ ∘ ys)) = ρ ∘ zs :=
          tupleVal_injective (by rw [heq, tupleVal_ofNatTuple hn _ _ (tupleVal_lt _)])
        rwa [hx, hz] at hfinal

-- Single-variable addition, multiplication, and Euclidean division on `Fin G.1`.
def finAddF (x y z : ℕ) : TCFO :=
  tupleAddF (d := 1) (fun _ => x) (fun _ => y) (fun _ => z)

def finMulF (x y z : ℕ) : TCFO :=
  tupleMulF (d := 1) (fun _ => x) (fun _ => y) (fun _ => z)

def finDivModF (x b q r : ℕ) : TCFO :=
  .and (ltF r b)
    (.exists (.and (finMulF (q + 1) (b + 1) 0) (finAddF 0 (r + 1) (x + 1))))

theorem tcEval_finAddF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x y z : ℕ) :
    tcEval G ρ (tcBase G) (finAddF x y z) ↔ (ρ x).val + (ρ y).val = (ρ z).val := by
  simpa [finAddF, tupleVal_one] using
    tcEval_tupleAddF (d := 1) G ρ (fun _ => x) (fun _ => y) (fun _ => z)

theorem tcEval_finMulF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x y z : ℕ) :
    tcEval G ρ (tcBase G) (finMulF x y z) ↔ (ρ x).val * (ρ y).val = (ρ z).val := by
  simpa [finMulF, tupleVal_one] using
    tcEval_tupleMulF (d := 1) G ρ (fun _ => x) (fun _ => y) (fun _ => z)

theorem tcEval_finDivModF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (x b q r : ℕ) :
    tcEval G ρ (tcBase G) (finDivModF x b q r) ↔
      (ρ r).val < (ρ b).val ∧ (ρ q).val * (ρ b).val + (ρ r).val = (ρ x).val := by
  simp only [finDivModF, tcEval_and, tcEval_ltF, tcEval_exists, tcEval_finMulF, tcEval_finAddF,
    consEnv_zero, consEnv_succ]
  refine and_congr Iff.rfl ⟨fun ⟨w, hw1, hw2⟩ => by omega, fun h => ?_⟩
  exact ⟨⟨(ρ q).val * (ρ b).val, lt_of_le_of_lt (by omega) (ρ x).isLt⟩, rfl, h⟩

-- Division with remainder by 2 on `d`-tuples (`xs = 2 * qs + r`, `r < 2`).
def tupleDivMod2F {d : ℕ} (xs qs : Fin d → ℕ) (r : ℕ) : TCFO :=
  .or
    (.and (isConstF 0 r) (tupleAddF qs qs xs))
    (.and (isConstF 1 r)
      (existsN d (.and
        (tupleAddF (fun i => qs i + d) (fun i => qs i + d) (fun i => i.val))
        (tupleSuccF (d := d) (fun i => i.val) (fun i => xs i + d)))))

theorem tcEval_tupleDivMod2F {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (xs qs : Fin d → ℕ) (r : ℕ) :
    tcEval G ρ (tcBase G) (tupleDivMod2F xs qs r) ↔
      (ρ r).val < 2 ∧ tupleVal (ρ ∘ xs) = 2 * tupleVal (ρ ∘ qs) + (ρ r).val := by
  simp only [tupleDivMod2F, tcEval, tcEval_isConstF, tcEval_tupleAddF, tcEval_existsN,
    tcEval_tupleSuccF]
  have hq : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => qs i + d) = ρ ∘ qs :=
    fun w => funext fun i => extendEnv_add w ρ (qs i)
  have hx : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => xs i + d) = ρ ∘ xs :=
    fun w => funext fun i => extendEnv_add w ρ (xs i)
  have hw : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => i.val) = w :=
    fun w => funext fun i => extendEnv_lt w ρ i
  simp only [hq, hx, hw]
  constructor
  · rintro (⟨hr, hadd⟩ | ⟨hr, w, hadd, hsucc⟩) <;> omega
  · rintro ⟨hr, heq⟩
    have hrc : (ρ r).val = 0 ∨ (ρ r).val = 1 := by omega
    rcases hrc with hr0 | hr1
    · exact Or.inl ⟨hr0, by omega⟩
    · right
      have hn : 0 < G.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ r).isLt
      have hlt : 2 * tupleVal (ρ ∘ qs) < G.1 ^ d := lt_of_le_of_lt (by omega) (tupleVal_lt (ρ ∘ xs))
      refine ⟨hr1, ofNatTuple hn d (2 * tupleVal (ρ ∘ qs)), ?_⟩
      rw [tupleVal_ofNatTuple hn d _ hlt]; omega

-- Tripling and division with remainder by 3 on `d`-tuples (`xs = 3 * qs + r`, `r < 3`).
def tupleTripleF {d : ℕ} (qs ts : Fin d → ℕ) : TCFO :=
  existsN d (.and
    (tupleAddF (fun i => qs i + d) (fun i => qs i + d) (fun i => i.val))
    (tupleAddF (fun i => i.val) (fun i => qs i + d) (fun i => ts i + d)))

theorem tcEval_tupleTripleF {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (qs ts : Fin d → ℕ) :
    tcEval G ρ (tcBase G) (tupleTripleF qs ts) ↔
      tupleVal (ρ ∘ ts) = 3 * tupleVal (ρ ∘ qs) := by
  simp only [tupleTripleF, tcEval_existsN, tcEval, tcEval_tupleAddF]
  have hq : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => qs i + d) = ρ ∘ qs :=
    fun w => funext fun i => extendEnv_add w ρ (qs i)
  have ht : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => ts i + d) = ρ ∘ ts :=
    fun w => funext fun i => extendEnv_add w ρ (ts i)
  have hw : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => i.val) = w :=
    fun w => funext fun i => extendEnv_lt w ρ i
  simp only [hq, ht, hw]
  constructor
  · rintro ⟨w, h1, h2⟩; omega
  · intro heq
    cases d with
    | zero => exact ⟨Fin.elim0, by simp [tupleVal], by simp [tupleVal]⟩
    | succ d' =>
      have hn : 0 < G.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ (qs 0)).isLt
      have hlt : 2 * tupleVal (ρ ∘ qs) < G.1 ^ (d' + 1) :=
        lt_of_le_of_lt (by omega) (tupleVal_lt (ρ ∘ ts))
      refine ⟨ofNatTuple hn (d' + 1) (2 * tupleVal (ρ ∘ qs)), ?_⟩
      rw [tupleVal_ofNatTuple hn _ _ hlt]; omega

def tupleDivMod3F {d : ℕ} (xs qs : Fin d → ℕ) (r : ℕ) : TCFO :=
  .or
    (.and (isConstF 0 r) (tupleTripleF qs xs))
    (.or
      (.and (isConstF 1 r)
        (existsN d (.and
          (tupleTripleF (fun i => qs i + d) (fun i => i.val))
          (tupleSuccF (d := d) (fun i => i.val) (fun i => xs i + d)))))
      (.and (isConstF 2 r)
        (existsN d (existsN d (.and
          (tupleTripleF (fun i => qs i + 2 * d) (fun i => d + i.val))
          (.and
            (tupleSuccF (d := d) (fun i => d + i.val) (fun i => i.val))
            (tupleSuccF (d := d) (fun i => i.val) (fun i => xs i + 2 * d))))))))

theorem tcEval_tupleDivMod3F {d : ℕ} (G : TCOrderedGraph) (ρ : ℕ → Fin G.1)
    (xs qs : Fin d → ℕ) (r : ℕ) :
    tcEval G ρ (tcBase G) (tupleDivMod3F xs qs r) ↔
      (ρ r).val < 3 ∧ tupleVal (ρ ∘ xs) = 3 * tupleVal (ρ ∘ qs) + (ρ r).val := by
  simp only [tupleDivMod3F, tcEval, tcEval_isConstF, tcEval_tupleTripleF, tcEval_existsN,
    tcEval_tupleSuccF]
  have hq1 : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => qs i + d) = ρ ∘ qs :=
    fun w => funext fun i => extendEnv_add w ρ (qs i)
  have hx1 : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => xs i + d) = ρ ∘ xs :=
    fun w => funext fun i => extendEnv_add w ρ (xs i)
  have hw1 : ∀ w : Fin d → Fin G.1, (extendEnv w ρ ∘ fun i : Fin d => i.val) = w :=
    fun w => funext fun i => extendEnv_lt w ρ i
  have hq2 : ∀ w₁ w₂ : Fin d → Fin G.1,
      (extendEnv w₂ (extendEnv w₁ ρ) ∘ fun i : Fin d => qs i + 2 * d) = ρ ∘ qs :=
    fun w₁ w₂ => funext fun i => by
      simp only [Function.comp_apply, show qs i + 2 * d = (qs i + d) + d by omega, extendEnv_add]
  have hx2 : ∀ w₁ w₂ : Fin d → Fin G.1,
      (extendEnv w₂ (extendEnv w₁ ρ) ∘ fun i : Fin d => xs i + 2 * d) = ρ ∘ xs :=
    fun w₁ w₂ => funext fun i => by
      simp only [Function.comp_apply, show xs i + 2 * d = (xs i + d) + d by omega, extendEnv_add]
  have hw12 : ∀ w₁ w₂ : Fin d → Fin G.1,
      (extendEnv w₂ (extendEnv w₁ ρ) ∘ fun i : Fin d => d + i.val) = w₁ :=
    fun w₁ w₂ => funext fun i => by
      simp only [Function.comp_apply, extendEnv_add_left, extendEnv_lt]
  have hw22 : ∀ w₁ w₂ : Fin d → Fin G.1,
      (extendEnv w₂ (extendEnv w₁ ρ) ∘ fun i : Fin d => i.val) = w₂ :=
    fun w₁ w₂ => funext fun i => extendEnv_lt w₂ _ i
  simp only [hq1, hx1, hw1, hq2, hx2, hw12, hw22]
  constructor
  · rintro (⟨hr, h0⟩ | ⟨hr, w, h1, h2⟩ | ⟨hr, w₁, w₂, h1, h2, h3⟩) <;> omega
  · rintro ⟨hr, heq⟩
    have hn : 0 < G.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ r).isLt
    have hrc : (ρ r).val = 0 ∨ (ρ r).val = 1 ∨ (ρ r).val = 2 := by omega
    rcases hrc with hr0 | hr1 | hr2
    · exact Or.inl ⟨hr0, by omega⟩
    · right; left
      have hlt : 3 * tupleVal (ρ ∘ qs) < G.1 ^ d := lt_of_le_of_lt (by omega) (tupleVal_lt (ρ ∘ xs))
      refine ⟨hr1, ofNatTuple hn d (3 * tupleVal (ρ ∘ qs)), ?_⟩
      rw [tupleVal_ofNatTuple hn d _ hlt]; omega
    · right; right
      have hlt1 : 3 * tupleVal (ρ ∘ qs) < G.1 ^ d :=
        lt_of_le_of_lt (by omega) (tupleVal_lt (ρ ∘ xs))
      have hlt2 : 3 * tupleVal (ρ ∘ qs) + 1 < G.1 ^ d :=
        lt_of_le_of_lt (by omega) (tupleVal_lt (ρ ∘ xs))
      refine ⟨hr2, ofNatTuple hn d (3 * tupleVal (ρ ∘ qs)),
        ofNatTuple hn d (3 * tupleVal (ρ ∘ qs) + 1), ?_⟩
      rw [tupleVal_ofNatTuple hn d _ hlt1, tupleVal_ofNatTuple hn d _ hlt2]; omega

-- Power of 2 inside `Fin G.1`: `(ρ p).val = 2 ^ (ρ r).val` (for `2 ≤ G.1`).
def pow2F (r p : ℕ) : TCFO :=
  .exists (.exists (.and (isConstF 0 1) (.and (isConstF 1 0)
    (tcTuples (a := 2)
      (.and (isSuccF 0 2) (finAddF 1 1 3))
      (fun i : Fin 2 => if i.val = 0 then 1 else 0)
      (fun i : Fin 2 => if i.val = 0 then r + 2 else p + 2)))))

theorem tcEval_pow2F (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1) (r p : ℕ) :
    tcEval G ρ (tcBase G) (pow2F r p) ↔ (ρ p).val = 2 ^ (ρ r).val := by
  simp only [pow2F, tcEval_exists, tcEval_and, tcEval_isConstF, tcEval_tcTuples,
    consEnv_zero, consEnv_succ]
  have hstep : ∀ (ρ' : ℕ → Fin G.1) (s t : Fin 2 → Fin G.1),
      tcEval G (tcBodyEnv s t ρ') (tcBase G) (.and (isSuccF 0 2) (finAddF 1 1 3)) ↔
        (t 0).val = (s 0).val + 1 ∧ (t 1).val = 2 * (s 1).val := by
    intro ρ' s t
    simp only [tcEval_and, tcEval_isSuccF, tcEval_finAddF]
    have h0 : tcBodyEnv s t ρ' 0 = s 0 := tcBodyEnv_left s t ρ' 0
    have h1 : tcBodyEnv s t ρ' 1 = s 1 := tcBodyEnv_left s t ρ' 1
    have h2' : tcBodyEnv s t ρ' 2 = t 0 := tcBodyEnv_right s t ρ' 0
    have h3 : tcBodyEnv s t ρ' 3 = t 1 := tcBodyEnv_right s t ρ' 1
    rw [h0, h1, h2', h3]; omega
  constructor
  · rintro ⟨a0, a1, ha0, ha1, hreach⟩
    have hinv : ∀ u v : Fin 2 → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv a1 (consEnv a0 ρ))) (tcBase G)
            (.and (isSuccF 0 2) (finAddF 1 1 3)))
          u v →
        (u 0).val = 0 → (u 1).val = 1 → (v 1).val = 2 ^ (v 0).val := by
      intro u v hr hu0 hu1
      induction hr with
      | refl => simp [hu0, hu1]
      | tail _ hst ih =>
        obtain ⟨h0, h1⟩ := (hstep _ _ _).mp hst
        rw [h1, ih, h0, Nat.pow_succ']
    have hres := hinv _ _ hreach ha0 ha1
    simpa [consEnv] using hres
  · intro heq
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, ?_⟩
    have hbuild : ∀ k ≤ (ρ r).val, (hk : k < G.1) → (hp : 2 ^ k < G.1) →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)))
            (tcBase G) (.and (isSuccF 0 2) (finAddF 1 1 3)))
          (fun i : Fin 2 => consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)
            (if i.val = 0 then 1 else 0))
          (fun i : Fin 2 => if i.val = 0 then ⟨k, hk⟩ else ⟨2 ^ k, hp⟩) := by
      intro k hk hkg hpg
      induction k with
      | zero =>
        have hstart : (fun i : Fin 2 => consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)
            (if i.val = 0 then 1 else 0)) =
            (fun i : Fin 2 => if i.val = 0 then ⟨0, hkg⟩ else ⟨2 ^ 0, hpg⟩) := by
          funext i
          rcases i with ⟨_ | _ | _, hi⟩
          · rfl
          · rfl
          · omega
        rw [hstart]
      | succ k ih =>
        have hpg' : 2 ^ k < G.1 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hpg
        refine Relation.ReflTransGen.tail (ih (by omega) (by omega) hpg') ?_
        rw [hstep]; simp [Nat.pow_succ']
    have hfinal := hbuild (ρ r).val le_rfl (ρ r).isLt (heq ▸ (ρ p).isLt)
    have hend : (fun i : Fin 2 => if i.val = 0 then (⟨(ρ r).val, (ρ r).isLt⟩ : Fin G.1)
        else ⟨2 ^ (ρ r).val, heq ▸ (ρ p).isLt⟩) =
        (fun i : Fin 2 => consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)
          (if i.val = 0 then r + 2 else p + 2)) := by
      funext i; rcases i with ⟨_ | _ | _, hi⟩ <;> try omega
      · exact Fin.ext rfl
      · exact Fin.ext heq.symm
    rwa [hend] at hfinal

-- Bit extraction on `d`-tuples: `(tupleVal xs).testBit (ρ idx).val = true` (for `2 ≤ G.1`).
def tupleBitF {d : ℕ} (xs : Fin d → ℕ) (idx : ℕ) : TCFO :=
  .exists (existsN d (.and (isConstF 0 d)
    (.and
      (tcTuples (a := d + 1)
        (.and (isSuccF 0 (d + 1))
          (.exists (tupleDivMod2F
            (fun i : Fin d => i.val + 2)
            (fun i : Fin d => d + 1 + i.val + 2)
            0)))
        (Fin.cons d (fun i : Fin d => xs i + (d + 1)))
        (Fin.cons (idx + (d + 1)) (fun i : Fin d => i.val)))
      (existsN d (.exists (.and
        (tupleDivMod2F (fun i : Fin d => i.val + (d + 1)) (fun i : Fin d => i.val + 1) 0)
        (isConstF 1 0)))))))

theorem tcEval_tupleBitF {d : ℕ} (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1)
    (xs : Fin d → ℕ) (idx : ℕ) :
    tcEval G ρ (tcBase G) (tupleBitF xs idx) ↔
      (tupleVal (ρ ∘ xs)).testBit (ρ idx).val = true := by
  simp only [tupleBitF, tcEval_exists, tcEval_existsN, tcEval_and, tcEval_isConstF, tcEval_tcTuples]
  have hstep : ∀ (ρ' : ℕ → Fin G.1) (s t : Fin (d + 1) → Fin G.1),
      tcEval G (tcBodyEnv s t ρ') (tcBase G)
        (.and (isSuccF 0 (d + 1))
          (.exists (tupleDivMod2F
            (fun i : Fin d => i.val + 2)
            (fun i : Fin d => d + 1 + i.val + 2)
            0))) ↔
        (t 0).val = (s 0).val + 1 ∧
        tupleVal (fun i : Fin d => t i.succ) = tupleVal (fun i : Fin d => s i.succ) / 2 := by
    intro ρ' s t
    simp only [tcEval_and, tcEval_isSuccF, tcEval_exists, tcEval_tupleDivMod2F, consEnv_zero]
    have h0 : tcBodyEnv s t ρ' 0 = s 0 := tcBodyEnv_left s t ρ' 0
    have hd1 : tcBodyEnv s t ρ' (d + 1) = t 0 := tcBodyEnv_right s t ρ' 0
    rw [h0, hd1]
    refine and_congr Iff.rfl ?_
    have hs : ∀ rem : Fin G.1,
        (consEnv rem (tcBodyEnv s t ρ') ∘ fun i : Fin d => i.val + 2) =
        fun i : Fin d => s i.succ := fun rem => funext fun i => by
      simp only [Function.comp_apply, show i.val + 2 = (i.val + 1) + 1 by omega, consEnv_succ]
      exact tcBodyEnv_left s t ρ' i.succ
    have ht : ∀ rem : Fin G.1,
        (consEnv rem (tcBodyEnv s t ρ') ∘ fun i : Fin d => d + 1 + i.val + 2) =
        fun i : Fin d => t i.succ := fun rem => funext fun i => by
      simp only [Function.comp_apply,
        show d + 1 + i.val + 2 = ((d + 1) + (i.val + 1)) + 1 by omega, consEnv_succ]
      exact tcBodyEnv_right s t ρ' i.succ
    simp only [hs, ht]
    refine ⟨fun ⟨rem, hr, heq⟩ => by omega, fun hdiv => ?_⟩
    exact ⟨⟨tupleVal (fun i : Fin d => s i.succ) % 2,
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h2⟩, Nat.mod_lt _ (by omega), by simp; omega⟩
  have hodd : ∀ (w : Fin d → Fin G.1) (ρ' : ℕ → Fin G.1),
      (∃ q : Fin d → Fin G.1, ∃ rem : Fin G.1,
        tcEval G (consEnv rem (extendEnv q (extendEnv w ρ'))) (tcBase G)
          (tupleDivMod2F (fun i : Fin d => i.val + (d + 1)) (fun i : Fin d => i.val + 1) 0) ∧
        (consEnv rem (extendEnv q (extendEnv w ρ')) 0).val = 1) ↔
        tupleVal w % 2 = 1 := by
    intro w ρ'
    simp only [tcEval_tupleDivMod2F, consEnv_zero]
    have hw' : ∀ (q : Fin d → Fin G.1) (rem : Fin G.1),
        (consEnv rem (extendEnv q (extendEnv w ρ')) ∘ fun i : Fin d => i.val + (d + 1)) = w :=
      fun q rem => funext fun i => by
        simp only [Function.comp_apply, show i.val + (d + 1) = (i.val + d) + 1 by omega,
          consEnv_succ, extendEnv_add, extendEnv_lt]
    have hq' : ∀ (q : Fin d → Fin G.1) (rem : Fin G.1),
        (consEnv rem (extendEnv q (extendEnv w ρ')) ∘ fun i : Fin d => i.val + 1) = q :=
      fun q rem => funext fun i => by simp [consEnv_succ, extendEnv_lt]
    simp only [hw', hq']
    constructor
    · rintro ⟨q, rem, ⟨_, hdm⟩, h1⟩; omega
    · intro hmod
      have hqlt : tupleVal w / 2 < G.1 ^ d := lt_of_le_of_lt (Nat.div_le_self _ _) (tupleVal_lt w)
      refine ⟨ofNatTuple (by omega : 0 < G.1) d (tupleVal w / 2), ⟨1, by omega⟩, ⟨by simp, ?_⟩, rfl⟩
      rw [tupleVal_ofNatTuple (by omega) d _ hqlt]; simp; omega
  simp only [hodd]
  have hstartEq : ∀ (a0 : Fin G.1) (w : Fin d → Fin G.1),
      (fun i : Fin (d + 1) => extendEnv w (consEnv a0 ρ)
        ((Fin.cons d (fun j : Fin d => xs j + (d + 1)) : Fin (d + 1) → ℕ) i)) =
        Fin.cons a0 (ρ ∘ xs) := fun a0 w => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using extendEnv_add w (consEnv a0 ρ) 0
    · simp only [Fin.cons_succ, show xs j + (d + 1) = (xs j + 1) + d by omega,
        extendEnv_add, consEnv_succ, Function.comp_apply]
  have hendEq : ∀ (a0 : Fin G.1) (w : Fin d → Fin G.1),
      (fun i : Fin (d + 1) => extendEnv w (consEnv a0 ρ)
        ((Fin.cons (idx + (d + 1)) (fun j : Fin d => j.val) : Fin (d + 1) → ℕ) i)) =
        Fin.cons (ρ idx) w := fun a0 w => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, show idx + (d + 1) = (idx + 1) + d by omega,
        extendEnv_add, consEnv_succ]
    · simp [extendEnv_lt]
  have ha0Eq : ∀ (a0 : Fin G.1) (w : Fin d → Fin G.1),
      extendEnv w (consEnv a0 ρ) d = a0 := fun a0 w => by
    simpa using extendEnv_add w (consEnv a0 ρ) 0
  simp only [hstartEq, hendEq, ha0Eq]
  constructor
  · rintro ⟨a0, w, ha0val, hreach, hmod⟩
    have hinv : ∀ v : Fin (d + 1) → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (extendEnv w (consEnv a0 ρ))) (tcBase G)
            (.and (isSuccF 0 (d + 1))
              (.exists (tupleDivMod2F
                (fun i : Fin d => i.val + 2)
                (fun i : Fin d => d + 1 + i.val + 2)
                0))))
          (Fin.cons a0 (ρ ∘ xs)) v →
        tupleVal (fun i : Fin d => v i.succ) = tupleVal (ρ ∘ xs) / 2 ^ (v 0).val := by
      intro v hr
      induction hr with
      | refl => simp [ha0val]; rfl
      | tail _ hst ih =>
        obtain ⟨h0, hdiv⟩ := (hstep _ _ _).mp hst
        rw [hdiv, ih, h0, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hwval := hinv _ hreach
    simp only [Fin.cons_zero, Fin.cons_succ] at hwval
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hwval]
    exact hmod
  · intro hbit
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit
    have hwlt : tupleVal (ρ ∘ xs) / 2 ^ (ρ idx).val < G.1 ^ d :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (tupleVal_lt (ρ ∘ xs))
    let w := ofNatTuple (by omega : 0 < G.1) d (tupleVal (ρ ∘ xs) / 2 ^ (ρ idx).val)
    refine ⟨⟨0, by omega⟩, w, rfl, ?_, by rw [tupleVal_ofNatTuple (by omega) d _ hwlt]; exact hbit⟩
    have hbuild : ∀ k ≤ (ρ idx).val, (hk : k < G.1) →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (extendEnv w (consEnv ⟨0, by omega⟩ ρ))) (tcBase G)
            (.and (isSuccF 0 (d + 1))
              (.exists (tupleDivMod2F
                (fun i : Fin d => i.val + 2)
                (fun i : Fin d => d + 1 + i.val + 2)
                0))))
          (Fin.cons ⟨0, by omega⟩ (ρ ∘ xs))
          (Fin.cons ⟨k, hk⟩ (ofNatTuple (by omega : 0 < G.1) d (tupleVal (ρ ∘ xs) / 2 ^ k))) := by
      intro k hk hkg
      induction k with
      | zero =>
        have h0 : ofNatTuple (by omega : 0 < G.1) d (tupleVal (ρ ∘ xs) / 2 ^ 0) = ρ ∘ xs :=
          tupleVal_injective (by
            rw [Nat.pow_zero, Nat.div_one, tupleVal_ofNatTuple _ d _ (tupleVal_lt _)])
        rw [h0]
      | succ k ih =>
        refine Relation.ReflTransGen.tail (ih (by omega) (by omega)) ?_
        rw [hstep]
        have hlt1 : tupleVal (ρ ∘ xs) / 2 ^ k < G.1 ^ d :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (tupleVal_lt (ρ ∘ xs))
        have hlt2 : tupleVal (ρ ∘ xs) / 2 ^ (k + 1) < G.1 ^ d :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (tupleVal_lt (ρ ∘ xs))
        simp only [Fin.cons_zero, Fin.cons_succ,
          tupleVal_ofNatTuple _ d _ hlt1, tupleVal_ofNatTuple _ d _ hlt2,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        exact ⟨trivial, trivial⟩
    have hfinal := hbuild (ρ idx).val le_rfl (ρ idx).isLt
    have hidx : (⟨(ρ idx).val, (ρ idx).isLt⟩ : Fin G.1) = ρ idx := Fin.ext rfl
    rwa [hidx] at hfinal

-- Single-variable bit extraction: `(ρ x).val.testBit (ρ idx).val = true` (for `2 ≤ G.1`).
def bitF (x idx : ℕ) : TCFO :=
  tupleBitF (d := 1) (fun _ => x) idx

theorem tcEval_bitF (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1) (x idx : ℕ) :
    tcEval G ρ (tcBase G) (bitF x idx) ↔ (ρ x).val.testBit (ρ idx).val = true := by
  simpa [bitF, tupleVal_one] using tcEval_tupleBitF (d := 1) G h2 ρ (fun _ => x) idx

-- Bit extraction on `G.1` itself: `G.1.testBit (ρ idx).val = true` (for `2 ≤ G.1`).
def domainBitF (idx : ℕ) : TCFO :=
  .exists (.exists (.and (isConstF 0 1) (.and (isConstF 1 0)
    (tupleBitF (d := 2) (fun i : Fin 2 => if i.val = 0 then 0 else 1) (idx + 2)))))

theorem tcEval_domainBitF (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1) (idx : ℕ) :
    tcEval G ρ (tcBase G) (domainBitF idx) ↔ G.1.testBit (ρ idx).val = true := by
  simp only [domainBitF, tcEval_exists, tcEval_and, tcEval_isConstF, tcEval_tupleBitF G h2,
    consEnv_zero, consEnv_succ]
  constructor
  · rintro ⟨a0, a1, ha0, ha1, hbit⟩
    have hval : tupleVal (consEnv a1 (consEnv a0 ρ) ∘
        fun i : Fin 2 => if i.val = 0 then 0 else 1) = G.1 := by
      rw [tupleVal_two]; simp [ha0, ha1]
    rwa [hval] at hbit
  · intro hbit
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, ?_⟩
    have hval : tupleVal (consEnv (⟨1, by omega⟩ : Fin G.1) (consEnv ⟨0, by omega⟩ ρ) ∘
        fun i : Fin 2 => if i.val = 0 then 0 else 1) = G.1 := by
      rw [tupleVal_two]; simp
    rwa [hval]

-- Floor base-2 logarithm of `G.1`: `(ρ l).val = Nat.log 2 G.1` (for `2 ≤ G.1`).
def log2F (l : ℕ) : TCFO :=
  .exists (.exists (.and (isConstF 0 1) (.and (isConstF 1 0)
    (tcTuples (a := 3)
      (.and (isSuccF 0 3)
        (.exists (tupleDivMod2F (d := 2)
          (fun i : Fin 2 => i.val + 2)
          (fun i : Fin 2 => i.val + 5)
          0)))
      (fun i : Fin 3 => if i.val = 0 then 1 else if i.val = 1 then 0 else 1)
      (fun i : Fin 3 => if i.val = 0 then l + 2 else if i.val = 1 then 1 else 0)))))

theorem tcEval_log2F (G : TCOrderedGraph) (h2 : 2 ≤ G.1) (ρ : ℕ → Fin G.1) (l : ℕ) :
    tcEval G ρ (tcBase G) (log2F l) ↔ (ρ l).val = Nat.log 2 G.1 := by
  simp only [log2F, tcEval_exists, tcEval_and, tcEval_isConstF, tcEval_tcTuples,
    consEnv_zero, consEnv_succ]
  have hstep : ∀ (ρ' : ℕ → Fin G.1) (s t : Fin 3 → Fin G.1),
      tcEval G (tcBodyEnv s t ρ') (tcBase G)
        (.and (isSuccF 0 3)
          (.exists (tupleDivMod2F (d := 2)
            (fun i : Fin 2 => i.val + 2)
            (fun i : Fin 2 => i.val + 5)
            0))) ↔
        (t 0).val = (s 0).val + 1 ∧
        tupleVal (fun i : Fin 2 => t i.succ) = tupleVal (fun i : Fin 2 => s i.succ) / 2 := by
    intro ρ' s t
    simp only [tcEval_and, tcEval_isSuccF, tcEval_exists, tcEval_tupleDivMod2F, consEnv_zero]
    have h0 : tcBodyEnv s t ρ' 0 = s 0 := tcBodyEnv_left s t ρ' 0
    have h3 : tcBodyEnv s t ρ' 3 = t 0 := tcBodyEnv_right s t ρ' 0
    rw [h0, h3]
    refine and_congr Iff.rfl ?_
    have hs : ∀ rem : Fin G.1,
        (consEnv rem (tcBodyEnv s t ρ') ∘ fun i : Fin 2 => i.val + 2) =
        fun i : Fin 2 => s i.succ := fun rem => funext fun i => by
      simp only [Function.comp_apply, show i.val + 2 = (i.val + 1) + 1 by omega, consEnv_succ]
      exact tcBodyEnv_left s t ρ' i.succ
    have ht : ∀ rem : Fin G.1,
        (consEnv rem (tcBodyEnv s t ρ') ∘ fun i : Fin 2 => i.val + 5) =
        fun i : Fin 2 => t i.succ := fun rem => funext fun i => by
      simp only [Function.comp_apply, show i.val + 5 = (3 + (i.val + 1)) + 1 by omega, consEnv_succ]
      exact tcBodyEnv_right s t ρ' i.succ
    simp only [hs, ht]
    refine ⟨fun ⟨rem, _, heq⟩ => by omega, fun hdiv => ?_⟩
    exact ⟨⟨tupleVal (fun i : Fin 2 => s i.succ) % 2,
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h2⟩, Nat.mod_lt _ (by omega), by simp; omega⟩
  constructor
  · rintro ⟨a0, a1, ha0, ha1, hreach⟩
    have hinv : ∀ u v : Fin 3 → Fin G.1,
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv a1 (consEnv a0 ρ))) (tcBase G)
            (.and (isSuccF 0 3)
              (.exists (tupleDivMod2F (d := 2)
                (fun i : Fin 2 => i.val + 2)
                (fun i : Fin 2 => i.val + 5)
                0))))
          u v →
        (u 0).val = 0 → tupleVal (fun i : Fin 2 => u i.succ) = G.1 →
        tupleVal (fun i : Fin 2 => v i.succ) = G.1 / 2 ^ (v 0).val := by
      intro u v hr hu0 huv
      induction hr with
      | refl => simp [hu0, huv]
      | tail _ hst ih =>
        obtain ⟨h0, hdiv⟩ := (hstep _ _ _).mp hst
        rw [hdiv, ih, h0, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have huv : tupleVal (fun i : Fin 2 => consEnv a1 (consEnv a0 ρ)
        (if i.succ.val = 0 then 1 else if i.succ.val = 1 then 0 else 1)) = G.1 := by
      rw [tupleVal_two]; simp [ha0, ha1]
    have hres := hinv _ _ hreach ha0 huv
    have hendv : tupleVal (fun i : Fin 2 => consEnv a1 (consEnv a0 ρ)
        (if i.succ.val = 0 then l + 2 else if i.succ.val = 1 then 1 else 0)) = 1 := by
      rw [tupleVal_two]; simp [ha0, ha1]
    rw [hendv] at hres
    have hres' : 1 = G.1 / 2 ^ (ρ l).val := by simpa using hres
    have hpow_pos : 0 < 2 ^ (ρ l).val := Nat.pow_pos (by omega)
    have hle : 2 ^ (ρ l).val ≤ G.1 := by
      have := Nat.div_mul_le_self G.1 (2 ^ (ρ l).val)
      rw [← hres', Nat.one_mul] at this; exact this
    have hlt : G.1 < 2 ^ ((ρ l).val + 1) := by
      rw [Nat.pow_succ']
      have := Nat.lt_div_mul_add hpow_pos (a := G.1)
      rw [← hres', Nat.one_mul] at this; omega
    exact ((Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hle, hlt⟩).symm
  · intro hl
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, ?_⟩
    have hn2 : G.1 < G.1 ^ 2 := by
      calc G.1 = G.1 * 1 := (Nat.mul_one _).symm
        _ < G.1 * G.1 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = G.1 ^ 2 := (Nat.pow_two _).symm
    have hbuild : ∀ k ≤ Nat.log 2 G.1, (hk : k < G.1) →
        Relation.ReflTransGen
          (fun s t => tcEval G (tcBodyEnv s t (consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)))
            (tcBase G)
            (.and (isSuccF 0 3)
              (.exists (tupleDivMod2F (d := 2)
                (fun i : Fin 2 => i.val + 2)
                (fun i : Fin 2 => i.val + 5)
                0))))
          (fun i : Fin 3 => consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)
            (if i.val = 0 then 1 else if i.val = 1 then 0 else 1))
          (Fin.cons ⟨k, hk⟩ (ofNatTuple (by omega : 0 < G.1) 2 (G.1 / 2 ^ k))) := by
      intro k hk hkg
      induction k with
      | zero =>
        have h2eq : (fun i : Fin 2 => consEnv (⟨1, by omega⟩ : Fin G.1) (consEnv ⟨0, by omega⟩ ρ)
            (if i.succ.val = 0 then 1 else if i.succ.val = 1 then 0 else 1)) =
            ofNatTuple (by omega : 0 < G.1) 2 (G.1 / 2 ^ 0) := tupleVal_injective (by
          rw [Nat.pow_zero, Nat.div_one, tupleVal_ofNatTuple _ 2 G.1 hn2, tupleVal_two]; simp)
        have hstart : (fun i : Fin 3 => consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)
            (if i.val = 0 then 1 else if i.val = 1 then 0 else 1)) =
            Fin.cons ⟨0, hkg⟩ (ofNatTuple (by omega : 0 < G.1) 2 (G.1 / 2 ^ 0)) := by
          funext i; exact Fin.cases rfl (fun j => congrFun h2eq j) i
        rw [hstart]
      | succ k ih =>
        refine Relation.ReflTransGen.tail (ih (by omega) (by omega)) ?_
        rw [hstep]
        have hlt1 : G.1 / 2 ^ k < G.1 ^ 2 := lt_of_le_of_lt (Nat.div_le_self _ _) hn2
        have hlt2 : G.1 / 2 ^ (k + 1) < G.1 ^ 2 := lt_of_le_of_lt (Nat.div_le_self _ _) hn2
        simp only [Fin.cons_zero, Fin.cons_succ,
          tupleVal_ofNatTuple _ 2 _ hlt1, tupleVal_ofNatTuple _ 2 _ hlt2,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        exact ⟨trivial, trivial⟩
    have hloglt : Nat.log 2 G.1 < G.1 := Nat.log_lt_self 2 (by omega)
    have hfinal := hbuild (Nat.log 2 G.1) le_rfl hloglt
    have hdiv1 : G.1 / 2 ^ Nat.log 2 G.1 = 1 := by
      have h1 : 2 ^ Nat.log 2 G.1 ≤ G.1 := Nat.pow_log_le_self 2 (by omega)
      have h2' : G.1 < 2 ^ (Nat.log 2 G.1 + 1) := Nat.lt_pow_succ_log_self (by omega) G.1
      rw [Nat.pow_succ'] at h2'
      have hge : 1 ≤ G.1 / 2 ^ Nat.log 2 G.1 :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by simpa using h1)
      have hlt' : G.1 / 2 ^ Nat.log 2 G.1 < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by simpa [Nat.mul_comm] using h2')
      omega
    have hend : Fin.cons ⟨Nat.log 2 G.1, hloglt⟩
        (ofNatTuple (by omega : 0 < G.1) 2 (G.1 / 2 ^ Nat.log 2 G.1)) =
        (fun i : Fin 3 => consEnv ⟨1, by omega⟩ (consEnv ⟨0, by omega⟩ ρ)
          (if i.val = 0 then l + 2 else if i.val = 1 then 1 else 0)) := by
      have h2eq : ofNatTuple (by omega : 0 < G.1) 2 1 =
          (fun i : Fin 2 => consEnv (⟨1, by omega⟩ : Fin G.1) (consEnv ⟨0, by omega⟩ ρ)
            (if i.succ.val = 0 then l + 2 else if i.succ.val = 1 then 1 else 0)) :=
        tupleVal_injective (by
          rw [tupleVal_ofNatTuple _ 2 1 (by omega), tupleVal_two]; simp)
      rw [hdiv1]
      funext i
      exact Fin.cases (Fin.ext hl.symm) (fun j => congrFun h2eq j) i
    rwa [hend] at hfinal

-- `n.size = Nat.log 2 n + 1` for every `n ≥ 1`.
theorem nat_size_eq_log2_succ {n : ℕ} (hn : 0 < n) : n.size = Nat.log 2 n + 1 := by
  have hle : n.size ≤ Nat.log 2 n + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by omega) n)
  have hgt : Nat.log 2 n < n.size :=
    Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by omega))
  omega

-- `n.size < n` for every `n ≥ 3`.
theorem nat_size_lt_self {n : ℕ} (hn : 3 ≤ n) : n.size < n := by
  rw [nat_size_eq_log2_succ (by omega)]
  have hpow : n < 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    induction k with
    | zero => decide
    | succ k ih =>
      have : k + 3 + 1 - 1 = (k + 3 - 1) + 1 := by omega
      rw [this, Nat.pow_succ']; omega
  have hlt : Nat.log 2 n < n - 1 := Nat.log_lt_of_lt_pow (by omega) hpow
  omega

-- Bit-length of `G.1`: `(ρ s).val = G.1.size` (for `3 ≤ G.1`).
def natSizeF (s : ℕ) : TCFO :=
  .exists (.and (log2F 0) (isSuccF 0 (s + 1)))

theorem tcEval_natSizeF (G : TCOrderedGraph) (h3 : 3 ≤ G.1) (ρ : ℕ → Fin G.1) (s : ℕ) :
    tcEval G ρ (tcBase G) (natSizeF s) ↔ (ρ s).val = G.1.size := by
  simp only [natSizeF, tcEval_exists, tcEval, tcEval_log2F G (by omega), tcEval_isSuccF,
    consEnv_zero, consEnv_succ]
  rw [nat_size_eq_log2_succ (by omega)]
  exact ⟨fun ⟨l, hl, hs⟩ => by omega,
    fun hs => ⟨⟨Nat.log 2 G.1, Nat.log_lt_self 2 (by omega)⟩, rfl, hs⟩⟩

-- First-order domain-size predicates and small-graph lookup formulas.
def hasSizeF : ℕ → TCFO
  | 0 => ff
  | k + 1 => .exists (.and (isConstF k 0) (isMaxF 0))

def hasSizeGeF : ℕ → TCFO
  | 0 => tt
  | k + 1 => .exists (isConstF k 0)

theorem isFO_hasSizeF (m : ℕ) : IsFO (hasSizeF m) := by
  cases m with
  | zero => exact isFO_ff
  | succ k => exact ⟨isFO_isConstF k 0, isFO_isMaxF 0⟩

theorem isFO_hasSizeGeF (m : ℕ) : IsFO (hasSizeGeF m) := by
  cases m with
  | zero => exact isFO_tt
  | succ k => exact isFO_isConstF k 0

theorem tcEval_hasSizeF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (m : ℕ) :
    tcEval G ρ (tcBase G) (hasSizeF m) ↔ G.1 = m := by
  cases m with
  | zero =>
    simp only [hasSizeF, tcEval_ff, false_iff]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ 0).isLt)
  | succ k =>
    simp only [hasSizeF, tcEval_exists, tcEval_and, tcEval_isConstF, tcEval_isMaxF, consEnv_zero]
    exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨⟨k, by omega⟩, rfl, by simp [h]⟩⟩

theorem tcEval_hasSizeGeF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (m : ℕ) :
    tcEval G ρ (tcBase G) (hasSizeGeF m) ↔ m ≤ G.1 := by
  cases m with
  | zero => simp [hasSizeGeF]
  | succ k =>
    simp only [hasSizeGeF, tcEval_exists, tcEval_isConstF, consEnv_zero]
    exact ⟨fun ⟨a, ha⟩ => by have := a.isLt; omega, fun h => ⟨⟨k, by omega⟩, rfl⟩⟩

-- Exact edge-table match formula for a fixed graph of size `m`.
private def edgeCellF (a b : ℕ) (bit : Bool) : TCFO :=
  .exists (.exists (.and (isConstF a 1) (.and (isConstF b 0)
    (if bit then edgeF 1 0 else .not (edgeF 1 0)))))

private theorem isFO_edgeCellF (a b : ℕ) (bit : Bool) : IsFO (edgeCellF a b bit) := by
  refine ⟨isFO_isConstF a 1, isFO_isConstF b 0, ?_⟩
  cases bit <;> exact isFO_edgeF 1 0

private def matchesGraphF (m : ℕ) (T : Fin (m * m) → Bool) : TCFO :=
  .and (hasSizeF m)
    (bigAnd (List.ofFn fun idx : Fin (m * m) =>
      edgeCellF (idx.val / m) (idx.val % m) (T idx)))

private theorem isFO_matchesGraphF (m : ℕ) (T : Fin (m * m) → Bool) :
    IsFO (matchesGraphF m T) := by
  refine ⟨isFO_hasSizeF m, isFO_bigAnd fun _ h => ?_⟩
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
  exact isFO_edgeCellF _ _ _

private theorem tcEval_matchesGraphF (G : TCOrderedGraph) (hT : G.2.length = G.1 * G.1)
    (ρ : ℕ → Fin G.1) (m : ℕ) (T : Fin (m * m) → Bool) :
    tcEval G ρ (tcBase G) (matchesGraphF m T) ↔ G = (m, List.ofFn T) := by
  simp only [matchesGraphF, tcEval_and, tcEval_hasSizeF, tcEval_bigAnd, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨hm, hcells⟩
    rcases G with ⟨n, es⟩
    simp only at hm hT hcells
    subst hm
    have hlen : es.length = (List.ofFn T).length := by simp [hT]
    refine Prod.ext rfl (List.ext_getElem hlen fun k hk _ => ?_)
    have hk' : k < n * n := hT ▸ hk
    have hcell := hcells ⟨k, hk'⟩
    simp only [edgeCellF, tcEval_exists, tcEval_and, tcEval_isConstF,
      consEnv_zero, consEnv_succ] at hcell
    obtain ⟨u, v, hu, hv, hedge⟩ := hcell
    have hpos : u.val * n + v.val = k := by rw [hu, hv, Nat.mul_comm, Nat.div_add_mod]
    have hget : es.getD k false = es[k] := by simp [List.getD_eq_getElem?_getD, hk]
    simp only [List.getElem_ofFn]
    cases hb : T ⟨k, hk'⟩
    · rw [hb] at hedge
      simp only [Bool.false_eq_true, ↓reduceIte, tcEval_not, tcEval_edgeF, consEnv_zero,
        consEnv_succ, tcEdge, hpos, hget] at hedge
      cases hval : es[k] with
      | false => rfl
      | true => exact (hedge hval).elim
    · rw [hb] at hedge
      simp only [↓reduceIte, tcEval_edgeF, consEnv_zero, consEnv_succ, tcEdge, hpos, hget] at hedge
      exact hedge
  · intro hG
    rcases G with ⟨n, es⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hG
    refine ⟨rfl, fun idx => ?_⟩
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ idx.isLt
    have hdiv : idx.val / n < n := (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt
    have hmod : idx.val % n < n := Nat.mod_lt _ hn
    simp only [edgeCellF, tcEval_exists, tcEval_and, tcEval_isConstF, consEnv_zero, consEnv_succ]
    refine ⟨⟨idx.val / n, hdiv⟩, ⟨idx.val % n, hmod⟩, rfl, rfl, ?_⟩
    have hpos : (idx.val / n) * n + idx.val % n = idx.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    cases hb : T idx <;> simp [tcEval_not, tcEval_edgeF, tcEdge, hpos, hb]

-- Any class of canonical ordered graphs of bounded size `0 < G.1 < N₀` is FO-definable.
theorem exists_fo_of_lt_bound (N₀ : ℕ) (K : Set TCOrderedGraph) :
    ∃ φ : TCFO, IsFO φ ∧ ∀ G : TCOrderedGraph, G.2.length = G.1 * G.1 →
      (hpos : 0 < G.1) → G.1 < N₀ → (tcSat G hpos φ ↔ G ∈ K) := by
  classical
  let perSize (m : ℕ) : TCFO :=
    bigOr ((Finset.univ.filter fun T : Fin (m * m) → Bool => (m, List.ofFn T) ∈ K).toList.map
      (matchesGraphF m))
  let φ : TCFO := bigOr ((List.range N₀).map perSize)
  refine ⟨φ, ?_, ?_⟩
  · refine isFO_bigOr fun ψ hψ => ?_
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hψ
    refine isFO_bigOr fun χ hχ => ?_
    obtain ⟨T, -, rfl⟩ := List.mem_map.mp hχ
    exact isFO_matchesGraphF m T
  · intro G hT hpos hlt
    simp only [tcSat, φ, tcEval_bigOr, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨m, _, rfl⟩, hper⟩
      simp only [perSize, tcEval_bigOr, List.mem_map, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_univ, true_and] at hper
      obtain ⟨_, ⟨T, hTK, rfl⟩, hmatch⟩ := hper
      rw [tcEval_matchesGraphF G hT] at hmatch
      rwa [hmatch]
    · intro hGK
      refine ⟨perSize G.1, ⟨G.1, hlt, rfl⟩, ?_⟩
      simp only [perSize, tcEval_bigOr, List.mem_map, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_univ, true_and]
      let T : Fin (G.1 * G.1) → Bool := fun i => G.2[i.val]'(by omega)
      have hof : List.ofFn T = G.2 := List.ext_getElem (by simp [hT]) fun k hk _ => by simp [T]
      have hGeq : (G.1, List.ofFn T) = G := Prod.ext rfl hof
      refine ⟨matchesGraphF G.1 T, ⟨T, hGeq.symm ▸ hGK, rfl⟩, ?_⟩
      rw [tcEval_matchesGraphF G hT]
      exact hGeq.symm

end Cslib.Complexity.FOTC.Internal
