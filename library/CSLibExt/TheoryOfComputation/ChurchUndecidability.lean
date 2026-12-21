/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.GodelNumbering
public import CSLibExt.Logics.FirstOrder.Arithmetic
public import Mathlib.Computability.RE
import Mathlib.Computability.Halting
import Mathlib.Tactic.FinCases

/-!
# Undecidability of first-order validity

`Cslib.Logic.ChurchWanted.church_fol_validity_undecidable` reduces the halting problem
for partial recursive codes to validity in the first-order language of arithmetic.
-/

@[expose] public section

namespace Cslib.Logic.ChurchWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

section Helpers

open Arithmetic
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval encodeCode)

private theorem codeTuple_injective {k : ℕ} : Function.Injective (@codeTuple k) := by
  induction k with
  | zero => intro xs ys _; exact Subsingleton.elim _ _
  | succ k ih =>
    intro xs ys h
    have h' := Nat.pair_eq_pair.mp h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h'.2
    · exact congrFun (ih h'.1) j

private theorem codeTerm_injective {n : ℕ} : Function.Injective (@codeTerm n) := by
  intro t
  induction t with
  | var x =>
    rintro (y | ⟨f, ts⟩) h
    · rcases x with x | i
      · exact x.elim
      rcases y with y | j
      · exact y.elim
      exact congrArg (fun k => Term.var (Sum.inr k)) (Fin.ext (Nat.pair_eq_pair.mp h).2)
    · rcases x with x | i
      · exact x.elim
      exact (by decide : (1 : ℕ) ≠ 2) (Nat.pair_eq_pair.mp h).1 |>.elim
  | @func k f ts ih =>
    rintro (x | ⟨g, us⟩) h
    · rcases x with x | i
      · exact x.elim
      exact (by decide : (2 : ℕ) ≠ 1) (Nat.pair_eq_pair.mp h).1 |>.elim
    · have h' := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
      change ArithmeticFunctions k at f
      change ArithmeticFunctions _ at g
      cases f <;> cases g <;> simp only [codeFun] at h'
      all_goals try (exfalso; have := h'.1; omega)
      all_goals
        have ht : (fun i => codeTerm (ts i)) = (fun i => codeTerm (us i)) :=
          codeTuple_injective h'.2
        exact congrArg _ (funext fun i => ih i (congrFun ht i))

private theorem codeFormula_injective {n : ℕ} : Function.Injective (@codeFormula n) := by
  intro φ
  induction φ with
  | falsum =>
    intro ψ h
    cases ψ with
    | falsum => rfl
    | rel R _ => exact R.elim
    | equal _ _ =>
      change Nat.pair 0 0 = Nat.pair _ _ at h
      exact (by decide : (0 : ℕ) ≠ 1) (Nat.pair_eq_pair.mp h).1 |>.elim
    | imp _ _ =>
      change Nat.pair 0 0 = Nat.pair _ _ at h
      exact (by decide : (0 : ℕ) ≠ 2) (Nat.pair_eq_pair.mp h).1 |>.elim
    | all _ =>
      change Nat.pair 0 0 = Nat.pair _ _ at h
      exact (by decide : (0 : ℕ) ≠ 3) (Nat.pair_eq_pair.mp h).1 |>.elim
  | rel R _ => exact R.elim
  | equal t u =>
    intro ψ h
    cases ψ with
    | falsum =>
      change Nat.pair _ _ = Nat.pair 0 0 at h
      exact (by decide : (1 : ℕ) ≠ 0) (Nat.pair_eq_pair.mp h).1 |>.elim
    | rel R _ => exact R.elim
    | equal t' u' =>
      obtain ⟨ht, hu⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
      rw [codeTerm_injective ht, codeTerm_injective hu]
    | imp _ _ => exact (by decide : (1 : ℕ) ≠ 2) (Nat.pair_eq_pair.mp h).1 |>.elim
    | all _ => exact (by decide : (1 : ℕ) ≠ 3) (Nat.pair_eq_pair.mp h).1 |>.elim
  | imp φ ψ ihφ ihψ =>
    intro θ h
    cases θ with
    | falsum =>
      change Nat.pair _ _ = Nat.pair 0 0 at h
      exact (by decide : (2 : ℕ) ≠ 0) (Nat.pair_eq_pair.mp h).1 |>.elim
    | rel R _ => exact R.elim
    | equal _ _ => exact (by decide : (2 : ℕ) ≠ 1) (Nat.pair_eq_pair.mp h).1 |>.elim
    | imp φ' ψ' =>
      obtain ⟨hφ, hψ⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
      rw [ihφ hφ, ihψ hψ]
    | all _ => exact (by decide : (2 : ℕ) ≠ 3) (Nat.pair_eq_pair.mp h).1 |>.elim
  | all φ ih =>
    intro ψ h
    cases ψ with
    | falsum =>
      change Nat.pair _ _ = Nat.pair 0 0 at h
      exact (by decide : (3 : ℕ) ≠ 0) (Nat.pair_eq_pair.mp h).1 |>.elim
    | rel R _ => exact R.elim
    | equal _ _ => exact (by decide : (3 : ℕ) ≠ 1) (Nat.pair_eq_pair.mp h).1 |>.elim
    | imp _ _ => exact (by decide : (3 : ℕ) ≠ 2) (Nat.pair_eq_pair.mp h).1 |>.elim
    | all ψ => rw [ih (Nat.pair_eq_pair.mp h).2]

private abbrev BTerm (n : ℕ) := ArithmeticLanguage.Term (Empty ⊕ Fin n)

private def num {n : ℕ} : ℕ → BTerm n
  | 0 => zeroTermBound
  | k + 1 => tSucc (num k)

-- The arithmetic function symbols serve as zero, successor, pairing and a dispatcher.
private def dispatch {n : ℕ} (tag : ℕ) (x y : BTerm n) : BTerm n :=
  tMul (tAdd (num tag) x) y

private def plus {n : ℕ} (x y : BTerm n) : BTerm n := dispatch 0 x y

private def times {n : ℕ} (x y : BTerm n) : BTerm n := dispatch 1 x y

private def runs {n : ℕ} (c x y : BTerm n) : ArithmeticLanguage.BoundedFormula Empty n :=
  eqF (dispatch 2 (tAdd c x) y) (num 0)

private def byte {n : ℕ} (tag : ℕ) (x : BTerm n) : BTerm n :=
  plus (times (num 4) x) (num tag)

local notation "Z" => zeroTermBound
local notation "S" => tSucc
local notation "P" => tAdd
local notation "A" => plus
local notation "B" => times
local notation "E" => runs
local notation "v₀" => bvar 0
local notation "v₁" => bvar 1
local notation "v₂" => bvar 2
local notation "v₃" => bvar 3
local notation "v₄" => bvar 4

-- The clauses for `prec` and `rfind'` unfold one step of recursion and search.
private def program : ArithmeticLanguage.Sentence :=
  (eqF (A (bvar (n := 1) 0) Z) v₀).alls ⊓
  (eqF (A (bvar (n := 2) 0) (S v₁)) (S (A v₀ v₁))).alls ⊓
  (eqF (B (bvar (n := 1) 0) Z) Z).alls ⊓
  (eqF (B (bvar (n := 2) 0) (S v₁)) (A (B v₀ v₁) v₀)).alls ⊓
  ((eqF (S (A (bvar (n := 3) 0) v₂)) v₁).imp (eqF (P v₀ v₁) (A (B v₁ v₁) v₀))).alls ⊓
  ((eqF (A (bvar (n := 3) 1) v₂) v₀).imp (eqF (P v₀ v₁) (A (A (B v₀ v₀) v₀) v₁))).alls ⊓
  (E (num 0) (bvar (n := 1) 0) Z).alls ⊓
  (E (num 1) (bvar (n := 1) 0) (S v₀)).alls ⊓
  (E (num 2) (P (bvar (n := 2) 0) v₁) v₀).alls ⊓
  (E (num 3) (P (bvar (n := 2) 0) v₁) v₁).alls ⊓
  (((E (bvar (n := 5) 0) v₂ v₃) ⊓ (E v₁ v₂ v₄)).imp (E (byte 4 (P v₀ v₁)) v₂ (P v₃ v₄))).alls ⊓
  (((E (bvar (n := 5) 1) v₂ v₃) ⊓ (E v₀ v₃ v₄)).imp (E (byte 6 (P v₀ v₁)) v₂ v₄)).alls ⊓
  ((E (bvar (n := 4) 0) v₂ v₃).imp (E (byte 5 (P v₀ v₁)) (P v₂ Z) v₃)).alls ⊓
  (((E (byte 5 (P (bvar (n := 6) 0) v₁)) (P v₂ v₃) v₄) ⊓ (E v₁ (P v₂ (P v₃ v₄)) (bvar 5))).imp
    (E (byte 5 (P v₀ v₁)) (P v₂ (S v₃)) (bvar 5))).alls ⊓
  ((E (bvar (n := 3) 0) (P v₁ v₂) Z).imp (E (byte 7 v₀) (P v₁ v₂) v₂)).alls ⊓
  (((E (bvar (n := 5) 0) (P v₁ v₂) (S v₃)) ⊓ (E (byte 7 v₀) (P v₁ (S v₂)) v₄)).imp
    (E (byte 7 v₀) (P v₁ v₂) v₄)).alls

variable {M : Type} [ArithmeticLanguage.Structure M]

private def zero : M := Structure.funMap (L := ArithmeticLanguage) .zero Fin.elim0

private def next (x : M) : M := Structure.funMap (L := ArithmeticLanguage) .succ ![x]

private def pair (x y : M) : M := Structure.funMap (L := ArithmeticLanguage) .add ![x, y]

private def raw (x y : M) : M := Structure.funMap (L := ArithmeticLanguage) .mul ![x, y]

private def embed : ℕ → M
  | 0 => zero
  | k + 1 => next (embed k)

private def select (tag : ℕ) (x y : M) : M := raw (pair (embed tag) x) y

private abbrev add (x y : M) : M := select 0 x y

private abbrev mul (x y : M) : M := select 1 x y

private def run (c x y : M) : Prop := select 2 (pair c x) y = zero

private def opcode (tag : ℕ) (x : M) : M := add (mul (embed 4) x) (embed tag)

private structure Rules (M : Type) [ArithmeticLanguage.Structure M] : Prop where
  addZero : ∀ x : M, add x zero = x
  addSucc : ∀ x y : M, add x (next y) = next (add x y)
  mulZero : ∀ x : M, mul x zero = zero
  mulSucc : ∀ x y : M, mul x (next y) = add (mul x y) x
  pairLt : ∀ x y k : M, next (add x k) = y → pair x y = add (mul y y) x
  pairGe : ∀ x y k : M, add y k = x → pair x y = add (add (mul x x) x) y
  runZero : ∀ x : M, run (embed 0) x zero
  runSucc : ∀ x : M, run (embed 1) x (next x)
  runLeft : ∀ x y : M, run (embed 2) (pair x y) x
  runRight : ∀ x y : M, run (embed 3) (pair x y) y
  runPair : ∀ c d x y z : M, run c x y ∧ run d x z →
    run (opcode 4 (pair c d)) x (pair y z)
  runComp : ∀ c d x y z : M, run d x y ∧ run c y z → run (opcode 6 (pair c d)) x z
  runPrecZero : ∀ c d x y : M, run c x y → run (opcode 5 (pair c d)) (pair x zero) y
  runPrecSucc : ∀ c d x n y z : M,
    run (opcode 5 (pair c d)) (pair x n) y ∧ run d (pair x (pair n y)) z →
    run (opcode 5 (pair c d)) (pair x (next n)) z
  runFindZero : ∀ c x n : M, run c (pair x n) zero → run (opcode 7 c) (pair x n) n
  runFindSucc : ∀ c x n y z : M,
    run c (pair x n) (next y) ∧ run (opcode 7 c) (pair x (next n)) z →
    run (opcode 7 c) (pair x n) z

private theorem realizeTermZero {n : ℕ} (xs : Fin n → M) :
    (Z : BTerm n).realize (Sum.elim default xs) = zero := by
  simp only [zeroTermBound, Term.realize, zero]
  congr 1
  exact Subsingleton.elim _ _

private theorem realizeTermSucc {n : ℕ} (t : BTerm n) (xs : Fin n → M) :
    (S t).realize (Sum.elim default xs) =
      next (t.realize (Sum.elim default xs)) := by
  rw [tSucc, Term.realize.eq_def, next]
  dsimp only
  congr 1
  funext i
  fin_cases i
  rfl

private theorem realizeTermPair {n : ℕ} (t u : BTerm n) (xs : Fin n → M) :
    (P t u).realize (Sum.elim default xs) =
      pair (t.realize (Sum.elim default xs)) (u.realize (Sum.elim default xs)) := by
  rw [tAdd, Term.realize.eq_def, pair]
  dsimp only
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem realizeNum {n : ℕ} (k : ℕ) (xs : Fin n → M) :
    (num k).realize (Sum.elim default xs) = embed k := by
  induction k with
  | zero => exact realizeTermZero xs
  | succ k ih => rw [num, realizeTermSucc, ih, embed]

private theorem realizeDispatch {n : ℕ} (tag : ℕ) (t u : BTerm n) (xs : Fin n → M) :
    (dispatch tag t u).realize (Sum.elim default xs) =
      select tag (t.realize (Sum.elim default xs)) (u.realize (Sum.elim default xs)) := by
  rw [dispatch, tMul, Term.realize.eq_def, select, raw]
  dsimp only
  congr 1
  funext i
  fin_cases i
  · exact (realizeTermPair _ _ _).trans (by rw [realizeNum]; rfl)
  · rfl

private theorem realizeBvar {n : ℕ} (i : Fin n) (xs : Fin n → M) :
    (bvar i).realize (Sum.elim default xs) = xs i := rfl

private theorem realizeEq {n : ℕ} (t u : BTerm n) (xs : Fin n → M) :
    (eqF t u).Realize (default : Empty → M) xs ↔
      t.realize (Sum.elim default xs) = u.realize (Sum.elim default xs) := Iff.rfl

private theorem realizeRuns {n : ℕ} (c x y : BTerm n) (xs : Fin n → M) :
    (E c x y).Realize (default : Empty → M) xs ↔
      run (c.realize (Sum.elim default xs)) (x.realize (Sum.elim default xs))
        (y.realize (Sum.elim default xs)) := by
  simp only [runs, realizeEq, realizeDispatch, realizeTermPair, realizeNum, run, embed]

private theorem realizeByte {n : ℕ} (tag : ℕ) (t : BTerm n) (xs : Fin n → M) :
    (byte tag t).realize (Sum.elim default xs) =
      opcode tag (t.realize (Sum.elim default xs)) := by
  simp only [byte, plus, times, realizeDispatch, realizeNum, opcode, add, mul]

private theorem realizeSentenceAll {n : ℕ} (φ : ArithmeticLanguage.BoundedFormula Empty n) :
    (M ⊨ φ.alls) ↔ ∀ xs : Fin n → M, φ.Realize (default : Empty → M) xs :=
  BoundedFormula.realize_alls

private theorem realizeProgram : (M ⊨ program) ↔ Rules M := by
  simp only [program, Sentence.realize_inf, realizeSentenceAll, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, realizeEq, realizeRuns, realizeNum,
    realizeTermZero, realizeTermSucc, realizeTermPair, realizeByte, realizeBvar, plus, times,
    realizeDispatch, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩
    exact ⟨fun x => h₁ ![x], fun x y => h₂ ![x, y], fun x => h₃ ![x],
      fun x y => h₄ ![x, y], fun x y k => h₅ ![x, y, k], fun x y k => h₆ ![x, y, k],
      fun x => h₇ ![x], fun x => h₈ ![x], fun x y => h₉ ![x, y], fun x y => h₁₀ ![x, y],
      fun c d x y z => h₁₁ ![c, d, x, y, z], fun c d x y z => h₁₂ ![c, d, x, y, z],
      fun c d x y => h₁₃ ![c, d, x, y], fun c d x n y z => h₁₄ ![c, d, x, n, y, z],
      fun c x n => h₁₅ ![c, x, n], fun c x n y z => h₁₆ ![c, x, n, y, z]⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩
    exact ⟨fun xs => h₁ (xs 0), fun xs => h₂ (xs 0) (xs 1), fun xs => h₃ (xs 0),
      fun xs => h₄ (xs 0) (xs 1), fun xs => h₅ (xs 0) (xs 1) (xs 2),
      fun xs => h₆ (xs 0) (xs 1) (xs 2), fun xs => h₇ (xs 0), fun xs => h₈ (xs 0),
      fun xs => h₉ (xs 0) (xs 1), fun xs => h₁₀ (xs 0) (xs 1),
      fun xs => h₁₁ (xs 0) (xs 1) (xs 2) (xs 3) (xs 4),
      fun xs => h₁₂ (xs 0) (xs 1) (xs 2) (xs 3) (xs 4),
      fun xs => h₁₃ (xs 0) (xs 1) (xs 2) (xs 3),
      fun xs => h₁₄ (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5),
      fun xs => h₁₅ (xs 0) (xs 1) (xs 2), fun xs => h₁₆ (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)⟩

private theorem embedAdd (h : Rules M) (x y : ℕ) :
    add (embed x) (embed y) = (embed (x + y) : M) := by
  induction y with
  | zero => exact h.addZero _
  | succ y ih => rw [embed, h.addSucc, ih, Nat.add_succ, embed]

private theorem embedMul (h : Rules M) (x y : ℕ) :
    mul (embed x) (embed y) = (embed (x * y) : M) := by
  induction y with
  | zero => exact h.mulZero _
  | succ y ih => rw [embed, h.mulSucc, ih, embedAdd h, Nat.mul_succ]

private theorem embedPair (h : Rules M) (x y : ℕ) :
    pair (embed x) (embed y) = (embed (Nat.pair x y) : M) := by
  rw [Nat.pair]
  split
  · rename_i hxy
    rw [h.pairLt _ _ (embed (y - x - 1)) (by rw [embedAdd h, ← embed]; congr 1; omega),
      embedMul h, embedAdd h]
  · rename_i hxy
    rw [h.pairGe _ _ (embed (x - y)) (by rw [embedAdd h]; congr 1; omega),
      embedMul h, embedAdd h, embedAdd h]

private theorem embedOpcode (h : Rules M) (tag x : ℕ) :
    opcode tag (embed x) = (embed (4 * x + tag) : M) := by
  rw [opcode, embedMul h, embedAdd h]

private theorem encodePair (c d : Code) :
    encodeCode (.pair c d) = 4 * Nat.pair (encodeCode c) (encodeCode d) + 4 := by
  simp only [encodeCode]
  omega

private theorem encodeComp (c d : Code) :
    encodeCode (.comp c d) = 4 * Nat.pair (encodeCode c) (encodeCode d) + 6 := by
  simp only [encodeCode]
  omega

private theorem encodePrec (c d : Code) :
    encodeCode (.prec c d) = 4 * Nat.pair (encodeCode c) (encodeCode d) + 5 := by
  simp only [encodeCode]
  omega

private theorem encodeFind (c : Code) : encodeCode (.rfind' c) = 4 * encodeCode c + 7 := by
  simp only [encodeCode]
  omega

private theorem evalFind {c : Code} {x n z : ℕ} :
    z ∈ eval (.rfind' c) (Nat.pair x n) ↔
      n ≤ z ∧ 0 ∈ eval c (Nat.pair x z) ∧
        ∀ i, n ≤ i → i < z → ∃ y : ℕ, y.succ ∈ eval c (Nat.pair x i) := by
  simp only [eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hz, hs⟩ := Nat.mem_rfind.mp hk
    rcases (Part.mem_map_iff _).mp hz with ⟨y, hy, hy0⟩
    have hy0' : y = 0 := by simpa using hy0
    refine ⟨by omega, hy0' ▸ hy, fun i hi hiz => ?_⟩
    obtain ⟨j, hj, hj0⟩ := (Part.mem_map_iff _).mp (hs (m := i - n) (by omega))
    have hjne : j ≠ 0 := by simpa using hj0
    rw [show i - n + n = i by omega] at hj
    exact ⟨j - 1, by rwa [show (j - 1).succ = j by omega]⟩
  · rintro ⟨hnz, hz, hs⟩
    refine ⟨z - n, Nat.mem_rfind.mpr ⟨?_, ?_⟩, by omega⟩
    · rw [show z - n + n = z by omega]
      exact (Part.mem_map_iff _).mpr ⟨0, hz, rfl⟩
    · intro i hi
      obtain ⟨j, hj⟩ := hs (i + n) (by omega) (by omega)
      exact (Part.mem_map_iff _).mpr ⟨j.succ, hj, by simp⟩

private theorem embed_zero : (embed 0 : M) = zero := rfl

private theorem embed_succ (n : ℕ) : (embed n.succ : M) = next (embed n) := rfl

private theorem evalPair {c d : Code} {x y : ℕ} :
    y ∈ eval (.pair c d) x ↔ ∃ u ∈ eval c x, ∃ v ∈ eval d x, Nat.pair u v = y := by
  change y ∈ (Part.map Nat.pair (eval c x)).bind (fun f => Part.map f (eval d x)) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨f, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨Nat.pair u, ⟨u, hu, rfl⟩, v, hv, rfl⟩

private theorem evalComp {c d : Code} {x y : ℕ} :
    y ∈ eval (.comp c d) x ↔ ∃ u ∈ eval d x, y ∈ eval c u :=
  Part.mem_bind_iff

private theorem runOfEval (h : Rules M) (c : Code) (x y : ℕ) (hy : y ∈ eval c x) :
    run (embed (encodeCode c)) (embed x) (embed y : M) := by
  have hp := embedPair h
  have ho := embedOpcode h
  induction c generalizing x y with
  | zero =>
    have : y = 0 := Part.mem_some_iff.mp hy
    subst y
    exact h.runZero _
  | succ =>
    have : y = x.succ := Part.mem_some_iff.mp hy
    subst y
    exact h.runSucc _
  | left =>
    have : y = x.unpair.1 := Part.mem_some_iff.mp hy
    subst y
    simpa only [hp, Nat.pair_unpair, encodeCode] using
      h.runLeft (embed x.unpair.1) (embed x.unpair.2)
  | right =>
    have : y = x.unpair.2 := Part.mem_some_iff.mp hy
    subst y
    simpa only [hp, Nat.pair_unpair, encodeCode] using
      h.runRight (embed x.unpair.1) (embed x.unpair.2)
  | pair c d ihc ihd =>
    rw [evalPair] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := hy
    simpa only [hp, ho, encodePair] using
      h.runPair _ _ _ _ _ ⟨ihc _ _ hu, ihd _ _ hv⟩
  | comp c d ihc ihd =>
    rw [evalComp] at hy
    obtain ⟨u, hu, hv⟩ := hy
    simpa only [hp, ho, encodeComp] using
      h.runComp _ _ _ _ _ ⟨ihd _ _ hu, ihc _ _ hv⟩
  | prec c d ihc ihd =>
    rw [← Nat.pair_unpair x] at hy ⊢
    generalize x.unpair.1 = a at hy ⊢
    generalize x.unpair.2 = n at hy ⊢
    induction n generalizing y with
    | zero =>
      rw [Nat.Partrec.Code.eval_prec_zero] at hy
      simpa only [← embed_zero, hp, ho, encodePrec] using
        h.runPrecZero _ (embed (encodeCode d)) _ _ (ihc _ _ hy)
    | succ n ihn =>
      rw [Nat.Partrec.Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff] at hy
      obtain ⟨u, hu, hv⟩ := hy
      simpa only [← embed_succ, hp, ho, encodePrec] using
        h.runPrecSucc (embed (encodeCode c)) (embed (encodeCode d)) (embed a) (embed n)
          (embed u) (embed y) ⟨by simpa only [hp, ho, encodePrec] using ihn u hu,
            by simpa only [hp] using ihd _ _ hv⟩
  | rfind' c ih =>
    rw [← Nat.pair_unpair x] at hy ⊢
    generalize x.unpair.1 = a at hy ⊢
    generalize x.unpair.2 = n at hy ⊢
    obtain ⟨hn, hz, hs⟩ := evalFind.mp hy
    suffices ∀ k i, n ≤ i → i + k = y →
        run (embed (encodeCode (.rfind' c))) (embed (Nat.pair a i)) (embed y : M) from
      this (y - n) n le_rfl (by omega)
    intro k
    induction k with
    | zero =>
      intro i _ hi
      have : i = y := by omega
      subst i
      simpa only [hp, ho, encodeFind] using
        h.runFindZero (embed (encodeCode c)) (embed a) (embed y)
          (by simpa only [← embed_zero, hp] using ih _ _ hz)
    | succ k ihk =>
      intro i hni hi
      obtain ⟨u, hu⟩ := hs i hni (by omega)
      simpa only [← embed_succ, hp, ho, encodeFind] using
        h.runFindSucc (embed (encodeCode c)) (embed a) (embed i) (embed u) (embed y)
          ⟨by simpa only [← embed_succ, hp] using ih _ _ hu,
           by simpa only [← embed_succ, hp, ho, encodeFind] using
             ihk i.succ (by omega) (by omega)⟩

@[instance_reducible] private noncomputable def interpreter : ArithmeticLanguage.Structure ℕ := by
  classical
  exact {
    funMap := fun f xs => match f with
      | .zero => 0
      | .succ => (xs 0).succ
      | .add => Nat.pair (xs 0) (xs 1)
      | .mul =>
        let tag := Nat.unpair (xs 0)
        match tag.1 with
        | 0 => tag.2 + xs 1
        | 1 => tag.2 * xs 1
        | _ + 2 =>
          let args := Nat.unpair tag.2
          if xs 1 ∈ eval (Denumerable.ofNat Code args.1) args.2 then 0 else 1
    RelMap := fun R _ => R.elim }

section Interpreter

attribute [local instance] interpreter

private theorem interpreterEmbed (n : ℕ) : (embed n : ℕ) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (embed n : ℕ).succ = n.succ
    rw [ih]

open scoped Classical in
private theorem interpreterSelect (tag x y : ℕ) :
    select tag x y =
      match tag with
      | 0 => x + y
      | 1 => x * y
      | _ + 2 =>
        if y ∈ eval (Denumerable.ofNat Code x.unpair.1) x.unpair.2 then 0 else 1 := by
  classical
  change (match (Nat.unpair (Nat.pair (embed tag) x)).1 with
    | 0 => (Nat.unpair (Nat.pair (embed tag) x)).2 + y
    | 1 => (Nat.unpair (Nat.pair (embed tag) x)).2 * y
    | _ + 2 =>
      let args := Nat.unpair (Nat.unpair (Nat.pair (embed tag) x)).2
      if y ∈ eval (Denumerable.ofNat Code args.1) args.2 then 0 else 1) = _
  rw [interpreterEmbed, Nat.unpair_pair]

private theorem interpreterRun (c x y : ℕ) :
    run c x y ↔ y ∈ eval (Denumerable.ofNat Code c) x := by
  classical
  change select 2 (Nat.pair c x) y = 0 ↔ _
  simp [interpreterSelect, Nat.unpair_pair]

private theorem interpreterOpcode (tag x : ℕ) : opcode tag x = 4 * x + tag := by
  simp [opcode, add, mul, interpreterSelect, interpreterEmbed]

private theorem decodeKey (c : Code) : Denumerable.ofNat Code (encodeCode c) = c :=
  Denumerable.ofNat_encode c

private theorem interpreterRules : Rules ℕ := by
  have hp (a b : ℕ) : pair a b = Nat.pair a b := rfl
  have hs (a : ℕ) : next a = a.succ := rfl
  have hz : (zero : ℕ) = 0 := rfl
  have ha (a b : ℕ) : add a b = a + b := interpreterSelect 0 a b
  have hm (a b : ℕ) : mul a b = a * b := interpreterSelect 1 a b
  have reindex (n : ℕ) : ∃ c : Code, encodeCode c = n :=
    ⟨Denumerable.ofNat Code n, by
      simpa only [Nat.Partrec.Code.encodeCode_eq] using Denumerable.encode_ofNat (α := Code) n⟩
  have hdecodeZero : Denumerable.ofNat Code 0 = Code.zero := decodeKey Code.zero
  have hdecodeSucc : Denumerable.ofNat Code 1 = Code.succ := decodeKey Code.succ
  have hdecodeLeft : Denumerable.ofNat Code 2 = Code.left := decodeKey Code.left
  have hdecodeRight : Denumerable.ofNat Code 3 = Code.right := decodeKey Code.right
  constructor
  · simp [ha, hz]
  · intro x y
    simp only [ha, hs, Nat.add_succ]
  · simp [hm, hz]
  · simp [ha, hm, hs, Nat.mul_succ]
  · intro x y k hk
    simp only [hs, ha] at hk
    simp [hp, ha, hm, Nat.pair, show x < y by omega]
  · intro x y k hk
    simp only [ha] at hk
    simp [hp, ha, hm, Nat.pair, show ¬ x < y by omega]
  · intro x
    rw [interpreterRun, interpreterEmbed, hdecodeZero, hz]
    exact (Part.mem_some 0 : 0 ∈ eval Code.zero x)
  · intro x
    rw [interpreterRun, interpreterEmbed, hdecodeSucc, hs]
    exact (Part.mem_some x.succ : x.succ ∈ eval Code.succ x)
  · intro x y
    rw [interpreterRun, interpreterEmbed, hp, hdecodeLeft]
    change x ∈ Part.some (Nat.unpair (Nat.pair x y)).1
    simp [Nat.unpair_pair]
  · intro x y
    rw [interpreterRun, interpreterEmbed, hp, hdecodeRight]
    change y ∈ Part.some (Nat.unpair (Nat.pair x y)).2
    simp [Nat.unpair_pair]
  · intro c d x y z
    obtain ⟨c', rfl⟩ := reindex c
    obtain ⟨d', rfl⟩ := reindex d
    simp only [hp, interpreterOpcode, interpreterRun, ← encodePair, decodeKey, evalPair]
    exact fun ⟨hy, hz⟩ => ⟨y, hy, z, hz, rfl⟩
  · intro c d x y z
    obtain ⟨c', rfl⟩ := reindex c
    obtain ⟨d', rfl⟩ := reindex d
    simp only [hp, interpreterOpcode, interpreterRun, ← encodeComp, decodeKey, evalComp]
    exact fun ⟨hy, hz⟩ => ⟨y, hy, hz⟩
  · intro c d x y
    obtain ⟨c', rfl⟩ := reindex c
    obtain ⟨d', rfl⟩ := reindex d
    simp only [hp, hz, interpreterOpcode, interpreterRun, ← encodePrec, decodeKey,
      Nat.Partrec.Code.eval_prec_zero, imp_self]
  · intro c d x n y z
    obtain ⟨c', rfl⟩ := reindex c
    obtain ⟨d', rfl⟩ := reindex d
    simp only [hp, hs, interpreterOpcode, interpreterRun, ← encodePrec, decodeKey]
    rw [Nat.Partrec.Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff]
    exact fun ⟨hy, hz⟩ => ⟨y, hy, hz⟩
  · intro c x n
    obtain ⟨c', rfl⟩ := reindex c
    simp only [hp, hz, interpreterOpcode, interpreterRun, ← encodeFind, decodeKey, evalFind]
    intro h
    exact ⟨le_rfl, h, fun i hi hn => (Nat.not_lt_of_ge hi hn).elim⟩
  · intro c x n y z
    obtain ⟨c', rfl⟩ := reindex c
    simp only [hp, hs, interpreterOpcode, interpreterRun, ← encodeFind, decodeKey, evalFind]
    rintro ⟨hy, hnz, htarget, hbefore⟩
    refine ⟨by omega, htarget, fun i hi hiz => ?_⟩
    by_cases h : i = n
    · subst i
      exact ⟨y, hy⟩
    · exact hbefore i (by omega) hiz

end Interpreter

private def query (c : Code) : ArithmeticLanguage.Sentence :=
  program.imp (E (num (Encodable.encode c)) Z (bvar (0 : Fin 1))).ex

private theorem realizeQuery (c : Code) :
    (M ⊨ query c) ↔ (Rules M → ∃ y : M, run (embed (Encodable.encode c)) zero y) := by
  rw [query, Sentence.realize_imp, realizeProgram]
  change (Rules M → BoundedFormula.Realize (E (num (Encodable.encode c)) Z (bvar (0 : Fin 1))).ex
    (default : Empty → M) (default : Fin 0 → M)) ↔ _
  simp only [BoundedFormula.realize_ex, realizeRuns, realizeNum, realizeTermZero, realizeBvar]
  rfl

private theorem validQuery (c : Code) :
    (∀ (M : Type) [ArithmeticLanguage.Structure M], M ⊨ query c) ↔ (eval c 0).Dom := by
  constructor
  · intro h
    let _ := interpreter
    obtain ⟨y, hy⟩ := (realizeQuery c).mp (h ℕ) interpreterRules
    have hz : (zero : ℕ) = 0 := rfl
    exact Part.dom_iff_mem.mpr ⟨y, by
      simpa only [interpreterRun, interpreterEmbed, Denumerable.ofNat_encode, hz] using hy⟩
  · intro hd M inst
    apply (realizeQuery c).mpr
    intro h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    exact ⟨embed y, runOfEval h c 0 y hy⟩

private theorem codeNum {n : ℕ} (k : ℕ) : codeTerm (num k : BTerm n) =
    (fun v => Nat.pair 2 (Nat.pair 1 (Nat.pair 0 v)))^[k] (Nat.pair 2 (Nat.pair 0 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', num]
    change Nat.pair 2 (Nat.pair 1 (Nat.pair 0 (codeTerm (num k : BTerm n)))) = _
    rw [ih]

private theorem codeBinary {n : ℕ} (f : ArithmeticFunctions 2) (t u : BTerm n) :
    codeTerm (Term.func f ![t, u]) =
      Nat.pair 2 (Nat.pair (codeFun f) (Nat.pair (Nat.pair 0 (codeTerm t)) (codeTerm u))) := rfl

private theorem computableQuery : Computable (fun c => codeSentence (query c)) := by
  have hnum : Computable (fun c : Code => codeTerm (num (Encodable.encode c) : BTerm 1)) := by
    have hstep : Primrec₂ (fun (_ : ℕ) v => Nat.pair 2 (Nat.pair 1 (Nat.pair 0 v))) :=
      Primrec₂.natPair.comp (Primrec₂.const 2) (Primrec₂.natPair.comp (Primrec₂.const 1)
        (Primrec₂.natPair.comp (Primrec₂.const 0) Primrec.snd))
    exact ((Primrec.id.nat_iterate (Primrec.const (Nat.pair 2 (Nat.pair 0 0)))
      hstep).to_comp.comp Computable.encode).of_eq fun c => (codeNum (Encodable.encode c)).symm
  have hpair {f g : Code → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun c => Nat.pair (f c) (g c)) := Primrec₂.natPair.to_comp.comp hf hg
  have htag (k : ℕ) {f : Code → ℕ} (hf : Computable f) :
      Computable (fun c => Nat.pair k (f c)) := hpair (Computable.const k) hf
  have hfun (k : ℕ) {f g : Code → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun c => Nat.pair 2 (Nat.pair k (Nat.pair (Nat.pair 0 (f c)) (g c)))) :=
    htag 2 (htag k (hpair (htag 0 hf) hg))
  have hinput := hfun 2 hnum (Computable.const (codeTerm (Z : BTerm 1)))
  have hargs := hfun 2 (Computable.const (codeTerm (num 2 : BTerm 1))) hinput
  have hcall := hfun 3 hargs (Computable.const (codeTerm (bvar (0 : Fin 1))))
  have heq := htag 1 (hpair hcall (Computable.const (codeTerm (Z : BTerm 1))))
  have hnot {f : Code → ℕ} (hf : Computable f) :
      Computable (fun c => Nat.pair 2 (Nat.pair (f c) 0)) := htag 2 (hpair hf (Computable.const 0))
  have h := htag 2 (htag (codeFormula program) (hnot (htag 3 (hnot heq))))
  refine h.of_eq fun c => ?_
  simp only [query, BoundedFormula.ex, BoundedFormula.not, codeSentence, codeFormula,
    runs, eqF, dispatch, tAdd, tMul, codeBinary, codeFun, num.eq_1]

end Helpers

/-- Church's theorem: validity of first-order sentences in the language of arithmetic is
undecidable. The set of Gödel codes of valid sentences is not computable: there is no
computable predicate on `ℕ` that holds exactly on the codes of sentences true in every
structure. The statement is a `ComputablePred` over `ℕ` via the explicit Gödel numbering
`codeSentence`: a bare `¬ ∃ dec : Sentence → Bool` would be false, since classical
choice supplies a characteristic function for every predicate. Validity is quantified
over structures in `Type` only; this is no restriction, since a sentence failing in some
model fails in a countable model by downward Löwenheim–Skolem.
Source: A. Church, "A Note on the Entscheidungsproblem", Journal of Symbolic Logic 1
(1936), 40-41; see also H. Enderton, A Mathematical Introduction to Logic, 2nd ed.,
Academic Press, 2001, §3.5, and M. Sipser, Introduction to the Theory of Computation,
3rd ed., Cengage, 2013, §6.3 (the Entscheidungsproblem). -/
public theorem church_fol_validity_undecidable :
    ¬ ComputablePred (fun n : ℕ => ∃ φ : ArithmeticLanguage.Sentence,
      codeSentence φ = n ∧ ∀ (M : Type) [ArithmeticLanguage.Structure M], (M ⊨ φ))
    := by
  intro h
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, hchar⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.computable_iff.mpr
  refine ⟨f ∘ (fun c => codeSentence (query c)), hf.comp computableQuery, ?_⟩
  funext c
  apply propext
  change (Nat.Partrec.Code.eval c 0).Dom ↔ f (codeSentence (query c))
  rw [← validQuery, ← show (∃ φ : ArithmeticLanguage.Sentence,
    codeSentence φ = codeSentence (query c) ∧
      ∀ (M : Type) [ArithmeticLanguage.Structure M], M ⊨ φ) =
        (f (codeSentence (query c)) : Prop) from congrFun hchar _]
  constructor
  · exact fun hv => ⟨query c, rfl, hv⟩
  · rintro ⟨φ, hφ, hv⟩
    exact codeFormula_injective hφ ▸ hv

end Cslib.Logic.ChurchWanted
