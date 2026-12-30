/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.AnalyticalHierarchy
public import Mathlib.Computability.Reduce
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.OfFn

/-!
# Binary witnesses for the first analytical class

The witness is an infinite sequence of bits. The matrix may quantify over numbers.
Hardness uses computable many-one reductions between predicates on the naturals.
-/

@[expose] public section

namespace Cslib.Decidability

open Nat.Partrec (Code)

-- Ordinary programs can serve as matrices that ignore their oracle.
private def withoutOracle : Code → OracleCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair a b => .pair (withoutOracle a) (withoutOracle b)
  | .comp a b => .comp (withoutOracle a) (withoutOracle b)
  | .prec a b => .prec (withoutOracle a) (withoutOracle b)
  | .rfind' a => .rfind (withoutOracle a)

private theorem oracleEval_withoutOracle (o : ℕ → Option ℕ) (c : Code) (n : ℕ) :
    oracleEval o (withoutOracle c) n = c.eval n := by
  rw [oracleEval, Code.eval_eq_rfindOpt]
  congr 1
  funext k
  induction k generalizing c n with
  | zero => simp [oracleEvaln, Code.evaln]
  | succ k ih =>
    induction c generalizing n <;> simp only [withoutOracle, oracleEvaln, Code.evaln, *]
    case prec a b _ _ =>
      have hp := ih (.prec a b)
      simp only [withoutOracle] at hp
      simp only [hp]
    case rfind' a _ =>
      have hr := ih (.rfind' a)
      simp only [withoutOracle] at hr
      simp only [hr]

private def HasArithmeticMatrix (P : ℕ → Prop) : Prop :=
  ∀ (k : ℕ) (g : List ℕ → ℕ), Primrec g → ∃ φ : AnalyticalFormula 1 k,
    φ.functionPrefix = [] ∧ ∀ f a, P (g (List.ofFn a)) ↔ φ.Realize f a

private theorem matrix_of_computable {P : ℕ → Prop} (hP : ComputablePred P) :
    HasArithmeticMatrix P := by
  intro k g hg
  let Q (z : ℕ) := P (g (Denumerable.ofNat (List ℕ) z))
  have hQ : ComputablePred Q := computablePred_comp hP
    (hg.to_comp.comp (Computable.ofNat (List ℕ)))
  obtain ⟨c, hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (computablePred_iff_partrec_charFun.mp hQ))
  have he (f : Fin 1 → ℕ → ℕ) (a : Fin k → ℕ) :
      oracleEval (tupleOracle f) (withoutOracle c) (Encodable.encode (List.ofFn a)) =
        charFun P (g (List.ofFn a)) := by
    rw [oracleEval_withoutOracle, hc]
    have hd : Denumerable.ofNat (List ℕ) (Encodable.encode (List.ofFn a)) = List.ofFn a :=
      Denumerable.ofNat_encode _
    exact congrArg (fun l ↦ charFun P (g l)) hd
  let matrix : OracleMatrix 1 k := {
    code := withoutOracle c
    total := by
      intro f a
      rw [he]
      by_cases h : P (g (List.ofFn a))
      · exact ⟨true, by rw [charFun_of_pos h]; exact Part.mem_some _⟩
      · exact ⟨false, by rw [charFun_of_neg h]; exact Part.mem_some _⟩ }
  refine ⟨.atom matrix true, rfl, fun f a ↦ ?_⟩
  change _ ↔ 1 ∈ oracleEval (tupleOracle f) (withoutOracle c) (Encodable.encode (List.ofFn a))
  rw [he, one_mem_charFun]

-- The new binder is at the head. Pair it on the right of the previous argument.
private theorem extend_matrix {Q : ℕ → Prop} (hQ : HasArithmeticMatrix Q)
    (k : ℕ) (g : List ℕ → ℕ) (hg : Primrec g) :
    ∃ φ : AnalyticalFormula 1 (k + 1), φ.functionPrefix = [] ∧
      ∀ f (a : Fin k → ℕ) y,
        Q (Nat.pair (g (List.ofFn a)) y) ↔ φ.Realize f (Fin.cons y a) := by
  obtain ⟨φ, hp, he⟩ := hQ (k + 1) (fun l ↦ Nat.pair (g l.tail) l.headI)
    (Primrec₂.natPair.comp (hg.comp Primrec.list_tail) Primrec.list_headI)
  refine ⟨φ, hp, fun f a y ↦ ?_⟩
  simpa only [List.ofFn_cons, List.tail_cons, List.headI_cons] using he f (Fin.cons y a)

private theorem arithmetic_matrices (n : ℕ) :
    (∀ P, IsSigma n P → HasArithmeticMatrix P) ∧
    (∀ P, IsPi n P → HasArithmeticMatrix P) := by
  induction n with
  | zero =>
    simp only [IsSigma, IsPi]
    exact ⟨fun _ h ↦ matrix_of_computable h, fun _ h ↦ matrix_of_computable h⟩
  | succ n ih =>
    constructor
    · intro P h k g hg
      rw [IsSigma] at h
      obtain ⟨Q, hQ, hP⟩ := h
      obtain ⟨φ, hp, he⟩ := extend_matrix (ih.2 Q hQ) k g hg
      refine ⟨.existsNat φ, hp, fun f a ↦ ?_⟩
      rw [hP, AnalyticalFormula.Realize]
      exact exists_congr (he f a)
    · intro P h k g hg
      rw [IsPi] at h
      obtain ⟨Q, hQ, hP⟩ := h
      obtain ⟨φ, hp, he⟩ := extend_matrix (ih.1 Q hQ) k g hg
      refine ⟨.forallNat φ, hp, fun f a ↦ ?_⟩
      rw [hP, AnalyticalFormula.Realize]
      exact forall_congr' (he f a)

/-- A predicate is in the binary-witness class Σ¹₁ if one arithmetical oracle formula
has a satisfying infinite binary sequence at exactly those inputs where the predicate
holds. The empty function prefix allows only number quantifiers inside that formula.
The single free function reads the bits as zeros and ones.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher
Dimension* (arXiv:2202.07377v1, §2.2, Definition 6)][callard2022aperiodic]
(not read; unverified). -/
def IsBinaryAnalyticalSigmaOne (P : ℕ → Prop) : Prop :=
  ∃ φ : AnalyticalFormula 1 1, φ.functionPrefix = [] ∧
    ∀ n, P n ↔ ∃ f : ℕ → Bool, φ.Realize (fun _ i ↦ (f i).toNat) (fun _ ↦ n)

/-- A predicate is hard for binary-witness Σ¹₁ when every member many-one reduces to it.
Neither injectivity nor class membership of the target is required.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher
Dimension* (arXiv:2202.07377v1, §2.2, Definition 6 and hierarchy of
undecidability)][callard2022aperiodic] (not read; unverified). -/
def IsBinaryAnalyticalSigmaOneHard (P : ℕ → Prop) : Prop :=
  ∀ Q, IsBinaryAnalyticalSigmaOne Q → ManyOneReducible Q P

/-- Completeness requires both membership in binary-witness Σ¹₁ and many-one hardness
for that class.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher
Dimension* (arXiv:2202.07377v1, §2.2, Definition 6 and hierarchy of
undecidability)][callard2022aperiodic] (not read; unverified). -/
def IsBinaryAnalyticalSigmaOneComplete (P : ℕ → Prop) : Prop :=
  IsBinaryAnalyticalSigmaOne P ∧ IsBinaryAnalyticalSigmaOneHard P

/-- For a Boolean decision problem, membership uses precisely the inputs returning true. -/
theorem isBinaryAnalyticalSigmaOne_iff_bool (P : ℕ → Bool) :
    IsBinaryAnalyticalSigmaOne (fun n ↦ P n = true) ↔
      ∃ φ : AnalyticalFormula 1 1, φ.functionPrefix = [] ∧
        ∀ n, P n = true ↔ ∃ f : ℕ → Bool, φ.Realize (fun _ i ↦ (f i).toNat) (fun _ ↦ n) :=
  Iff.rfl

/-- Every arithmetical predicate, expressed as membership at analytical level zero,
admits a binary witness. The arithmetical formula can ignore the sequence entirely.

Source: [A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher
Dimension* (arXiv:2202.07377v1, §2.2, after Definition 6)][callard2022aperiodic]
(not read; unverified). -/
theorem IsBinaryAnalyticalSigmaOne.of_arithmetical {P : ℕ → Prop}
    (h : IsAnalyticalSigma 0 P) : IsBinaryAnalyticalSigmaOne P := by
  rw [IsAnalyticalSigma] at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨φ, hp, he⟩ := (arithmetic_matrices n).1 P hn 1 List.headI Primrec.list_headI
  have hm (x : ℕ) (f : ℕ → Bool) :
      P x ↔ φ.Realize (fun _ i ↦ (f i).toNat) (fun _ ↦ x) := by
    simpa [List.ofFn_succ] using he (fun _ i ↦ (f i).toNat) (fun _ ↦ x)
  exact ⟨φ, hp, fun x ↦ ⟨fun hx ↦ ⟨fun _ ↦ false, (hm x _).mp hx⟩,
    fun ⟨f, hf⟩ ↦ (hm x f).mpr hf⟩⟩

/-- It suffices to test many-one hardness on Boolean decision problems. No computability
assumption is imposed on their answer functions. -/
theorem isBinaryAnalyticalSigmaOneHard_iff_bool (P : ℕ → Prop) :
    IsBinaryAnalyticalSigmaOneHard P ↔ ∀ Q : ℕ → Bool,
      IsBinaryAnalyticalSigmaOne (fun n ↦ Q n = true) →
        ManyOneReducible (fun n ↦ Q n = true) P := by
  classical
  refine ⟨fun h _ hQ ↦ h _ hQ, fun h Q hQ ↦ ?_⟩
  simpa using h (fun n ↦ decide (Q n)) (by simpa using hQ)

/-- By `ManyOneReducible.trans`, a many-one reduction from a hard problem transfers
hardness for binary-witness Σ¹₁ to its target. -/
theorem IsBinaryAnalyticalSigmaOneHard.trans {P Q : ℕ → Prop}
    (h : IsBinaryAnalyticalSigmaOneHard P) (r : ManyOneReducible P Q) :
    IsBinaryAnalyticalSigmaOneHard Q :=
  fun R hR ↦ (h R hR).trans r

/-- By `OneOneReducible.to_many_one`, injective reductions from every member of the
same binary-witness class suffice for many-one hardness. This does not compare the
binary witnesses with the arbitrary function witnesses of `IsAnalyticalSigmaHard`. -/
theorem IsBinaryAnalyticalSigmaOneHard.of_injective {P : ℕ → Prop}
    (h : ∀ Q, IsBinaryAnalyticalSigmaOne Q → OneOneReducible Q P) :
    IsBinaryAnalyticalSigmaOneHard P :=
  fun Q hQ ↦ (h Q hQ).to_many_one

end Cslib.Decidability
