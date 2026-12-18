/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationsWithLength.LengthRegularConstraints
public import Mathlib.Computability.TuringMachine.Computable
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Recursive.ToTM2

/-!
# Negation reduces length constraints to one-terminal equations

Over an alphabet `Fin (k + 1)` with a fixed letter `a`, every word equation with a finite system
of signed affine length equalities is reduced, by a multi-stack Turing machine, to an
equisatisfiable conjunction of equations, disequations and affine length equalities whose
only literal constant is `a`.

## Main results

* `negation_reduces_length_constraints_to_one_terminal`: the reduction exists and is computable
  by a finite multi-stack Turing machine on the binary encodings.

## Implementation notes

The reduction adds one fresh variable `x_b` for every letter `b`, with the length equality
`|x_b| = 1`, the disequations `x_b ≠ x_c` for `b ≠ c`, and the equation `x_a = a`. Every
constant `b` of the input equation is replaced by `x_b`. In a solution the words `x_b` are
pairwise distinct letters, so `b ↦ x_b` is a permutation of the alphabet; applying its inverse
letter by letter preserves lengths and turns the new equation back into the old one.

Computability goes through `tm2Computable_of_computable`. Every encoded input and output ends
with `false`, so negating its bits yields the binary word of a natural number. A machine for a
primitive recursive function on these numbers then computes the reduction once both of its
alphabets are identified with the booleans through negation. The function on bits parses the
input header and the two sides of the equation, copies the encoded length system, and appends
the fixed fresh-variable parts.

## References

* J. D. Day, V. Ganesh, P. He, F. Manea and D. Nowotka, *The Satisfiability of Word Equations:
  Decidable and Undecidable Theories*, RP 2018, Theorem 3 and its preceding paragraph,
  <https://doi.org/10.1007/978-3-030-00250-3_2>.
* J. D. Day, V. Ganesh, P. He, F. Manea and D. Nowotka, *The Satisfiability of Extended Word
  Equations: The Boundary Between Decidability and Undecidability*, Theorem 5.2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.WordEquationsWithLength.OneTerminalWithNegationWanted

open Cslib.AutomatedReasoning.StringConstraints

def extendLengthExpr (n m : Nat) (e : LinearExpr n) : LinearExpr (n + m) :=
  ⟨e.constant, e.terms.map fun (i, c) => (Fin.castAdd m i, c)⟩

abbrev LengthInput (k : Nat) :=
  Σ n : Nat, WordEq (Fin (k + 1)) (Fin n) × List (LinearExpr n)

abbrev OneTerminalOutput (k n : Nat) :=
  Σ m : Nat, List (WordEq (Fin (k + 1)) (Fin (n + m))) ×
    List (WordEq (Fin (k + 1)) (Fin (n + m))) × List (LinearExpr (n + m))

def encodeInput (k : Nat) (p : LengthInput k) : List Bool :=
  (⟨p.2.1, some (LengthConstraint.system p.2.2), []⟩ :
    ConstrainedWordEquation k p.1).encode

def encodeOutput (k : Nat) (p : Σ n : Nat, OneTerminalOutput k n) : List Bool :=
  let encodeEquation := fun q : WordEq (Fin (k + 1)) (Fin (p.1 + p.2.1)) =>
    Binary.fields Binary.encodeSymbol q.lhs ++ Binary.fields Binary.encodeSymbol q.rhs
  Cslib.CookLevin.encodeNatPrefix p.1 ++ Cslib.CookLevin.encodeNatPrefix p.2.1 ++
    Binary.fields encodeEquation p.2.2.1 ++ Binary.fields encodeEquation p.2.2.2.1 ++
    Binary.encodeLength (some (LengthConstraint.system p.2.2.2.2))

open Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Recursive
open Cslib.CookLevin (encodeNatPrefix)

/-! ### The reduction -/

/-- The fresh variable standing for the letter `b`. -/
private def freshVar (k n : Nat) (b : Fin (k + 1)) : Fin (n + (k + 1)) := Fin.natAdd n b

/-- Replace each constant by its fresh variable and move old variables into the new context. -/
private def renameSym (k n : Nat) : Fin (k + 1) ⊕ Fin n → Fin (k + 1) ⊕ Fin (n + (k + 1))
  | .inl c => .inr (freshVar k n c)
  | .inr x => .inr (Fin.castAdd (k + 1) x)

/-- All ordered pairs of distinct letters. -/
private def letterPairs (k : Nat) : List (Fin (k + 1) × Fin (k + 1)) :=
  (List.finRange (k + 1)).flatMap fun b =>
    ((List.finRange (k + 1)).filter fun c => b ≠ c).map fun c => (b, c)

/-- The length equality `|x_b| - 1 = 0`. -/
private def lengthOne (k n : Nat) (b : Fin (k + 1)) : LinearExpr (n + (k + 1)) :=
  ⟨-1, [(freshVar k n b, 1)]⟩

/-- The reduction to equations, disequations and affine length equalities with `a` as the
only literal constant. -/
private abbrev reduceFn (k : Nat) (a : Fin (k + 1)) (n : Nat) (e : WordEq (Fin (k + 1)) (Fin n))
    (θ : List (LinearExpr n)) : OneTerminalOutput k n :=
  ⟨k + 1,
    [⟨[.inr (freshVar k n a)], [.inl a]⟩, ⟨e.lhs.map (renameSym k n), e.rhs.map (renameSym k n)⟩],
    (letterPairs k).map (fun p => ⟨[.inr (freshVar k n p.1)], [.inr (freshVar k n p.2)]⟩),
    θ.map (extendLengthExpr n (k + 1)) ++ (List.finRange (k + 1)).map (lengthOne k n)⟩

private theorem mem_letterPairs {k : Nat} {b c : Fin (k + 1)} :
    (b, c) ∈ letterPairs k ↔ b ≠ c := by
  simp [letterPairs]

private theorem renameSym_ne_inl {k n : Nat} (s : Fin (k + 1) ⊕ Fin n) (b : Fin (k + 1)) :
    renameSym k n s ≠ .inl b := by
  cases s <;> simp [renameSym]

private theorem eval_extend {n m : Nat} (c : LinearExpr n) (x : Fin (n + m) → Nat) :
    (extendLengthExpr n m c).eval x = c.eval (fun i => x (Fin.castAdd m i)) := by
  simp [extendLengthExpr, LinearExpr.eval, Function.comp_def]

private theorem evalWord_single_inr {α V : Type} (σ : V → List α) (x : V) :
    evalWord σ [Sum.inr x] = σ x := by
  simp [evalWord]

private theorem evalWord_rename {k n : Nat} (σ : Fin (n + (k + 1)) → List (Fin (k + 1)))
    (w : List (Fin (k + 1) ⊕ Fin n)) :
    evalWord σ (w.map (renameSym k n)) =
      w.flatMap (Sum.elim (fun c => σ (freshVar k n c)) (fun x => σ (Fin.castAdd (k + 1) x))) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp_all [evalWord, renameSym]

private theorem reduce_sat_iff (k : Nat) (a : Fin (k + 1)) (n : Nat)
    (e : WordEq (Fin (k + 1)) (Fin n)) (θ : List (LinearExpr n)) :
    (∃ σ : Fin (n + (k + 1)) → List (Fin (k + 1)),
      (∀ q ∈ (reduceFn k a n e θ).2.1, q.Satisfies σ) ∧
      (∀ q ∈ (reduceFn k a n e θ).2.2.1, ¬ q.Satisfies σ) ∧
      (LengthConstraint.system (reduceFn k a n e θ).2.2.2).Realize (fun i => (σ i).length)) ↔
    (⟨e, some (LengthConstraint.system θ), []⟩ : ConstrainedWordEquation k n).Satisfiable := by
  rw [satisfiable_length]
  dsimp only [reduceFn]
  constructor
  · rintro ⟨σ', heqs, hdis, hlen⟩
    have hmain : evalWord σ' (e.lhs.map (renameSym k n)) =
        evalWord σ' (e.rhs.map (renameSym k n)) :=
      heqs ⟨e.lhs.map (renameSym k n), e.rhs.map (renameSym k n)⟩ (by simp)
    have hlen' : ∀ c ∈ (reduceFn k a n e θ).2.2.2, c.Holds fun i => (σ' i).length := hlen
    have hone : ∀ b, (σ' (freshVar k n b)).length = 1 := by
      intro b
      have h := hlen' (lengthOne k n b)
        (List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))
      simp only [LinearExpr.Holds, LinearExpr.eval, lengthOne, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at h
      omega
    choose π hπ using fun b => List.length_eq_one_iff.mp (hone b)
    have hinj : Function.Injective π := by
      intro b c hbc
      by_contra hne
      apply hdis ⟨[.inr (freshVar k n b)], [.inr (freshVar k n c)]⟩
        (List.mem_map.mpr ⟨(b, c), mem_letterPairs.mpr hne, rfl⟩)
      change evalWord σ' [Sum.inr (freshVar k n b)] = evalWord σ' [Sum.inr (freshVar k n c)]
      rw [evalWord_single_inr, evalWord_single_inr, hπ, hπ, hbc]
    have hbij := Finite.injective_iff_bijective.mp hinj
    have hπ' : ∀ c, (Equiv.ofBijective π hbij).symm (π c) = c :=
      Equiv.ofBijective_symm_apply_apply π hbij
    have key : ∀ w : List (Fin (k + 1) ⊕ Fin n),
        (evalWord σ' (w.map (renameSym k n))).map (Equiv.ofBijective π hbij).symm =
          evalWord (fun x => (σ' (Fin.castAdd (k + 1) x)).map (Equiv.ofBijective π hbij).symm)
            w := by
      intro w
      rw [evalWord_rename]
      induction w with
      | nil => rfl
      | cons s w ih =>
        cases s <;> simp_all [evalWord]
    refine ⟨fun x => (σ' (Fin.castAdd (k + 1) x)).map (Equiv.ofBijective π hbij).symm, ?_, ?_⟩
    · change evalWord _ e.lhs = evalWord _ e.rhs
      rw [← key, ← key, hmain]
    · intro c hc
      have h : (extendLengthExpr n (k + 1) c).eval (fun i => (σ' i).length) = 0 :=
        hlen' (extendLengthExpr n (k + 1) c)
          (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      rw [eval_extend] at h
      simpa [LinearExpr.Holds] using h
  · rintro ⟨σ, heq, hlen⟩
    have hlen' : ∀ c ∈ θ, c.Holds fun i => (σ i).length := hlen
    let σ' : Fin (n + (k + 1)) → List (Fin (k + 1)) :=
      Fin.addCases (motive := fun _ => List (Fin (k + 1))) σ fun b => [b]
    have hl : ∀ x, σ' (Fin.castAdd (k + 1) x) = σ x := fun x => Fin.addCases_left x
    have hr : ∀ b, σ' (freshVar k n b) = [b] := fun b => Fin.addCases_right b
    have hw : ∀ w, evalWord σ' (w.map (renameSym k n)) = evalWord σ w := by
      intro w
      rw [evalWord_rename]
      induction w with
      | nil => rfl
      | cons s w ih =>
        cases s <;> simp_all [evalWord]
    refine ⟨σ', ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · change evalWord σ' [Sum.inr (freshVar k n a)] = evalWord σ' [Sum.inl a]
        rw [evalWord_single_inr, hr]
        simp [evalWord]
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Eq.trans (hw _) (Eq.trans heq (hw _).symm)
        · simp at hq
    · intro q hq
      obtain ⟨⟨b, c⟩, hbc, rfl⟩ := List.mem_map.mp hq
      have hne := mem_letterPairs.mp hbc
      change ¬ evalWord σ' [Sum.inr (freshVar k n b)] = evalWord σ' [Sum.inr (freshVar k n c)]
      rw [evalWord_single_inr, evalWord_single_inr, hr, hr]
      simpa using hne
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        have h : c0.eval (fun i => (σ i).length) = 0 := hlen' c0 hc0
        change (extendLengthExpr n (k + 1) c0).eval _ = 0
        rw [eval_extend]
        simpa [hl] using h
      · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
        simp [LinearExpr.Holds, LinearExpr.eval, lengthOne, hr]

/-! ### Encodings that end with `false` -/

private theorem last_append {u v : List Bool} (hu : u.getLast? ≠ some true)
    (hv : v.getLast? ≠ some true) : (u ++ v).getLast? ≠ some true := by
  rw [List.getLast?_append]
  cases h : v.getLast? <;> simp_all

private theorem last_delimit (l : List Bool) : (delimit l).getLast? = some false := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, List.getLast?_cons, ih]

private theorem last_encNP (n : Nat) : (encodeNatPrefix n).getLast? ≠ some true := by
  simp [encodeNatPrefix, last_delimit]

private theorem last_cons_encNP (b : Bool) (n : Nat) :
    (b :: encodeNatPrefix n).getLast? ≠ some true := by
  simp [List.getLast?_cons, encodeNatPrefix, last_delimit]

private theorem last_flatMap {β : Type} {f : β → List Bool} :
    ∀ l : List β, (∀ x ∈ l, (f x).getLast? ≠ some true) → (l.flatMap f).getLast? ≠ some true
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact last_append (h x (by simp)) (last_flatMap l fun y hy => h y (by simp [hy]))

private theorem last_fields {β : Type} {f : β → List Bool} {l : List β}
    (h : ∀ x ∈ l, (f x).getLast? ≠ some true) : (Binary.fields f l).getLast? ≠ some true :=
  last_append (last_encNP _) (last_flatMap l h)

private theorem last_sym {k n : Nat} (s : Fin (k + 1) ⊕ Fin n) :
    (Binary.encodeSymbol s).getLast? ≠ some true := by
  cases s <;> exact last_cons_encNP _ _

private theorem last_expr {n : Nat} (e : LinearExpr n) :
    (Binary.encodeExpr e).getLast? ≠ some true :=
  last_append (last_cons_encNP _ _) (last_fields fun t _ => by
    obtain ⟨i, c⟩ := t
    exact last_append (last_encNP _) (last_cons_encNP _ _))

private theorem encodeInput_last (k : Nat) (p : LengthInput k) :
    (encodeInput k p).getLast? ≠ some true :=
  last_append (last_fields fun _ _ => last_encNP _) (last_append (last_encNP _)
    (last_append (last_fields fun s _ => last_sym s)
      (last_append (last_fields fun s _ => last_sym s)
        (last_append (last_append (by decide) (last_fields fun c _ => last_expr c))
          (last_fields fun _ h => by simp at h)))))

private theorem encodeOutput_last (k : Nat) (x : Σ n : Nat, OneTerminalOutput k n) :
    (encodeOutput k x).getLast? ≠ some true :=
  last_append (last_append (last_append (last_append (last_encNP _) (last_encNP _))
    (last_fields fun _ _ => last_append (last_fields fun s _ => last_sym s)
      (last_fields fun s _ => last_sym s)))
    (last_fields fun _ _ => last_append (last_fields fun s _ => last_sym s)
      (last_fields fun s _ => last_sym s)))
    (last_append (by decide) (last_fields fun c _ => last_expr c))

/-! ### From primitive recursive functions on bits to multi-stack machines -/

/-- Negation of bits, as an equivalence. -/
private def boolNot : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

private theorem encodeNat_bitsVal :
    ∀ w : List Bool, w.getLast? ≠ some false → encodeNat (bitsVal w) = w
  | [], _ => rfl
  | [b], h => by
    cases b
    · simp at h
    · rfl
  | b :: c :: w, h => by
    have ih := encodeNat_bitsVal (c :: w) (by simpa using h)
    have hne : bitsVal (c :: w) ≠ 0 := by
      intro h0
      rw [h0, encodeNat_zero] at ih
      exact List.cons_ne_nil _ _ ih.symm
    have hv : bitsVal (b :: c :: w) = 2 * bitsVal (c :: w) + cond b 1 0 := rfl
    generalize bitsVal (c :: w) = v at hv hne ih
    rw [hv, encodeNat_eq_cons (by omega)]
    have h1 : (2 * v + cond b 1 0) / 2 = v := by
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
    have h2 : decide ((2 * v + cond b 1 0) % 2 = 1) = b := by
      cases b <;>
        simp only [Bool.cond_false, Bool.cond_true, decide_eq_false_iff_not, decide_eq_true_eq] <;>
        omega
    rw [h1, h2, ih]

private theorem tm2Computable_of_bits {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (F : List Bool → List Bool) (hF : Primrec F) (hFeq : ∀ x, F (ea x) = eb (f x))
    (ha : ∀ x, (ea x).getLast? ≠ some true) (hb : ∀ x, (eb (f x)).getLast? ≠ some true) :
    Nonempty (Turing.TM2Computable ea eb f) := by
  let g : ℕ → ℕ := fun N => bitsVal ((F ((encodeNat N).map not)).map not)
  have hg : Computable g :=
    (primrec_bitsVal.comp (Primrec.list_map (hF.comp (Primrec.list_map primrec_encodeNat
      (Primrec.not.comp Primrec.snd).to₂)) (Primrec.not.comp Primrec.snd).to₂)).to_comp
  obtain ⟨T⟩ := tm2Computable_of_computable hg
  have hrt : ∀ w : List Bool, w.getLast? ≠ some true →
      encodeNat (bitsVal (w.map not)) = w.map not := fun w hw =>
    encodeNat_bitsVal _ (by
      rw [List.getLast?_map]
      cases h : w.getLast? with
      | none => simp
      | some b => cases b <;> simp_all)
  refine ⟨⟨⟨T.tm, T.inputAlphabet.trans boolNot, T.outputAlphabet.trans boolNot⟩, fun x => ?_⟩⟩
  have key := T.outputsFun (bitsVal ((ea x).map not))
  have hin : encodeNat (bitsVal ((ea x).map not)) = (ea x).map not := hrt _ (ha x)
  have h2 : ((ea x).map not).map not = ea x := by simp [List.map_map, Function.comp_def]
  have hout : encodeNat (g (bitsVal ((ea x).map not))) = (eb (f x)).map not := by
    change encodeNat (bitsVal ((F ((encodeNat (bitsVal ((ea x).map not))).map not)).map not)) = _
    rw [hin, h2, hFeq]
    exact hrt _ (hb x)
  rw [hin, hout, List.map_map, List.map_map] at key
  exact key

/-! ### Parsing bits -/

private theorem primrec_delimit : Primrec delimit := by
  refine (Primrec.list_foldr (h := fun _ (b, s) => true :: b :: s)
    Primrec.id (Primrec.const [false]) ?_).of_eq ?_
  · exact Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  · change ∀ s, s.foldr (fun b t => true :: b :: t) [false] = delimit s
    intro s
    induction s with
    | nil => rfl
    | cons b s ih => simp [delimit, ih]

private theorem primrec_encNP : Primrec encodeNatPrefix :=
  (primrec_delimit.comp primrec_encodeNat).of_eq fun _ => rfl

/-- Parse one self-delimiting block, together with the parse of the tail of the list. -/
private def undelPair : List Bool → (List Bool × List Bool) × (List Bool × List Bool)
  | [] => (([], []), ([], []))
  | x :: l => (bif x then (l.headI :: (undelPair l).2.1, (undelPair l).2.2) else ([], l),
      (undelPair l).1)

private theorem undelPair_delimit (p r : List Bool) : (undelPair (delimit p ++ r)).1 = (p, r) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, undelPair, ih]

private theorem primrec_undelPair : Primrec undelPair := by
  have hh : Primrec₂ fun (_ : List Bool)
      (p : Bool × List Bool × (List Bool × List Bool) × (List Bool × List Bool)) =>
      ((bif p.1 then (p.2.1.headI :: p.2.2.2.1, p.2.2.2.2) else ([], p.2.1)), p.2.2.1) := by
    have hl := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := List Bool)
      (β := Bool × List Bool × (List Bool × List Bool) × (List Bool × List Bool))))
    have hs := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := List Bool)
      (β := Bool × List Bool × (List Bool × List Bool) × (List Bool × List Bool))))
    exact (Primrec.pair (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.list_cons.comp (Primrec.list_headI.comp hl)
        (Primrec.fst.comp (Primrec.snd.comp hs))) (Primrec.snd.comp (Primrec.snd.comp hs)))
      (Primrec.pair (Primrec.const []) hl)) (Primrec.fst.comp hs)).to₂
  refine (Primrec.list_rec Primrec.id (Primrec.const (([], []), ([], []))) hh).of_eq fun w => ?_
  induction w with
  | nil => rfl
  | cons x l ih =>
    rw [undelPair, ← ih]
    rfl

/-- Read one prefix-coded natural number. -/
private def parseNat (w : List Bool) : ℕ × List Bool :=
  (bitsVal (undelPair w).1.1, (undelPair w).1.2)

private theorem parseNat_enc (n : ℕ) (r : List Bool) :
    parseNat (encodeNatPrefix n ++ r) = (n, r) := by
  simp [parseNat, encodeNatPrefix, undelPair_delimit, bitsVal_encodeNat]

private theorem primrec_parseNat : Primrec parseNat :=
  Primrec.pair (primrec_bitsVal.comp (Primrec.fst.comp (Primrec.fst.comp primrec_undelPair)))
    (Primrec.snd.comp (Primrec.fst.comp primrec_undelPair))

/-- A symbol stored as its kind tag (`true` for variables) and its index. -/
private def encRaw (s : Bool × ℕ) : List Bool := s.1 :: encodeNatPrefix s.2

/-- Read one tagged symbol. -/
private def parseSym (w : List Bool) : (Bool × ℕ) × List Bool :=
  ((w.headI, (parseNat w.tail).1), (parseNat w.tail).2)

private theorem parseSym_enc (s : Bool × ℕ) (r : List Bool) :
    parseSym (encRaw s ++ r) = (s, r) := by
  simp [parseSym, encRaw, parseNat_enc]

private theorem primrec_parseSym : Primrec parseSym :=
  Primrec.pair (Primrec.pair Primrec.list_headI
      (Primrec.fst.comp (primrec_parseNat.comp Primrec.list_tail)))
    (Primrec.snd.comp (primrec_parseNat.comp Primrec.list_tail))

/-- Read one more symbol into the accumulator. -/
private def symStep (s : List (Bool × ℕ) × List Bool) : List (Bool × ℕ) × List Bool :=
  (s.1 ++ [(parseSym s.2).1], (parseSym s.2).2)

private theorem primrec_symStep : Primrec symStep :=
  Primrec.pair (Primrec.list_concat.comp Primrec.fst
      (Primrec.fst.comp (primrec_parseSym.comp Primrec.snd)))
    (Primrec.snd.comp (primrec_parseSym.comp Primrec.snd))

private theorem symStep_iter (l acc : List (Bool × ℕ)) (r : List Bool) :
    symStep^[l.length] (acc, l.flatMap encRaw ++ r) = (acc ++ l, r) := by
  induction l generalizing acc with
  | nil => simp
  | cons s l ih =>
    have h1 : symStep (acc, (s :: l).flatMap encRaw ++ r) =
        (acc ++ [s], l.flatMap encRaw ++ r) := by
      simp only [symStep, List.flatMap_cons, List.append_assoc, parseSym_enc]
    rw [List.length_cons, Function.iterate_succ_apply, h1, ih]
    simp

/-- Read a length-prefixed list of tagged symbols. -/
private def parseSymList (w : List Bool) : List (Bool × ℕ) × List Bool :=
  symStep^[(parseNat w).1] ([], (parseNat w).2)

private theorem primrec_parseSymList : Primrec parseSymList :=
  Primrec.nat_iterate (Primrec.fst.comp primrec_parseNat)
    (Primrec.pair (Primrec.const []) (Primrec.snd.comp primrec_parseNat))
    (primrec_symStep.comp Primrec.snd).to₂

/-- The raw form of a constant or variable. -/
private def rawSym {k n : Nat} : Fin (k + 1) ⊕ Fin n → Bool × ℕ
  | .inl c => (false, c.val)
  | .inr x => (true, x.val)

private theorem flatMap_encodeSymbol {k n : Nat} (w : List (Fin (k + 1) ⊕ Fin n)) :
    w.flatMap Binary.encodeSymbol = (w.map rawSym).flatMap encRaw := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [ih, Binary.encodeSymbol, rawSym, encRaw]

private theorem parseSymList_spec {k n : Nat} (w : List (Fin (k + 1) ⊕ Fin n)) (r : List Bool) :
    parseSymList (encodeNatPrefix w.length ++ (w.flatMap Binary.encodeSymbol ++ r)) =
      (w.map rawSym, r) := by
  rw [flatMap_encodeSymbol, ← List.length_map (f := rawSym)]
  simp only [parseSymList, parseNat_enc]
  rw [symStep_iter]
  simp

/-! ### The function on bits -/

/-- The output code of a renamed symbol. -/
private def outSym (n : ℕ) (s : Bool × ℕ) : List Bool :=
  true :: encodeNatPrefix (bif s.1 then s.2 else n + s.2)

private theorem encodeSymbol_inl {k n : Nat} (c : Fin (k + 1)) :
    Binary.encodeSymbol (.inl c : Fin (k + 1) ⊕ Fin n) = false :: encodeNatPrefix c.val := rfl

private theorem encodeSymbol_inr {k n : Nat} (x : Fin n) :
    Binary.encodeSymbol (.inr x : Fin (k + 1) ⊕ Fin n) = true :: encodeNatPrefix x.val := rfl

private theorem encodeSymbol_renameSym {k n : Nat} (s : Fin (k + 1) ⊕ Fin n) :
    Binary.encodeSymbol (renameSym k n s) = outSym n (rawSym s) := by
  cases s <;> simp [renameSym, rawSym, outSym, Binary.encodeSymbol, freshVar]

/-- The output code of a renamed side of the equation. -/
private def symsBits (n : ℕ) (l : List (Bool × ℕ)) : List Bool :=
  encodeNatPrefix l.length ++ l.flatMap (outSym n)

/-- The code of the equation `x_a = a`. -/
private def eqABits (k : Nat) (a : Fin (k + 1)) (n : ℕ) : List Bool :=
  encodeNatPrefix 1 ++ (true :: encodeNatPrefix (n + a.val)) ++
    (encodeNatPrefix 1 ++ (false :: encodeNatPrefix a.val))

/-- The codes of the disequations `x_b ≠ x_c`. -/
private def diseqBits (k n : ℕ) : List Bool :=
  (letterPairs k).flatMap fun p => encodeNatPrefix 1 ++ (true :: encodeNatPrefix (n + p.1.val)) ++
    (encodeNatPrefix 1 ++ (true :: encodeNatPrefix (n + p.2.val)))

/-- The code of the length equality `|x_b| - 1 = 0`. -/
private def lenBits (k n : ℕ) (b : Fin (k + 1)) : List Bool :=
  true :: (encodeNatPrefix 1 ++ (encodeNatPrefix 1 ++
    (encodeNatPrefix (n + b.val) ++ (false :: encodeNatPrefix 1))))

private theorem encodeExpr_lengthOne (k n : ℕ) (b : Fin (k + 1)) :
    Binary.encodeExpr (lengthOne k n b) = lenBits k n b := by
  simp [Binary.encodeExpr, Binary.signedField, Binary.fields, lengthOne, lenBits, freshVar]

private theorem encodeExpr_extend {n m : ℕ} (c : LinearExpr n) :
    Binary.encodeExpr (extendLengthExpr n m c) = Binary.encodeExpr c := by
  obtain ⟨c0, ts⟩ := c
  simp only [Binary.encodeExpr, extendLengthExpr, Binary.fields, List.length_map,
    List.flatMap_map]
  rfl

/-- The codes of all length equalities `|x_b| - 1 = 0`. -/
private def lBits (k n : ℕ) : List Bool := (List.finRange (k + 1)).flatMap (lenBits k n)

/-- The output, from the parsed number of variables, the two raw sides, the number of length
equalities and their copied code. -/
private def outBits (k : Nat) (a : Fin (k + 1))
    (x : ℕ × List (Bool × ℕ) × List (Bool × ℕ) × ℕ × List Bool) : List Bool :=
  encodeNatPrefix x.1 ++ encodeNatPrefix (k + 1) ++
    (encodeNatPrefix 2 ++ (eqABits k a x.1 ++ (symsBits x.1 x.2.1 ++ symsBits x.1 x.2.2.1))) ++
    (encodeNatPrefix (letterPairs k).length ++ diseqBits k x.1) ++
    ([true, false] ++ (encodeNatPrefix (x.2.2.2.1 + (k + 1)) ++ (x.2.2.2.2 ++ lBits k x.1)))

/-- The length of the fixed alphabet header of an input. -/
private def headLen (k : Nat) : ℕ := (Binary.fields encodeNatPrefix (List.range (k + 1))).length

/-- The reduction on bits. -/
private def bitF (k : Nat) (a : Fin (k + 1)) (w : List Bool) : List Bool :=
  outBits k a ((parseNat (w.drop (headLen k))).1,
    (parseSymList (parseNat (w.drop (headLen k))).2).1,
    (parseSymList (parseSymList (parseNat (w.drop (headLen k))).2).2).1,
    (parseNat ((parseSymList (parseSymList (parseNat (w.drop (headLen k))).2).2).2.drop 2)).1,
    (parseNat ((parseSymList (parseSymList (parseNat (w.drop (headLen k))).2).2).2.drop
      2)).2.dropLast)

private theorem primrec_outBits (k : Nat) (a : Fin (k + 1)) : Primrec (outBits k a) := by
  have hE := primrec_encNP
  have hout : Primrec₂ outSym :=
    (Primrec.list_cons.comp (Primrec.const true) (hE.comp (Primrec.cond
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))).to₂
  have hsyms : Primrec₂ symsBits :=
    (Primrec.list_append.comp (hE.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_flatMap Primrec.snd
        (hout.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂
  have heqA : Primrec (eqABits k a) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_cons.comp (Primrec.const true)
        (hE.comp (Primrec.nat_add.comp Primrec.id (Primrec.const _))))) (Primrec.const _)
  have hdis : Primrec (diseqBits k) :=
    Primrec.list_flatMap (Primrec.const _)
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _)
        (Primrec.list_cons.comp (Primrec.const true) (hE.comp (Primrec.nat_add.comp Primrec.fst
          (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd))))))
        (Primrec.list_append.comp (Primrec.const _)
          (Primrec.list_cons.comp (Primrec.const true) (hE.comp (Primrec.nat_add.comp
            Primrec.fst (Primrec.fin_val.comp (Primrec.snd.comp Primrec.snd))))))).to₂
  have hL : Primrec (lBits k) :=
    Primrec.list_flatMap (Primrec.const _)
      (Primrec.list_cons.comp (Primrec.const true) (Primrec.list_append.comp (Primrec.const _)
        (Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp
          (hE.comp (Primrec.nat_add.comp Primrec.fst (Primrec.fin_val.comp Primrec.snd)))
          (Primrec.const _))))).to₂
  have h1 := Primrec.fst (α := ℕ) (β := List (Bool × ℕ) × List (Bool × ℕ) × ℕ × List Bool)
  have h2 := Primrec.snd (α := ℕ) (β := List (Bool × ℕ) × List (Bool × ℕ) × ℕ × List Bool)
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (hE.comp h1) (Primrec.const _))
    (Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp (heqA.comp h1)
      (Primrec.list_append.comp (hsyms.comp h1 (Primrec.fst.comp h2))
        (hsyms.comp h1 (Primrec.fst.comp (Primrec.snd.comp h2)))))))
    (Primrec.list_append.comp (Primrec.const _) (hdis.comp h1)))
    (Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp
      (hE.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h2)))
        (Primrec.const _)))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h2)))
        (hL.comp h1))))

private theorem primrec_bitF (k : Nat) (a : Fin (k + 1)) : Primrec (bitF k a) := by
  have hdl : Primrec (@List.dropLast Bool) :=
    (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
      Primrec.id).of_eq fun _ => List.dropLast_eq_take.symm
  have hA : Primrec fun w : List Bool => parseNat (w.drop (headLen k)) :=
    primrec_parseNat.comp (Primrec.list_drop.comp (Primrec.const _) Primrec.id)
  have hB := primrec_parseSymList.comp (Primrec.snd.comp hA)
  have hC := primrec_parseSymList.comp (Primrec.snd.comp hB)
  have hD := primrec_parseNat.comp (Primrec.list_drop.comp (Primrec.const 2)
    (Primrec.snd.comp hC))
  exact (primrec_outBits k a).comp (Primrec.pair (Primrec.fst.comp hA)
    (Primrec.pair (Primrec.fst.comp hB) (Primrec.pair (Primrec.fst.comp hC)
      (Primrec.pair (Primrec.fst.comp hD) (hdl.comp (Primrec.snd.comp hD))))))

private theorem drop_two (x y : Bool) (l : List Bool) : (x :: y :: l).drop 2 = l := rfl

private theorem bitF_spec (k : Nat) (a : Fin (k + 1)) (p : LengthInput k) :
    bitF k a (encodeInput k p) = encodeOutput k ⟨p.1, reduceFn k a p.1 p.2.1 p.2.2⟩ := by
  obtain ⟨n, e, θ⟩ := p
  have hin : encodeInput k ⟨n, e, θ⟩ = Binary.fields encodeNatPrefix (List.range (k + 1)) ++
      (encodeNatPrefix n ++ ((encodeNatPrefix e.lhs.length ++ e.lhs.flatMap Binary.encodeSymbol) ++
      ((encodeNatPrefix e.rhs.length ++ e.rhs.flatMap Binary.encodeSymbol) ++
      (([true, false] ++ (encodeNatPrefix θ.length ++ θ.flatMap Binary.encodeExpr)) ++
        [false])))) := rfl
  rw [hin]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  simp only [bitF, headLen, List.drop_left, parseNat_enc, parseSymList_spec, drop_two,
    List.dropLast_concat]
  simp [outBits, symsBits, eqABits, diseqBits, lBits, encodeOutput, reduceFn, Binary.fields,
    Binary.encodeLength, List.flatMap_map, encodeSymbol_inl, encodeSymbol_inr, freshVar,
    encodeSymbol_renameSym,
    encodeExpr_extend, encodeExpr_lengthOne]

/-- **Negation reduces length constraints to one-terminal equations.** Over the finite
alphabet `Fin (k + 1)` with at least two letters, fix a letter `a`. There is a uniform
Turing-computable transformation taking every word equation in `n` variables and finite
system `θ` of signed affine length equalities to an equisatisfiable finite conjunction
of equations, disequations and affine length equalities using only `a` as a literal constant.
The variable context
extends to `Fin (n + m)` via `Fin.castAdd m`, and the new finite length system contains
every original equality with its indices transported by this inclusion. Substitutions
still take values in words over the entire alphabet, and may assign empty words.

Inputs use `ConstrainedWordEquation.encode`. Outputs encode `n`, the number `m` of fresh
variables, the equation list, the disequation list, and the length system, using the same
self-delimiting binary natural-number and signed-affine encodings. Computability is by a
finite multi-stack Turing machine; no time bound is asserted.

Sources: Day, Ganesh, He, Manea and Nowotka, *The Satisfiability of Word Equations:
Decidable and Undecidable Theories*, RP 2018, Theorem 3 and its preceding paragraph,
https://doi.org/10.1007/978-3-030-00250-3_2; their extended version, *The Satisfiability
of Extended Word Equations: The Boundary Between Decidability and Undecidability*,
Theorem 5.2; Day, Ganesh, Grewal, Konefal and
Manea, *A Closer Look at the Expressive Power of Logics Based on Word Equations*,
Theory of Computing Systems 68 (2024), Lemma 3,
https://doi.org/10.1007/s00224-023-10154-8. -/
public theorem negation_reduces_length_constraints_to_one_terminal
    (k : Nat) (hA : 2 ≤ k + 1) (a : Fin (k + 1)) :
    ∃ reduce : (n : Nat) → WordEq (Fin (k + 1)) (Fin n) →
      List (LinearExpr n) → OneTerminalOutput k n,
      Nonempty (Turing.TM2Computable (encodeInput k) (encodeOutput k)
        (fun p : LengthInput k => ⟨p.1, reduce p.1 p.2.1 p.2.2⟩)) ∧
      ∀ (n : Nat) (e : WordEq (Fin (k + 1)) (Fin n)) (θ : List (LinearExpr n)),
        let result := reduce n e θ
        let m := result.1
        let equations := result.2.1
        let disequations := result.2.2.1
        let θ' := result.2.2.2
        (∀ q ∈ equations ++ disequations, ∀ b : Fin (k + 1),
          Sum.inl b ∈ q.lhs ++ q.rhs → b = a) ∧
        (∀ c ∈ θ, extendLengthExpr n m c ∈ θ') ∧
        ((∃ σ : Fin (n + m) → List (Fin (k + 1)),
          (∀ q ∈ equations, q.Satisfies σ) ∧
          (∀ q ∈ disequations, ¬ q.Satisfies σ) ∧
          (LengthConstraint.system θ').Realize (fun i => (σ i).length)) ↔
          (⟨e, some (LengthConstraint.system θ), []⟩ :
            ConstrainedWordEquation k n).Satisfiable) := by
  -- The construction works over every alphabet, so the size hypothesis is not needed.
  have _ := hA
  refine ⟨reduceFn k a, ?_, fun n e θ => ⟨?_, ?_, reduce_sat_iff k a n e θ⟩⟩
  · exact tm2Computable_of_bits (encodeInput k) (encodeOutput k) _ (bitF k a) (primrec_bitF k a)
      (bitF_spec k a) (encodeInput_last k) (fun _ => encodeOutput_last k _)
  · dsimp only [reduceFn]
    intro q hq b hb
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · simpa using hb
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp [renameSym_ne_inl] at hb
        · simp at hq
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
      simp at hb
  · intro c hc
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

end Cslib.AutomatedReasoning.WordEquationsWithLength.OneTerminalWithNegationWanted
