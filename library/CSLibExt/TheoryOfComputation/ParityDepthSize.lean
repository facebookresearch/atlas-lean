/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.ACGateBridge
public import CSLibExt.Logics.Propositional.CNF.ResK
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.Logics.Propositional.CNF.TruthTableSynthesis
import CSLibExt.Computability.Complexity.ParityNotInAC0

/-!
# Depth–size tradeoff for parity

`Cslib.Complexity.Classes.parity_depth_size_tradeoff` gives the exact minimum DNF and CNF sizes
of odd and even parity on a positive number of bits. At each fixed depth of at least two, block
parities give an upper bound for AND/OR circuit size, and encoding paths under restrictions gives
the matching exponential lower bound for odd parity. The theorem includes parity’s exclusion from
`Cslib.Complexity.Classes.AC0`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open Cslib.Circuits Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.ResK
open scoped BigOperators

private def signedParity {n : ℕ} (neg : Bool) (x : Fin n → Bool) : Bool :=
  xor neg (parityDec (List.ofFn x))

private lemma parityDec_cons (b : Bool) (l : List Bool) :
    parityDec (b :: l) = xor b (parityDec l) := by
  cases b
  · simp [parityDec]
  · simp only [parityDec, List.filter_cons, ite_true, List.length_cons, Bool.true_xor]
    let k := (l.filter fun b => b).length
    change decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1)
    by_cases hk : k % 2 = 1
    · have he : (k + 1) % 2 ≠ 1 := by omega
      simp only [hk, he, decide_false, decide_true, Bool.not_true]
    · have he : (k + 1) % 2 = 1 := by omega
      simp only [hk, he, decide_false, decide_true, Bool.not_false]

private lemma parity_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    parityDec (List.ofFn (Fin.cons b x)) = xor b (parityDec (List.ofFn x)) := by
  simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using parityDec_cons b (List.ofFn x)

private lemma signedParity_flip {n : ℕ} (neg : Bool) (x : Fin n → Bool) (i : Fin n) :
    signedParity neg (Function.update x i (!x i)) = !signedParity neg x := by
  have flip : ∀ (m : ℕ) (y : Fin m → Bool) (j : Fin m),
      parityDec (List.ofFn (Function.update y j (!y j))) = !parityDec (List.ofFn y) := by
    intro m
    induction m with
    | zero => intro y j; exact Fin.elim0 j
    | succ m ih =>
      intro y j
      have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
      refine Fin.cases ?_ (fun j => ?_) j
      · have hu : Function.update y 0 (!y 0) = Fin.cons (!y 0) (Fin.tail y) := by
          funext k
          refine Fin.cases ?_ (fun k => ?_) k
          · simp
          · simp [Fin.tail, Function.update_of_ne, Fin.succ_ne_zero]
        have hpy : parityDec (List.ofFn y) = xor (y 0) (parityDec (List.ofFn (Fin.tail y))) :=
          congrArg (fun f => parityDec (List.ofFn f)) hy |>.trans (parity_cons _ _)
        rw [hu, parity_cons, hpy]
        cases y 0 <;> cases parityDec (List.ofFn (Fin.tail y)) <;> rfl
      · have hu : Function.update y j.succ (!y j.succ) =
            Fin.cons (y 0) (Function.update (Fin.tail y) j (!(Fin.tail y j))) := by
          funext k
          refine Fin.cases ?_ (fun k => ?_) k
          · simp [Function.update_of_ne, Ne.symm (Fin.succ_ne_zero j)]
          · by_cases hk : k = j
            · subst k; simp [Fin.tail]
            · simp [Fin.tail, hk, Function.update_of_ne]
        have hpy : parityDec (List.ofFn y) = xor (y 0) (parityDec (List.ofFn (Fin.tail y))) :=
          congrArg (fun f => parityDec (List.ofFn f)) hy |>.trans (parity_cons _ _)
        rw [hu, parity_cons, ih, hpy]
        cases y 0 <;> cases parityDec (List.ofFn (Fin.tail y)) <;> rfl
  unfold signedParity
  rw [flip]
  cases neg <;> cases parityDec (List.ofFn x) <;> rfl

private def accepting (n : ℕ) (neg : Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => signedParity neg x = true

private lemma card_accepting {n : ℕ} (hn : 1 ≤ n) (neg : Bool) :
    (accepting n neg).card = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    let complete (x : Fin m → Bool) : Fin (m + 1) → Bool :=
      Fin.cons (!(signedParity neg x)) x
    have hcomplete (x : Fin m → Bool) : signedParity neg (complete x) = true := by
      change xor neg (parityDec (List.ofFn (Fin.cons (!(signedParity neg x)) x))) = true
      rw [parity_cons]
      unfold signedParity
      cases neg <;> cases parityDec (List.ofFn x) <;> rfl
    have hset : accepting (m + 1) neg = Finset.univ.image complete := by
      ext x
      simp only [accepting, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨Fin.tail x, ?_⟩
        have hp : parityDec (List.ofFn x) =
            xor (x 0) (parityDec (List.ofFn (Fin.tail x))) :=
          congrArg (fun f => parityDec (List.ofFn f)) (Fin.cons_self_tail x).symm |>.trans
            (parity_cons _ _)
        have hb : Bool.not (signedParity neg (Fin.tail x)) = x 0 := by
          have invert (a b c : Bool) : xor a (xor b c) = true → Bool.not (xor a c) = b := by
            cases a <;> cases b <;> cases c <;> decide
          unfold signedParity at hx ⊢
          rw [hp] at hx
          exact invert _ _ _ hx
        calc
          complete (Fin.tail x) = Fin.cons (x 0) (Fin.tail x) := by
            change Fin.cons (Bool.not (signedParity neg (Fin.tail x))) (Fin.tail x) = _
            rw [hb]
          _ = x := Fin.cons_self_tail x
      · rintro ⟨y, rfl⟩
        exact hcomplete y
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro x y h
      exact congrArg Fin.tail h

private def extendCube {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool :=
  if hi : i < n then x ⟨i, hi⟩ else false

@[simp] private lemma extendCube_fin {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    extendCube x i = x i := dite_eq_left i.isLt

private def assignmentTerm {n : ℕ} (x : Fin n → Bool) : Term :=
  Finset.univ.image fun i : Fin n => (i.val, x i)

private lemma assignmentTerm_bound {n : ℕ} {x : Fin n → Bool} {l : ℕ × Bool}
    (hl : l ∈ assignmentTerm x) : l.1 < n := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  exact i.isLt

private lemma assignmentTerm_satisfies {n : ℕ} (x : Fin n → Bool) (a : ℕ → Bool) :
    (assignmentTerm x).Satisfies a ↔ (fun i : Fin n => a i) = x := by
  constructor
  · intro h
    funext i
    exact h _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro h l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact congrFun h i

private lemma assignmentTerm_injective (n : ℕ) :
    Function.Injective (assignmentTerm (n := n)) := by
  intro x y h
  have hx : (assignmentTerm x).Satisfies (extendCube x) :=
    (assignmentTerm_satisfies _ _).mpr (by funext i; simp)
  rw [h] at hx
  simpa using (assignmentTerm_satisfies _ _).mp hx

private def IsParityDNF (n : ℕ) (neg : Bool) (F : DNF) : Prop :=
  (∀ t ∈ F, ∀ l ∈ t, l.1 < n) ∧ ∀ a : ℕ → Bool,
    F.Satisfies a ↔ signedParity neg (fun i : Fin n => a i) = true

private def IsParityCNF (n : ℕ) (neg : Bool) (φ : CNF) : Prop :=
  (∀ C ∈ φ, ∀ l ∈ C, l.1 < n) ∧ ∀ a : ℕ → Bool,
    φ.Satisfies a ↔ signedParity neg (fun i : Fin n => a i) = true

private lemma exists_parityDNF (n : ℕ) (neg : Bool) :
    ∃ F : DNF, IsParityDNF n neg F ∧ F.card = (accepting n neg).card := by
  refine ⟨(accepting n neg).image assignmentTerm, ⟨?_, ?_⟩,
    Finset.card_image_of_injective _ (assignmentTerm_injective n)⟩
  · intro t ht l hl
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact assignmentTerm_bound hl
  · intro a
    simp only [DNF.Satisfies, Finset.mem_image, accepting, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨x, hx, rfl⟩, ht⟩
      rw [(assignmentTerm_satisfies _ _).mp ht]
      exact hx
    · intro hx
      exact ⟨assignmentTerm (fun i : Fin n => a i), ⟨_, hx, rfl⟩,
        (assignmentTerm_satisfies _ _).mpr rfl⟩

-- If a term certifies parity, every variable must occur in it.
private lemma parityTerm_mentions {n : ℕ} {neg : Bool} {F : DNF}
    (hF : IsParityDNF n neg F) {t : Term} (ht : t ∈ F) {x : Fin n → Bool}
    (hx : t.Satisfies (extendCube x)) (i : Fin n) : ∃ b, (i.val, b) ∈ t := by
  classical
  by_contra! h
  let y := Function.update x i (!x i)
  have hy : t.Satisfies (extendCube y) := by
    intro l hl
    have hlt := hF.1 t ht l hl
    have hne : (⟨l.1, hlt⟩ : Fin n) ≠ i := by
      intro heq
      exact h l.2 (by simpa [← congrArg Fin.val heq] using hl)
    simpa [extendCube, hlt, y, Function.update_of_ne hne] using hx l hl
  have hp : signedParity neg x = true := by
    simpa only [extendCube_fin] using (hF.2 _).mp ⟨t, ht, hx⟩
  have hq : signedParity neg y = true := by
    simpa only [extendCube_fin] using (hF.2 _).mp ⟨t, ht, hy⟩
  dsimp only [y] at hq
  rw [signedParity_flip, hp] at hq
  contradiction

private lemma parityDNF_card_le {n : ℕ} {neg : Bool} {F : DNF}
    (hF : IsParityDNF n neg F) : (accepting n neg).card ≤ F.card := by
  classical
  have hex (x : Fin n → Bool) (hx : x ∈ accepting n neg) :
      ∃ t ∈ F, t.Satisfies (extendCube x) :=
    (hF.2 _).mpr (by simpa [accepting] using hx)
  let select (x : Fin n → Bool) : Term :=
    if hx : x ∈ accepting n neg then (hex x hx).choose else ∅
  have hsel (x : Fin n → Bool) (hx : x ∈ accepting n neg) :
      select x ∈ F ∧ (select x).Satisfies (extendCube x) := by
    simpa only [select, dite_eq_left hx] using (hex x hx).choose_spec
  refine Finset.card_le_card_of_injOn select (fun x hx => (hsel x hx).1) ?_
  intro x hx y hy heq
  obtain ⟨hm, hs⟩ := hsel x hx
  have hys := (hsel y hy).2
  rw [← heq] at hys
  funext i
  obtain ⟨b, hb⟩ := parityTerm_mentions hF hm hs i
  have hx' : extendCube x i = b := hs _ hb
  have hy' : extendCube y i = b := hys _ hb
  simpa only [extendCube_fin] using hx'.trans hy'.symm

private def dualLiteral (l : ℕ × Bool) : ℕ × Bool := (l.1, !l.2)

private lemma satisfies_dualLiteral {a : ℕ → Bool} (l : ℕ × Bool) :
    CNFLiteral.Satisfies a (dualLiteral l) ↔ ¬CNFLiteral.Satisfies a l := by
  obtain ⟨i, b⟩ := l
  cases b <;> cases h : a i <;> simp [dualLiteral, h]

private lemma signedParity_not {n : ℕ} (neg : Bool) (x : Fin n → Bool) :
    signedParity (!neg) x = !signedParity neg x := by
  cases neg <;> cases h : parityDec (List.ofFn x) <;> simp [signedParity, h]

private lemma exists_parityCNF (n : ℕ) (neg : Bool) :
    ∃ φ : CNF, IsParityCNF n neg φ ∧ φ.length = (accepting n (!neg)).card := by
  classical
  refine ⟨CNF.truthTableCNF (signedParity neg), ⟨?_, CNF.truthTableCNF_satisfies _⟩, ?_⟩
  · intro C hC l hl
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hC
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact i.isLt
  · rw [(CNF.truthTableCNF_dimensions (signedParity (n := n) neg)).1]
    congr 1
    ext x
    simp [accepting, signedParity_not]

private lemma parityCNF_card_le {n : ℕ} {neg : Bool} {φ : CNF}
    (hφ : IsParityCNF n neg φ) : (accepting n (!neg)).card ≤ φ.length := by
  classical
  let F : DNF := φ.toFinset.image fun C => C.toFinset.image dualLiteral
  have hF : IsParityDNF n (!neg) F := by
    constructor
    · intro t ht l hl
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
      exact hφ.1 _ (List.mem_toFinset.mp hC) l' (List.mem_toFinset.mp hl')
    · intro a
      have hdual : F.Satisfies a ↔ ¬ φ.Satisfies a := by
        simp only [F, DNF.Satisfies, Finset.exists_mem_image, Term.Satisfies,
          Finset.forall_mem_image, List.mem_toFinset, satisfies_dualLiteral,
          CNF.satisfies_def, CNFClause.Satisfies]
        push Not
        rfl
      rw [hdual, hφ.2, signedParity_not]
      cases signedParity neg (fun i : Fin n => a i) <;> decide
  exact (parityDNF_card_le hF).trans
    (Finset.card_image_le.trans (List.toFinset_card_le φ))

private lemma depthTwoSize (n : ℕ) (hn : 1 ≤ n) (neg : Bool) :
    (∃ F : DNF, IsParityDNF n neg F ∧ F.card = 2 ^ (n - 1)) ∧
    (∀ F : DNF, IsParityDNF n neg F → 2 ^ (n - 1) ≤ F.card) ∧
    (∃ φ : CNF, IsParityCNF n neg φ ∧ φ.length = 2 ^ (n - 1)) ∧
    (∀ φ : CNF, IsParityCNF n neg φ → 2 ^ (n - 1) ≤ φ.length) := by
  have h := card_accepting hn neg
  have h' := card_accepting hn (!neg)
  exact ⟨h ▸ exists_parityDNF n neg, fun _ hF => h ▸ parityDNF_card_le hF,
    h' ▸ exists_parityCNF n neg, fun _ hφ => h' ▸ parityCNF_card_le hφ⟩

private noncomputable def combine {ι : Type} (all : Bool) (v : ι → Bool) : Bool := by
  classical
  exact if ∀ i, v i = all then all else !all

private lemma combine_eq_mode {ι : Type} (all : Bool) (v : ι → Bool) :
    combine all v = all ↔ ∀ i, v i = all := by
  classical
  unfold combine
  split_ifs with h
  · simp [h]
  · cases all <;> simp [h]

private lemma combine_eq_flip {ι : Type} (all : Bool) (v : ι → Bool) :
    combine all v = !all ↔ ∃ i, v i = !all := by
  classical
  have h := combine_eq_mode all v
  cases all <;> simpa [Bool.not_eq_true, Bool.not_eq_false, not_forall] using not_congr h

private lemma combine_reindex {ι κ : Type} (e : ι ≃ κ) (all : Bool) (v : κ → Bool) :
    combine all (v ∘ e) = combine all v := by
  rw [Bool.eq_iff_iff]
  cases all
  · change combine false (v ∘ e) = !false ↔ combine false v = !false
    simp only [combine_eq_flip, Function.comp_apply]
    exact (e.surjective.exists (p := fun i => v i = true)).symm
  · simp only [combine_eq_mode, Function.comp_apply]
    exact (e.surjective.forall (p := fun i => v i = true)).symm

private lemma combine_sigma {ι : Type} {k : ι → ℕ} (all : Bool)
    (v : (i : ι) → Fin (k i) → Bool) :
    combine all (fun i => combine all (v i)) =
      combine all (fun p : Σ i, Fin (k i) => v p.1 p.2) := by
  rw [Bool.eq_iff_iff]
  cases all
  · change combine false _ = !false ↔ combine false _ = !false
    simp only [combine_eq_flip]
    exact ⟨fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩, fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩⟩
  · simp only [combine_eq_mode]
    exact ⟨fun h p => h p.1 p.2, fun h i j => h ⟨i, j⟩⟩

private def IsAndOr {n k : ℕ} (c : Circuit acSignature n k) : Prop :=
  ∀ j : Fin c.size, match (c.program.lines j).op with
    | .and k | .or k => 0 < k
    | _ => False

private def andOrLine {n m : ℕ} (all : Bool) {k : ℕ} (w : Fin k → Wire n m) :
    Line acSignature n m :=
  if all then ⟨.and k, w⟩ else ⟨.or k, w⟩

private lemma arity_andOrLine {n m : ℕ} (all : Bool) {k : ℕ} (w : Fin k → Wire n m) :
    acSignature.Arity (andOrLine all w).op = k := by cases all <;> rfl

private lemma andOrLine_depth {n m : ℕ} (all : Bool) {k : ℕ} (w : Fin k → Wire n m)
    (depth : Wire n m → ℕ) {d : ℕ} (hw : ∀ i, depth (w i) ≤ d) :
    (andOrLine all w).depth depth ≤ d + 1 := by
  cases all <;> exact (Line.depth_le_add_one_iff _ _).mpr hw

private lemma andOrLine_eval {n m : ℕ} (all : Bool) {k : ℕ} (w : Fin k → Wire n m)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    (andOrLine all w).eval acInterpretation x y =
      combine all (fun i => Wire.elim x y (w i)) := by
  rw [Bool.eq_iff_iff]
  cases all
  · change acInterpretation (.or k) (fun i => Wire.elim x y (w i)) = true ↔
      combine false _ = true
    rw [acInterpretation_or, decide_eq_true_eq]
    exact (combine_eq_flip false _).symm
  · change acInterpretation (.and k) (fun i => Wire.elim x y (w i)) = true ↔
      combine true _ = true
    rw [acInterpretation_and, decide_eq_true_eq]
    exact (combine_eq_mode true _).symm

private lemma andOr_snoc {n l k : ℕ} (c : Circuit acSignature n l) (hc : IsAndOr c)
    (all : Bool) (w : Fin k → Wire n c.size) (hk : 0 < k) :
    IsAndOr (c.snocLine (andOrLine all w)) := by
  intro j
  change (match ((c.program.gate (andOrLine all w)).lines j).op with
    | .and k | .or k => 0 < k
    | _ => False)
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Program.lines_gate_last]
    cases all <;> exact hk
  · rw [Program.lines_gate_castSucc]
    exact hc j

-- Append one layer, preserving access to the earlier outputs.
private lemma exists_gate_layer {n m : ℕ} (c : Circuit acSignature n m) (hc : IsAndOr c)
    {d : ℕ} (hd : c.depth ≤ d) (all : Bool) :
    ∀ {k : ℕ} (arity : Fin k → ℕ) (feed : (j : Fin k) → Fin (arity j) → Fin m),
      (∀ j, 0 < arity j) →
      ∃ C : Circuit acSignature n (m + k),
        C.size = c.size + k ∧ IsAndOr C ∧
        (∀ i : Fin m, C.outputDepths (i.castAdd k) ≤ d) ∧ C.depth ≤ d + 1 ∧
        (∀ x i, C.eval acInterpretation x (i.castAdd k) = c.eval acInterpretation x i) ∧
        ∀ x j, C.eval acInterpretation x (j.natAdd m) =
          combine all (fun i => c.eval acInterpretation x (feed j i)) := by
  intro k
  induction k with
  | zero =>
    intro arity feed hk
    exact ⟨c, rfl, hc, fun i => (c.outputDepths_le_depth i).trans hd, hd.trans (Nat.le_succ _),
      fun _ _ => rfl, fun _ j => j.elim0⟩
  | succ k ih =>
    intro arity feed hk
    obtain ⟨C, hsize, hlegal, hprev, hdepth, hval, hgate⟩ :=
      ih (fun j => arity j.castSucc) (fun j => feed j.castSucc) (fun j => hk j.castSucc)
    let w (i : Fin (arity (Fin.last k))) : Wire n C.size :=
      C.outputs ((feed (Fin.last k) i).castAdd k)
    let line := andOrLine all w
    refine ⟨C.snocLine line, by simp [hsize, Nat.add_assoc], andOr_snoc C hlegal all w (hk _),
      ?_, ?_, ?_, ?_⟩
    · intro i
      simpa only [← Fin.castSucc_castAdd, Circuit.outputDepths_snocLine_castSucc] using hprev i
    · apply (Circuit.depth_le_iff _).mpr
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · change (C.snocLine line).outputDepths (Fin.last (m + k)) ≤ _
        rw [Circuit.outputDepths_snocLine_last]
        exact andOrLine_depth all w _ (fun i => hprev (feed (Fin.last k) i))
      · rw [Circuit.outputDepths_snocLine_castSucc]
        exact (C.outputDepths_le_depth j).trans hdepth
    · intro x i
      simpa only [← Fin.castSucc_castAdd, Circuit.eval_snocLine_castSucc] using hval x i
    · intro x j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have hj : (Fin.last k).natAdd m = Fin.last (m + k) := rfl
        rw [hj, Circuit.eval_snocLine_last, andOrLine_eval]
        exact congrArg (combine all) (funext fun i => hval x (feed (Fin.last k) i))
      · have hj : j.castSucc.natAdd m = (j.natAdd m).castSucc := rfl
        rw [hj, Circuit.eval_snocLine_castSucc, hgate]

private def withNegations {n : ℕ} (x : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.addCases x (fun i => !x i)

private inductive Alternating (n bound : ℕ) :
    ℕ → Bool → ((Fin n → Bool) → Bool) → Prop
  | input (i : Fin (n + n)) (all : Bool) :
      Alternating n bound 0 all (fun x => withNegations x i)
  | gate {d : ℕ} {all : Bool} {k : ℕ} (hk : 0 < k) (hb : k ≤ bound)
      (f : Fin k → (Fin n → Bool) → Bool)
      (hf : ∀ i, Alternating n bound d (!all) (f i)) :
      Alternating n bound (d + 1) all (fun x => combine all (fun i => f i x))

private lemma compile_alternating {n bound : ℕ} (hb : 0 < bound) :
    ∀ (d : ℕ) (all : Bool) {k : ℕ} (f : Fin k → (Fin n → Bool) → Bool),
      (∀ j, Alternating n bound d all (f j)) →
      ∃ c : Circuit acSignature (n + n) k, IsAndOr c ∧ c.depth ≤ d ∧
        c.size ≤ k * (bound + 1) ^ d ∧
        ∀ x j, c.eval acInterpretation (withNegations x) j = f j x := by
  classical
  intro d
  induction d with
  | zero =>
    intro all k f hf
    have he (g : (Fin n → Bool) → Bool) (h : Alternating n bound 0 all g) :
        ∃ i : Fin (n + n), g = fun x => withNegations x i := by
      cases h with
      | input i => exact ⟨i, rfl⟩
    choose i hi using fun j => he _ (hf j)
    refine ⟨Circuit.wiring acSignature i, fun j => j.elim0, ?_, by simp, ?_⟩
    · exact (Circuit.depth_le_iff _).mpr (fun _ => Nat.le_refl 0)
    · intro x j
      rw [hi j]
      rfl
  | succ d ih =>
    intro all k f hf
    have he (F : (Fin n → Bool) → Bool) (h : Alternating n bound (d + 1) all F) :
        ∃ (a : ℕ) (_ : 0 < a) (_ : a ≤ bound) (g : Fin a → (Fin n → Bool) → Bool),
          (∀ i, Alternating n bound d (!all) (g i)) ∧
          F = fun x => combine all (fun i => g i x) := by
      cases h with
      | gate hk hb g hg => exact ⟨_, hk, hb, g, hg, rfl⟩
    choose a ha hab g hg heq using fun j => he _ (hf j)
    let Q := Σ j, Fin (a j)
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let outputs (p : Fin (Fintype.card Q)) := g (e.symm p).1 (e.symm p).2
    obtain ⟨c, hc, hd, hs, hv⟩ :=
      ih (!all) outputs (fun p => hg (e.symm p).1 (e.symm p).2)
    obtain ⟨C, hCs, hC, _, hCd, _, hCv⟩ :=
      exists_gate_layer c hc hd all a (fun j i => e ⟨j, i⟩) ha
    refine ⟨C.comapOutputs (Fin.natAdd (Fintype.card Q)), hC, ?_, ?_, ?_⟩
    · exact (Circuit.depth_le_iff _).mpr fun j =>
        (C.outputDepths_le_depth (j.natAdd (Fintype.card Q))).trans hCd
    · change C.size ≤ _
      have hQ : Fintype.card Q ≤ k * bound := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        calc
          _ ≤ ∑ _ : Fin k, bound := Finset.sum_le_sum fun j _ => hab j
          _ = _ := by simp
      rw [hCs, pow_succ]
      calc
        c.size + k ≤ Fintype.card Q * (bound + 1) ^ d + k := Nat.add_le_add_right hs _
        _ ≤ k * bound * (bound + 1) ^ d + k * (bound + 1) ^ d := by
          gcongr
          exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
        _ = k * ((bound + 1) ^ d * (bound + 1)) := by ring
    · intro x j
      rw [Circuit.eval_comapOutputs, Function.comp_apply, hCv, heq]
      congr 1
      funext i
      rw [hv]
      change g (e.symm (e (⟨j, i⟩ : Q))).1 (e.symm (e (⟨j, i⟩ : Q))).2 x = g j i x
      rw [e.symm_apply_apply]

private def TopForm (n bound top depth : ℕ) (all : Bool) (f : (Fin n → Bool) → Bool) :
    Prop :=
  ∃ k, 0 < k ∧ k ≤ top ∧ ∃ children : Fin k → (Fin n → Bool) → Bool,
    (∀ i, Alternating n bound depth (!all) (children i)) ∧
      f = fun x => combine all (fun i => children i x)

private lemma TopForm.alternating {n a top d : ℕ} {all : Bool} {f : (Fin n → Bool) → Bool}
    (h : TopForm n a top d all f) (ht : top ≤ a) : Alternating n a (d + 1) all f := by
  obtain ⟨k, hk, hb, g, hg, rfl⟩ := h
  exact .gate hk (hb.trans ht) g hg

private lemma parity_truth_table {n k a top depth : ℕ} (hk : 1 ≤ k) (htop : 2 ^ k ≤ top)
    (neg all : Bool) (v : Fin k → (Fin n → Bool) → Bool)
    (hrow : ∀ b : Fin k → Bool, Alternating n a depth (!all)
      (fun x => combine (!all) (fun i => xor (xor all (!b i)) (v i x)))) :
    TopForm n a top depth all (fun x => signedParity neg (fun i => v i x)) := by
  classical
  let rows := accepting k (if all then !neg else neg)
  let e := (rows.equivFin).symm
  have hcards : rows.card = 2 ^ (k - 1) := card_accepting hk _
  have hpos : 0 < rows.card := hcards.symm ▸ pow_pos (by decide) _
  have hwidth : rows.card ≤ top := by
    rw [hcards]
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans htop
  have hmem (b : Fin k → Bool) : b ∈ rows ↔ signedParity neg b = !all := by
    cases all <;> simp [rows, accepting, signedParity_not]
  refine ⟨rows.card, hpos, hwidth,
    fun j x => combine (!all) (fun i => xor (xor all (!((e j).val i))) (v i x)),
    fun j => hrow (e j).val, ?_⟩
  funext x
  have hiff : signedParity neg (fun i => v i x) = !all ↔
      combine all (fun j => combine (!all)
        (fun i => xor (xor all (!((e j).val i))) (v i x))) = !all := by
    rw [combine_eq_flip]
    simp only [combine_eq_mode]
    have bit (b c : Bool) : xor (xor all (!b)) c = !all ↔ c = b := by
      cases all <;> cases b <;> cases c <;> decide
    simp only [bit]
    constructor
    · intro h
      let b : rows := ⟨fun i => v i x, (hmem _).mpr h⟩
      refine ⟨e.symm b, ?_⟩
      simp [b]
    · rintro ⟨j, hj⟩
      have h := (hmem (e j).val).mp (e j).property
      rwa [← funext hj] at h
  have bool_ext (a b c : Bool) (h : a = c ↔ b = c) : a = b := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact bool_ext _ _ _ hiff

private lemma parityDec_append (l r : List Bool) :
    parityDec (l ++ r) = xor (parityDec l) (parityDec r) := by
  induction l with
  | nil =>
    have h : parityDec [] = false := rfl
    simp [h]
  | cons b l ih =>
    simp only [List.cons_append, parityDec_cons, ih, Bool.xor_assoc]

private lemma parityDec_flatten (ls : List (List Bool)) :
    parityDec ls.flatten = parityDec (ls.map parityDec) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons, parityDec_append, ih, List.map_cons, parityDec_cons]

private lemma split_blocks {α : Type} (l : List α) {t b : ℕ} (h : l.length ≤ t * b) :
    ∃ chunks : Fin t → List α, (∀ i, (chunks i).length ≤ b) ∧
      (List.ofFn chunks).flatten = l := by
  induction t generalizing l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by simpa using h)
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hl]⟩
  | succ t ih =>
    have hh : (l.drop b).length ≤ t * b := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨c, hc, hflat⟩ := ih _ hh
    refine ⟨Fin.cons (l.take b) c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ hc i
      simp
    · simp [List.ofFn_succ, hflat]

private lemma compare_literal {n : ℕ} (i : Fin n) (all b : Bool) (bound : ℕ) :
    Alternating n bound 0 all (fun x => xor (xor all b) (x i)) := by
  cases h : xor all b
  · simpa [h, withNegations] using Alternating.input (i.castAdd n) all (n := n) (bound := bound)
  · simpa only [h, Bool.true_xor, withNegations, Fin.addCases_right] using
      Alternating.input (i.natAdd n) all (n := n) (bound := bound)

private lemma constant_topForm {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (all c : Bool) :
    TopForm n (m * 2 ^ m) (2 ^ m) 1 all (fun _ => c) := by
  let i : Fin n := ⟨0, hn⟩
  have ht : 2 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hm
  have ha : 2 ≤ m * 2 ^ m := ht.trans (by simpa using Nat.mul_le_mul_right (2 ^ m) hm)
  let l (j : Fin 2) (x : Fin n → Bool) : Bool := if j = 0 then x i else !(x i)
  have hl (j : Fin 2) : Alternating n (m * 2 ^ m) 0 all (l j) := by
    by_cases h : j = 0
    · simpa [l, h, withNegations] using
        Alternating.input (i.castAdd n) all (n := n) (bound := m * 2 ^ m)
    · simpa only [l, ite_eq_right h, withNegations, Fin.addCases_right] using
        Alternating.input (i.natAdd n) all (n := n) (bound := m * 2 ^ m)
  by_cases h : c = all
  · subst c
    let f (_ : Fin 1) (x : Fin n → Bool) := combine (!all) (fun j => l j x)
    refine ⟨1, by decide, by omega, f,
      fun _ => .gate (by decide) ha l (by simpa only [Bool.not_not] using hl), ?_⟩
    funext x
    symm
    apply (combine_eq_mode _ _).mpr
    intro j
    change combine (!all) (fun j => l j x) = all
    have H := (combine_eq_flip (!all) (fun j => l j x)).mpr
    rw [Bool.not_not] at H
    cases e : x i
    · cases all
      · exact H ⟨0, by simp [l, e]⟩
      · exact H ⟨1, by simp [l, e]⟩
    · cases all
      · exact H ⟨1, by simp [l, e]⟩
      · exact H ⟨0, by simp [l, e]⟩
  · have hc : c = !all := by cases c <;> cases all <;> simp_all
    subst c
    let f (j : Fin 2) (x : Fin n → Bool) := combine (!all) (fun _ : Fin 1 => l j x)
    refine ⟨2, by decide, ht, f, fun j => .gate (by decide) (by omega) (fun _ => l j)
      (fun _ => by simpa only [Bool.not_not] using hl j), ?_⟩
    funext x
    symm
    apply (combine_eq_flip _ _).mpr
    suffices ∃ j, l j x = !all by
      obtain ⟨j, hj⟩ := this
      exact ⟨j, (combine_eq_mode _ _).mpr (fun _ => hj)⟩
    cases e : x i <;> cases all
    · exact ⟨1, by simp [l, e]⟩
    · exact ⟨0, by simp [l, e]⟩
    · exact ⟨0, by simp [l, e]⟩
    · exact ⟨1, by simp [l, e]⟩

private lemma parity_blocks_form {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∀ (r : ℕ) (l : List (Fin n)), l.length ≤ m ^ (r + 1) → ∀ (neg all : Bool),
    TopForm n (m * 2 ^ m) (2 ^ m) (r + 1) all (fun x => xor neg (parityDec (l.map x))) := by
  classical
  have hbound : m ≤ m * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
  intro r
  induction r with
  | zero =>
    intro l hl neg all
    by_cases hzero : l.length = 0
    · have he : l = [] := List.length_eq_zero_iff.mp hzero
      subst l
      have hnil : parityDec [] = false := rfl
      simpa [hnil] using constant_topForm hn hm all neg
    · have hlen : l.length ≤ m := by simpa using hl
      have hlist : ∀ x : Fin n → Bool, l.map x = List.ofFn (fun i => x (l.get i)) := by
        intro x
        calc
          _ = (List.ofFn l.get).map x := congrArg (List.map x) (List.ofFn_get l).symm
          _ = _ := by simp only [List.map_ofFn, Function.comp_def]
      simp_rw [hlist]
      refine parity_truth_table (by omega) (Nat.pow_le_pow_right (by decide) hlen) neg all
        (fun i x => x (l.get i)) ?_
      intro b
      exact .gate (by omega) (hlen.trans hbound) _ fun i => by
        simpa only [Bool.not_not] using compare_literal (l.get i) all (!b i) (m * 2 ^ m)
  | succ r ih =>
    intro l hl neg all
    have hsplit : l.length ≤ m * m ^ (r + 1) := by simpa [pow_succ, Nat.mul_comm] using hl
    obtain ⟨ls, hls, hlflat⟩ := split_blocks l hsplit
    let v (i : Fin m) (x : Fin n → Bool) := parityDec ((ls i).map x)
    have hmapped (x : Fin n → Bool) : l.map x = (List.ofFn (fun i => (ls i).map x)).flatten := by
      rw [← hlflat, List.map_flatten, List.map_ofFn]
      rfl
    have hlp (x : Fin n → Bool) : parityDec (l.map x) = parityDec (List.ofFn (fun i => v i x)) := by
      rw [hmapped, parityDec_flatten, List.map_ofFn]
      rfl
    simp_rw [hlp]
    refine parity_truth_table hm le_rfl neg all v ?_
    intro b
    have hreps (i : Fin m) := ih (ls i) (hls i) (xor all (!b i)) (!all)
    choose k hk hktop f hf heq using hreps
    let Q := Σ i, Fin (k i)
    let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
    have hQpos : 0 < Fintype.card Q := by
      let i : Fin m := ⟨0, hm⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨i, 0, hk i⟩⟩
    have hQle : Fintype.card Q ≤ m * 2 ^ m := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      calc
        _ ≤ ∑ _ : Fin m, 2 ^ m := Finset.sum_le_sum fun i _ => hktop i
        _ = _ := by simp
    let g (j : Fin (Fintype.card Q)) := f (e j).1 (e j).2
    have hEq :
        (fun x => combine (!all) (fun i => xor (xor all (!b i)) (v i x))) =
          fun x => combine (!all) (fun j => g j x) := by
      funext x
      calc
        _ = combine (!all) (fun i => combine (!all) (fun j => f i j x)) :=
          congrArg (combine (!all)) (funext fun i => congrFun (heq i) x)
        _ = combine (!all) (fun p : Q => f p.1 p.2 x) := combine_sigma _ _
        _ = combine (!all) (fun j => g j x) := (combine_reindex e _ _).symm
    rw [hEq]
    refine .gate hQpos hQle g ?_
    intro j
    simpa only [Bool.not_not] using hf (e j).1 (e j).2

private lemma parity_circuit_nat_bound (n d m : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hm : 1 ≤ m) (hnm : n ≤ m ^ (d - 1)) (neg : Bool) :
    ∃ c : Circuit acSignature (n + n) 1, IsAndOr c ∧ c.depth ≤ d ∧
      c.size ≤ (m * 2 ^ m + 1) ^ d ∧
      ∀ x, c.eval acInterpretation (withNegations x) 0 = signedParity neg x := by
  have he : d - 2 + 1 = d - 1 := by omega
  have hed : d - 2 + 1 + 1 = d := by omega
  let l := List.ofFn (fun i : Fin n => i)
  have hl : l.length ≤ m ^ (d - 2 + 1) := by simpa [l, he] using hnm
  have ht : 2 ^ m ≤ m * 2 ^ m := by simpa using Nat.mul_le_mul_right (2 ^ m) hm
  have hform := (parity_blocks_form hn hm (d - 2) l hl neg false).alternating ht
  rw [hed] at hform
  obtain ⟨C, hC, hCd, hs, hv⟩ :=
    compile_alternating (by positivity) d false (fun _ : Fin 1 => _) (fun _ => hform)
  refine ⟨C, hC, hCd, by simpa using hs, fun x => ?_⟩
  simpa [l, List.map_ofFn, signedParity, Function.comp_def] using hv x 0

private lemma real_root_pow {n d : ℕ} (hd : 2 ≤ d) :
    (((n : ℝ) ^ (1 / ((d : ℝ) - 1))) ^ (d - 1 : ℕ)) = n := by
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast,
    one_div_mul_cancel (by linarith : (d : ℝ) - 1 ≠ 0), Real.rpow_one]

private lemma parity_circuit_upper :
    ∀ d : ℕ, 2 ≤ d → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ neg : Bool,
      ∃ c : Circuit acSignature (n + n) 1, c.depth ≤ d ∧ IsAndOr c ∧
        (∀ x, c.eval acInterpretation (withNegations x) 0 = signedParity neg x) ∧
        (c.size : ℝ) ≤ (2 : ℝ) ^ (K * (n : ℝ) ^ (1 / ((d : ℝ) - 1))) := by
  intro d hd
  refine ⟨6 * d, by exact mul_pos (by norm_num) (by exact_mod_cast (show 0 < d by omega)), ?_⟩
  intro n hn neg
  let x : ℝ := (n : ℝ) ^ (1 / ((d : ℝ) - 1))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 1 ≤ x := Real.one_le_rpow hn' (one_div_nonneg.mpr (by linarith))
  let m := ⌈x⌉₊
  have hm₁ : x ≤ (m : ℝ) := Nat.le_ceil _
  have hm₂ : (m : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x by positivity)
    dsimp [m]
    linarith
  have hm : 1 ≤ m := by exact_mod_cast hx.trans hm₁
  have hxpow : x ^ (d - 1) = (n : ℝ) := real_root_pow hd
  have hnm : n ≤ m ^ (d - 1) := by
    exact_mod_cast hxpow ▸ pow_le_pow_left₀ (by positivity : 0 ≤ x) hm₁ (d - 1)
  obtain ⟨c, hc, hcd, hcs, hcv⟩ := parity_circuit_nat_bound n d m hn hd hm hnm neg
  refine ⟨c, hcd, hc, hcv, ?_⟩
  have hmpow : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hbase : m * 2 ^ m + 1 ≤ 2 ^ (3 * m) := by
    have h : m * 2 ^ m + 1 ≤ (m + 1) * 2 ^ m := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
    calc
      _ ≤ (m + 1) * 2 ^ m := h
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hmpow
      _ = 2 ^ (m + m) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hsz : c.size ≤ 2 ^ ((3 * m) * d) := hcs.trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase _)
  calc
    (c.size : ℝ) ≤ (2 : ℝ) ^ ((3 * m) * d : ℕ) := by exact_mod_cast hsz
    _ = (2 : ℝ) ^ (3 * (m : ℝ) * d) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ (2 : ℝ) ^ ((6 * d : ℝ) * x) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hm₂ (show (0 : ℝ) ≤ d by positivity)]

private abbrev PartialCube (n : ℕ) := Fin n → Option Bool

private def PartialCube.complete {n : ℕ} (r : PartialCube n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (r i).getD (x i)

private def PartialCube.blank {n : ℕ} (r : PartialCube n) : Finset (Fin n) :=
  Finset.univ.filter fun i => r i = none

private def PartialCube.fill {n : ℕ} (r : PartialCube n) (Q : Finset (Fin n)) (x : Fin n → Bool) :
    PartialCube n := fun i => if i ∈ Q then some (x i) else r i

private def PartialCube.Extends {n : ℕ} (r' r : PartialCube n) : Prop :=
  ∀ i b, r i = some b → r' i = some b

private lemma blank_iff {n : ℕ} (r : PartialCube n) (i : Fin n) :
    i ∈ r.blank ↔ r i = none := by simp [PartialCube.blank]

private lemma fill_extends {n : ℕ} {r : PartialCube n} {Q : Finset (Fin n)}
    (hQ : Q ⊆ r.blank) (x : Fin n → Bool) : (r.fill Q x).Extends r := by
  intro i b h
  have hi : i ∉ Q := by
    intro hi
    have := (blank_iff r i).mp (hQ hi)
    simp_all
  simp [PartialCube.fill, hi, h]

private structure NarrowDNF (n w : ℕ) where
  count : ℕ
  support : Fin count → Finset (Fin n)
  value : Fin count → Fin n → Bool
  support_le : ∀ i, (support i).card ≤ w
  width_pos : 0 < w

private def NarrowDNF.accepts {n w : ℕ} (F : NarrowDNF n w) (x : Fin n → Bool) : Prop :=
  ∃ i, ∀ j ∈ F.support i, x j = F.value i j

private def NarrowDNF.compatible {n w : ℕ} (F : NarrowDNF n w) (r : PartialCube n)
    (i : Fin F.count) : Prop :=
  ∀ j ∈ F.support i, r j = none ∨ r j = some (F.value i j)

private def NarrowDNF.first {n w : ℕ} (F : NarrowDNF n w) (r : PartialCube n)
    (i : Fin F.count) : Prop :=
  F.compatible r i ∧ ∀ j, j < i → ¬ F.compatible r j

private def NarrowDNF.free {n w : ℕ} (F : NarrowDNF n w) (r : PartialCube n)
    (i : Fin F.count) : Finset (Fin n) := F.support i ∩ r.blank

private lemma NarrowDNF.exists_first {n w : ℕ} (F : NarrowDNF n w) (r : PartialCube n)
    (h : ∃ i, F.compatible r i) : ∃ i, F.first r i := by
  classical
  let L := Finset.univ.filter (F.compatible r)
  have hL : L.Nonempty := by simpa [L, Finset.Nonempty] using h
  refine ⟨L.min' hL, (Finset.mem_filter.mp (L.min'_mem hL)).2, ?_⟩
  intro j hj hcomp
  exact (not_le_of_gt hj) (L.min'_le j (by simp [L, hcomp]))

private lemma NarrowDNF.first_unique {n w : ℕ} {F : NarrowDNF n w} {r : PartialCube n}
    {i j : Fin F.count} (hi : F.first r i) (hj : F.first r j) : i = j := by
  apply le_antisymm
  · exact le_of_not_gt fun h => hi.2 j h hj.1
  · exact le_of_not_gt fun h => hj.2 i h hi.1

private lemma NarrowDNF.compatible_of_extends {n w : ℕ} {F : NarrowDNF n w}
    {r r' : PartialCube n} (hr : r'.Extends r) {i : Fin F.count}
    (hi : F.compatible r' i) : F.compatible r i := by
  intro j hj
  cases h : r j with
  | none => exact Or.inl rfl
  | some b =>
    have h' := hi j hj
    have he : b = F.value i j := by simpa [hr j b h] using h'
    exact Or.inr (congrArg some he)

private noncomputable def NarrowDNF.rank {n w : ℕ} (F : NarrowDNF n w) (i : Fin F.count)
    (j : Fin n) : Fin w :=
  if hj : j ∈ F.support i then ⟨((F.support i).equivFin ⟨j, hj⟩).val,
    ((F.support i).equivFin ⟨j, hj⟩).isLt.trans_le (F.support_le i)⟩ else ⟨0, F.width_pos⟩

private lemma NarrowDNF.rank_inj {n w : ℕ} (F : NarrowDNF n w) (i : Fin F.count) :
    Set.InjOn (F.rank i) (F.support i : Set (Fin n)) := by
  intro j hj k hk h
  change j ∈ F.support i at hj
  change k ∈ F.support i at hk
  have he : (F.support i).equivFin ⟨j, hj⟩ = (F.support i).equivFin ⟨k, hk⟩ := by
    apply Fin.ext
    simpa [NarrowDNF.rank, hj, hk] using congrArg Fin.val h
  exact congrArg Subtype.val ((F.support i).equivFin.injective he)

private noncomputable def NarrowDNF.read {n w : ℕ} (F : NarrowDNF n w) (i : Fin F.count)
    (S : Finset (Fin n)) (x : Fin n → Bool) : List (Fin w × Bool) :=
  S.toList.map fun j => (F.rank i j, x j)

-- The last query in each term has a marker so the code can be read one term at a time.
private def markBlock {α : Type} : List α → List (α × Bool)
  | [] => []
  | a :: as => (a, as.isEmpty) :: markBlock as

private def readBlock {α : Type} : List (α × Bool) → List α
  | [] => []
  | (a, stop) :: as => a :: (if stop then [] else readBlock as)

private def skipBlock {α : Type} : List (α × Bool) → List (α × Bool)
  | [] => []
  | (_, stop) :: as => if stop then as else skipBlock as

private lemma length_markBlock {α : Type} (xs : List α) :
    (markBlock xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [markBlock, ih]

private lemma readBlock_markBlock {α : Type} {xs : List α} (hne : xs ≠ [])
    (ys : List (α × Bool)) : readBlock (markBlock xs ++ ys) = xs := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [markBlock, readBlock]
    | cons b bs =>
      have h := ih (List.cons_ne_nil b bs)
      simpa only [markBlock, List.cons_append, readBlock, List.isEmpty_cons, ite_false,
        Bool.false_eq_true, h] using congrArg (List.cons a) h

private lemma skipBlock_markBlock {α : Type} {xs : List α} (hne : xs ≠ [])
    (ys : List (α × Bool)) : skipBlock (markBlock xs ++ ys) = ys := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [markBlock, skipBlock]
    | cons b bs =>
      exact ih (List.cons_ne_nil b bs)

private inductive RestrictionTrace {n w : ℕ} (F : NarrowDNF n w) :
    PartialCube n → PartialCube n → List ((Fin w × Bool) × Bool) → Prop
  | nil (r : PartialCube n) : RestrictionTrace F r r []
  | cons {r v : PartialCube n} {code : List ((Fin w × Bool) × Bool)} {i : Fin F.count}
      {Q : Finset (Fin n)} {x : Fin n → Bool}
      (hfirst : F.first r i) (hsub : Q ⊆ F.free r i) (hne : Q.Nonempty)
      (hfull : code ≠ [] → Q = F.free r i)
      (tail : RestrictionTrace F (r.fill Q x) v code) :
      RestrictionTrace F r (v.fill Q (F.value i)) (markBlock (F.read i Q x) ++ code)

private lemma RestrictionTrace.extends {n w : ℕ} {F : NarrowDNF n w} {r v : PartialCube n}
    {code} (h : RestrictionTrace F r v code) : v.Extends r := by
  induction h with
  | nil => exact fun _ _ h => h
  | @cons r v code i Q x hfirst hsub hne hfull tail ih =>
    intro j b hj
    have hQ : Q ⊆ r.blank := fun _ h => (Finset.mem_inter.mp (hsub h)).2
    have hn : j ∉ Q := by
      intro hm
      have := (blank_iff r j).mp (hQ hm)
      simp_all
    simpa [PartialCube.fill, hn] using ih j b (fill_extends hQ x j b hj)

private lemma RestrictionTrace.nil_code {n w : ℕ} {F : NarrowDNF n w} {r v : PartialCube n}
    {code} (h : RestrictionTrace F r v code) (hc : code = []) : v = r := by
  cases h with
  | nil => rfl
  | @cons r v code i Q x hfirst hsub hne hfull tail =>
    have hz := congrArg List.length hc
    simp [length_markBlock, NarrowDNF.read, hne.card_pos.ne'] at hz

private lemma first_on_encoded {n w : ℕ} {F : NarrowDNF n w} {r v : PartialCube n}
    {code} {i : Fin F.count} {Q : Finset (Fin n)} {x : Fin n → Bool}
    (hi : F.first r i) (hQ : Q ⊆ F.free r i)
    (hf : code ≠ [] → Q = F.free r i) (h : RestrictionTrace F (r.fill Q x) v code) :
    F.first (v.fill Q (F.value i)) i := by
  have ext : (v.fill Q (F.value i)).Extends r := by
    intro j b hj
    have hn : j ∉ Q := by
      intro hm
      have := (blank_iff r j).mp ((Finset.mem_inter.mp (hQ hm)).2)
      simp_all
    simpa [PartialCube.fill, hn] using
      h.extends j b (by simpa [PartialCube.fill, hn] using hj)
  refine ⟨?_, fun j hj hc => hi.2 j hj (F.compatible_of_extends ext hc)⟩
  intro j hj
  by_cases hm : j ∈ Q
  · right
    simp [PartialCube.fill, hm]
  · by_cases hr : r j = none
    · have hz : code = [] := by
        by_contra hn
        exact hm ((hf hn).symm ▸ Finset.mem_inter.mpr ⟨hj, (blank_iff r j).mpr hr⟩)
      subst code
      rw [h.nil_code rfl]
      simp [PartialCube.fill, hm, hr]
    · exact Or.inr (ext _ _ ((hi.1 j hj).resolve_left hr))

private lemma read_eq {n w : ℕ} {F : NarrowDNF n w} {i : Fin F.count}
    {Q Q' : Finset (Fin n)} {x x' : Fin n → Bool} (hQ : Q ⊆ F.support i)
    (hQ' : Q' ⊆ F.support i) (h : F.read i Q x = F.read i Q' x') :
    Q = Q' ∧ ∀ j ∈ Q, x j = x' j := by
  have pair_mem (j : Fin n) (hj : j ∈ Q) : j ∈ Q' ∧ x j = x' j := by
    have he : (F.rank i j, x j) ∈ F.read i Q x :=
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩
    rw [h] at he
    obtain ⟨j', hj', heq⟩ := List.mem_map.mp he
    have hmem := Finset.mem_toList.mp hj'
    have hji : j' = j := F.rank_inj i (hQ' hmem) (hQ hj) (congrArg Prod.fst heq)
    subst j'
    exact ⟨hmem, (congrArg Prod.snd heq).symm⟩
  refine ⟨Finset.eq_of_subset_of_card_le (fun j hj => (pair_mem j hj).1) ?_,
    fun j hj => (pair_mem j hj).2⟩
  simpa [NarrowDNF.read] using (congrArg List.length h).symm.le

private lemma trace_decode {n w : ℕ} {F : NarrowDNF n w} {r v : PartialCube n}
    {code} (h : RestrictionTrace F r v code) :
    ∀ {r' v' code'}, RestrictionTrace F r' v' code' → v' = v → code' = code → r' = r := by
  induction h with
  | nil =>
    intro r' v' code' h' hv hc
    subst code'
    exact (h'.nil_code rfl).symm.trans hv
  | @cons r v code i Q x hfirst hsub hne hfull tail ih =>
    intro r' v' code' h' hv hc
    have hnon : F.read i Q x ≠ [] := by
      have hp := hne.card_pos
      intro hz
      simpa [NarrowDNF.read, hp.ne'] using congrArg List.length hz
    cases h' with
    | nil =>
      have hh := congrArg List.length hc
      simp only [List.length_nil, List.length_append, length_markBlock, NarrowDNF.read,
        List.length_map, Finset.length_toList] at hh
      have := hne.card_pos
      omega
    | @cons r' v' code' j T y hfirst' hsub' hne' hfull' tail' =>
      have hnon' : F.read j T y ≠ [] := by
        have hp := hne'.card_pos
        intro hz
        simpa [NarrowDNF.read, hp.ne'] using congrArg List.length hz
      have hji : j = i := NarrowDNF.first_unique
        (hv ▸ first_on_encoded hfirst' hsub' hfull' tail')
        (first_on_encoded hfirst hsub hfull tail)
      subst j
      have hc' := congrArg readBlock hc
      simp only [readBlock_markBlock hnon, readBlock_markBlock hnon'] at hc'
      obtain ⟨hT, hbits⟩ := read_eq
        (fun _ h => (Finset.mem_inter.mp (hsub' h)).1)
        (fun _ h => (Finset.mem_inter.mp (hsub h)).1) hc'
      subst T
      have htail := congrArg skipBlock hc
      simp only [skipBlock_markBlock hnon, skipBlock_markBlock hnon'] at htail
      have hvalues : v' = v := by
        funext j
        by_cases hj : j ∈ Q
        · have hr' := tail'.extends j (y j) (by simp [PartialCube.fill, hj])
          have hr := tail.extends j (x j) (by simp [PartialCube.fill, hj])
          rw [hr', hr, hbits j hj]
        · simpa [PartialCube.fill, hj] using congrFun hv j
      have heq := ih tail' hvalues htail
      funext j
      by_cases hj : j ∈ Q
      · exact ((blank_iff _ _).mp ((Finset.mem_inter.mp (hsub' hj)).2)).trans
          (((blank_iff _ _).mp ((Finset.mem_inter.mp (hsub hj)).2)).symm)
      · simpa [PartialCube.fill, hj] using congrFun heq j

private def TraceBad {n w : ℕ} (F : NarrowDNF n w) (t : ℕ) (r : PartialCube n) : Prop :=
  ∃ v code, RestrictionTrace F r v code ∧ code.length = t

private def HasCertificate {n : ℕ} (w : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Prop :=
  ∃ Q : Finset (Fin n), Q.card ≤ w ∧ ∀ y, (∀ i ∈ Q, y i = x i) → f y = f x

private lemma no_trace_certifies {n w : ℕ} (F : NarrowDNF n w)
    (f : (Fin n → Bool) → Bool) (hF : ∀ x, f x = true ↔ F.accepts x) :
    ∀ t : ℕ, 0 < t → ∀ r, ¬ TraceBad F t r → ∀ x,
      HasCertificate (t - 1) (f ∘ r.complete) x := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht r hbad x
    by_cases hcomp : ∃ i, F.compatible r i
    · obtain ⟨i, hfirst⟩ := F.exists_first r hcomp
      let S := F.free r i
      by_cases hS : S.Nonempty
      · have hsmall : S.card < t := by
          by_contra! hge
          obtain ⟨Q, hQ, hcard⟩ := Finset.exists_subset_card_eq hge
          have hQpos : Q.Nonempty := Finset.card_pos.mp (hcard ▸ ht)
          apply hbad
          refine ⟨_, _, .cons hfirst hQ hQpos (fun h => (h rfl).elim)
            (.nil (r.fill Q x)), ?_⟩
          simp [length_markBlock, NarrowDNF.read, hcard]
        have hrest : ¬ TraceBad F (t - S.card) (r.fill S x) := by
          rintro ⟨v, code, htr, hlen⟩
          apply hbad
          refine ⟨_, _, .cons hfirst (by intro j hj; exact hj) hS (fun _ => rfl) htr, ?_⟩
          simp [length_markBlock, NarrowDNF.read, hlen]
          omega
        obtain ⟨Q, hQ, hcert⟩ :=
          ih (t - S.card) (by have := hS.card_pos; omega) (by omega) _ hrest x
        refine ⟨S ∪ Q, ?_, ?_⟩
        · have := Finset.card_union_le S Q
          omega
        · intro y hy
          have mix (z : Fin n → Bool) (hz : ∀ j ∈ S, z j = x j) :
              r.complete z = (r.fill S x).complete z := by
            funext j
            by_cases hj : j ∈ S
            · have hblank := (blank_iff r j).mp ((Finset.mem_inter.mp hj).2)
              simp [PartialCube.complete, PartialCube.fill, hj, hblank, hz j hj]
            · simp [PartialCube.complete, PartialCube.fill, hj]
          change f (r.complete y) = f (r.complete x)
          rw [mix x (fun _ _ => rfl), mix y (fun j hj => hy j (Finset.mem_union_left _ hj))]
          exact hcert y (fun j hj => hy j (Finset.mem_union_right _ hj))
      · have hall (y : Fin n → Bool) : f (r.complete y) = true := by
          apply (hF _).mpr
          refine ⟨i, fun j hj => ?_⟩
          have hb : r j ≠ none := fun hn =>
            hS ⟨j, Finset.mem_inter.mpr ⟨hj, (blank_iff r j).mpr hn⟩⟩
          simp [PartialCube.complete, (hfirst.1 j hj).resolve_left hb]
        exact ⟨∅, by simp, fun y _ => (hall y).trans (hall x).symm⟩
    · have hall (y : Fin n → Bool) : f (r.complete y) = false := by
        rw [← Bool.not_eq_true, hF]
        rintro ⟨i, h⟩
        apply hcomp
        refine ⟨i, fun j hj => ?_⟩
        cases hr : r j with
        | none => exact Or.inl rfl
        | some b =>
          have hb : b = F.value i j := by simpa [PartialCube.complete, hr] using h j hj
          exact Or.inr (congrArg some hb)
      exact ⟨∅, by simp, fun y _ => (hall y).trans (hall x).symm⟩

private noncomputable def bitMass (p : ℝ) (b : Option Bool) : ℝ :=
  if b = none then p else (1 - p) / 2

private noncomputable def restrictionMass {n : ℕ} (p : ℝ) (r : PartialCube n) : ℝ :=
  ∏ i, bitMass p (r i)

private lemma restrictionMass_nonneg {n : ℕ} {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (r : PartialCube n) : 0 ≤ restrictionMass p r := by
  apply Finset.prod_nonneg
  intro j _
  cases r j with
  | none => exact h₀
  | some b => exact div_nonneg (sub_nonneg.mpr h₁) (by norm_num)

private lemma sum_bitMass (p : ℝ) : ∑ b, bitMass p b = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [bitMass]

private lemma sum_restrictionMass (n : ℕ) (p : ℝ) :
    ∑ r : PartialCube n, restrictionMass p r = 1 := by
  unfold restrictionMass
  rw [← Fintype.prod_sum]
  simp only [sum_bitMass, Finset.prod_const_one]

private lemma mass_fill {n : ℕ} (p : ℝ) (r : PartialCube n) (Q : Finset (Fin n))
    (x : Fin n → Bool) :
    restrictionMass p (r.fill Q x) =
      (∏ j ∈ Finset.univ \ Q, bitMass p (r j)) * ((1 - p) / 2) ^ Q.card := by
  unfold restrictionMass
  rw [← Finset.prod_sdiff (Finset.subset_univ Q)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [PartialCube.fill, (Finset.mem_sdiff.mp hj).2]
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro j hj
    simp [PartialCube.fill, hj, bitMass]

private lemma mass_blank_fill {n : ℕ} {p : ℝ} (hp : p < 1) {r : PartialCube n}
    {Q : Finset (Fin n)} (hQ : Q ⊆ r.blank) (x : Fin n → Bool) :
    restrictionMass p r = (p / ((1 - p) / 2)) ^ Q.card * restrictionMass p (r.fill Q x) := by
  have h₀ : (∏ j ∈ Q, bitMass p (r j)) = p ^ Q.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by simp [bitMass, (blank_iff _ _).mp (hQ hj)]
  have hne : (1 - p) / 2 ≠ 0 := by linarith
  rw [mass_fill, div_pow]
  conv_lhs => unfold restrictionMass; rw [← Finset.prod_sdiff (Finset.subset_univ Q), h₀]
  field_simp

private lemma RestrictionTrace.mass {n w : ℕ} {F : NarrowDNF n w} {r v : PartialCube n}
    {code} (h : RestrictionTrace F r v code) {p : ℝ} (hp : p < 1) :
    restrictionMass p r = (p / ((1 - p) / 2)) ^ code.length * restrictionMass p v := by
  induction h with
  | nil => simp
  | @cons r v code i Q x hfirst hsub hne hfull tail ih =>
    have hblank : Q ⊆ r.blank := fun _ h => (Finset.mem_inter.mp (hsub h)).2
    have hfix : v.fill Q x = v := by
      funext j
      by_cases hj : j ∈ Q
      · simpa [PartialCube.fill, hj] using (tail.extends j (x j) (by
          simp [PartialCube.fill, hj])).symm
      · simp [PartialCube.fill, hj]
    have hv : restrictionMass p v = restrictionMass p (v.fill Q (F.value i)) := by
      conv_lhs => rw [← hfix]
      rw [mass_fill, mass_fill]
    rw [mass_blank_fill hp hblank x, ih, hv, List.length_append, length_markBlock,
      NarrowDNF.read, List.length_map, Finset.length_toList, pow_add, mul_assoc]

open scoped Classical in
private lemma trace_bad_mass {n w : ℕ} (F : NarrowDNF n w) (t : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑ r with TraceBad F t r, restrictionMass p r) ≤
      (4 * w * (p / ((1 - p) / 2))) ^ t := by
  classical
  let B := Finset.univ.filter (TraceBad F t)
  have hex (r : B) : ∃ v code, RestrictionTrace F r.val v code ∧ code.length = t :=
    (Finset.mem_filter.mp r.property).2
  choose v code hv hc using hex
  let tag (r : B) (j : Fin t) : (Fin w × Bool) × Bool :=
    (code r).get (j.cast (hc r).symm)
  have tagList (r : B) : List.ofFn (tag r) = code r := by
    apply List.ext_getElem (by simp [hc r])
    intro i hi _
    simp [tag]
  let encode (r : B) := (v r, tag r)
  have hinj : Function.Injective encode := by
    intro r s h
    have hcodes : code s = code r := by
      have he : tag s = tag r := (congrArg Prod.snd h).symm
      rw [← tagList s, ← tagList r, he]
    exact Subtype.ext (trace_decode (hv r) (hv s) (congrArg Prod.fst h).symm hcodes).symm
  let W (z : PartialCube n × (Fin t → ((Fin w × Bool) × Bool))) := restrictionMass p z.1
  have H : (∑ r : B, W (encode r)) ≤ (4 * (w : ℝ)) ^ t := by
    have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image encode)
      (fun z => restrictionMass_nonneg hp₀ hp₁.le z.1)
    change (∑ z ∈ Finset.univ.image encode, W z) ≤ ∑ z, W z at h
    rw [Finset.sum_image (fun _ _ _ _ heq => hinj heq), Fintype.sum_prod_type] at h
    simpa [W, ← Finset.mul_sum, Fintype.card_pi_const, sum_restrictionMass, mul_comm, mul_left_comm]
      using h
  change (∑ r ∈ B, restrictionMass p r) ≤ _
  rw [← Finset.sum_coe_sort, mul_pow]
  simp_rw [fun r : B => (hv r).mass hp₁, hc, ← Finset.mul_sum]
  rw [mul_comm ((4 * (w : ℝ)) ^ t)]
  exact mul_le_mul_of_nonneg_left H (by positivity)

private lemma sum_mass_with_free {n : ℕ} (p : ℝ) (j : Fin n) :
    (∑ r : PartialCube n, restrictionMass p r * (if r j = none then (1 : ℝ) else 0)) = p := by
  have hr (r : PartialCube n) : restrictionMass p r * (if r j = none then (1 : ℝ) else 0) =
      ∏ i, (if i = j then if r i = none then p else 0 else bitMass p (r i)) := by
    unfold restrictionMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [ite_true]
    have heq : (∏ i ∈ Finset.univ.erase j, (if i = j then
        (if r i = none then p else 0) else bitMass p (r i))) =
        ∏ i ∈ Finset.univ.erase j, bitMass p (r i) := by
      exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [heq]
    by_cases h : r j = none <;> simp [h, bitMass]
  let weight (i : Fin n) (b : Option Bool) := if i = j then if b = none then p else 0
    else bitMass p b
  simp_rw [hr]
  change (∑ r : PartialCube n, ∏ i, weight i (r i)) = p
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have heq : (∏ i ∈ Finset.univ.erase j, ∑ b : Option Bool,
      (if i = j then (if b = none then p else 0) else bitMass p b)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, sum_bitMass]
  dsimp only [weight]
  rw [heq, mul_one]
  simp

private lemma expected_card_free {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    (∑ r : PartialCube n, restrictionMass p r * ((S ∩ r.blank).card : ℝ)) = p * S.card := by
  classical
  have hcard (r : PartialCube n) : ((S ∩ r.blank).card : ℝ) =
      ∑ i ∈ S, if r i = none then (1 : ℝ) else 0 := by
    have he : S ∩ r.blank = S.filter fun i => r i = none := by
      ext i
      simp [blank_iff]
    rw [he, ← Finset.sum_filter]
    simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ S, p := Finset.sum_congr rfl fun i _ => sum_mass_with_free p i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma exists_good_restriction {n w s t : ℕ} (F : Fin s → NarrowDNF n w)
    (S : Finset (Fin n)) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hsize : s * (4 * w * (p / ((1 - p) / 2))) ^ t < p / 2) :
    ∃ r : PartialCube n, p * (S.card : ℝ) / 2 ≤ ((S ∩ r.blank).card : ℝ) ∧
      ∀ i, ¬ TraceBad (F i) t r := by
  classical
  let B := Finset.univ.filter (fun r => ∃ i, TraceBad (F i) t r)
  have hB : ∑ r ∈ B, restrictionMass p r ≤ s * (4 * w * (p / ((1 - p) / 2))) ^ t := by
    calc
      _ ≤ ∑ r : PartialCube n, ∑ i : Fin s,
          if TraceBad (F i) t r then restrictionMass p r else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro r _
        let contribution (j : Fin s) : ℝ := if TraceBad (F j) t r then restrictionMass p r else 0
        have hnonneg (j : Fin s) : 0 ≤ contribution j := by
          dsimp only [contribution]
          split <;> first | exact restrictionMass_nonneg hp₀.le hp₁.le _ | exact le_rfl
        by_cases h : ∃ i, TraceBad (F i) t r
        · rw [ite_eq_left h]
          obtain ⟨i, hi⟩ := h
          have hsingle := Finset.single_le_sum (f := contribution)
            (fun j _ => hnonneg j) (Finset.mem_univ i)
          calc
            restrictionMass p r = contribution i := (ite_eq_left hi).symm
            _ ≤ _ := hsingle
        · rw [ite_eq_right h]
          exact Finset.sum_nonneg fun j _ => hnonneg j
      _ = ∑ i : Fin s, ∑ r with TraceBad (F i) t r, restrictionMass p r := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ _ := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
          (fun i _ => trace_bad_mass (F i) t hp₀.le hp₁)
  by_contra! hnone
  have hgood (r : PartialCube n) (hr : r ∉ B) :
        ((S ∩ r.blank).card : ℝ) < p * S.card / 2 :=
    lt_of_not_ge fun h => hr (by simpa [B] using hnone r h)
  by_cases hS : S.card = 0
  · have hr (r : PartialCube n) : r ∈ B := by
      by_contra h
      have := hgood r h
      simp only [hS, Nat.cast_zero, mul_zero, zero_div] at this
      exact (not_lt_of_ge (Nat.cast_nonneg _)) this
    have hb : B = Finset.univ := Finset.eq_univ_of_forall hr
    rw [hb, sum_restrictionMass] at hB
    linarith
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
  have H : (∑ r : PartialCube n, restrictionMass p r * ((S ∩ r.blank).card : ℝ)) ≤
      (∑ r ∈ B, restrictionMass p r) * S.card + p * S.card / 2 := by
    have hpt (r : PartialCube n) : ((S ∩ r.blank).card : ℝ) ≤
        (if r ∈ B then (S.card : ℝ) else 0) + p * S.card / 2 := by
      by_cases hr : r ∈ B
      · have hle : (S ∩ r.blank).card ≤ S.card :=
          Finset.card_le_card Finset.inter_subset_left
        simpa [hr] using (le_add_of_le_of_nonneg (by exact_mod_cast hle)
          (by positivity : 0 ≤ p * (S.card : ℝ) / 2))
      · simpa [hr] using (hgood r hr).le
    calc
      _ ≤ ∑ r : PartialCube n, restrictionMass p r *
          ((if r ∈ B then (S.card : ℝ) else 0) + p * S.card / 2) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hpt r) (restrictionMass_nonneg hp₀.le hp₁.le _)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_restrictionMass, one_mul]
        congr 1
        rw [Finset.sum_mul]
        simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
  rw [expected_card_free] at H
  have hf := mul_lt_mul_of_pos_right (hB.trans_lt hsize) hSc
  nlinarith

private lemma dnf_of_certificates {n w : ℕ} (hw : 0 < w) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, f x = true → HasCertificate w f x) :
    ∃ F : NarrowDNF n w, ∀ x, f x = true ↔ F.accepts x := by
  classical
  let A := Finset.univ.filter fun x => f x = true
  let e := A.equivFin.symm
  have he (j : Fin A.card) : f (e j).val = true := (Finset.mem_filter.mp (e j).property).2
  choose S hS hcert using fun j => hf (e j).val (he j)
  refine ⟨⟨A.card, S, fun j => (e j).val, hS, hw⟩, fun x => ?_⟩
  constructor
  · intro h
    let z : A := ⟨x, by simp [A, h]⟩
    refine ⟨e.symm z, ?_⟩
    simp [z]
  · rintro ⟨j, hj⟩
    exact (hcert j x hj).trans (he j)

private lemma certificate_mono {n w k : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (h : HasCertificate w f x) (hw : w ≤ k) : HasCertificate k f x := by
  obtain ⟨S, hS, hcert⟩ := h
  exact ⟨S, hS.trans hw, hcert⟩

private lemma certificate_compare {n w : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {b : Bool} (h : HasCertificate w f x) : HasCertificate w (fun y => decide (f y = b)) x := by
  obtain ⟨S, hS, hcert⟩ := h
  exact ⟨S, hS, fun y hy => congrArg (fun a => decide (a = b)) (hcert y hy)⟩

private lemma certificate_of_compare {n w : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {b : Bool} (h : HasCertificate w (fun y => decide (f y = b)) x) : HasCertificate w f x := by
  obtain ⟨S, hS, hcert⟩ := h
  refine ⟨S, hS, fun y hy => ?_⟩
  have inj (a c b : Bool) : decide (a = b) = decide (c = b) → a = c := by
    cases a <;> cases c <;> cases b <;> decide
  exact inj _ _ b (hcert y hy)

private def PartialCube.merge {n : ℕ} (r s : PartialCube n) : PartialCube n :=
  fun i => (r i).orElse (fun _ => s i)

private lemma complete_merge {n : ℕ} (r s : PartialCube n) (x : Fin n → Bool) :
    r.complete (s.complete x) = (r.merge s).complete x := by
  funext i
  cases h : r i <;> simp [PartialCube.merge, PartialCube.complete, h]

private lemma blank_merge {n : ℕ} (r s : PartialCube n) :
    (r.merge s).blank = r.blank ∩ s.blank := by
  ext i
  simp only [Finset.mem_inter, blank_iff, PartialCube.merge]
  cases r i <;> simp

private lemma lines_depth {n g : ℕ} (p : Program acSignature n g) (i : Fin g) :
    (p.lines i).depth p.wireDepths = p.depths i := by
  induction p with
  | empty => exact i.elim0
  | gate p line ih =>
    have widen (l : Line acSignature n _) :
        (l.mapWires Wire.Renaming.castSucc).depth (p.gate line).wireDepths =
          l.depth p.wireDepths := by
      simp only [Line.depth, Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Program.lines_gate_last, Program.depths_gate_last]
      exact widen _
    · rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc, widen]
      exact ih i

private def RestrictedWire {n g : ℕ} (p : Program acSignature (n + n) g)
    (r : PartialCube n) (u : Wire (n + n) g) : (Fin n → Bool) → Bool :=
  fun x => p.trace acInterpretation (withNegations (r.complete x)) u

private def WireCertificates {n g : ℕ} (p : Program acSignature (n + n) g)
    (r : PartialCube n) (d w : ℕ) : Prop :=
  ∀ u, p.wireDepths u ≤ d → ∀ x, HasCertificate w (RestrictedWire p r u) x

private lemma input_certificate {n g w : ℕ} (hw : 0 < w)
    (p : Program acSignature (n + n) g) (r : PartialCube n) (i : Fin (n + n)) (x : Fin n → Bool) :
    HasCertificate w (RestrictedWire p r (.input i)) x := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine ⟨{j}, by rw [Finset.card_singleton]; omega, fun y he => ?_⟩
    have h := he j (Finset.mem_singleton_self _)
    simp [RestrictedWire, withNegations, PartialCube.complete, h]
  · intro j
    refine ⟨{j}, by rw [Finset.card_singleton]; omega, fun y he => ?_⟩
    have h := he j (Finset.mem_singleton_self _)
    change withNegations (r.complete y) (Fin.natAdd n j) =
      withNegations (r.complete x) (Fin.natAdd n j)
    simp only [withNegations, Fin.addCases_right, PartialCube.complete, h]

private lemma wire_certificates_of_gates {n k d w : ℕ} {C : Circuit acSignature (n + n) k}
    (hw : 0 < w) (r : PartialCube n)
    (h : ∀ j, C.program.depths j ≤ d →
      ∀ x, HasCertificate w (RestrictedWire C.program r (.gate j)) x) :
    WireCertificates C.program r d w := by
  intro u
  cases u with
  | input i => exact fun _ => input_certificate hw _ _ i
  | gate i => exact h i

private def gateMode : ACOp → Bool
  | .and _ => true
  | _ => false

private lemma line_combine {n g : ℕ} (l : Line acSignature n g)
    (h : match l.op with | .and k | .or k => 0 < k | _ => False)
    (x : Fin n → Bool) (z : Fin g → Bool) :
    l.eval acInterpretation x z =
      combine (gateMode l.op) (fun i => Wire.elim x z (l.wires i)) := by
  cases l with
  | mk op wires =>
    cases op <;> try exact h.elim
    · exact andOrLine_eval true wires x z
    · exact andOrLine_eval false wires x z

private lemma gate_one_certificate {n k d w : ℕ} {C : Circuit acSignature (n + n) k}
    (hC : IsAndOr C) {r : PartialCube n} (hr : WireCertificates C.program r d w)
    (j : Fin C.size) (hj : C.program.depths j ≤ d + 1) (x : Fin n → Bool)
    (hx : RestrictedWire C.program r (.gate j) x = !gateMode (C.program.lines j).op) :
    HasCertificate w (RestrictedWire C.program r (.gate j)) x := by
  let l := C.program.lines j
  let f (i : Fin (acSignature.Arity l.op)) := RestrictedWire C.program r (l.wires i)
  have hcombine (x : Fin n → Bool) :
      RestrictedWire C.program r (.gate j) x = combine (gateMode l.op) (fun i => f i x) := by
    unfold RestrictedWire
    rw [Program.trace_gateWire]
    change C.program.eval acInterpretation _ j = _
    rw [← C.program.lines_eval acInterpretation _ j]
    exact line_combine l (hC j) _ _
  rw [hcombine] at hx
  obtain ⟨i, hi⟩ := (combine_eq_flip _ _).mp hx
  have hdepth : C.program.wireDepths (l.wires i) ≤ d := by
    apply (Line.depth_le_add_one_iff l C.program.wireDepths).mp _ i
    rwa [show l.depth C.program.wireDepths = C.program.depths j from lines_depth _ _]
  obtain ⟨S, hS, hs⟩ := hr (l.wires i) hdepth x
  refine ⟨S, hS, fun y hy => ?_⟩
  rw [hcombine x, hcombine y, hx]
  exact (combine_eq_flip _ _).mpr ⟨i, (hs y hy).trans hi⟩

private lemma exists_switch_layer {n k d w t : ℕ} {C : Circuit acSignature (n + n) k}
    (hC : IsAndOr C) (hw : 0 < w) (ht : 0 < t) {r : PartialCube n}
    (hr : WireCertificates C.program r d w)
    (hsize : C.size * (1 / 4 : ℝ) ^ t < 1 / (128 * w)) :
    ∃ s : PartialCube n, (r.blank.card : ℝ) / (128 * w) ≤ s.blank.card ∧
      WireCertificates C.program s (d + 1) t := by
  classical
  let p : ℝ := 1 / (64 * (w : ℝ))
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hp₀ : 0 < p := by positivity
  have hp₂ : p ≤ 1 / 2 := by
    dsimp [p]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * w)).mpr
    linarith
  have hp₁ : p < 1 := by linarith
  have hbase : 4 * w * (p / ((1 - p) / 2)) ≤ (1 / 4 : ℝ) := by
    have hq : (1 / 4 : ℝ) ≤ (1 - p) / 2 := by linarith
    have hz : (4 * (w : ℝ)) * p = 1 / 16 := by
      dsimp [p]
      field_simp
      ring
    rw [← mul_div_assoc, hz, div_le_iff₀ (by linarith)]
    linarith
  have hm : C.size * (4 * w * (p / ((1 - p) / 2))) ^ t < p / 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _)
      (by positivity)).trans_lt ?_
    convert hsize using 1
    dsimp [p]
    ring
  let f (j : Fin C.size) (x : Fin n → Bool) : Bool :=
    if C.program.depths j ≤ d + 1 then
      decide (RestrictedWire C.program r (.gate j) x = !gateMode (C.program.lines j).op)
    else false
  have he (j : Fin C.size) : ∃ F : NarrowDNF n w, ∀ x, f j x = true ↔ F.accepts x := by
    apply dnf_of_certificates hw
    intro x hx
    by_cases h : C.program.depths j ≤ d + 1
    · have hval : RestrictedWire C.program r (.gate j) x = !gateMode (C.program.lines j).op := by
        simpa [f, h] using hx
      simpa [f, h] using certificate_compare (b := !gateMode (C.program.lines j).op)
        (gate_one_certificate hC hr j h x hval)
    · simp [f, h] at hx
  choose F hF using he
  obtain ⟨s, hs, hgood⟩ := exists_good_restriction F r.blank hp₀ hp₁ hm
  refine ⟨r.merge s, ?_, wire_certificates_of_gates ht _ ?_⟩
  · rw [blank_merge]
    convert hs using 1
    dsimp [p]
    ring
  · intro j hj x
    have hc := no_trace_certifies (F j) (f j) (hF j) t ht s (hgood j) x
    apply certificate_mono _ (Nat.sub_le t 1)
    apply certificate_of_compare (b := !gateMode (C.program.lines j).op)
    have heq : f j ∘ s.complete =
        fun y => decide (RestrictedWire C.program (r.merge s) (.gate j) y =
          !gateMode (C.program.lines j).op) := by
      funext y
      let test (z : Fin n → Bool) := decide
        (C.program.trace acInterpretation (withNegations z) (.gate j) =
          !gateMode (C.program.lines j).op)
      calc
        f j (s.complete y) = test (r.complete (s.complete y)) := ite_eq_left hj
        _ = test ((r.merge s).complete y) := congrArg test (complete_merge r s y)
    rwa [heq] at hc

private lemma parity_complete_flip {n : ℕ} (r : PartialCube n) {i : Fin n}
    (hi : i ∈ r.blank) (x : Fin n → Bool) :
    signedParity false (r.complete (Function.update x i (!x i))) =
      !signedParity false (r.complete x) := by
  have he : r.complete (Function.update x i (!x i)) =
      Function.update (r.complete x) i (!(r.complete x i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [PartialCube.complete, (blank_iff _ _).mp hi]
    · simp [PartialCube.complete, Function.update_of_ne h]
  rw [he, signedParity_flip]

private lemma parity_certificate_bound {n w : ℕ} {r : PartialCube n} {x : Fin n → Bool}
    (h : HasCertificate w (fun y => signedParity false (r.complete y)) x) :
    r.blank.card ≤ w := by
  obtain ⟨S, hS, hcert⟩ := h
  refine (Finset.card_le_card ?_).trans hS
  intro i hi
  by_contra hn
  have he := hcert (Function.update x i (!x i))
    (fun j hj => Function.update_of_ne (show j ≠ i from fun h => hn (h ▸ hj)) _ _)
  dsimp only at he
  rw [parity_complete_flip r hi x] at he
  exact (by decide : ∀ b : Bool, (!b) ≠ b) _ he

private lemma iterate_switch {n k t : ℕ} {C : Circuit acSignature (n + n) k}
    (hC : IsAndOr C) (ht : 0 < t) (hs : C.size * (1 / 4 : ℝ) ^ t < 1 / (128 * t)) :
    ∀ (i d : ℕ) (r : PartialCube n), WireCertificates C.program r d t →
      ∃ s : PartialCube n, (r.blank.card : ℝ) / (128 * t) ^ i ≤ s.blank.card ∧
        WireCertificates C.program s (d + i) t := by
  intro i
  induction i with
  | zero => intro d r hr; exact ⟨r, by simp, hr⟩
  | succ i ih =>
    intro d r hr
    obtain ⟨s, hcount, hcert⟩ := ih d r hr
    obtain ⟨s', hcount', hcert'⟩ := exists_switch_layer hC ht ht hcert hs
    refine ⟨s', ?_, hcert'⟩
    rw [pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right hcount (by positivity)).trans hcount'

private lemma depth_parity_discrete_lower {n d t : ℕ} (hd : 2 ≤ d) (ht : 0 < t)
    (C : Circuit acSignature (n + n) 1) (hdepth : C.depth ≤ d) (hC : IsAndOr C)
    (hcompute : ∀ x, C.eval acInterpretation (withNegations x) 0 = signedParity false x)
    (hs : C.size * (1 / 4 : ℝ) ^ t < 1 / (128 * t)) :
    (n : ℝ) ≤ (128 * t) ^ (d - 1) := by
  classical
  let u := C.outputs 0
  let r : PartialCube n := fun _ => none
  have hr : WireCertificates C.program r 0 1 := by
    apply wire_certificates_of_gates (by decide)
    intro j hj
    have hpos := (C.program.lines j).depth_pos C.program.wireDepths
    rw [lines_depth] at hpos
    omega
  have hs₁ : C.size * (1 / 4 : ℝ) ^ t < 1 / (128 * (1 : ℕ)) := by
    refine hs.trans_le ?_
    have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  obtain ⟨r₁, hr₁, hc₁⟩ := exists_switch_layer hC (by decide) ht hr hs₁
  obtain ⟨s, hcount, hc⟩ := iterate_switch hC ht hs (d - 2) (0 + 1) r₁ hc₁
  have hv : C.program.wireDepths u ≤ d := (C.outputDepths_le_depth 0).trans hdepth
  have he : RestrictedWire C.program s u = fun x => signedParity false (s.complete x) :=
    funext fun x => hcompute _
  have hcard : s.blank.card ≤ t := by
    by_contra! hlarge
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.blank.card)
    cases hu : u with
    | input j =>
      have hc := input_certificate ht C.program s j (fun _ => false)
      rw [← hu, he] at hc
      exact (not_le_of_gt hlarge) (parity_certificate_bound hc)
    | gate j =>
      have hdep : C.program.depths j ≤ (0 + 1 + (d - 2)) + 1 := by
        rw [hu] at hv
        have : d = (0 + 1 + (d - 2)) + 1 := by omega
        exact this ▸ hv
      have htarget : ∃ x, RestrictedWire C.program s (.gate j) x =
          !gateMode (C.program.lines j).op := by
        let x₀ : Fin n → Bool := fun _ => false
        let x₁ := Function.update x₀ i (!x₀ i)
        have hh : RestrictedWire C.program s (.gate j) x₁ =
            !RestrictedWire C.program s (.gate j) x₀ := by
          rw [← hu, he]
          exact parity_complete_flip s hi x₀
        by_cases h : RestrictedWire C.program s (.gate j) x₀ = !gateMode (C.program.lines j).op
        · exact ⟨x₀, h⟩
        · refine ⟨x₁, ?_⟩
          rw [hh]
          have flip (a b : Bool) : a ≠ !b → (!a) = !b := by
            cases a <;> cases b <;> decide
          exact flip _ _ h
      obtain ⟨x, hx⟩ := htarget
      have hw := gate_one_certificate hC hc j hdep x hx
      rw [← hu, he] at hw
      exact (not_le_of_gt hlarge) (parity_certificate_bound hw)
  have hrNormalized : (n : ℝ) / 128 ≤ (r₁.blank.card : ℝ) := by
    simpa [r, PartialCube.blank] using hr₁
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hdiv : (n : ℝ) / 128 / (128 * t) ^ (d - 2) ≤ t :=
    ((div_le_div_of_nonneg_right hrNormalized (by positivity)).trans hcount).trans
      (by exact_mod_cast hcard)
  have hmult := (div_le_iff₀ (by positivity : (0 : ℝ) < (128 * t) ^ (d - 2))).mp hdiv
  have H := (div_le_iff₀ (by norm_num : (0 : ℝ) < 128)).mp hmult
  convert H using 1
  rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
  ring

private lemma two_pow_gt_linear {t : ℕ} (ht : 16 ≤ t) : 128 * t < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

private lemma parity_circuit_lower :
    ∀ d : ℕ, 2 ≤ d → ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ ∀ n ≥ N,
      ∀ C : Circuit acSignature (n + n) 1, C.depth ≤ d → IsAndOr C →
        (∀ x, C.eval acInterpretation (withNegations x) 0 = signedParity false x) →
        (2 : ℝ) ^ (ε * (n : ℝ) ^ (1 / ((d : ℝ) - 1))) < C.size := by
  intro d hd
  refine ⟨1 / 512, 8192 ^ (d - 1), by norm_num, ?_⟩
  intro n hn C hdepth hC hcompute
  let x := (n : ℝ) ^ (1 / ((d : ℝ) - 1))
  have hxpow : x ^ (d - 1) = n := real_root_pow hd
  have hx : (8192 : ℝ) ≤ x := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity : 0 ≤ x) (by omega : d - 1 ≠ 0)
    rw [hxpow] at hh
    exact (not_lt_of_ge (by exact_mod_cast hn)) hh
  let t := ⌈x / 512⌉₊
  have h₀ : x / 512 ≤ (t : ℝ) := Nat.le_ceil _
  have h₁ : (t : ℝ) < x / 512 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 16 ≤ t := by
    have : (16 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  by_contra! hsize
  have hst : (C.size : ℝ) ≤ 2 ^ t := by
    refine hsize.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change (1 / 512 : ℝ) * x ≤ t; linarith)
  have hgt : (128 * (t : ℝ)) < 2 ^ t := by exact_mod_cast two_pow_gt_linear ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs : (C.size : ℝ) * (1 / 4 : ℝ) ^ t < 1 / (128 * t) := by
    calc
      _ ≤ (2 : ℝ) ^ t * (1 / 4 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right hst (by positivity)
      _ = 1 / ((2 : ℝ) ^ t) := by rw [← mul_pow, ← one_div_pow]; norm_num
      _ < _ := one_div_lt_one_div_of_lt (by positivity) hgt
  have hf := depth_parity_discrete_lower hd (by omega : 0 < t) C hdepth hC hcompute hs
  have htx : (128 : ℝ) * t < x := by linarith
  have hh : (0 : ℝ) ≤ 128 * t := by positivity
  have H := pow_lt_pow_left₀ htx hh (by omega : d - 1 ≠ 0)
  rw [hxpow] at H
  exact (not_lt_of_ge hf) H

/-- **Depth–size tradeoff for parity.** On $n\ge1$ bits, both odd and even parity require
exactly $2^{n-1}$ terms in a smallest DNF and exactly $2^{n-1}$ clauses in a smallest CNF.
These depth-two sizes count terms or clauses, not the output connective or input literals.

At each fixed depth $d\ge2$, both functions have unbounded fan-in AND/OR circuits of depth
at most $d$ and size $2^{O(n^{1/(d-1)})}$. Conversely, for some $\varepsilon_d>0$ and all
sufficiently large $n$, no such circuit of size at most $2^{\varepsilon_d n^{1/(d-1)}}$
computes odd parity. Here variables and their negations are available as inputs for free;
size counts operation gates. In particular, parity does not belong to $\mathsf{AC}^0$.

Source: R. Williams, *CS294-152: Lower Bounds*, MIT (2018), lecture notes on restricted circuit
lower bounds, <https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.txt>: the
depth-two theorem, the all-depth upper bound and Håstad's lower bound. -/
public theorem parity_depth_size_tradeoff :
    let parity (n : ℕ) (neg : Bool) (x : Fin n → Bool) : Bool := xor neg (parityDec (List.ofFn x))
    let dnfFor (n : ℕ) (neg : Bool) (F : DNF) : Prop :=
      (∀ term ∈ F, ∀ l ∈ term, l.1 < n) ∧ ∀ a : ℕ → Bool,
        F.Satisfies a ↔ parity n neg (fun i => a i) = true
    let cnfFor (n : ℕ) (neg : Bool) (φ : CNF) : Prop :=
      (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < n) ∧ ∀ a : ℕ → Bool,
        CNF.Satisfies a φ ↔ parity n neg (fun i => a i) = true
    let computesAtDepth (n d : ℕ) (neg : Bool) (C : Circuit acSignature (n + n) 1) : Prop :=
      C.depth ≤ d ∧ (∀ j : Fin C.size, match (C.program.lines j).op with
        | .and k | .or k => 0 < k
        | _ => False) ∧ ∀ x : Fin n → Bool,
          C.eval acInterpretation (Fin.addCases x (fun i => !x i)) 0 = parity n neg x
    (∀ n : ℕ, 1 ≤ n → ∀ neg : Bool,
      (∃ F : DNF, dnfFor n neg F ∧ F.card = 2 ^ (n - 1)) ∧
      (∀ F : DNF, dnfFor n neg F → 2 ^ (n - 1) ≤ F.card) ∧
      (∃ φ : CNF, cnfFor n neg φ ∧ φ.length = 2 ^ (n - 1)) ∧
      (∀ φ : CNF, cnfFor n neg φ → 2 ^ (n - 1) ≤ φ.length)) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ neg : Bool,
      ∃ C, computesAtDepth n d neg C ∧
        (C.size : ℝ) ≤ (2 : ℝ) ^ (K * (n : ℝ) ^ (1 / ((d : ℝ) - 1)))) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ ∀ n ≥ N, ∀ C,
      computesAtDepth n d false C → (2 : ℝ) ^ (ε * (n : ℝ) ^ (1 / ((d : ℝ) - 1))) < C.size) ∧
    parityDec ∉ AC0
    := by
  refine ⟨depthTwoSize, ?_, ?_,
    MetaMathlibExt.Complexity.KeyTheorems.ParityNotInAC0.parity_not_in_ac0⟩
  · intro d hd
    obtain ⟨K, hK, h⟩ := parity_circuit_upper d hd
    refine ⟨K, hK, fun n hn neg => ?_⟩
    obtain ⟨C, hdepth, hC, hcompute, hsize⟩ := h n hn neg
    exact ⟨C, ⟨hdepth, hC, hcompute⟩, hsize⟩
  · intro d hd
    obtain ⟨ε, N, hε, h⟩ := parity_circuit_lower d hd
    refine ⟨ε, N, hε, fun n hn C hC => ?_⟩
    exact h n hn C hC.1 hC.2.1 hC.2.2

end Cslib.Complexity.Classes
