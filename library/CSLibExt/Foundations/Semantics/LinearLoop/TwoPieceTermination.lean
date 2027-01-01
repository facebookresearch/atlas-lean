/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Foundations.Semantics.LinearLoop.IntegerHullBitSize
public import CSLibExt.Foundations.Semantics.LinearLoop.TwoPiece
import CSLibExt.TheoryOfComputation.CounterMachineHalting
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Termination of two-piece linear integer loops from a polyhedral set is undecidable

A two-piece linear integer loop (`TwoPieceLoop`) checks a guard `B x ≥ b` and then applies one of
two integer matrices, chosen by the sign of one coordinate. No multi-stack Turing machine decides,
given such a loop and rational inequalities `C x ≤ d`, whether every execution that starts at an
integer solution of the inequalities is finite
(`TwoPieceLoop.not_tm2Decidable_termination_from_polyhedron`).

## The proof

Some counter machine has an undecidable halting problem
(`Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval`): a fixed program with finitely many
registers, whose input is the first register at the start. This problem reduces to termination.

* The states of the loop have one block of coordinates for each label of the program, one block for
  the halted states, and a test coordinate. A block holds a flag and the registers. A machine state
  is represented as follows (`coords`): the block of its label holds the flag `1` and the contents
  of the registers, all other blocks are `0`, and the test coordinate holds the register that the
  instruction at this label uses.
* The flag serves as the constant `1`. So an instruction acts linearly on the block of its label,
  once its register is known to be zero or positive. One integer matrix makes a step of the machine
  whenever this register is `0`, and another one whenever it is positive (`update_coords`). The
  guard asks that the flag of the halted states be at most `0`, so the loop stops exactly when the
  machine has halted (`step_state`).
* The inequalities `y ≤ v` and `-y ≤ -v` have the start `v` as their only solution (`starts_box`).
  The loop and the left-hand side do not depend on the input `x` of the machine, and each entry of
  `v` is `x`, `0` or `1`. So the code of the loop with its inequalities is a primitive recursive
  function of `x` (`primrec_code`).
* The code determines the loop and the inequalities (`code_injective`): the digits of each integer
  come after its sign and their number in unary, so the list of the integers can be read off.

## References

* [Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine and James Worrell, *Termination Analysis of
  Linear-Constraint Programs* (§3.3, Theorem 3.8, p. 38)][benamram2026terminationv3]
  (not read; unverified). As the page records, the survey attributes the result to Ben-Amram,
  Genaim and Masud (2012) (not read; unverified)
-/

namespace Cslib.Semantics.LinearLoop.TwoPieceLoop

open Cslib.Decidability
open scoped Matrix

variable (L : TwoPieceLoop)

-- The integer solutions of `C x ≤ d`.
private def starts {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ) (d : Fin m → ℚ) : Set L.State :=
  {x | C *ᵥ (fun k ↦ (x k : ℚ)) ≤ d}

-- Every execution that starts in `S` is finite.
private def TerminatesFrom (S : Set L.State) : Prop :=
  ∀ r, L.InfiniteExecution r → r 0 ∉ S

-- The numerator and the denominator of each rational.
private def fractions (l : List ℚ) : List ℤ :=
  l.flatMap fun q ↦ [q.num, (q.den : ℤ)]

-- The code of a loop with inequalities.
private def codeWith {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ) (d : Fin m → ℚ) : ℕ :=
  Nat.ofDigits 2 (1 :: (L.fields ++ (m : ℤ) :: fractions
    ((List.finRange m).flatMap (fun j ↦ List.ofFn (C j)) ++ List.ofFn d)).flatMap block).reverse

/-! ### The code determines the input -/

-- The binary digits of a natural number, most significant first, with one digit for zero.
private def magnitude (n : ℕ) : List ℕ := if n = 0 then [0] else (Nat.digits 2 n).reverse

private theorem ofDigits_magnitude (n : ℕ) : Nat.ofDigits 2 (magnitude n).reverse = n := by
  unfold magnitude
  split_ifs with h
  · simp [h]
  · rw [List.reverse_reverse, Nat.ofDigits_digits]

private theorem block_eq (z : ℤ) : block z = (if z < 0 then 1 else 0) ::
    ((magnitude z.natAbs).map (fun _ ↦ 1) ++ 0 :: magnitude z.natAbs) := by
  simp [block, magnitude]

private theorem lt_two_of_mem_block {z : ℤ} {a : ℕ} (h : a ∈ block z) : a < 2 := by
  have hm : ∀ n, ∀ a ∈ magnitude n, a < 2 := by
    intro n a ha
    unfold magnitude at ha
    split_ifs at ha with hn
    · simp at ha
      omega
    · exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.1 ha)
  rw [block_eq] at h
  simp only [List.mem_cons, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨_, _, h⟩ | h | h
  · split_ifs at h <;> omega
  · omega
  · omega
  · exact hm _ a h

private theorem ones_append_inj : ∀ {u u' v v' : List ℕ},
    u.map (fun _ ↦ 1) ++ 0 :: v = u'.map (fun _ ↦ 1) ++ 0 :: v' → u.length = u'.length ∧ v = v'
  | [], [], _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: u, _ :: u', _, _, h => by
    obtain ⟨h₁, h₂⟩ := ones_append_inj (u := u) (u' := u') (by simpa using h)
    exact ⟨by simp [h₁], h₂⟩

-- A block can be read off from the front of a word.
private theorem block_append_inj {z z' : ℤ} {s s' : List ℕ} (h : block z ++ s = block z' ++ s') :
    z = z' ∧ s = s' := by
  simp only [block_eq, List.cons_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨hsign, h⟩ := h
  obtain ⟨hlen, h⟩ := ones_append_inj h
  obtain ⟨hmag, h⟩ := List.append_inj h hlen
  have habs := congrArg (fun l ↦ Nat.ofDigits 2 l.reverse) hmag
  simp only [ofDigits_magnitude] at habs
  refine ⟨?_, h⟩
  split_ifs at hsign <;> omega

private theorem flatMap_block_inj : ∀ {l l' : List ℤ}, l.flatMap block = l'.flatMap block → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [block_eq] at h
  | _ :: _, [], h => by simp [block_eq] at h
  | _ :: l, _ :: l', h => by
    obtain ⟨hz, h⟩ := block_append_inj (by simpa only [List.flatMap_cons] using h)
    rw [hz, flatMap_block_inj (l := l) (l' := l') h]

private theorem fractions_inj : ∀ {l l' : List ℚ}, fractions l = fractions l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [fractions] at h
  | _ :: _, [], h => by simp [fractions] at h
  | _ :: l, _ :: l', h => by
    simp only [fractions, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    rw [Rat.ext h.1 (by exact_mod_cast h.2.1), fractions_inj (l := l) (l' := l') h.2.2]

private theorem flatMap_inj {α β : Type*} {f g : α → List β} : ∀ {l : List α},
    (∀ a, (f a).length = (g a).length) → l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | [], _, _, _, ha => by simp at ha
  | b :: l, hlen, h, a, ha => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (hlen b)
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h₁
    · exact flatMap_inj hlen h₂ a ha

-- A matrix of known size can be read off from the front of a list, row by row.
private theorem rows_append_inj {α : Type*} {m n : ℕ} {M M' : Matrix (Fin m) (Fin n) α}
    {t t' : List α} (h : (List.finRange m).flatMap (fun j ↦ List.ofFn (M j)) ++ t =
      (List.finRange m).flatMap (fun j ↦ List.ofFn (M' j)) ++ t') : M = M' ∧ t = t' := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [List.length_flatMap])
  exact ⟨funext fun j ↦ List.ofFn_injective
    (flatMap_inj (by simp) h₁ j (List.mem_finRange j)), h₂⟩

private theorem ofFn_append_inj {α : Type*} {m : ℕ} {f f' : Fin m → α} {t t' : List α}
    (h : List.ofFn f ++ t = List.ofFn f' ++ t') : f = f' ∧ t = t' := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  exact ⟨List.ofFn_injective h₁, h₂⟩

private theorem ofDigits_flatMap_block_inj {u u' : List ℤ}
    (h : Nat.ofDigits 2 (1 :: u.flatMap block).reverse =
      Nat.ofDigits 2 (1 :: u'.flatMap block).reverse) : u = u' := by
  have key (v : List ℤ) : Nat.digits 2 (Nat.ofDigits 2 (1 :: v.flatMap block).reverse) =
      (1 :: v.flatMap block).reverse := by
    refine Nat.digits_ofDigits 2 (by norm_num) _ (fun a ha ↦ ?_) (fun _ ↦ by simp)
    rcases List.mem_cons.1 (List.mem_reverse.1 ha) with rfl | ha
    · norm_num
    · obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 ha
      exact lt_two_of_mem_block hz
  have h := congrArg (Nat.digits 2) h
  rw [key, key, List.reverse_inj, List.cons.injEq] at h
  exact flatMap_block_inj h.2

-- Inputs with the same code are equal.
private theorem code_injective {L L' : TwoPieceLoop} {m m' : ℕ}
    {C : Matrix (Fin m) (Fin L.n.val) ℚ} {d : Fin m → ℚ}
    {C' : Matrix (Fin m') (Fin L'.n.val) ℚ} {d' : Fin m' → ℚ}
    (h : L.codeWith C d = L'.codeWith C' d') : L = L' ∧ m = m' ∧ HEq C C' ∧ HEq d d' := by
  have h := ofDigits_flatMap_block_inj h
  obtain ⟨n, p, i, B, b, A₀, A₁⟩ := L
  obtain ⟨n', p', i', B', b', A₀', A₁'⟩ := L'
  simp only [fields, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq] at h
  obtain ⟨hn, hp, hi, h⟩ := h
  obtain rfl : n = n' := PNat.eq (by exact_mod_cast hn)
  obtain rfl : p = p' := PNat.eq (by exact_mod_cast hp)
  obtain rfl : i = i' := Fin.ext (by omega)
  obtain ⟨rfl, h⟩ := rows_append_inj h
  obtain ⟨rfl, h⟩ := ofFn_append_inj h
  obtain ⟨rfl, h⟩ := rows_append_inj h
  obtain ⟨rfl, h⟩ := rows_append_inj h
  obtain ⟨hm, h⟩ := List.cons.inj h
  obtain rfl : m = m' := by exact_mod_cast hm
  obtain ⟨rfl, hd⟩ := rows_append_inj (fractions_inj h)
  obtain rfl := List.ofFn_injective hd
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

/-! ### The code is primitive recursive in the right-hand side -/

private theorem primrec_digits : Primrec (Nat.digits 2) := by
  have h : Primrec₂ fun (_ : Unit) n ↦ Nat.digits 2 n := by
    refine Primrec.nat_strong_rec _
      (g := fun _ l ↦ some (if l.length = 0 then [] else
        l.length % 2 :: l.getD (l.length / 2) [])) ?_ fun _ n ↦ ?_
    · have hlen : Primrec fun q : Unit × List (List ℕ) ↦ q.2.length :=
        Primrec.list_length.comp Primrec.snd
      refine Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
        (Primrec.const []) (Primrec.list_cons.comp
          (Primrec.nat_mod.comp hlen (Primrec.const 2)) ?_))
      exact (Primrec.list_getD []).comp Primrec.snd (Primrec.nat_div.comp hlen (Primrec.const 2))
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h2 : n / 2 < n := Nat.div_lt_self hn (by norm_num)
        simp [hn.ne', Nat.digits_def' (by norm_num : 1 < 2) hn, List.getD, h2]
  exact h.comp (Primrec.const ()) Primrec.id

private theorem primrec_magnitude : Primrec magnitude :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const [0])
    (Primrec.list_reverse.comp primrec_digits)

private theorem primrec_block_natCast : Primrec fun x : ℕ ↦ block (x : ℤ) := by
  have h : Primrec fun x : ℕ ↦ 0 :: ((magnitude x).map (fun _ ↦ 1) ++ 0 :: magnitude x) :=
    Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_append.comp
      (Primrec.list_map primrec_magnitude (Primrec.const 1).to₂)
      (Primrec.list_cons.comp (Primrec.const 0) primrec_magnitude))
  exact h.of_eq fun x ↦ by simp [block_eq]

private theorem primrec_block_neg_natCast : Primrec fun x : ℕ ↦ block (-(x : ℤ)) := by
  have h : Primrec fun x : ℕ ↦ (if x = 0 then 0 else 1) ::
      ((magnitude x).map (fun _ ↦ 1) ++ 0 :: magnitude x) :=
    Primrec.list_cons.comp (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1)) (Primrec.list_append.comp
      (Primrec.list_map primrec_magnitude (Primrec.const 1).to₂)
      (Primrec.list_cons.comp (Primrec.const 0) primrec_magnitude))
  exact h.of_eq fun x ↦ by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [block_eq]
    · simp [block_eq, hx.ne', hx]

-- Only the right-hand side `w x` depends on `x`, and its entries are integers.
private theorem primrec_code {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ) (w : ℕ → Fin m → ℤ)
    (hw : ∀ j, Primrec fun x ↦ block (w x j)) :
    Primrec fun x ↦ L.codeWith C fun j ↦ (w x j : ℚ) := by
  have h : Primrec fun x ↦ (1 :: ((L.fields ++ (m : ℤ) :: fractions
      ((List.finRange m).flatMap fun j ↦ List.ofFn (C j))).flatMap block ++
        (List.ofFn fun j ↦ block (w x j) ++ block 1).flatten)).foldl
      (fun s a ↦ a + 2 * s) (0 : ℕ) := by
    refine Primrec.list_foldl (h := fun _ q ↦ q.2 + 2 * q.1)
      (Primrec.list_cons.comp (Primrec.const 1) (Primrec.list_append.comp (Primrec.const _)
        (Primrec.list_flatten.comp (Primrec.list_ofFn fun j ↦
          Primrec.list_append.comp (hw j) (Primrec.const _))))) (Primrec.const 0) ?_
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  refine h.of_eq fun x ↦ ?_
  have happ (a b : List ℚ) : fractions (a ++ b) = fractions a ++ fractions b :=
    List.flatMap_append
  have hd : (List.ofFn fun j ↦ block (w x j) ++ block 1).flatten =
      (fractions (List.ofFn fun j ↦ (w x j : ℚ))).flatMap block := by
    rw [fractions, List.flatMap_assoc, List.flatMap_def, List.map_ofFn]
    simp [Function.comp_def]
  simp only [codeWith, Nat.ofDigits_eq_foldr, List.foldr_reverse, happ, hd,
    ← List.flatMap_append, List.append_assoc, List.cons_append, Nat.cast_id]

/-! ### Inequalities with one solution -/

-- The left-hand side of the inequalities `y ≤ v` and `-y ≤ -v`.
private def boxMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin n) ℚ := fun j k ↦
  Fin.addCases (fun i ↦ if i = k then 1 else 0) (fun i ↦ if i = k then -1 else 0) j

-- The right-hand side of the inequalities `y ≤ v` and `-y ≤ -v`.
private def boxBound {n : ℕ} (v : Fin n → ℤ) : Fin (n + n) → ℤ := Fin.append v (-v)

private theorem starts_box (v : L.State) :
    L.starts (boxMatrix L.n.val) (fun j ↦ (boxBound v j : ℚ)) = {v} := by
  ext y
  have h₁ (k : Fin L.n.val) : (boxMatrix L.n.val *ᵥ fun k ↦ (y k : ℚ)) (Fin.castAdd _ k) = y k := by
    simp [Matrix.mulVec, dotProduct, boxMatrix]
  have h₂ (k : Fin L.n.val) : (boxMatrix L.n.val *ᵥ fun k ↦ (y k : ℚ)) (Fin.natAdd _ k) = -y k := by
    simp only [Matrix.mulVec, dotProduct, boxMatrix, Fin.addCases_right]
    simp
  simp only [starts, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_add, h₁, h₂, boxBound,
    Fin.append_left, Fin.append_right, Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Int.cast_le,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ funext fun k ↦ le_antisymm (h.1 k) (h.2 k), fun h ↦ by simp [h]⟩

/-! ### The loop of a counter machine -/

section CounterMachine

open Cslib.CounterMachineEquivalenceWanted

variable (prog : List CounterInstr)

-- The positions in a block: the flag and the registers.
private abbrev Slot := Fin (regBound prog + 1)

-- The labels of the program, and a last one for the halted states.
private abbrev Label := Fin (prog.length + 1)

-- The coordinates of the loop: the test coordinate `none`, and one block for each label.
private abbrev Coord := Option (Label prog × Slot prog)

-- The position of register `r` in a block. Position `0` is that of the flag.
private def slot (r : ℕ) : Slot prog := Fin.ofNat _ (r + 1)

-- The label of a program counter.
private def label (q : ℕ) : Label prog := ⟨min q prog.length, by omega⟩

-- The register used at label `q`, and `0` when the program has no instruction there.
private def usedReg (q : ℕ) : ℕ := (prog[q]?.map instrReg).getD 0

-- The program counter after a step at label `q`, when the register used there is positive
-- (`pos = true`) or `0`.
private def nextLabel (pos : Bool) (q : ℕ) : ℕ :=
  match prog[q]? with
  | some (.jz _ t) => if pos then q + 1 else t
  | _ => q + 1

-- The change of the register used at label `q`, in the same two cases.
private def change (pos : Bool) (q : ℕ) : ℤ :=
  match prog[q]? with
  | some (.inc _) => 1
  | some (.dec _) => if pos then -1 else 0
  | _ => 0

-- The active block at a machine state: the flag `1`, then the registers.
private def contents (s : CounterState) : Slot prog → ℤ := fun j ↦
  if j = 0 then 1 else (s.regs (j.val - 1) : ℤ)

-- Put `w` into the block of label `q`, and the register used there into the test coordinate.
private def place (q : Label prog) : (Slot prog → ℤ) →ₗ[ℤ] (Coord prog → ℤ) :=
  LinearMap.pi fun
    | none => LinearMap.proj (slot prog (usedReg prog q))
    | some (p, j) => if p = q then LinearMap.proj j else 0

-- The coordinates that represent a machine state.
private def coords (s : CounterState) : Coord prog → ℤ :=
  place prog (label prog s.pc) (contents prog s)

-- The change of the block that the instruction at label `q` makes.
private def modify (pos : Bool) (q : ℕ) : (Slot prog → ℤ) →ₗ[ℤ] (Slot prog → ℤ) :=
  LinearMap.id + change prog pos q •
    (LinearMap.single ℤ (fun _ ↦ ℤ) (slot prog (usedReg prog q)) ∘ₗ LinearMap.proj 0)

-- The two updates of the loop: take each block, modify it and put it into its next block.
private def update (pos : Bool) : (Coord prog → ℤ) →ₗ[ℤ] (Coord prog → ℤ) :=
  ∑ q : Fin prog.length, place prog (label prog (nextLabel prog pos q)) ∘ₗ modify prog pos q ∘ₗ
    LinearMap.funLeft ℤ ℤ fun j ↦ some (q.castSucc, j)

private theorem usedReg_lt (q : ℕ) : usedReg prog q < regBound prog := by
  unfold usedReg
  cases h : prog[q]? with
  | none => simp [regBound]
  | some i => simpa using instrReg_lt (List.mem_of_getElem? h)

variable {prog} in
private theorem val_slot {r : ℕ} (hr : r < regBound prog) : (slot prog r : ℕ) = r + 1 := by
  rw [slot, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.succ_lt_succ hr)]

variable {prog} in
private theorem slot_ne_zero {r : ℕ} (hr : r < regBound prog) : slot prog r ≠ 0 := fun h ↦ by
  have := congrArg Fin.val h
  rw [val_slot hr] at this
  exact Nat.succ_ne_zero _ this

-- The test coordinate holds the register that the machine uses next.
private theorem coords_none {s : CounterState} (hs : s.pc < prog.length) :
    coords prog s none = s.regs (usedReg prog s.pc) := by
  have hq : (label prog s.pc : ℕ) = s.pc := by simp [label, hs.le]
  have hr := usedReg_lt prog s.pc
  simp only [coords, place, LinearMap.pi_apply, LinearMap.proj_apply, hq, contents,
    slot_ne_zero hr, ite_false, val_slot hr, Nat.add_sub_cancel]

private theorem coords_last (s : CounterState) :
    coords prog s (some (Fin.last _, 0)) = if s.pc < prog.length then 0 else 1 := by
  have h : Fin.last prog.length = label prog s.pc ↔ ¬s.pc < prog.length := by
    rw [Fin.ext_iff]
    change prog.length = min s.pc prog.length ↔ _
    omega
  by_cases hs : s.pc < prog.length <;> simp [coords, place, h, hs, contents]

private theorem contents_add_single {s s' : CounterState} {r : ℕ} {c : ℤ} (hr : r < regBound prog)
    (h : ∀ k, (s'.regs k : ℤ) = s.regs k + if k = r then c else 0) :
    contents prog s + c • Pi.single (slot prog r) (contents prog s 0) = contents prog s' := by
  funext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [contents, slot_ne_zero hr]
  · have hj' : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    have hslot : j = slot prog r ↔ (j : ℕ) - 1 = r := by
      rw [Fin.ext_iff, val_slot hr]
      omega
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, contents, hj, ite_false, h, hslot]
    split_ifs <;> simp

-- One update of the loop makes one step of the machine.
private theorem update_coords {s : CounterState} (hs : s.pc < prog.length) :
    update prog (decide (0 < s.regs (usedReg prog s.pc))) (coords prog s) =
      coords prog (counterStep prog s) := by
  set pos := decide (0 < s.regs (usedReg prog s.pc)) with hpos
  -- Only the block of the current label is not `0`.
  have hq (q : Fin prog.length) :
      (LinearMap.funLeft ℤ ℤ fun j ↦ some (q.castSucc, j)) (coords prog s) =
        if q = ⟨s.pc, hs⟩ then contents prog s else 0 := by
    have hlab : label prog s.pc = (⟨s.pc, hs⟩ : Fin prog.length).castSucc := by
      ext
      simp [label, hs.le]
    funext j
    simp only [LinearMap.funLeft_apply, coords, place, LinearMap.pi_apply, hlab,
      Fin.castSucc_inj]
    split_ifs <;> rfl
  have hstep : modify prog pos s.pc (contents prog s) = contents prog (counterStep prog s) ∧
      nextLabel prog pos s.pc = (counterStep prog s).pc := by
    obtain ⟨i, hi⟩ : ∃ i, prog[s.pc]? = some i := ⟨_, List.getElem?_eq_getElem hs⟩
    have hr : usedReg prog s.pc = instrReg i := by simp [usedReg, hi]
    have hlt := usedReg_lt prog s.pc
    rw [hr] at hlt hpos
    simp only [modify, hr, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    cases i with
    | inc r =>
      refine ⟨contents_add_single prog hlt fun k ↦ ?_, ?_⟩
      · by_cases hk : k = r <;> simp [counterStep, hi, change, instrReg, hk]
      · simp [nextLabel, counterStep, hi]
    | dec r =>
      refine ⟨contents_add_single prog hlt fun k ↦ ?_, ?_⟩
      · by_cases hk : k = r
        · subst hk
          rcases Nat.eq_zero_or_pos (s.regs k) with h0 | h0
          · simp [counterStep, hi, change, hpos, instrReg, h0]
          · simp [counterStep, hi, change, hpos, instrReg, h0]
            omega
        · simp [counterStep, hi, instrReg, hk]
      · simp [nextLabel, counterStep, hi]
    | jz r t =>
      refine ⟨contents_add_single prog hlt fun k ↦ ?_, ?_⟩
      · simp [counterStep, hi, change]
      · by_cases h0 : s.regs r = 0 <;>
          simp [nextLabel, counterStep, hi, hpos, instrReg, h0, Nat.pos_iff_ne_zero]
  rw [update, LinearMap.sum_apply, Finset.sum_eq_single ⟨s.pc, hs⟩]
  · simp only [LinearMap.comp_apply, hq, ite_true]
    rw [hstep.1, hstep.2, coords]
  · intro q _ hne
    simp [hq, hne]
  · simp

-- The loop of the program. Its guard is the inequality `-u ≥ 0` on the flag `u` of the block for
-- the halted states.
private noncomputable def machineLoop : TwoPieceLoop where
  n := ⟨Fintype.card (Coord prog), Fintype.card_pos⟩
  p := 1
  i := Fintype.equivFin (Coord prog) none
  B := fun _ k ↦ if (Fintype.equivFin (Coord prog)).symm k = some (Fin.last _, 0) then -1 else 0
  b := 0
  A₀ := (LinearMap.toMatrix' (update prog false)).submatrix
    (Fintype.equivFin (Coord prog)).symm (Fintype.equivFin (Coord prog)).symm
  A₁ := (LinearMap.toMatrix' (update prog true)).submatrix
    (Fintype.equivFin (Coord prog)).symm (Fintype.equivFin (Coord prog)).symm

-- The state of the loop that represents a machine state.
private noncomputable def state (s : CounterState) : (machineLoop prog).State :=
  coords prog s ∘ (Fintype.equivFin (Coord prog)).symm

private theorem guard_state (s : CounterState) :
    (machineLoop prog).guard (state prog s) ↔ s.pc < prog.length := by
  have h (j : Fin (machineLoop prog).p.val) :
      ((machineLoop prog).B *ᵥ state prog s) j = -coords prog s (some (Fin.last _, 0)) := by
    change ∑ k, (if (Fintype.equivFin (Coord prog)).symm k = some (Fin.last _, 0) then (-1 : ℤ)
      else 0) * coords prog s ((Fintype.equivFin (Coord prog)).symm k) = _
    rw [Equiv.sum_comp (Fintype.equivFin (Coord prog)).symm fun c ↦
      (if c = some (Fin.last _, 0) then (-1 : ℤ) else 0) * coords prog s c]
    simp
  have hb (j : Fin (machineLoop prog).p.val) : (machineLoop prog).b j = 0 := rfl
  simp only [guard, h, hb, coords_last]
  split_ifs with hs <;> simp [hs]

-- The loop makes one step of the machine, and stops when the machine has halted.
private theorem step_state (s : CounterState) :
    (machineLoop prog).step (state prog s) =
      if s.pc < prog.length then some (state prog (counterStep prog s)) else none := by
  split_ifs with hs
  · have hz : state prog s (machineLoop prog).i = s.regs (usedReg prog s.pc) := by
      rw [← coords_none prog hs]
      exact congrArg (coords prog s) ((Fintype.equivFin (Coord prog)).symm_apply_apply none)
    have hA (pos : Bool) : (LinearMap.toMatrix' (update prog pos)).submatrix
        (Fintype.equivFin (Coord prog)).symm (Fintype.equivFin (Coord prog)).symm *ᵥ
          (coords prog s ∘ (Fintype.equivFin (Coord prog)).symm) =
            update prog pos (coords prog s) ∘ (Fintype.equivFin (Coord prog)).symm := by
      rw [Matrix.submatrix_mulVec_equiv, LinearMap.toMatrix'_mulVec]
      congr 2
      funext c
      simp
    have hup := update_coords prog hs
    rw [step_eq_some_iff, guard_state, hz]
    refine ⟨hs, ?_⟩
    rcases Nat.eq_zero_or_pos (s.regs (usedReg prog s.pc)) with h0 | h0
    · refine Or.inl ⟨by simp [h0], ?_⟩
      rw [h0] at hup
      exact ((hA false).trans (congrArg (· ∘ _) hup)).symm
    · refine Or.inr ⟨by exact_mod_cast h0, ?_⟩
      rw [decide_eq_true h0] at hup
      exact ((hA true).trans (congrArg (· ∘ _) hup)).symm
  · rw [step_eq_none_iff]
    have hg := (guard_state prog s).not.2 hs
    simpa [guard, not_forall] using hg

-- The loop has an infinite execution from the state of `s` exactly when the machine never halts.
private theorem exists_infiniteExecution_iff (s : CounterState) :
    (∃ r, (machineLoop prog).InfiniteExecution r ∧ r 0 = state prog s) ↔
      ∀ t, (counterExecN prog t s).pc < prog.length := by
  have hsucc (t : ℕ) : counterExecN prog (t + 1) s = counterStep prog (counterExecN prog t s) :=
    Function.iterate_succ_apply' ..
  constructor
  · rintro ⟨r, hr, h0⟩
    have key (t : ℕ) : r t = state prog (counterExecN prog t s) := by
      induction t with
      | zero => exact h0
      | succ t ih =>
        have h := hr t
        rw [ih, step_state] at h
        split_ifs at h with hs
        rw [hsucc, ← Option.some.inj h]
    intro t
    have h := hr t
    rw [key t, step_state] at h
    by_contra hs
    simp [hs] at h
  · intro h
    refine ⟨fun t ↦ state prog (counterExecN prog t s), fun t ↦ ?_, rfl⟩
    rw [step_state, ite_eq_left (h t), ← hsucc]

private theorem terminatesFrom_iff (x : ℕ) :
    (machineLoop prog).TerminatesFrom ((machineLoop prog).starts (boxMatrix _)
      fun j ↦ (boxBound (state prog (counterInit [x])) j : ℚ)) ↔ (counterEval prog [x]).Dom := by
  rw [starts_box, counterEval_dom_iff, ← not_iff_not]
  simp only [TerminatesFrom, Set.mem_singleton_iff, not_forall, not_not, exists_prop, not_exists,
    not_le]
  exact exists_infiniteExecution_iff prog _

-- Each coordinate of the start is the input `x`, or does not depend on it.
private theorem coords_counterInit (c : Coord prog) :
    (∀ x, coords prog (counterInit [x]) c = x) ∨
      ∃ a : ℤ, ∀ x, coords prog (counterInit [x]) c = a := by
  have h (j : Slot prog) : (∀ x, contents prog (counterInit [x]) j = x) ∨
      ∃ a : ℤ, ∀ x, contents prog (counterInit [x]) j = a := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact Or.inr ⟨1, fun x ↦ by simp [contents]⟩
    · by_cases h1 : (j : ℕ) - 1 = 0
      · exact Or.inl fun x ↦ by simp [contents, hj, counterInit, h1]
      · refine Or.inr ⟨0, fun x ↦ ?_⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        simp [contents, hj, counterInit, hk]
  rcases c with _ | ⟨q, j⟩
  · exact h (slot prog (usedReg prog (label prog 0)))
  · by_cases hq : q = label prog 0
    · simpa [coords, place, counterInit, hq] using h j
    · exact Or.inr ⟨0, fun x ↦ by simp [coords, place, counterInit, hq]⟩

private theorem primrec_block_boxBound (j : Fin _) :
    Primrec fun x ↦ block (boxBound (state prog (counterInit [x])) j) := by
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp only [boxBound, Fin.append_left]
    rcases coords_counterInit prog ((Fintype.equivFin (Coord prog)).symm k) with h | ⟨a, h⟩
    · exact primrec_block_natCast.of_eq fun x ↦ congrArg block (h x).symm
    · exact (Primrec.const (block a)).of_eq fun x ↦ congrArg block (h x).symm
  · simp only [boxBound, Fin.append_right]
    rcases coords_counterInit prog ((Fintype.equivFin (Coord prog)).symm k) with h | ⟨a, h⟩
    · exact primrec_block_neg_natCast.of_eq fun x ↦ congrArg (fun z ↦ block (-z)) (h x).symm
    · exact (Primrec.const (block (-a))).of_eq fun x ↦ congrArg (fun z ↦ block (-z)) (h x).symm

private theorem not_tm2Decidable_codeWith :
    ¬TM2Decidable fun c : ℕ ↦ ∃ (L : TwoPieceLoop) (m : ℕ) (C : Matrix (Fin m) (Fin L.n.val) ℚ)
      (d : Fin m → ℚ), L.codeWith C d = c ∧ L.TerminatesFrom (L.starts C d) := by
  intro h
  obtain ⟨prog, hprog⟩ := exists_not_tm2Decidable_dom_counterEval
  refine hprog (tm2Decidable_of_manyOneReducible ⟨fun x ↦ (machineLoop prog).codeWith (boxMatrix _)
    fun j ↦ (boxBound (state prog (counterInit [x])) j : ℚ),
      (primrec_code _ _ _ (primrec_block_boxBound prog)).to_comp, fun x ↦ ?_⟩ h)
  refine (terminatesFrom_iff prog x).symm.trans
    ⟨fun hx ↦ ⟨_, _, _, _, rfl, hx⟩, fun ⟨L, m, C, d, hc, hx⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl, hC, hd⟩ := code_injective hc
  rwa [eq_of_heq hC, eq_of_heq hd] at hx

end CounterMachine

/-- **Termination of two-piece linear integer loops from a polyhedral set is undecidable.** An
input consists of a two-piece linear integer loop $L$ (`TwoPieceLoop`) of dimension $n \ge 1$, a
natural number $m$, possibly $0$, a matrix $C \in \mathbb{Q}^{m \times n}$ and a vector
$d \in \mathbb{Q}^m$. The loop has a matrix $B \in \mathbb{Z}^{p \times n}$ and a vector
$b \in \mathbb{Z}^p$ with $p \ge 1$, matrices $A_0, A_1 \in \mathbb{Z}^{n \times n}$ and a tested
coordinate $i$. At a state $x \in \mathbb{Z}^n$ it stops unless $B x \ge b$. If $B x \ge b$, it
goes to $A_0 x$ when $x_i \le 0$ and to $A_1 x$ when $x_i > 0$.

Let $P = \{y \in \mathbb{Q}^n : C y \le d\}$ and $S_0 = \{x \in \mathbb{Z}^n : C x \le d\}$. All
inequalities between vectors are componentwise. The loop *terminates from* $S_0$ when no infinite
execution of $L$ (`TwoPieceLoop.InfiniteExecution`) has its first state in $S_0$. The later states
need not lie in $S_0$.

The *code* of an input is a natural number. List the integers of $L$ as `TwoPieceLoop.fields` does,
then $m$, then the entries of $C$ row by row and the entries of $d$, writing each rational as its
reduced numerator followed by its positive denominator (so $0$ as $0, 1$). Replace each integer by
its block of binary digits (`TwoPieceLoop.block`), put one digit $1$ in front of the whole word, and
read the result as a binary number.

1. No multi-stack Turing machine decides, given a natural number $c$, whether $c$ is the code of an
   input whose loop terminates from $S_0$. Numbers that are not codes count as no.
2. For every input, $P$ is a rational polyhedron, and $S_0$ is the set of its integer points.
3. If $S_0$ is empty, then the loop terminates from $S_0$.
4. If $m = 0$, then $S_0 = \mathbb{Z}^n$.

Source: [Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine and James Worrell, *Termination Analysis of
Linear-Constraint Programs* (§3.3, Theorem 3.8, p. 38)][benamram2026terminationv3]
(not read; unverified). As the page records, the survey attributes the result to Ben-Amram, Genaim
and Masud (2012) (not read; unverified). The code is a convention here. -/
public theorem not_tm2Decidable_termination_from_polyhedron :
    let P {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℚ) (d : Fin m → ℚ) : Set (Fin n → ℚ) :=
      {y | C *ᵥ y ≤ d}
    let S₀ (L : TwoPieceLoop) {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ) (d : Fin m → ℚ) :
        Set L.State :=
      {x | (fun k ↦ (x k : ℚ)) ∈ P C d}
    let Terminates (L : TwoPieceLoop) (S : Set L.State) : Prop :=
      ∀ r, L.InfiniteExecution r → r 0 ∉ S
    let code (L : TwoPieceLoop) {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ) (d : Fin m → ℚ) : ℕ :=
      let rationals := (List.finRange m).flatMap (fun j ↦ List.ofFn (C j)) ++ List.ofFn d
      let integers := L.fields ++ (m : ℤ) :: rationals.flatMap fun q ↦ [q.num, (q.den : ℤ)]
      Nat.ofDigits 2 (1 :: integers.flatMap block).reverse
    (¬TM2Decidable fun c : ℕ ↦ ∃ (L : TwoPieceLoop) (m : ℕ) (C : Matrix (Fin m) (Fin L.n.val) ℚ)
        (d : Fin m → ℚ), code L C d = c ∧ Terminates L (S₀ L C d)) ∧
      ∀ (L : TwoPieceLoop) (m : ℕ) (C : Matrix (Fin m) (Fin L.n.val) ℚ) (d : Fin m → ℚ),
        IsRationalPolyhedron (P C d) ∧
        (fun (x : L.State) k ↦ (x k : ℚ)) '' S₀ L C d = P C d ∩ integerPoints L.n.val ∧
        (S₀ L C d = ∅ → Terminates L (S₀ L C d)) ∧
        (m = 0 → S₀ L C d = Set.univ) := by
  intro P S₀ Terminates code
  refine ⟨not_tm2Decidable_codeWith, fun L m C d ↦ ⟨⟨m, C, d, rfl⟩, ?_, fun h r _ hr ↦ ?_, ?_⟩⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x, rfl⟩
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, hy, rfl⟩
  · simp [h] at hr
  · rintro rfl
    exact Set.eq_univ_of_forall fun x j ↦ j.elim0

end Cslib.Semantics.LinearLoop.TwoPieceLoop
