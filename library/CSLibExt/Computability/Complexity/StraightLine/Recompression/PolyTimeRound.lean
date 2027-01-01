/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A round of recompression in polynomial time
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Decide
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.StraightLine.Recompression.PolyTimePhase

/-!
# A round of recompression in polynomial time

The block phase, the pair phase for the partitions by one binary digit, renaming, the search for the
best partition, and with them a whole round of recompression are raw polynomial-time maps.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

open MetaMathlibExt.BitstringEncoding PolynomialEncoding PolynomialEncoding.PolyRaw

/-! ### The two phases -/

private theorem polyJoiner_blockJoiner {κ : Type} [MetaMathlibExt.BitstringEncoding κ] :
    PolyJoiner fun _ : κ => blockJoiner where
  test := by
    have hs : PolyRaw (fun q : κ × Sym × Sym => q.2.1) := comp snd fst
    have ht : PolyRaw (fun q : κ × Sym × Sym => q.2.2) := comp snd snd
    exact (boolOp (fun a b => !a && b) (eqNat (comp hs snd) (const 0))
      (boolOp (fun a b => !a && b) (eqNat (comp ht snd) (const 0))
        (eqNat (comp hs fst) (comp ht fst)))).congr fun q => by simp [blockJoiner]
  glue := pair (comp (comp snd fst) fst)
    (natAdd (comp (comp snd fst) snd) (comp (comp snd snd) snd))
  short _ s t _ := by
    have := length_encode_add_le s.2 t.2
    simp only [blockJoiner, length_encode_prod]
    omega

private theorem polyRaw_blockPhase :
    PolyRaw (fun q : ℕ × Grammar => phase blockScheme q.1 q.2) :=
  comp (f := fun q : ℕ × Grammar => (0, q)) (pair (const 0) PolyRaw.id)
    (polyRaw_phase (κ := ℕ) (S := fun _ => blockScheme)
      ⟨polyJoiner_blockJoiner, const true, const true, polyJoiner_blockJoiner⟩
      fun _ => exact_blockJoiner)

private theorem polyRaw_bitPart :
    PolyRaw (fun q : (ℕ × Bool) × ℕ => bitPart q.1.1 q.1.2 q.2) := by
  have h₁ : PolyRaw (fun q : (ℕ × Bool) × ℕ => (q.2, q.1.1)) := pair snd (comp fst fst)
  have h₂ : PolyRaw (fun q : (ℕ × Bool) × ℕ => q.2.testBit q.1.1) :=
    comp (g := fun p : ℕ × ℕ => p.1.testBit p.2) h₁ testBit
  have h₃ : PolyRaw (fun q : (ℕ × Bool) × ℕ => q.1.2) := comp fst snd
  exact (boolOp (fun a b => a == b) h₂ h₃).congr fun _ => rfl

private theorem polyRaw_pairPhase :
    PolyRaw (fun q : (ℕ × Bool) × ℕ × Grammar =>
      phase (pairScheme (bitPart q.1.1 q.1.2)) q.2.1 q.2.2) := by
  have hs : PolyRaw (fun q : (ℕ × Bool) × Sym × Sym => q.2.1) := comp snd fst
  have ht : PolyRaw (fun q : (ℕ × Bool) × Sym × Sym => q.2.2) := comp snd snd
  have hL := comp (pair fst (comp hs fst)) polyRaw_bitPart
  have hR := comp (pair fst (comp ht fst)) polyRaw_bitPart
  refine polyRaw_phase (S := fun c : ℕ × Bool => pairScheme (bitPart c.1 c.2))
    ⟨⟨const false, comp snd fst, fun _ _ _ h => absurd h Bool.false_ne_true⟩,
      (boolOp (fun a _ => !a) polyRaw_bitPart (const true)).congr fun _ => rfl, polyRaw_bitPart,
      ⟨(boolOp (· && ·) (eqNat (comp hs snd) (const 1)) (boolOp (· && ·)
        (eqNat (comp ht snd) (const 1)) (boolOp (fun a b => a && !b) hL hR))).congr fun _ => rfl,
        pair (comp hs fst) (natAdd (comp ht fst) (const 2)), fun c s t h => ?_⟩⟩
    fun c => (sound_pairScheme _).pre
  -- The pair `(a, b + 2)` is shorter than the two letters `(a, 1)` and `(b, 1)`.
  obtain ⟨h₁, h₂⟩ : s.2 = 1 ∧ t.2 = 1 := by
    simp only [pairScheme, pairJoiner, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have h₃ : (t.1 + 2).size ≤ t.1.size + 2 := by
    rw [Nat.size_le, pow_add]
    have := Nat.lt_size_self t.1
    omega
  have h₄ : (1 : ℕ).size = 1 := rfl
  simp only [pairScheme, pairJoiner, length_encode_prod, h₁, h₂,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode, h₄]
  omega

/-! ### Renaming -/

private theorem filterMap_eq_flatMap (b : List Sym) :
    (b.filterMap fun s => if s.2 = 0 then none else some s.1) =
      b.flatMap fun s => if s.2 = 0 then [] else [s.1] := by
  induction b with
  | nil => rfl
  | cons s b ih =>
    by_cases h : s.2 = 0 <;> simp [h, ih]

/-- **The letters of a grammar are listed in raw polynomial time.** -/
private theorem polyRaw_letterList : PolyRaw letterList := by
  have h₁ : PolyRaw (fun q : List Sym × Sym => if q.2.2 = 0 then ([] : List ℕ) else [q.2.1]) :=
    (ite (eqNat (comp snd snd) (const 0)) nil (singleton (comp snd fst))).congr fun q => by simp
  have h₂ : PolyRaw (fun b : List Sym => b.flatMap fun s =>
      if s.2 = 0 then ([] : List ℕ) else [s.1]) :=
    listFlatMap (h := fun b : List Sym => b)
      (f := fun _ s => if s.2 = 0 then ([] : List ℕ) else [s.1]) PolyRaw.id h₁
  have h₃ : PolyRaw (fun q : Grammar × List Sym => q.2.flatMap fun s =>
      if s.2 = 0 then ([] : List ℕ) else [s.1]) := comp snd h₂
  refine (listFlatMap (h := fun G : Grammar => G) (f := fun _ b => b.flatMap fun s =>
    if s.2 = 0 then ([] : List ℕ) else [s.1]) PolyRaw.id h₃).congr fun G => ?_
  unfold letterList
  exact List.flatMap_congr fun b _ => (filterMap_eq_flatMap b).symm

private theorem polyRaw_renameSym : PolyRaw (fun q : List ℕ × Sym => renameSym q.1 q.2) :=
  (ite (eqNat (comp snd snd) (const 0)) snd
    (pair (comp (pair fst (comp snd fst)) idxOf) (comp snd snd))).congr fun q => by
      simp [renameSym]

private theorem polyRaw_rename : PolyRaw rename := by
  have h₁ : PolyRaw (fun q : List ℕ × List Sym => q.2.map (renameSym q.1)) :=
    listMap (f := fun q s => renameSym q.1 s) snd
      (comp (pair (comp fst fst) snd) polyRaw_renameSym)
  have h₂ : PolyRaw (fun q : List ℕ × Grammar => q.2.map fun b => b.map (renameSym q.1)) :=
    listMap (f := fun q (b : List Sym) => b.map (renameSym q.1)) snd
      (comp (pair (comp fst fst) snd) h₁)
  exact (comp (f := fun G : Grammar => (letterList G, G)) (pair polyRaw_letterList PolyRaw.id)
    h₂).congr fun _ => rfl

/-! ### Weights -/

/-- **The letter sums of the rules are raw polynomial-time.** -/
theorem polyRaw_letterSums : PolyRaw letterSums :=
  polyRaw_weigh (w := fun s => s.2 * (s.1 + 1)) (natMul snd (comp fst succ)) fun s => by
    have h₁ : s.2 ≤ 2 ^ s.2.size := (Nat.lt_size_self s.2).le
    have h₂ : s.1 + 1 ≤ 2 ^ s.1.size := Nat.lt_size_self s.1
    calc s.2 * (s.1 + 1) ≤ 2 ^ s.2.size * 2 ^ s.1.size := Nat.mul_le_mul h₁ h₂
      _ = 2 ^ (s.2.size + s.1.size) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by
        rw [length_encode_prod]
        simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
        omega)

private theorem polyRaw_rootLen : PolyRaw (fun q : ℕ × Grammar => rootLen q.1 q.2) := by
  have h : PolyRaw (fun q : ℕ × Grammar => lens q.2) := comp snd polyRaw_lens
  exact natAdd (comp (pair h fst) (getD 0)) (comp (pair h (comp fst succ)) (getD 0))

/-! ### The best partition and a round -/

private theorem argminBy_mem {α : Type} (f : α → ℕ) : ∀ (cs : List α) (b : α),
    argminBy f cs b = b ∨ argminBy f cs b ∈ cs
  | [], _ => Or.inl rfl
  | c :: cs, b => by
    have e : argminBy f (c :: cs) b = argminBy f cs (if f c < f b then c else b) := rfl
    rw [e]
    rcases argminBy_mem f cs (if f c < f b then c else b) with h | h
    · rw [h]
      split_ifs
      · exact Or.inr (by simp)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **Searching a list for the least value is raw polynomial-time.** -/
private theorem polyRaw_argminBy {κ β : Type} [MetaMathlibExt.BitstringEncoding κ]
    [MetaMathlibExt.BitstringEncoding β] {f : κ → β → ℕ}
    (hf : PolyRaw (fun q : κ × β => f q.1 q.2)) (b : β) :
    PolyRaw (fun q : κ × List β => argminBy (f q.1) q.2 b) := by
  have h₁ : PolyRaw (fun p : (κ × List β) × β × β => f p.1.1 p.2.2) :=
    comp (f := fun p : (κ × List β) × β × β => (p.1.1, p.2.2)) (g := fun q : κ × β => f q.1 q.2)
      (pair (comp fst fst) (comp snd snd)) hf
  have h₂ : PolyRaw (fun p : (κ × List β) × β × β => f p.1.1 p.2.1) :=
    comp (f := fun p : (κ × List β) × β × β => (p.1.1, p.2.1)) (g := fun q : κ × β => f q.1 q.2)
      (pair (comp fst fst) (comp snd fst)) hf
  have hstep : PolyRaw (fun p : (κ × List β) × β × β =>
      if f p.1.1 p.2.2 < f p.1.1 p.2.1 then p.2.2 else p.2.1) :=
    (ite (lt h₁ h₂) (comp snd snd) (comp snd fst)).congr fun p => by simp
  refine foldl_ctx (c := fun _ : κ × List β => b) (l := fun q => q.2)
    (f := fun p : (κ × List β) × β × β => if f p.1.1 p.2.2 < f p.1.1 p.2.1 then p.2.2 else p.2.1)
    (const b) snd hstep (Polynomial.X + Polynomial.C (bitEncode b).length) fun q j => ?_
  change (bitEncode (argminBy (f q.1) (q.2.take j) b)).length ≤ _
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rcases argminBy_mem (f q.1) (q.2.take j) b with h | h
  · rw [h]; omega
  · have h₃ := length_encode_mem_le (List.mem_of_mem_take h)
    rw [length_encode_prod q]
    omega

private theorem polyRaw_parts : PolyRaw (fun L : List ℕ => parts L.length.size) := by
  have h₁ : PolyRaw (fun L : List ℕ => L.length.size) :=
    (comp (g := fun n : ℕ => (bitEncode n).length) length encLen).congr fun L => by
      rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have h₂ : PolyRaw (fun L : List ℕ => List.range L.length.size) :=
    range h₁ Polynomial.X fun L => by
      rw [Polynomial.eval_X]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (length_le_encode_list L)
  exact listFlatMap (h := fun L : List ℕ => List.range L.length.size)
    (f := fun _ j => [(j, true), (j, false)]) h₂
    (cons (pair snd (const true)) (cons (pair snd (const false)) nil))

private theorem polyRaw_bestPart : PolyRaw (fun q : ℕ × Grammar => bestPart q.1 q.2) := by
  have h : PolyRaw (fun q : (ℕ × Grammar) × ℕ × Bool =>
      rootLen q.1.1 (phase (pairScheme (bitPart q.2.1 q.2.2)) q.1.1 q.1.2)) :=
    comp (pair (comp fst fst) (comp (pair snd fst) polyRaw_pairPhase)) polyRaw_rootLen
  exact comp (pair PolyRaw.id (comp (comp snd polyRaw_letterList) polyRaw_parts))
    (polyRaw_argminBy (κ := ℕ × Grammar) (β := ℕ × Bool)
      (f := fun c x => rootLen c.1 (phase (pairScheme (bitPart x.1 x.2)) c.1 c.2)) h (0, true))

/-- **A round of recompression is raw polynomial-time.** -/
theorem polyRaw_round : PolyRaw (fun q : ℕ × Grammar => round q.1 q.2) := by
  have h : PolyRaw (fun q : ℕ × Grammar => (q.1, blockHalf q.1 q.2)) :=
    pair fst (comp polyRaw_blockPhase polyRaw_rename)
  exact comp (f := fun q : ℕ × Grammar => (q.1, blockHalf q.1 q.2))
    (g := fun q : ℕ × Grammar => pairHalf q.1 q.2) h
      (comp (comp (pair polyRaw_bestPart PolyRaw.id) polyRaw_pairPhase) polyRaw_rename)

end Cslib.Complexity.StraightLine.Recompression
