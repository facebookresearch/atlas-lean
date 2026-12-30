/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression.Checking
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Tactic

/-!
# The three fields guessed in a two-stage test

The outer guess fixes the output and the padding. The next guess fixes a single branch
for an entire inner vote. Each inner ballot can then guess its own preimage.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open MetaMathlibExt MetaMathlibExt.BitstringEncoding PolynomialEncoding FrameLoop
open MathlibExt.Complexity.AffineHash Finset Check

/-- The fixed function for evaluating a probe given its description. -/
abbrev Run := Tape × Tape × Bool × Tape → Tape

/-- The input for a branch guess includes the outer output and padding. -/
abbrev Outer := Tape × List Tape × Tape

/-- An inner preimage must reproduce the outer output under the chosen branch. -/
abbrev Inner := Outer × Tape

/-- Check a block of 64 words with `t` bits each. -/
def shape (p : ℕ × List Tape) :=
  decide (p.2.length = 64) && p.2.all fun r => decide (r.length = p.1)

private theorem raw_shape : PolyRaw shape := by
  have hc := PolyRaw.all_comp (l := fun p : ℕ × List Tape => p.2)
    (p := fun p r => decide (r.length = p.1)) PolyRaw.snd
    (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.natEq)
  exact PolyRaw.boolOp (· && ·) (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 64)).comp
    PolyRaw.natEq) hc

private theorem word_iff (v : Tape) (t : ℕ) : v.length = t ↔ ∃ x : Word t, v = List.ofFn x := by
  constructor
  · rintro rfl
    exact ⟨v.get, (List.ofFn_get v).symm⟩
  · rintro ⟨x, rfl⟩; simp

private theorem shape_iff (r : List Tape) (t : ℕ) :
    shape (t, r) ↔ ∃ x : Fin 64 → Word t, r = block x := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, hw⟩
    have he : ∃ f : Fin 64 → Tape, r = List.ofFn f := by
      refine ⟨fun i => r[i.val]'(by omega), ?_⟩
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hl
      · intro i _ hi
        rw [List.getElem_ofFn]
    obtain ⟨f, rfl⟩ := he
    rw [List.forall_mem_ofFn_iff] at hw
    choose x hx using fun i => (word_iff _ _).mp (hw i)
    exact ⟨x, congrArg List.ofFn (funext hx)⟩
  · rintro ⟨x, rfl⟩
    rw [block, List.length_ofFn, List.forall_mem_ofFn_iff]
    exact ⟨rfl, fun _ => List.length_ofFn⟩

/-- Verify the outer equations on a well-formed output block followed by a padding word. -/
def outerOk (p : Tape × (ℕ × ℕ × List Tape) × (List Tape × Tape)) :=
  shape (p.2.1.1, p.2.2.1) && decide (p.2.2.2.length = p.2.1.2.1) &&
    zeroTest (p.2.2.1.flatten ++ p.2.2.2, p.2.1.2.2)

/-- The outer shape and affine tests together are raw polynomial time. -/
theorem raw_outerOk : PolyRaw outerOk := by
  have a : PolyRaw (fun p : Tape × (ℕ × ℕ × List Tape) × (List Tape × Tape) => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have w : PolyRaw (fun p : Tape × (ℕ × ℕ × List Tape) × (List Tape × Tape) => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have y := w.comp PolyRaw.fst
  have v := w.comp PolyRaw.snd
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (((a.comp PolyRaw.fst).pair y).comp raw_shape)
    (((v.comp PolyRaw.length).pair ((a.comp PolyRaw.snd).comp PolyRaw.fst)).comp PolyRaw.natEq))
    ((((y.comp PolyRaw.flatten).append v).pair ((a.comp PolyRaw.snd).comp PolyRaw.snd)).comp
      raw_zeroTest)

/-- All padding bits at or beyond `k` vanish, and the shared branch has 64 bits. -/
def levelOk (p : Outer × ℕ × Tape) :=
  decide (p.2.2.length = 64) && p.1.2.2.zipIdx.all fun z => decide (z.2 < p.2.1) || !z.1

/-- The padding and branch-length check is raw polynomial time. -/
theorem raw_levelOk : PolyRaw levelOk := by
  have v : PolyRaw (fun p : Outer × ℕ × Tape => p.1.2.2.zipIdx) :=
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.zipIdx
  have hv := PolyRaw.all_comp (p := fun p z => decide (z.2 < p.2.1) || !z.1) v
    (PolyRaw.boolOp (fun b c => b || !c)
      (((PolyRaw.snd.comp PolyRaw.snd).pair ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst)).comp
        PolyRaw.natLt) (PolyRaw.snd.comp PolyRaw.fst))
  exact PolyRaw.boolOp (· && ·) ((((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.length).pair
    (PolyRaw.const 64)).comp PolyRaw.natEq) hv

/-- Compute one answer per zipped branch bit and mask, using the same slot description
and input throughout. Two lists of length 64 give 64 answers. -/
def answers (run : Run) (p : Inner × Tape × List Tape) :=
  (p.1.2.zip p.2.2).map fun z => run (p.2.1, p.1.1.1, z)

private theorem raw_answers {run : Run} (hr : PolyRaw run) : PolyRaw (answers run) := by
  have hz : PolyRaw (fun p : Inner × Tape × List Tape => p.1.2.zip p.2.2) :=
    (((PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd))).comp PolyRaw.zip
  have hx : PolyRaw (fun p : Inner × Tape × List Tape => p.1.1.1) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst
  exact PolyRaw.listMap (f := fun p z => run (p.2.1, p.1.1.1, z)) hz
    ((((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst).pair
      ((PolyRaw.fst.comp hx).pair PolyRaw.snd)).comp hr)

/-- Check that the seed is of the right shape, satisfies the inner equations, and maps to
the supplied block of answers. -/
def innerOk (run : Run) (p : Inner × (ℕ × Tape × List Tape) × List Tape) :=
  shape (p.2.1.1, p.2.2) && zeroTest (p.2.2.flatten, p.2.1.2.2) &&
    decide (answers run (p.1, p.2.1.2.1, p.2.2) = p.1.1.2.1)

/-- A raw polynomial-time probe gives a raw polynomial-time inner preimage check. -/
theorem raw_innerOk {run : Run} (hr : PolyRaw run) : PolyRaw (innerOk run) := by
  have a : PolyRaw (fun p : Inner × (ℕ × Tape × List Tape) × List Tape => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have w : PolyRaw (fun p : Inner × (ℕ × Tape × List Tape) × List Tape => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have key := (a.comp PolyRaw.snd).comp PolyRaw.fst
  have h := (PolyRaw.fst.pair (key.pair w)).comp (raw_answers hr)
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (((a.comp PolyRaw.fst).pair w).comp raw_shape)
    (((w.comp PolyRaw.flatten).pair ((a.comp PolyRaw.snd).comp PolyRaw.snd)).comp raw_zeroTest))
    (PolyRaw.decide_eq h (((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.fst))

variable {n t m d k : ℕ}

/-- Output block and padded rank representing a point of the projection. -/
def point (z : (Fin 64 → Word m) × Word (64 * t)) : List Tape × Tape :=
  (block z.1, List.ofFn z.2)

/-- The outer field checks exactly the points whose prescribed affine image is zero. -/
theorem outer_iff (h : Seed (64 * m + 64 * t) k) (x : Tape) (w : List Tape × Tape) :
    outerOk (x, (m, 64 * t, matrixTape h), w) ↔
      ∃ z : (Fin 64 → Word m) × Word (64 * t), w = point z ∧ eval h (paddedRows z) = 0 := by
  simp only [outerOk, Bool.and_eq_true, shape_iff, decide_eq_true_eq, word_iff]
  rcases w with ⟨y, v⟩
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ht⟩
    dsimp at ha hb ht
    subst y v
    refine ⟨(a,b), rfl, (zeroTest_iff _ _).mp ?_⟩
    rwa [tape_paddedRows]
  · rintro ⟨⟨a,b⟩, he, ht⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, ?_⟩
    have hh := (zeroTest_iff _ _).mpr ht
    rwa [tape_paddedRows] at hh

/-- The level check allows precisely the branch words of length 64 when the padding is
canonical at `k`. -/
theorem level_iff (x : Tape) (y : List Tape) (v : Word d) (k : ℕ) (w : Tape) :
    levelOk ((x, y, List.ofFn v), k, w) ↔ ∃ b : Word 64, w = List.ofFn b ∧ Padded v k := by
  have hidx : (List.ofFn v).zipIdx = List.ofFn fun i => (v i, i.val) := by
    apply List.ext_getElem <;> simp
  simp only [levelOk, Bool.and_eq_true, decide_eq_true_eq, word_iff, hidx, List.all_eq_true,
    List.forall_mem_ofFn_iff, Bool.or_eq_true, Bool.not_eq_true', Padded]
  simp only [← not_le, or_iff_not_imp_left, not_not, exists_and_right]

/-- Suppose `run` with advice `a` computes the encoded value of `f` on every encoded `n`-bit
input, branch bit and encoded `t`-bit word. For any seed `h` from `64 * t` to `k` bits, input
`x`, block `y` of 64 `m`-bit outputs, padding tape `v` and 64-bit branch word `b`, the inner
check accepts `w` exactly when there exists a block `r` of 64 `t`-bit words with `w = block r`,
`copies (f x) b r = y` and `eval h (rows r) = 0`. -/
theorem inner_iff {run : Run} (a : Tape) (f : Word n → Bool → Word t → Word m)
    (hr : ∀ x b r, run (a, List.ofFn x, b, List.ofFn r) = List.ofFn (f x b r))
    (h : Seed (64 * t) k) (x : Word n) (y : Fin 64 → Word m) (v : Tape) (b : Word 64)
    (w : List Tape) :
    innerOk run (((List.ofFn x, block y, v), List.ofFn b), (t, a, matrixTape h), w) ↔
      ∃ r : Fin 64 → Word t, w = block r ∧ r ∈ fiber (copies (f x) b) y ∧ eval h (rows r) = 0 := by
  have ha (r : Fin 64 → Word t) :
      answers run (((List.ofFn x, block y, v), List.ofFn b), a, block r) =
        block (copies (f x) b r) := by
    unfold answers block
    rw [zip_words, List.map_ofFn]
    apply congrArg List.ofFn
    exact funext fun i => hr _ _ _
  have hi (u z : Fin 64 → Word m) : block u = block z ↔ u = z := by
    simp only [block, List.ofFn_inj, funext_iff]
  simp only [innerOk, Bool.and_eq_true, shape_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨r, rfl⟩, hv⟩, he⟩
    rw [ha, hi] at he
    exact ⟨r, rfl, by simp [fiber, he], (zeroTest_iff _ _).mp (by rwa [tape_rows])⟩
  · rintro ⟨r, rfl, he, hv⟩
    have hy : copies (f x) b r = y := by simpa [fiber] using he
    rw [ha, hi]
    exact ⟨⟨⟨r, rfl⟩, by rw [← tape_rows, zeroTest_iff]; exact hv⟩, hy⟩

end Cslib.Complexity.AndCompression
