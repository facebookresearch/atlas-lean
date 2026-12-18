/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.GridStages
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-!
# A polynomial-time machine for the framing stage

The last stage of the grid-matrix emitter turns a unary count `n` followed by bits `bs` into
`frameEntries n bs`, the canonical encoding of the pair of `n` and the list of entries `1` (for
`true`) and `0` (for `false`).

The machine reads the unary prefix into a counter, translates every further bit into the
self-delimiting block of its entry onto a buffer, reverses the buffer onto the output, and puts
the self-delimiting binary code of the counter on top with the unary-to-binary converter
`Cslib.Complexity.PolynomialEncoding.UnaryNat`.

## Main results

* `Grid.frameMap`: the total function computed by the machine.
* `Grid.frameMap_unary_append`: `frameMap (unary n ++ bs) = frameEntries n bs`.
* `Grid.isPolyTime_frameMap`: `frameMap` is polynomial-time computable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier Cslib.Complexity.PolynomialEncoding
open Computability (encodeNat)

/-! ### The function -/

-- **Splitting off a unary prefix.** For a bit list $x$, the pair of the number of leading `true`
-- bits of $x$ and the bits of $x$ after its first `false`; when $x$ has no `false`, the pair of the
-- length of $x$ and the empty list.
def splitUnary : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: x => (0, x)
  | true :: x => ((splitUnary x).1 + 1, (splitUnary x).2)

theorem splitUnary_unary_append (n : ℕ) (bs : List Bool) :
    splitUnary (unary n ++ bs) = (n, bs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : unary (n + 1) ++ bs = true :: (unary n ++ bs) := by
      simp [unary, List.replicate_succ]
    rw [h, splitUnary, ih]

theorem splitUnary_length_le (x : List Bool) :
    (splitUnary x).1 + (splitUnary x).2.length ≤ x.length := by
  induction x with
  | nil => simp [splitUnary]
  | cons b x ih =>
    cases b with
    | false => simp only [splitUnary, List.length_cons]; omega
    | true => simp only [splitUnary, List.length_cons]; omega

-- **Entry block of a bit.** The bit list `[true, true, false]` for `true` and `[false]` for
-- `false`.
def entryBlock (b : Bool) : List Bool := if b then [true, true, false] else [false]

-- **Entry blocks of a bit list.** The concatenation, in order, of the entry blocks `entryBlock b`
-- of the bits `b` of the list.
def entryBits (bs : List Bool) : List Bool := bs.flatMap entryBlock

theorem frameEntries_eq (n : ℕ) (bs : List Bool) :
    frameEntries n bs = delimit (encodeNat n) ++ entryBits bs := by
  unfold frameEntries
  change delimit (encodeNat n) ++
      (((bs.map fun b => if b then (1 : ℕ) else 0).map bitEncode).map delimit).flatten = _
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, entryBits, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases b <;> rfl

/-- **The framing map.** Write bits as $1$ (true) and $0$ (false). For a bit list $x$, let $n$
be the number of leading $1$s of $x$ and $y$ the part of $x$ after its first $0$ ($y$ is empty
when $x$ has no $0$). The framing map sends $x$ to the self-delimiting block of the binary code of
$n$ (least significant bit first), followed by the block $110$ for each $1$ and the block $0$ for
each $0$ of $y$, in order. -/
def frameMap (x : List Bool) : List Bool :=
  delimit (encodeNat (splitUnary x).1) ++ entryBits (splitUnary x).2

/-- **The framing map on its intended inputs.** For every $n \in \mathbb{N}$ and bit list $b$,
the framing map sends $1^n 0 \, b$ ($n$ in unary, then $b$) to the canonical bitstring encoding of
the pair of $n$ and the list of natural numbers obtained from $b$ by writing $1$ for each true bit
and $0$ for each false bit. -/
theorem frameMap_unary_append (n : ℕ) (bs : List Bool) :
    frameMap (unary n ++ bs) = frameEntries n bs := by
  rw [frameMap, splitUnary_unary_append, frameEntries_eq]

/-! ### The machine -/

namespace FrameMachine

-- **Labels of the framing machine:** `read` (reading the unary prefix), `trans` (translating the
-- bits), `move` (moving the buffer onto the output), `code l` for each label `l` of the
-- unary-to-binary converter, and `done` (the halt).
inductive Lab | read | trans | move | code (l : UnaryNat.Lab) | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.read, .trans, .move, .done} ∪ Finset.univ.image Lab.code
  complete l := by cases l <;> simp

-- **Converter labels inside the framing machine.** The converter's label `done` is sent to `done`
-- and every other converter label `l` to `code l`.
def codeLabel : UnaryNat.Lab → Lab
  | .done => .done
  | l => .code l

-- **The framing machine.** The program on the stacks `EmitSS.K`, with the input on `X`, a unary
-- counter on `A`, a buffer on `Y` and the output on `O`. At `read` it pops `X` and pushes a counter
-- unit on `A` for each `true`, going to `trans` once it pops another symbol or finds `X` empty; at
-- `trans` it pops each bit of `X` and pushes its entry block, reversed, onto `Y`; at `move` it
-- moves `Y` symbol by symbol onto `O`; then it runs the unary-to-binary converter (`code`) and
-- halts at `done`.
def prog : Lab → TM2.Stmt EmitSS.Γ Lab Bool
  | .read =>
    .pop .X (fun _ o => EmitSS.isT o) <| .branch id
      (.push .A (fun _ => EmitSS.U) <| .goto fun _ => .read)
      (.goto fun _ => .trans)
  | .trans =>
    .peek .X (fun _ o => isBit Sym.bit? o) <| .branch id
      (.pop .X (fun _ o => bitOf Sym.bit? o) <| .branch id
        (.push .Y (fun _ => Sym.bit true) <| .push .Y (fun _ => Sym.bit true) <|
          .push .Y (fun _ => Sym.bit false) <| .goto fun _ => .trans)
        (.push .Y (fun _ => Sym.bit false) <| .goto fun _ => .trans))
      (.goto fun _ => .move)
  | .move => moveB .Y .O Sym.bit? id .move (.code (.emit .hv))
  | .code l => mapS UnaryNat.embedding codeLabel (UnaryNat.prog true l)
  | .done => .halt

private theorem code_ok : Embeds UnaryNat.embedding codeLabel (UnaryNat.prog true) prog := by
  intro l; left; cases l <;> rfl

-- **Reversed entry block.** The entry block of a bit, as symbols `Sym.bit`, reversed.
def revBlock (b : Bool) : List Sym := ((entryBlock b).map Sym.bit).reverse

private theorem read_run : ∀ (x : List Bool) (a : ℕ) (v : Bool) (S : ∀ k, List (EmitSS.Γ k)),
    S .X = x.map Sym.bit → S .A = cnt EmitSS.U a →
    ∃ v' S', Run prog ((splitUnary x).1 + 1) ⟨some .read, v, S⟩ ⟨some .trans, v', S'⟩ ∧
      S' .X = (splitUnary x).2.map Sym.bit ∧ S' .A = cnt EmitSS.U (a + (splitUnary x).1) ∧
      ∀ k, k ≠ .X → k ≠ .A → S' k = S k := by
  intro x
  induction x with
  | nil =>
    intro a v S hX hA
    refine ⟨false, update S .X [], Run.single ?_, by simp [splitUnary],
      by simpa [splitUnary] using hA,
      fun k hk _ => by simp [hk]⟩
    simp [prog, TM2.stepAux, hX, EmitSS.isT]
  | cons b y ih =>
    intro a v S hX hA
    cases b with
    | false =>
      refine ⟨false, update S .X (y.map Sym.bit), Run.single ?_, by simp [splitUnary],
        by simpa [splitUnary] using hA, fun k hk _ => by simp [hk]⟩
      simp [prog, TM2.stepAux, hX, EmitSS.isT]
    | true =>
      let S₁ := update (update S .X (y.map Sym.bit)) .A (EmitSS.U :: S .A)
      have h₁ : Run prog 1 ⟨some .read, v, S⟩ ⟨some .read, true, S₁⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, hX, EmitSS.isT, S₁]
      obtain ⟨v', S', r, hx, ha, hf⟩ := ih (a + 1) true S₁ (by simp [S₁])
        (by simp [S₁, hA, cnt_succ])
      refine ⟨v', S', (h₁.trans r).of_eq (by simp [splitUnary]; omega), by simpa [splitUnary]
        using hx, ?_, fun k hkx hka => ?_⟩
      · rw [ha]; simp [splitUnary]; omega
      · rw [hf k hkx hka]; simp [S₁, hkx, hka]

private theorem trans_run : ∀ (bs : List Bool) (v : Bool) (S : ∀ k, List (EmitSS.Γ k)),
    S .X = bs.map Sym.bit →
    ∃ v' S', Run prog (bs.length + 1) ⟨some .trans, v, S⟩ ⟨some .move, v', S'⟩ ∧
      S' .X = [] ∧ S' .Y = ((entryBits bs).map Sym.bit).reverse ++ S .Y ∧
      ∀ k, k ≠ .X → k ≠ .Y → S' k = S k := by
  intro bs
  induction bs with
  | nil =>
    intro v S hX
    refine ⟨false, S, Run.single ?_, hX, by simp [entryBits], fun _ _ _ => rfl⟩
    simp [prog, TM2.stepAux, hX, isBit]
  | cons b bs ih =>
    intro v S hX
    let S₁ := update (update S .X (bs.map Sym.bit)) .Y (revBlock b ++ S .Y)
    have h₁ : Run prog 1 ⟨some .trans, v, S⟩ ⟨some .trans, b, S₁⟩ := by
      apply Run.single
      cases b <;> simp [prog, TM2.stepAux, hX, isBit, bitOf, Sym.bit?, S₁, revBlock, entryBlock]
    obtain ⟨v', S', r, hx, hy, hf⟩ := ih b S₁ (by simp [S₁])
    refine ⟨v', S', (h₁.trans r).of_eq (by simp; omega), hx, ?_, fun k hkx hky => ?_⟩
    · rw [hy]
      simp [S₁, revBlock, entryBits, List.flatMap_cons]
    · rw [hf k hkx hky]; simp [S₁, hkx, hky]

-- **Initial stacks.** The bits of $x$, as symbols `Sym.bit`, on the input stack `X`; every other
-- stack is empty.
def init (x : List Bool) : ∀ k, List (EmitSS.Γ k) :=
  update (fun _ => []) EmitSS.K.X (x.map Sym.bit)

private theorem total (x : List Bool) :
    ∃ v S, RunLe prog (713 * x.length + 307) ⟨some .read, false, init x⟩
      ⟨some .done, v, S⟩ ∧ S .O = frameMap x := by
  set n := (splitUnary x).1
  set bs := (splitUnary x).2
  have hlen : n + bs.length ≤ x.length := splitUnary_length_le x
  obtain ⟨v₁, S₁, r₁, x₁, a₁, f₁⟩ := read_run x 0 false (init x) (by simp [init]) (by simp [init])
  obtain ⟨v₂, S₂, r₂, x₂, y₂, f₂⟩ := trans_run bs v₁ S₁ x₁
  have hy₁ : S₁ .Y = [] := by rw [f₁ _ (by decide) (by decide)]; simp [init]
  set e := entryBits bs
  obtain ⟨v₃, S₃, r₃, y₃, o₃, f₃⟩ := moveB_run (M := prog) (a := EmitSS.K.Y) (b := .O)
    (d := Sym.bit?) (g := id) (self := .move) (next := .code (.emit .hv)) rfl (by decide)
    e.reverse (e.map Sym.bit).reverse [] v₂ S₂ (by simp [y₂, hy₁])
    (by simp [IsBitBlock, List.map_reverse, List.map_map, Function.comp_def, Sym.bit?]) rfl
  have hO₂ : S₂ .O = [] := by
    rw [f₂ _ (by decide) (by decide), f₁ _ (by decide) (by decide)]; simp [init]
  have hO₃ : S₃ .O = e := by simp [o₃, hO₂]
  have hA₃ : S₃ .A = cnt EmitSS.U n := by
    rw [f₃ _ (by decide) (by decide), f₂ _ (by decide) (by decide), a₁]; simp [n]
  have hH₃ : S₃ .H = [] := by
    rw [f₃ _ (by decide) (by decide), f₂ _ (by decide) (by decide),
      f₁ _ (by decide) (by decide)]; simp [init]
  have hT₃ : S₃ .T = [] := by
    rw [f₃ _ (by decide) (by decide), f₂ _ (by decide) (by decide),
      f₁ _ (by decide) (by decide)]; simp [init]
  obtain ⟨U, rU, oU, -⟩ := UnaryNat.run_framed n e v₃ S₃ hA₃ hH₃ hT₃ hO₃
  have hag : Agree UnaryNat.embedding S₃ S₃ := by
    intro k
    change S₃ k = (S₃ k).map id
    simp
  obtain ⟨T, rT, aT, -⟩ := runLe_embed codeLabel code_ok rU hag
  have hTO : T .O = U .O := by
    have h := aT .O
    change T .O = (U .O).map id at h
    simpa using h
  have he : e.length ≤ 3 * bs.length := by
    simp only [e, entryBits, List.length_flatMap]
    have : ∀ b, (entryBlock b).length ≤ 3 := fun b => by cases b <;> simp [entryBlock]
    calc (bs.map fun b => (entryBlock b).length).sum ≤ (bs.map fun _ => 3).sum :=
          List.sum_le_sum (fun b _ => this b)
      _ = 3 * bs.length := by simp [mul_comm]
  refine ⟨false, T, ((((r₁.trans r₂).trans r₃).le le_rfl).trans rT).mono ?_, ?_⟩
  · simp only [List.length_reverse]
    omega
  · rw [hTO, oU]
    rfl

-- **The framing machine as a host component:** the stacks `EmitSS.K` with alphabets `EmitSS.Γ`, the
-- labels `Lab`, the program `prog`, and the list of all fifteen stacks.
abbrev component : Host.Comp where
  K := EmitSS.K
  Γ := EmitSS.Γ
  finΓ k := by cases k <;> infer_instance
  L := Lab
  prog := prog
  ks := [.X, .O, .A, .H, .N, .M, .C, .S1, .S2, .Y, .Z, .T, .L, .R, .Rt]
  ks_nodup := by decide
  mem_ks k := by cases k <;> simp

end FrameMachine

open FrameMachine in
/-- **The framing map is polynomial-time computable.** The framing map, from bit lists to bit
lists, is polynomial-time computable for the canonical bitstring encodings. -/
theorem isPolyTime_frameMap : ComplexityTheory.IsPolyTime frameMap := by
  apply Host.isPolyTime_reduction (c := FrameMachine.component)
    (cX := EmitSS.K.X) (cO := EmitSS.K.O) (gX := Sym.bit)
    (start := Lab.read) (done := Lab.done)
    (Equiv.refl Bool) frameMap
    (Polynomial.C 713 * Polynomial.X + Polynomial.C 307) rfl
  intro x
  obtain ⟨v, S, hr, ho⟩ := total x
  refine ⟨v, S, ?_, ?_⟩
  · simpa [init] using hr
  · simpa using ho

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
