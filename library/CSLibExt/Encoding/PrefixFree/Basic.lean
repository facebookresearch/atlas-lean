/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Prefix_Free_Code_Combinators/Prefix_Free_Code_Combinators.thy` (Archive of Formal
Proofs, entry `Prefix_Free_Code_Combinators`,
https://www.isa-afp.org/entries/Prefix_Free_Code_Combinators.html):
Copyright (c) Emin Karayel. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Emin Karayel
-/

module

public import CSLibExt.Encoding.ExpGolomb
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Option.NAry
public import MathlibExt.InformationTheory.PrefixFree
import Mathlib.Tactic.Ring

/-!
# Partial prefix-free codes and their combinators

A `PartialCode α` gives some values of `α` a binary codeword and gives the rest none.
`IsEncoding` says that the codewords it does give are prefix-free; the first theorem below
identifies this with `MathlibExt.InformationTheory.IsPrefixFree` applied to the values that
have a codeword, so the partial notion extends the existing total one rather than replacing
it. Bit counts live in `ℕ∞`, with `⊤` for a missing codeword. That choice keeps every count
in this development an exact equation, including for values outside a code's domain.

One concatenation principle carries the combinators. If the first-component code is an
encoding and each second-component code is one where the first component is
encodable, then concatenating the two codewords is prefix-free, because comparable
concatenations have comparable first codewords. The file states this for dependent pairs
(`sigma`) and derives dependent and ordinary products from it, alongside restriction and
composition with a map that's injective where it needs to be.

## Main definitions

* `PartialCode`, `IsEncoding` and `bitCount`: partial binary codes, prefix-freeness on the
  domain, and exact extended-natural bit counts.
* `total`, `restrict`, `comp`, `sigma`, `dependentProd` and `prod`: the combinators.
* `boundedNatCode`, `unaryNatCode`, `expGolombCode`, `eliasGammaCode` and `intCode`: the
  primitive number codes. Bounded naturals reuse `Nat.toBitsBE`, and the natural-number code
  is the existing `ExpGolomb.encodeUnsigned`, so its decoder applies unchanged.

## Main results

* `isEncoding_iff_isPrefixFree_domain` and `isEncoding_total_iff`: the bridges to
  `MathlibExt.InformationTheory.IsPrefixFree`.
* `IsEncoding.sigma`, `IsEncoding.dependentProd`, `IsEncoding.prod`, `IsEncoding.comp` and
  `IsEncoding.restrict_comp`: every combinator preserves prefix-freeness.
* The `bitCount_` equations: each combinator and primitive code has its exact count stated
  next to its prefix-freeness theorem.

Lists, finitely supported functions and finite sets are in
`CSLibExt.Encoding.PrefixFree.Collections`. A Huffman tree enters the same framework in
`CSLibExt.Algorithms.Lean.Greedy.HuffmanCombinators`.
-/

@[expose] public section

namespace Cslib.Encoding.PrefixFree

open MathlibExt.InformationTheory (IsPrefixFree)

variable {α β : Type*} {δ : α → Type*}

/-- A partial binary code: each value gets a codeword or no codeword at all. -/
abbrev PartialCode (α : Type*) := α → Option (List Bool)

/-- A partial code is an encoding when no codeword it assigns is a prefix of the codeword of
a different value. Values without a codeword impose no condition. -/
def IsEncoding (e : PartialCode α) : Prop :=
  ∀ ⦃x y : α⦄ ⦃w v : List Bool⦄, e x = some w → e y = some v → w <+: v → x = y

/-- A partial code is an encoding exactly when its restriction to the values that have a
codeword is prefix-free in the sense of `MathlibExt.InformationTheory.IsPrefixFree`. -/
theorem isEncoding_iff_isPrefixFree_domain {e : PartialCode α} :
    IsEncoding e ↔
      IsPrefixFree fun x : {x // (e x).isSome} => (e x.1).get x.2 := by
  constructor
  · intro h x y hne hp
    exact hne (Subtype.ext (h (Option.some_get _).symm (Option.some_get _).symm hp))
  · intro h x y w v hx hy hp
    have hx' : (e x).isSome := by rw [hx]; rfl
    have hy' : (e y).isSome := by rw [hy]; rfl
    have hxy : (⟨x, hx'⟩ : {x // (e x).isSome}) = ⟨y, hy'⟩ :=
      h.eq_of_isPrefix (by simpa [hx, hy] using hp)
    exact congrArg Subtype.val hxy

/-- An encoding assigns different codewords to different encodable values. -/
theorem IsEncoding.injOn {e : PartialCode α} (h : IsEncoding e) :
    Set.InjOn e {x | (e x).isSome} := by
  intro x hx y _ hxy
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
  exact h hw (hxy ▸ hw) ⟨[], by simp⟩

/-- The code that encodes nothing is an encoding. -/
theorem isEncoding_const_none : IsEncoding fun _ : α => none := by
  intro x y w v hx
  simp at hx

/-- The number of bits in a codeword, with a missing codeword costing `⊤`. -/
def bitCount : Option (List Bool) → ℕ∞
  | none => ⊤
  | some w => w.length

/-- A missing codeword costs `⊤` bits. -/
@[simp]
theorem bitCount_none : bitCount none = ⊤ := rfl

/-- A present codeword costs its length. -/
@[simp]
theorem bitCount_some (w : List Bool) : bitCount (some w) = w.length := rfl

/-- A bit count is `⊤` exactly for a missing codeword. -/
theorem bitCount_eq_top_iff {o : Option (List Bool)} : bitCount o = ⊤ ↔ o = none := by
  cases o <;> simp

/-- A bit count is finite exactly for a present codeword. -/
theorem bitCount_lt_top_iff {o : Option (List Bool)} : bitCount o < ⊤ ↔ o.isSome := by
  cases o <;> simp

/-- Concatenating two optional codewords adds their bit counts. In particular, the sum is
`⊤` as soon as either part is missing. -/
@[simp]
theorem bitCount_append (o p : Option (List Bool)) :
    bitCount (Option.map₂ (· ++ ·) o p) = bitCount o + bitCount p := by
  cases o <;> cases p <;> simp

/-- Comparable concatenations starting with codewords of an encoding start with the same
codeword, and their tails stay comparable. This is the one principle behind the product and
list codes: prefix-freeness identifies the first values, hence their codewords, and
cancelling that common codeword leaves the tails. -/
theorem IsEncoding.eq_of_append_isPrefix {e : PartialCode α} (h : IsEncoding e)
    {x y : α} {w₁ w₂ v₁ v₂ : List Bool} (hx : e x = some w₁) (hy : e y = some v₁)
    (hp : w₁ ++ w₂ <+: v₁ ++ v₂) : x = y ∧ w₂ <+: v₂ := by
  have hcmp := List.prefix_or_prefix_of_prefix ((List.prefix_append w₁ w₂).trans hp)
    (List.prefix_append v₁ v₂)
  have hxy : x = y := hcmp.elim (fun hpre => h hx hy hpre) (fun hpre => (h hy hx hpre).symm)
  subst hxy
  have hwv : w₁ = v₁ := Option.some.inj (hx.symm.trans hy)
  subst hwv
  exact ⟨rfl, (List.prefix_append_right_inj w₁).mp hp⟩

/-! ## Total codes, restriction and composition -/

/-- A total assignment of codewords, seen as a partial code that never fails. -/
def total (c : α → List Bool) : PartialCode α := fun x => some (c x)

/-- A total code assigns its given codeword to every value. -/
theorem total_apply (c : α → List Bool) (x : α) : total c x = some (c x) := rfl

/-- A total code is an encoding exactly when the underlying assignment of codewords is
prefix-free. -/
theorem isEncoding_total_iff {c : α → List Bool} :
    IsEncoding (total c) ↔ IsPrefixFree c := by
  constructor
  · intro h x y hne hp
    exact hne (h rfl rfl hp)
  · intro h x y w v hx hy hp
    simp only [total_apply, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact h.eq_of_isPrefix hp

/-- A total code costs the length of its codeword. -/
@[simp]
theorem bitCount_total (c : α → List Bool) (x : α) :
    bitCount (total c x) = (c x).length := rfl

/-- The restriction of a code to the values satisfying `p`: other values lose their
codeword, whether or not they had one. -/
def restrict (e : PartialCode α) (p : α → Prop) [DecidablePred p] : PartialCode α :=
  fun x => if p x then e x else none

/-- A restricted code keeps the codeword on `p` and has none off `p`. -/
@[simp]
theorem restrict_apply (e : PartialCode α) (p : α → Prop) [DecidablePred p] (x : α) :
    restrict e p x = if p x then e x else none := rfl

/-- Restricting an encoding keeps it an encoding. -/
theorem IsEncoding.restrict {e : PartialCode α} {p : α → Prop} [DecidablePred p]
    (h : IsEncoding e) : IsEncoding (restrict e p) := by
  intro x y w v hx hy hp
  by_cases hpx : p x <;> by_cases hpy : p y <;>
    simp only [restrict_apply, hpx, hpy, ↓reduceIte, reduceCtorEq] at hx hy
  exact h hx hy hp

/-- A restricted code keeps its bit count on `p` and costs `⊤` off `p`. -/
theorem bitCount_restrict (e : PartialCode α) (p : α → Prop) [DecidablePred p] (x : α) :
    bitCount (restrict e p x) = if p x then bitCount (e x) else ⊤ := by
  by_cases h : p x <;> simp [h]

/-- A code for `β` pulled back along a map into `β`. -/
def comp (e : PartialCode β) (g : α → β) : PartialCode α := fun x => e (g x)

/-- A pulled-back code encodes a value by encoding its image. -/
@[simp]
theorem comp_apply (e : PartialCode β) (g : α → β) (x : α) : comp e g x = e (g x) := rfl

/-- Pulling an encoding back along a map keeps it an encoding as soon as the map is
injective on the values whose image is encodable. Injectivity elsewhere isn't needed,
because those values have no codeword to compare. -/
theorem IsEncoding.comp {e : PartialCode β} {g : α → β} (h : IsEncoding e)
    (hg : Set.InjOn g {x | (e (g x)).isSome}) : IsEncoding (comp e g) := by
  intro x y w v hx hy hp
  simp only [comp_apply] at hx hy
  exact hg (by simp [hx]) (by simp [hy]) (h hx hy hp)

/-- Pulling an encoding back along an injective map keeps it an encoding. -/
theorem IsEncoding.comp_of_injective {e : PartialCode β} {g : α → β} (h : IsEncoding e)
    (hg : Function.Injective g) : IsEncoding (PrefixFree.comp e g) :=
  h.comp hg.injOn

/-- The guarded form of composition: if `g` is injective on `p`, then encoding the image
under `g` on `p`, and nothing off `p`, is an encoding. -/
theorem IsEncoding.restrict_comp {e : PartialCode β} {g : α → β} {p : α → Prop}
    [DecidablePred p] (h : IsEncoding e) (hg : Set.InjOn g {x | p x}) :
    IsEncoding (PrefixFree.restrict (PrefixFree.comp e g) p) := by
  intro x y w v hx hy hp
  by_cases hpx : p x <;> by_cases hpy : p y <;>
    simp only [restrict_apply, comp_apply, hpx, hpy, ↓reduceIte, reduceCtorEq] at hx hy
  exact hg hpx hpy (h hx hy hp)

/-- Composition doesn't change bit counts. -/
@[simp]
theorem bitCount_comp (e : PartialCode β) (g : α → β) (x : α) :
    bitCount (comp e g x) = bitCount (e (g x)) := rfl

/-! ## Dependent pairs and products -/

/-- The dependent-pair code: a pair gets the concatenation of the codeword of its first
component with the codeword that the corresponding second-component code gives its second
component, and it gets none when either part is missing. -/
def sigma (e : PartialCode α) (f : ∀ a, PartialCode (δ a)) : PartialCode (Sigma δ) :=
  fun x => Option.map₂ (· ++ ·) (e x.1) (f x.1 x.2)

/-- A dependent pair's codeword is the concatenation of its two parts. -/
theorem sigma_apply (e : PartialCode α) (f : ∀ a, PartialCode (δ a)) (x : Sigma δ) :
    sigma e f x = Option.map₂ (· ++ ·) (e x.1) (f x.1 x.2) := rfl

/-- Concatenation preserves prefix-freeness for dependent pairs, by
`IsEncoding.eq_of_append_isPrefix`. The second-component code at `a` only has to be an
encoding when `a` itself is encodable. -/
theorem IsEncoding.sigma {e : PartialCode α} {f : ∀ a, PartialCode (δ a)}
    (h : IsEncoding e) (hf : ∀ a, (e a).isSome → IsEncoding (f a)) :
    IsEncoding (sigma e f) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ w v hx hy hp
  obtain ⟨w₁, w₂, hw₁, hw₂, rfl⟩ := Option.map₂_eq_some_iff.mp hx
  obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := Option.map₂_eq_some_iff.mp hy
  rw [Option.mem_def] at hw₁ hw₂ hv₁ hv₂
  obtain ⟨hab, hp₂⟩ := h.eq_of_append_isPrefix hw₁ hv₁ hp
  subst hab
  have hxy : x = y := hf a (by rw [hw₁]; rfl) hw₂ hv₂ hp₂
  subst hxy
  rfl

/-- A dependent pair costs the sum of its two parts. -/
@[simp]
theorem bitCount_sigma (e : PartialCode α) (f : ∀ a, PartialCode (δ a)) (x : Sigma δ) :
    bitCount (sigma e f x) = bitCount (e x.1) + bitCount (f x.1 x.2) :=
  bitCount_append _ _

/-- The dependent-product code for `α × β`, where the second-component code may depend on
the first component even though the second type doesn't. This is the form the collections
use, since a list's length decides which fixed-length code reads the list. -/
def dependentProd (e : PartialCode α) (f : α → PartialCode β) : PartialCode (α × β) :=
  comp (sigma e f) fun x => ⟨x.1, x.2⟩

/-- A dependent product's codeword is the concatenation of its two parts. -/
theorem dependentProd_apply (e : PartialCode α) (f : α → PartialCode β) (x : α × β) :
    dependentProd e f x = Option.map₂ (· ++ ·) (e x.1) (f x.1 x.2) := rfl

/-- Concatenation preserves prefix-freeness for dependent products, again needing the
second-component code at `a` only when `a` is encodable. -/
theorem IsEncoding.dependentProd {e : PartialCode α} {f : α → PartialCode β}
    (h : IsEncoding e) (hf : ∀ a, (e a).isSome → IsEncoding (f a)) :
    IsEncoding (dependentProd e f) := by
  refine (h.sigma hf).comp_of_injective ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ hxy
  simp only [Sigma.mk.inj_iff] at hxy
  obtain ⟨rfl, hxy⟩ := hxy
  simpa using hxy

/-- A dependent product costs the sum of its two parts. -/
@[simp]
theorem bitCount_dependentProd (e : PartialCode α) (f : α → PartialCode β) (x : α × β) :
    bitCount (dependentProd e f x) = bitCount (e x.1) + bitCount (f x.1 x.2) :=
  bitCount_append _ _

/-- The product of two codes, by concatenation. -/
def prod (e : PartialCode α) (f : PartialCode β) : PartialCode (α × β) :=
  dependentProd e fun _ => f

/-- A product's codeword is the concatenation of its two parts. -/
theorem prod_apply (e : PartialCode α) (f : PartialCode β) (x : α × β) :
    prod e f x = Option.map₂ (· ++ ·) (e x.1) (f x.2) := rfl

/-- The product of two encodings is an encoding. -/
theorem IsEncoding.prod {e : PartialCode α} {f : PartialCode β}
    (h : IsEncoding e) (hf : IsEncoding f) : IsEncoding (prod e f) :=
  h.dependentProd fun _ _ => hf

/-- A product costs the sum of its two parts. -/
@[simp]
theorem bitCount_prod (e : PartialCode α) (f : PartialCode β) (x : α × β) :
    bitCount (prod e f x) = bitCount (e x.1) + bitCount (f x.2) :=
  bitCount_append _ _

/-! ## Number codes -/

/-- The fixed-length code for numbers below `l`, at the smallest width that holds them.
Numbers at or above `l` get no codeword. The one-element case is worth naming: `0` below
`1` gets the empty codeword, which is prefix-free only because nothing else is encodable. -/
def boundedNatCode (l : ℕ) : PartialCode ℕ :=
  fun n => if n < l then some (Nat.toBitsBE (Nat.clog 2 l) n) else none

/-- The bounded code gives the fixed-width codeword below the bound and none at or above
it. -/
theorem boundedNatCode_apply (l n : ℕ) :
    boundedNatCode l n = if n < l then some (Nat.toBitsBE (Nat.clog 2 l) n) else none := rfl

/-- The bounded code is an encoding: its codewords all have one length, so a prefix of
another codeword is that codeword, and `Nat.toBitsBE` is injective below the bound. -/
theorem isEncoding_boundedNatCode (l : ℕ) : IsEncoding (boundedNatCode l) := by
  intro x y w v hx hy hp
  by_cases hxl : x < l <;> by_cases hyl : y < l <;>
    simp only [boundedNatCode_apply, hxl, hyl, ↓reduceIte, Option.some.injEq,
      reduceCtorEq] at hx hy
  subst hx; subst hy
  exact Nat.toBitsBE_injOn _
    (hxl.trans_le (Nat.le_pow_clog (by decide) l))
    (hyl.trans_le (Nat.le_pow_clog (by decide) l))
    (hp.eq_of_length (by simp))

/-- The bounded code costs its fixed width below the bound and `⊤` at or above it. -/
theorem bitCount_boundedNatCode (l n : ℕ) :
    bitCount (boundedNatCode l n) = if n < l then (Nat.clog 2 l : ℕ∞) else ⊤ := by
  by_cases h : n < l <;> simp [boundedNatCode_apply, h]

/-- The unary code: `n` zeros followed by a one. -/
def unaryNatCode : PartialCode ℕ := total fun n => List.replicate n false ++ [true]

/-- A unary codeword is its run of zeros and its closing one. -/
theorem unaryNatCode_apply (n : ℕ) :
    unaryNatCode n = some (List.replicate n false ++ [true]) := rfl

/-- The unary code is an encoding. -/
theorem isEncoding_unaryNatCode : IsEncoding unaryNatCode := by
  have key : ∀ x y : ℕ, List.replicate x false ++ [true] <+:
      List.replicate y false ++ [true] → x = y := by
    intro x
    induction x with
    | zero =>
        intro y hp
        cases y with
        | zero => rfl
        | succ y => simp [List.replicate_succ] at hp
    | succ x ih =>
        intro y hp
        cases y with
        | zero => simp [List.replicate_succ] at hp
        | succ y =>
            simp only [List.replicate_succ, List.cons_append, List.cons_prefix_cons,
              true_and] at hp
            rw [ih y hp]
  rw [unaryNatCode, isEncoding_total_iff]
  exact fun x y hne hp => hne (key x y hp)

/-- The unary code for `n` costs `n + 1` bits. -/
@[simp]
theorem bitCount_unaryNatCode (n : ℕ) : bitCount (unaryNatCode n) = n + 1 := by
  simp [unaryNatCode_apply]

/-- The unsigned Exp-Golomb encoder is prefix-free. Its decoder consumes a codeword and
returns any appended suffix verbatim, which is exactly what rules out one codeword being a
prefix of another. -/
theorem isPrefixFree_encodeUnsigned : IsPrefixFree ExpGolomb.encodeUnsigned := by
  rintro a b hne ⟨rest, h⟩
  have ha := ExpGolomb.decodeUnsigned_encodeUnsigned a rest
  have hb := ExpGolomb.decodeUnsigned_encodeUnsigned b []
  rw [List.append_nil] at hb
  rw [h, hb] at ha
  exact hne (congrArg Prod.fst (Option.some.inj ha)).symm

/-- The order-zero Exp-Golomb code for all natural numbers, reusing
`ExpGolomb.encodeUnsigned` rather than building a second copy of it from the combinators.
`ExpGolomb.decodeUnsigned` therefore decodes these codewords. -/
def expGolombCode : PartialCode ℕ := total ExpGolomb.encodeUnsigned

/-- An Exp-Golomb codeword is the one `ExpGolomb.encodeUnsigned` produces. -/
theorem expGolombCode_apply (n : ℕ) :
    expGolombCode n = some (ExpGolomb.encodeUnsigned n) := rfl

/-- The Exp-Golomb code is an encoding. -/
theorem isEncoding_expGolombCode : IsEncoding expGolombCode :=
  isEncoding_total_iff.mpr isPrefixFree_encodeUnsigned

/-- The Exp-Golomb code for `n` costs `2 * log2 (n + 1) + 1` bits. -/
theorem bitCount_expGolombCode (n : ℕ) :
    bitCount (expGolombCode n) = 2 * Nat.log2 (n + 1) + 1 := by
  simp only [expGolombCode_apply, bitCount_some, ExpGolomb.encodeUnsigned_eq_spec,
    List.length_append, List.length_replicate, Nat.length_toBitsBE]
  push_cast
  ring

/-- The Elias gamma code for positive numbers: the Exp-Golomb code shifted down by one and
restricted to the positives, so `0` gets no codeword. -/
def eliasGammaCode : PartialCode ℕ :=
  restrict (comp expGolombCode fun n => n - 1) (0 < ·)

/-- The Elias gamma code is an encoding. -/
theorem isEncoding_eliasGammaCode : IsEncoding eliasGammaCode :=
  isEncoding_expGolombCode.restrict_comp fun {x} hx {y} hy h => by
    simp only [Set.mem_ofPred_eq] at hx hy
    omega

/-- The Elias gamma code for a positive `n` costs `2 * log2 n + 1` bits, and `0` costs
`⊤`. -/
theorem bitCount_eliasGammaCode (n : ℕ) :
    bitCount (eliasGammaCode n) = if 0 < n then 2 * (Nat.log2 n : ℕ∞) + 1 else ⊤ := by
  by_cases h : 0 < n
  · have hn : n - 1 + 1 = n := by omega
    simp [eliasGammaCode, h, bitCount_expGolombCode, hn]
  · simp [eliasGammaCode, h]

/-- The code number of an integer, in the order `0, 1, -1, 2, -2, …`: positives get odd
numbers and nonpositives even ones, so the result depends only on the absolute value and
the sign. This is the numbering `ExpGolomb.signedOfCodeNum` reads back. -/
def intCodeNum (x : ℤ) : ℕ := if x ≤ 0 then 2 * x.natAbs else 2 * x.natAbs - 1

/-- The existing signed Exp-Golomb numbering inverts `intCodeNum`, so
`ExpGolomb.decodeSigned` decodes the codewords `intCode` produces. -/
theorem signedOfCodeNum_intCodeNum (x : ℤ) :
    ExpGolomb.signedOfCodeNum (intCodeNum x) = x := by
  by_cases hx : x ≤ 0
  · have h : intCodeNum x = 2 * x.natAbs := ite_eq_left hx
    rw [h]
    simp [ExpGolomb.signedOfCodeNum, Int.ofNat_natAbs_of_nonpos hx]
  · have hpos : 0 < x := by omega
    have hm : 0 < x.natAbs := Int.natAbs_pos.mpr (by omega)
    have h : intCodeNum x = 2 * x.natAbs - 1 := ite_eq_right hx
    have hodd : (2 * x.natAbs - 1) % 2 = 1 := by omega
    have hdiv : (2 * x.natAbs - 1 + 1) / 2 = x.natAbs := by omega
    rw [h]
    simp [ExpGolomb.signedOfCodeNum, hodd, hdiv, Int.ofNat_natAbs_of_nonneg hpos.le]

/-- Distinct integers get distinct code numbers. -/
theorem intCodeNum_injective : Function.Injective intCodeNum :=
  Function.LeftInverse.injective signedOfCodeNum_intCodeNum

/-- The signed Exp-Golomb decoder reads an integer codeword and returns any appended
suffix verbatim, so the integer code needs no decoder of its own. -/
theorem decodeSigned_intCodeNum (x : ℤ) (rest : List Bool) :
    ExpGolomb.decodeSigned (ExpGolomb.encodeUnsigned (intCodeNum x) ++ rest) =
      some (x, rest) := by
  simp [ExpGolomb.decodeSigned, ExpGolomb.decodeUnsigned_encodeUnsigned,
    signedOfCodeNum_intCodeNum]

/-- The integer code: Exp-Golomb on the code number. -/
def intCode : PartialCode ℤ := comp expGolombCode intCodeNum

/-- The integer code is an encoding. -/
theorem isEncoding_intCode : IsEncoding intCode :=
  isEncoding_expGolombCode.comp_of_injective intCodeNum_injective

/-- The integer code for `x` costs `2 * log2 (2 * |x| + 1) + 1` bits, a count that depends
only on the absolute value. The positive case folds into the same formula because
`log2 (2 * m)` and `log2 (2 * m + 1)` agree for positive `m`. -/
theorem bitCount_intCode (x : ℤ) :
    bitCount (intCode x) = 2 * Nat.log2 (2 * x.natAbs + 1) + 1 := by
  by_cases hx : x ≤ 0
  · have h : intCodeNum x = 2 * x.natAbs := ite_eq_left hx
    simp [intCode, h, bitCount_expGolombCode]
  · have hm : 0 < x.natAbs := Int.natAbs_pos.mpr (by omega)
    have h : intCodeNum x = 2 * x.natAbs - 1 := ite_eq_right hx
    have hlog : Nat.log2 (2 * x.natAbs) = Nat.log2 (2 * x.natAbs + 1) := by
      symm
      rw [Nat.log2_eq_iff (by omega)]
      have hbounds := (Nat.log2_eq_iff (n := 2 * x.natAbs) (by omega)).mp rfl
      constructor
      · omega
      · have hpow : 2 ^ (Nat.log2 (2 * x.natAbs) + 1) =
            2 * 2 ^ Nat.log2 (2 * x.natAbs) := by
          rw [pow_succ]; ring
        omega
    have hn : 2 * x.natAbs - 1 + 1 = 2 * x.natAbs := by omega
    simp [intCode, h, bitCount_expGolombCode, hn, hlog]

end Cslib.Encoding.PrefixFree
