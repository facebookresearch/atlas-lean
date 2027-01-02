/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Motif counts under the Knudsen–Hein RNA grammar

The Knudsen–Hein stochastic context-free grammar, used by the RNA secondary structure predictor
Pfold, has the nonterminals `S`, `L`, `F` and the rules

`S → LS (p₁) | L (q₁)`, `L → dFd' (p₂) | s (q₂)`, `F → dFd' (p₃) | LS (q₃)`,

with `pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0`; `s` is an unpaired nucleotide and `d d'` a base pair. A
derivation (`Derivation`) has the weight `weight`, the product of the probabilities of the rules it
applies, and `size` nucleotides. The grammar is unambiguous: each secondary structure has exactly
one derivation. A random secondary structure with `n` nucleotides is a derivation from `S` with `n`
nucleotides, drawn with probability proportional to its weight (`prob`, `expect`).

The motifs are counted on derivations as in §4 of the source: a base pair is an application of
`L → dFd'` or `F → dFd'` (`basePairs`), a helix starts at each application of `L → dFd'`
(`helices`), and each application of `F → LS` opens one loop, whose type (`loopType`) depends on
which of the derivations from `L` produced by its `LS` part are helices (`components`): none for a
hairpin; one, first or last or neither, for a right bulge, a left bulge or an internal loop; and
`r ≥ 2` for a multi-branch loop of degree `r` (`loopCount`, `Motif.count`).

The asymptotics depend on the smallest positive root `ρ₀` (`rho0`) of the polynomial `R(z)`
(`polyR`), on the constants `α`, `β`, `γ` (`alpha`, `beta`, `gamma`), and, for the central limit
theorems, on the variability condition (8) (`variability`) for the polynomial `C⋆(z, u)` of each
motif (`Motif.poly`). The theorems are stated as targets in
`WantedExt.Biology.ComputationalBiology.KnudsenHeinMotifsWanted`.

## Main results

* `quadratic_of_system`: the generating-function system of the grammar gives the quadratic
  equation of `S(z)`.
* `polyR_one`: `R(1) = q₃ (p₂ - q₁ q₂)²` when `pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0`.
* `cBasePair_one`, `cHelix_one`, `cHairpin_one`, `cBulge_one`, `cInternal_one`, `cMulti_one`: the
  factorizations of the polynomials `C⋆(z, 1)` through `R(z)`.
* `size_eq_ruleCount`: the number of nucleotides of a derivation is the number of unpaired
  nucleotides plus twice the number of base pairs.

## References

* [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
  context-free grammar model of RNA folding* (§§2–4)][poznanovic2012asymptotic]
-/

public section

namespace Domains.Biology.ComputationalBiology.KnudsenHeinMotifs

/-! ### The grammar and its derivations -/

/-- **The nonterminals** `S`, `L` and `F` of the Knudsen–Hein grammar.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 3)][poznanovic2012asymptotic]. -/
inductive Nonterminal
  /-- The start symbol `S`. -/
  | S
  /-- The nonterminal `L`. -/
  | L
  /-- The nonterminal `F`. -/
  | F
  deriving DecidableEq

/-- **The rules** of the Knudsen–Hein grammar: `S → LS`, `S → L`, `L → dFd'`, `L → s`, `F → dFd'`
and `F → LS`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 3)][poznanovic2012asymptotic]. -/
inductive Rule
  /-- The rule `S → LS`. -/
  | sLS
  /-- The rule `S → L`. -/
  | sL
  /-- The rule `L → dFd'`. -/
  | lPair
  /-- The rule `L → s`. -/
  | lUnpaired
  /-- The rule `F → dFd'`. -/
  | fPair
  /-- The rule `F → LS`. -/
  | fLS
  deriving DecidableEq

/-- **A derivation** of the Knudsen–Hein grammar from a nonterminal: its parse tree, whose root
applies one rule to the nonterminal and whose subtrees are derivations from the nonterminals on the
right-hand side of that rule.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 3 and Example 2.1)][poznanovic2012asymptotic]. -/
inductive Derivation : Nonterminal → Type
  /-- The rule `S → LS`, followed by derivations from `L` and from `S`. -/
  | sLS : Derivation .L → Derivation .S → Derivation .S
  /-- The rule `S → L`, followed by a derivation from `L`. -/
  | sL : Derivation .L → Derivation .S
  /-- The rule `L → dFd'`: a base pair `d … d'` around a derivation from `F`. -/
  | lPair : Derivation .F → Derivation .L
  /-- The rule `L → s`: one unpaired nucleotide. -/
  | lUnpaired : Derivation .L
  /-- The rule `F → dFd'`: a base pair `d … d'` around a derivation from `F`. -/
  | fPair : Derivation .F → Derivation .F
  /-- The rule `F → LS`, followed by derivations from `L` and from `S`. -/
  | fLS : Derivation .L → Derivation .S → Derivation .F

/-- **The rule probabilities** of the Knudsen–Hein grammar: `S → LS`, `L → dFd'` and `F → dFd'`
have the probabilities `p₁`, `p₂` and `p₃`, and `S → L`, `L → s` and `F → LS` have the
probabilities `q₁`, `q₂` and `q₃`. The six numbers are arbitrary reals; the source asks that
`pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` (`Params.IsValid`).

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 3)][poznanovic2012asymptotic]. -/
structure Params where
  /-- The probability `p₁` of `S → LS`. -/
  p₁ : ℝ
  /-- The probability `p₂` of `L → dFd'`. -/
  p₂ : ℝ
  /-- The probability `p₃` of `F → dFd'`. -/
  p₃ : ℝ
  /-- The probability `q₁` of `S → L`. -/
  q₁ : ℝ
  /-- The probability `q₂` of `L → s`. -/
  q₂ : ℝ
  /-- The probability `q₃` of `F → LS`. -/
  q₃ : ℝ

namespace Params

/-- **Rule probabilities**: `pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 3)][poznanovic2012asymptotic]. -/
def IsValid (θ : Params) : Prop :=
  θ.p₁ + θ.q₁ = 1 ∧ θ.p₂ + θ.q₂ = 1 ∧ θ.p₃ + θ.q₃ = 1 ∧
    0 < θ.p₁ ∧ 0 < θ.p₂ ∧ 0 < θ.p₃ ∧ 0 < θ.q₁ ∧ 0 < θ.q₂ ∧ 0 < θ.q₃

-- Unfolds `Params.IsValid`.
theorem isValid_iff (θ : Params) :
    θ.IsValid ↔ θ.p₁ + θ.q₁ = 1 ∧ θ.p₂ + θ.q₂ = 1 ∧ θ.p₃ + θ.q₃ = 1 ∧
      0 < θ.p₁ ∧ 0 < θ.p₂ ∧ 0 < θ.p₃ ∧ 0 < θ.q₁ ∧ 0 < θ.q₂ ∧ 0 < θ.q₃ := by
  rw [IsValid]

/-- **The parameters of a point** `(p₁, p₂, p₃)`: the rule probabilities `p₁`, `p₂`, `p₃` with
`qᵢ = 1 - pᵢ`.

Source: derived here. -/
def ofTriple (x : ℝ × ℝ × ℝ) : Params :=
  ⟨x.1, x.2.1, x.2.2, 1 - x.1, 1 - x.2.1, 1 - x.2.2⟩

-- Unfolds `Params.ofTriple`, field by field.
@[simp] theorem ofTriple_p₁ (x : ℝ × ℝ × ℝ) : (ofTriple x).p₁ = x.1 := by
  rw [ofTriple]

@[simp] theorem ofTriple_p₂ (x : ℝ × ℝ × ℝ) : (ofTriple x).p₂ = x.2.1 := by
  rw [ofTriple]

@[simp] theorem ofTriple_p₃ (x : ℝ × ℝ × ℝ) : (ofTriple x).p₃ = x.2.2 := by
  rw [ofTriple]

@[simp] theorem ofTriple_q₁ (x : ℝ × ℝ × ℝ) : (ofTriple x).q₁ = 1 - x.1 := by
  rw [ofTriple]

@[simp] theorem ofTriple_q₂ (x : ℝ × ℝ × ℝ) : (ofTriple x).q₂ = 1 - x.2.1 := by
  rw [ofTriple]

@[simp] theorem ofTriple_q₃ (x : ℝ × ℝ × ℝ) : (ofTriple x).q₃ = 1 - x.2.2 := by
  rw [ofTriple]

end Params

/-- **The weight** `p(M)` of a derivation `M`: the product of the probabilities of the rules it
applies, each counted as often as it is applied. For rule probabilities (`Params.IsValid`), this is
the probability of the derivation.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, Example 2.1 and Figure
2)][poznanovic2012asymptotic]. -/
def weight (θ : Params) : {N : Nonterminal} → Derivation N → ℝ
  | _, .sLS l s => θ.p₁ * weight θ l * weight θ s
  | _, .sL l => θ.q₁ * weight θ l
  | _, .lPair f => θ.p₂ * weight θ f
  | _, .lUnpaired => θ.q₂
  | _, .fPair f => θ.p₃ * weight θ f
  | _, .fLS l s => θ.q₃ * weight θ l * weight θ s

/-- **The number of nucleotides** `n(M)` of a derivation `M`: one for each unpaired nucleotide `s`
and two for each base pair `d d'`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 4)][poznanovic2012asymptotic]. -/
def size : {N : Nonterminal} → Derivation N → ℕ
  | _, .sLS l s => size l + size s
  | _, .sL l => size l
  | _, .lPair f => size f + 2
  | _, .lUnpaired => 1
  | _, .fPair f => size f + 2
  | _, .fLS l s => size l + size s

/-- **The rule count**: the number of applications of the rule `r` in a derivation.

Source: derived here. -/
def ruleCount (r : Rule) : {N : Nonterminal} → Derivation N → ℕ
  | _, .sLS l s => (if r = .sLS then 1 else 0) + ruleCount r l + ruleCount r s
  | _, .sL l => (if r = .sL then 1 else 0) + ruleCount r l
  | _, .lPair f => (if r = .lPair then 1 else 0) + ruleCount r f
  | _, .lUnpaired => if r = .lUnpaired then 1 else 0
  | _, .fPair f => (if r = .fPair then 1 else 0) + ruleCount r f
  | _, .fLS l s => (if r = .fLS then 1 else 0) + ruleCount r l + ruleCount r s

/-! ### Motifs -/

/-- **The number of base pairs** of a derivation: the applications of `L → dFd'` and `F → dFd'`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.1)][poznanovic2012asymptotic]. -/
def basePairs {N : Nonterminal} (t : Derivation N) : ℕ :=
  ruleCount .lPair t + ruleCount .fPair t

/-- **The number of helices** of a derivation: a helix is started by each application of
`L → dFd'`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.2)][poznanovic2012asymptotic]. -/
def helices {N : Nonterminal} (t : Derivation N) : ℕ :=
  ruleCount .lPair t

/-- **The components** of a derivation from `S`: the derivations from `L` that it produces along its
chain of rules `S → LS`, ended by `S → L`, from left to right.

Source: derived here. -/
def components : Derivation .S → List (Derivation .L)
  | .sLS l s => l :: components s
  | .sL l => [l]

/-- **Helix starts**: whether a derivation from `L` starts a helix (`L → dFd'`) rather than giving
an unpaired nucleotide (`L → s`).

Source: derived here. -/
def isHelix : Derivation .L → Bool
  | .lPair _ => true
  | .lUnpaired => false

/-- **The types of loops**: hairpin loops, left bulges, right bulges, internal loops, and
multi-branch loops of degree `r`, which contain `r + 1` base pairs.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, Figure 1; §§4.3–4.4)][poznanovic2012asymptotic]. -/
inductive LoopType
  /-- A hairpin loop. -/
  | hairpin
  /-- A left bulge. -/
  | leftBulge
  /-- A right bulge. -/
  | rightBulge
  /-- An internal loop. -/
  | internal
  /-- A multi-branch loop of degree `r`; `loopType` gives it only for `r ≥ 2`. -/
  | multiBranch (r : ℕ)
  deriving DecidableEq

/-- **The type of the loop** that an application of `F → LS` opens, read from the derivations from
`L` produced by its part `LS`, in order: with no helix among them, `LS ⇒* sⁿ` and the loop is a
hairpin; with exactly one helix, `LS ⇒* dFd' sˡ` (helix first) gives a right bulge,
`LS ⇒* sᵏ dFd'` (helix last) a left bulge, and `LS ⇒* sᵏ dFd' sˡ` with `k, l ≥ 1` an internal
loop; with `r ≥ 2` helices the loop is a multi-branch loop of degree `r`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.3, pp. 10–11; §4.4)][poznanovic2012asymptotic]. -/
def loopType (cs : List (Derivation .L)) : LoopType :=
  if cs.countP isHelix = 0 then .hairpin
  else if cs.countP isHelix = 1 then
    if cs.head?.map isHelix = some true then .rightBulge
    else if cs.getLast?.map isHelix = some true then .leftBulge
    else .internal
  else .multiBranch (cs.countP isHelix)

/-- **The number of loops** whose type satisfies `P`: each application of `F → LS` opens one loop,
of type `loopType` of the derivations from `L` produced by its part `LS`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.3, p. 10)][poznanovic2012asymptotic]. -/
def loopCount (P : LoopType → Bool) : {N : Nonterminal} → Derivation N → ℕ
  | _, .sLS l s => loopCount P l + loopCount P s
  | _, .sL l => loopCount P l
  | _, .lPair f => loopCount P f
  | _, .lUnpaired => 0
  | _, .fPair f => loopCount P f
  | _, .fLS l s =>
    (if P (loopType (l :: components s)) then 1 else 0) + loopCount P l + loopCount P s

/-- **Multi-branch loop types**: whether a loop type is that of a multi-branch loop, of any degree.

Source: derived here. -/
def LoopType.isMultiBranch (k : LoopType) : Bool :=
  k matches .multiBranch _

-- Unfolds `LoopType.isMultiBranch` on each loop type.
@[simp] theorem LoopType.isMultiBranch_hairpin : LoopType.hairpin.isMultiBranch = false := by
  unfold LoopType.isMultiBranch
  rfl

@[simp] theorem LoopType.isMultiBranch_leftBulge :
    LoopType.leftBulge.isMultiBranch = false := by
  unfold LoopType.isMultiBranch
  rfl

@[simp] theorem LoopType.isMultiBranch_rightBulge :
    LoopType.rightBulge.isMultiBranch = false := by
  unfold LoopType.isMultiBranch
  rfl

@[simp] theorem LoopType.isMultiBranch_internal : LoopType.internal.isMultiBranch = false := by
  unfold LoopType.isMultiBranch
  rfl

@[simp] theorem LoopType.isMultiBranch_multiBranch (r : ℕ) :
    (LoopType.multiBranch r).isMultiBranch = true := by
  unfold LoopType.isMultiBranch
  rfl

/-- **The motifs** of the source's central limit theorems: base pairs, helices, hairpin loops, left
and right bulges, internal loops and multi-branch loops.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 2.2)][poznanovic2012asymptotic]. -/
inductive Motif
  /-- Base pairs. -/
  | basePair
  /-- Helices. -/
  | helix
  /-- Hairpin loops. -/
  | hairpin
  /-- Left bulges. -/
  | leftBulge
  /-- Right bulges. -/
  | rightBulge
  /-- Internal loops. -/
  | internal
  /-- Multi-branch loops. -/
  | multiBranch
  deriving DecidableEq

/-- **The number of occurrences of a motif** in a derivation from `S`: `basePairs` for base pairs,
`helices` for helices, and `loopCount` of the loops of the motif's type for hairpin loops, left
bulges, right bulges and internal loops; for multi-branch loops, the loops of every degree.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§§4.1–4.3)][poznanovic2012asymptotic]. -/
def Motif.count : Motif → Derivation .S → ℕ
  | .basePair => basePairs
  | .helix => helices
  | .hairpin => loopCount (· == .hairpin)
  | .leftBulge => loopCount (· == .leftBulge)
  | .rightBulge => loopCount (· == .rightBulge)
  | .internal => loopCount (· == .internal)
  | .multiBranch => loopCount LoopType.isMultiBranch

-- Unfolds `Motif.count` on each motif.
@[simp] theorem Motif.count_basePair : Motif.count .basePair = basePairs := by
  rw [Motif.count]

@[simp] theorem Motif.count_helix : Motif.count .helix = helices := by
  rw [Motif.count]

@[simp] theorem Motif.count_hairpin : Motif.count .hairpin = loopCount (· == .hairpin) := by
  rw [Motif.count]

@[simp] theorem Motif.count_leftBulge :
    Motif.count .leftBulge = loopCount (· == .leftBulge) := by
  rw [Motif.count]

@[simp] theorem Motif.count_rightBulge :
    Motif.count .rightBulge = loopCount (· == .rightBulge) := by
  rw [Motif.count]

@[simp] theorem Motif.count_internal : Motif.count .internal = loopCount (· == .internal) := by
  rw [Motif.count]

@[simp] theorem Motif.count_multiBranch :
    Motif.count .multiBranch = loopCount LoopType.isMultiBranch := by
  rw [Motif.count]

/-- **The number of multi-branch loops of degree `r`** in a derivation from `S`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.4)][poznanovic2012asymptotic]. -/
def multiBranchCount (r : ℕ) : Derivation .S → ℕ :=
  loopCount (· == .multiBranch r)

-- Unfolds `multiBranchCount`.
theorem multiBranchCount_def (r : ℕ) : multiBranchCount r = loopCount (· == .multiBranch r) := by
  rw [multiBranchCount]

/-! ### A random secondary structure with `n` nucleotides -/

/-- **The total weight** `[zⁿ]S(z)` of the derivations from `S` with `n` nucleotides; for rule
probabilities (`Params.IsValid`), their total probability.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§3, p. 6)][poznanovic2012asymptotic]. -/
noncomputable def totalProb (θ : Params) (n : ℕ) : ℝ :=
  ∑' t : {t : Derivation .S // size t = n}, weight θ t.1

-- Unfolds `totalProb`.
theorem totalProb_def (θ : Params) (n : ℕ) :
    totalProb θ n = ∑' t : {t : Derivation .S // size t = n}, weight θ t.1 := by
  rw [totalProb]

/-- **The probability of an event** in a random secondary structure with `n` nucleotides: the total
weight of the derivations from `S` with `n` nucleotides that satisfy `P`, divided by
`totalProb θ n` (Lean's division, `0` when `totalProb θ n = 0`, as for `n = 0`). For rule
probabilities (`Params.IsValid`) and `n ≥ 1`, this is the probability that a random secondary
structure with `n` nucleotides drawn from the grammar satisfies `P`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 2.2; Theorem 4.1, where
`P(Xₙ = k) = [zⁿuᵏ]G(z, u) / [zⁿ]G(z, 1)`)][poznanovic2012asymptotic]. -/
noncomputable def prob (θ : Params) (n : ℕ) (P : Derivation .S → Prop) : ℝ :=
  (∑' t : {t : Derivation .S // size t = n ∧ P t}, weight θ t.1) / totalProb θ n

-- Unfolds `prob`.
theorem prob_def (θ : Params) (n : ℕ) (P : Derivation .S → Prop) :
    prob θ n P =
      (∑' t : {t : Derivation .S // size t = n ∧ P t}, weight θ t.1) / totalProb θ n := by
  rw [prob]

/-- **The expectation of a count** `X` in a random secondary structure with `n` nucleotides:
`∑ X(M) p(M) / totalProb θ n`, the sum over the derivations `M` from `S` with `n` nucleotides
(Lean's division, `0` when `totalProb θ n = 0`, as for `n = 0`). For rule probabilities
(`Params.IsValid`) and `n ≥ 1`, this is the expectation of `X` in a random secondary structure with
`n` nucleotides drawn from the grammar.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorems 4.2–4.5)][poznanovic2012asymptotic]. -/
noncomputable def expect (θ : Params) (n : ℕ) (X : Derivation .S → ℕ) : ℝ :=
  (∑' t : {t : Derivation .S // size t = n}, (X t.1 : ℝ) * weight θ t.1) / totalProb θ n

-- Unfolds `expect`.
theorem expect_def (θ : Params) (n : ℕ) (X : Derivation .S → ℕ) :
    expect θ n X =
      (∑' t : {t : Derivation .S // size t = n}, (X t.1 : ℝ) * weight θ t.1) /
        totalProb θ n := by
  rw [expect]

/-- **The generating function** `N(z) = ∑ p(M) z^{n(M)}` of the derivations `M` from the
nonterminal `N`, as a formal power series; for rule probabilities (`Params.IsValid`), the
coefficient of `zⁿ` is the probability that the grammar, started from `N`, terminates with `n`
nucleotides, and the coefficients sum to the probability that it terminates, which need not be `1`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, p. 4)][poznanovic2012asymptotic]. -/
noncomputable def genFun (θ : Params) (N : Nonterminal) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑' t : {t : Derivation N // size t = n}, weight θ t.1

-- The coefficients of `genFun`.
theorem coeff_genFun (θ : Params) (N : Nonterminal) (n : ℕ) :
    PowerSeries.coeff n (genFun θ N) = ∑' t : {t : Derivation N // size t = n}, weight θ t.1 := by
  rw [genFun, PowerSeries.coeff_mk]

/-! ### The dominant singularity and the constants -/

/-- **The polynomial** `R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§3, eq. (6))][poznanovic2012asymptotic]. -/
def polyR (θ : Params) (z : ℝ) : ℝ :=
  (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) - 4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3

-- Unfolds `polyR`.
theorem polyR_def (θ : Params) (z : ℝ) :
    polyR θ z =
      (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) - 4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 := by
  rw [polyR]

/-- **The smallest positive root** `ρ₀` of the polynomial `R(z)` of `polyR`: the infimum of the
positive roots (Lean's `sInf`, which is `0` when `R` has no positive root). For rule probabilities
`R` has positive roots.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§3, Lemma 3.2 and the definition after
it)][poznanovic2012asymptotic]. -/
noncomputable def rho0 (θ : Params) : ℝ :=
  sInf {z : ℝ | 0 < z ∧ polyR θ z = 0}

-- Unfolds `rho0`.
theorem rho0_def (θ : Params) : rho0 θ = sInf {z : ℝ | 0 < z ∧ polyR θ z = 0} := by
  rw [rho0]

/-- **The constant `α`** `= 1 - p₁q₂ρ₀`, where `ρ₀` is the smallest positive root of `R(z)`
(`rho0`).

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (eq. (13))][poznanovic2012asymptotic]. -/
noncomputable def alpha (θ : Params) : ℝ :=
  1 - θ.p₁ * θ.q₂ * rho0 θ

-- Unfolds `alpha`.
theorem alpha_def (θ : Params) : alpha θ = 1 - θ.p₁ * θ.q₂ * rho0 θ := by
  rw [alpha]

/-- **The constant `β`** `= 1 - p₃ρ₀²`, where `ρ₀` is the smallest positive root of `R(z)` (`rho0`).

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (eq. (15))][poznanovic2012asymptotic]. -/
noncomputable def beta (θ : Params) : ℝ :=
  1 - θ.p₃ * rho0 θ ^ 2

-- Unfolds `beta`.
theorem beta_def (θ : Params) : beta θ = 1 - θ.p₃ * rho0 θ ^ 2 := by
  rw [beta]

/-- **The constant `γ`** `= 3 - p₁q₂ρ₀ - p₃ρ₀² - p₁p₃q₂ρ₀³`, where `ρ₀` is the smallest positive
root of `R(z)` (`rho0`).

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (eq. (13))][poznanovic2012asymptotic]. -/
noncomputable def gamma (θ : Params) : ℝ :=
  3 - θ.p₁ * θ.q₂ * rho0 θ - θ.p₃ * rho0 θ ^ 2 - θ.p₁ * θ.p₃ * θ.q₂ * rho0 θ ^ 3

-- Unfolds `gamma`.
theorem gamma_def (θ : Params) :
    gamma θ = 3 - θ.p₁ * θ.q₂ * rho0 θ - θ.p₃ * rho0 θ ^ 2 - θ.p₁ * θ.p₃ * θ.q₂ * rho0 θ ^ 3 := by
  rw [gamma]

/-! ### The polynomials of the central limit theorems -/

/-- **The polynomial of the base pairs**
`C^{bp}(z, u) = (1 - p₁q₂z)² (1 - p₃z²u)² - 4p₂q₁q₂q₃z³u (1 - p₃z²u)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (eq. (12))][poznanovic2012asymptotic]. -/
def cBasePair (θ : Params) (z u : ℝ) : ℝ :=
  (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2 * u) ^ 2 -
    4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * u * (1 - θ.p₃ * z ^ 2 * u)

-- Unfolds `cBasePair`.
theorem cBasePair_def (θ : Params) (z u : ℝ) :
    cBasePair θ z u = (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2 * u) ^ 2 -
      4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * u * (1 - θ.p₃ * z ^ 2 * u) := by
  rw [cBasePair]

/-- **The polynomial of the helices**
`C^{h}(z, u) = (1 - p₁q₂z)² (1 - p₃z²)² - 4p₂q₁q₂q₃z³u (1 - p₃z²)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (eq. (14))][poznanovic2012asymptotic]. -/
def cHelix (θ : Params) (z u : ℝ) : ℝ :=
  (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) ^ 2 -
    4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * u * (1 - θ.p₃ * z ^ 2)

-- Unfolds `cHelix`.
theorem cHelix_def (θ : Params) (z u : ℝ) :
    cHelix θ z u = (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) ^ 2 -
      4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * u * (1 - θ.p₃ * z ^ 2) := by
  rw [cHelix]

/-- **The polynomial of the hairpin loops** `C^{hp}(z, x)`:
`(p₁p₂q₁q₂²q₃z⁴(x - 1) - (1 - p₁q₂z)²(1 - p₃z²))² -
4p₂q₁q₂q₃z³(1 - p₁q₂z)(p₂q₁q₂q₃z³(x - 1) + (1 - p₁q₂z)(1 - p₃z²))`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 12)][poznanovic2012asymptotic].
-/
def cHairpin (θ : Params) (z x : ℝ) : ℝ :=
  (θ.p₁ * θ.p₂ * θ.q₁ * θ.q₂ ^ 2 * θ.q₃ * z ^ 4 * (x - 1) -
      (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2)) ^ 2 -
    4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - θ.p₁ * θ.q₂ * z) *
      (θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (x - 1) +
        (1 - θ.p₁ * θ.q₂ * z) * (1 - θ.p₃ * z ^ 2))

-- Unfolds `cHairpin`.
theorem cHairpin_def (θ : Params) (z x : ℝ) :
    cHairpin θ z x = (θ.p₁ * θ.p₂ * θ.q₁ * θ.q₂ ^ 2 * θ.q₃ * z ^ 4 * (x - 1) -
        (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2)) ^ 2 -
      4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - θ.p₁ * θ.q₂ * z) *
        (θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (x - 1) +
          (1 - θ.p₁ * θ.q₂ * z) * (1 - θ.p₃ * z ^ 2)) := by
  rw [cHairpin]

/-- **The polynomial of the bulges** `C^{lb}(z, u) = C^{rb}(z, u)`, for the left bulges and for the
right bulges:
`((1 - p₁q₂z)²(1 - p₃z²) + p₂q₁q₂q₃z³(1 - u)(1 - p₁q₂z))² -
4p₂q₁q₂q₃z³(1 - p₁q₂z)((1 - p₁q₂z)(1 - p₃z²) + p₂q₁q₂q₃z³(1 - u))`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 13)][poznanovic2012asymptotic].
-/
def cBulge (θ : Params) (z u : ℝ) : ℝ :=
  ((1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) +
      θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - u) * (1 - θ.p₁ * θ.q₂ * z)) ^ 2 -
    4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - θ.p₁ * θ.q₂ * z) *
      ((1 - θ.p₁ * θ.q₂ * z) * (1 - θ.p₃ * z ^ 2) + θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - u))

-- Unfolds `cBulge`.
theorem cBulge_def (θ : Params) (z u : ℝ) :
    cBulge θ z u = ((1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) +
        θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - u) * (1 - θ.p₁ * θ.q₂ * z)) ^ 2 -
      4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - θ.p₁ * θ.q₂ * z) *
        ((1 - θ.p₁ * θ.q₂ * z) * (1 - θ.p₃ * z ^ 2) +
          θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - u)) := by
  rw [cBulge]

/-- **The polynomial of the internal loops** `C^{i}(z, w)`:
`((1 - p₁q₂z)³(1 - p₃z²) + p₁p₂q₁q₂²q₃z⁴(1 - w)(1 - p₁q₂z))² -
4p₂q₁q₂q₃z³(1 - p₁q₂z)⁴(1 - p₃z²) - 4p₁p₂²q₁²q₂³q₃²z⁷(1 - w)(1 - p₁q₂z)²`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 13)][poznanovic2012asymptotic].
-/
def cInternal (θ : Params) (z w : ℝ) : ℝ :=
  ((1 - θ.p₁ * θ.q₂ * z) ^ 3 * (1 - θ.p₃ * z ^ 2) +
      θ.p₁ * θ.p₂ * θ.q₁ * θ.q₂ ^ 2 * θ.q₃ * z ^ 4 * (1 - w) * (1 - θ.p₁ * θ.q₂ * z)) ^ 2 -
    4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - θ.p₁ * θ.q₂ * z) ^ 4 * (1 - θ.p₃ * z ^ 2) -
    4 * θ.p₁ * θ.p₂ ^ 2 * θ.q₁ ^ 2 * θ.q₂ ^ 3 * θ.q₃ ^ 2 * z ^ 7 * (1 - w) *
      (1 - θ.p₁ * θ.q₂ * z) ^ 2

-- Unfolds `cInternal`.
theorem cInternal_def (θ : Params) (z w : ℝ) :
    cInternal θ z w = ((1 - θ.p₁ * θ.q₂ * z) ^ 3 * (1 - θ.p₃ * z ^ 2) +
        θ.p₁ * θ.p₂ * θ.q₁ * θ.q₂ ^ 2 * θ.q₃ * z ^ 4 * (1 - w) * (1 - θ.p₁ * θ.q₂ * z)) ^ 2 -
      4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - θ.p₁ * θ.q₂ * z) ^ 4 * (1 - θ.p₃ * z ^ 2) -
      4 * θ.p₁ * θ.p₂ ^ 2 * θ.q₁ ^ 2 * θ.q₂ ^ 3 * θ.q₃ ^ 2 * z ^ 7 * (1 - w) *
        (1 - θ.p₁ * θ.q₂ * z) ^ 2 := by
  rw [cInternal]

/-- **The polynomial of the multi-branch loops** `C^{m}(z, y)`:
`((1 - p₁q₂z)³(1 - p₃z²) - 2p₂q₁q₂q₃z³(1 - y)(1 - p₁q₂z))² -
4p₂q₁q₂q₃z³y(1 - p₁q₂z)⁴(1 - p₃z²) + 4p₂²q₁²q₂²q₃²z⁶y(1 - y)(1 - p₁q₂z)²`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 13)][poznanovic2012asymptotic].
-/
def cMulti (θ : Params) (z y : ℝ) : ℝ :=
  ((1 - θ.p₁ * θ.q₂ * z) ^ 3 * (1 - θ.p₃ * z ^ 2) -
      2 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - y) * (1 - θ.p₁ * θ.q₂ * z)) ^ 2 -
    4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * y * (1 - θ.p₁ * θ.q₂ * z) ^ 4 * (1 - θ.p₃ * z ^ 2) +
    4 * θ.p₂ ^ 2 * θ.q₁ ^ 2 * θ.q₂ ^ 2 * θ.q₃ ^ 2 * z ^ 6 * y * (1 - y) *
      (1 - θ.p₁ * θ.q₂ * z) ^ 2

-- Unfolds `cMulti`.
theorem cMulti_def (θ : Params) (z y : ℝ) :
    cMulti θ z y = ((1 - θ.p₁ * θ.q₂ * z) ^ 3 * (1 - θ.p₃ * z ^ 2) -
        2 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * (1 - y) * (1 - θ.p₁ * θ.q₂ * z)) ^ 2 -
      4 * θ.p₂ * θ.q₁ * θ.q₂ * θ.q₃ * z ^ 3 * y * (1 - θ.p₁ * θ.q₂ * z) ^ 4 *
        (1 - θ.p₃ * z ^ 2) +
      4 * θ.p₂ ^ 2 * θ.q₁ ^ 2 * θ.q₂ ^ 2 * θ.q₃ ^ 2 * z ^ 6 * y * (1 - y) *
        (1 - θ.p₁ * θ.q₂ * z) ^ 2 := by
  rw [cMulti]

/-- **The polynomial of a motif** `C⋆(z, u)`: `C^{bp}` (`cBasePair`), `C^{h}` (`cHelix`), `C^{hp}`
(`cHairpin`), `C^{lb}` and `C^{rb} = C^{lb}` (`cBulge`), `C^{i}` (`cInternal`) or `C^{m}`
(`cMulti`).

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorems 4.2–4.4)][poznanovic2012asymptotic]. -/
def Motif.poly : Motif → Params → ℝ → ℝ → ℝ
  | .basePair => cBasePair
  | .helix => cHelix
  | .hairpin => cHairpin
  | .leftBulge => cBulge
  | .rightBulge => cBulge
  | .internal => cInternal
  | .multiBranch => cMulti

-- Unfolds `Motif.poly` on each motif.
@[simp] theorem Motif.poly_basePair : Motif.poly .basePair = cBasePair := by
  rw [Motif.poly]

@[simp] theorem Motif.poly_helix : Motif.poly .helix = cHelix := by
  rw [Motif.poly]

@[simp] theorem Motif.poly_hairpin : Motif.poly .hairpin = cHairpin := by
  rw [Motif.poly]

@[simp] theorem Motif.poly_leftBulge : Motif.poly .leftBulge = cBulge := by
  rw [Motif.poly]

@[simp] theorem Motif.poly_rightBulge : Motif.poly .rightBulge = cBulge := by
  rw [Motif.poly]

@[simp] theorem Motif.poly_internal : Motif.poly .internal = cInternal := by
  rw [Motif.poly]

@[simp] theorem Motif.poly_multiBranch : Motif.poly .multiBranch = cMulti := by
  rw [Motif.poly]

/-- **The variability quantity** of a function `C(z, u)` at `(z₀, 1)`, the left-hand side of
condition (8):
`z₀C₁₀²C₀₂ - 2z₀C₁₀C₁₁C₀₁ + z₀C₂₀C₀₁² + C₀₁²C₁₀ + z₀C₀₁C₁₀²`, where `C_{ij}` is the partial
derivative `∂^{i+j}C / ∂zⁱ∂uʲ` at `(z₀, 1)`, taken with Lean's `deriv` (which is `0` where the
function is not differentiable; the polynomials `C⋆` are differentiable everywhere).

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 4.1 (iii), eq. (8);
§4.6)][poznanovic2012asymptotic]. -/
noncomputable def variability (C : ℝ → ℝ → ℝ) (z₀ : ℝ) : ℝ :=
  let c₁₀ := deriv (fun z => C z 1) z₀
  let c₀₁ := deriv (fun u => C z₀ u) 1
  let c₂₀ := deriv (fun z => deriv (fun z' => C z' 1) z) z₀
  let c₀₂ := deriv (fun u => deriv (fun u' => C z₀ u') u) 1
  let c₁₁ := deriv (fun u => deriv (fun z => C z u) z₀) 1
  z₀ * c₁₀ ^ 2 * c₀₂ - 2 * z₀ * c₁₀ * c₁₁ * c₀₁ + z₀ * c₂₀ * c₀₁ ^ 2 + c₀₁ ^ 2 * c₁₀ +
    z₀ * c₀₁ * c₁₀ ^ 2

-- Unfolds `variability`.
theorem variability_def (C : ℝ → ℝ → ℝ) (z₀ : ℝ) :
    variability C z₀ =
      z₀ * deriv (fun z => C z 1) z₀ ^ 2 * deriv (fun u => deriv (fun u' => C z₀ u') u) 1 -
        2 * z₀ * deriv (fun z => C z 1) z₀ * deriv (fun u => deriv (fun z => C z u) z₀) 1 *
          deriv (fun u => C z₀ u) 1 +
        z₀ * deriv (fun z => deriv (fun z' => C z' 1) z) z₀ * deriv (fun u => C z₀ u) 1 ^ 2 +
        deriv (fun u => C z₀ u) 1 ^ 2 * deriv (fun z => C z 1) z₀ +
        z₀ * deriv (fun u => C z₀ u) 1 * deriv (fun z => C z 1) z₀ ^ 2 := by
  rw [variability]

/-! ### Facts -/

-- Unfolds `weight` and `size` on each rule.
@[simp] theorem weight_sLS (θ : Params) (l : Derivation .L) (s : Derivation .S) :
    weight θ (.sLS l s) = θ.p₁ * weight θ l * weight θ s := by
  rw [weight]

@[simp] theorem weight_sL (θ : Params) (l : Derivation .L) :
    weight θ (.sL l) = θ.q₁ * weight θ l := by
  rw [weight]

@[simp] theorem weight_lPair (θ : Params) (f : Derivation .F) :
    weight θ (.lPair f) = θ.p₂ * weight θ f := by
  rw [weight]

@[simp] theorem weight_lUnpaired (θ : Params) : weight θ .lUnpaired = θ.q₂ := by
  rw [weight]

@[simp] theorem weight_fPair (θ : Params) (f : Derivation .F) :
    weight θ (.fPair f) = θ.p₃ * weight θ f := by
  rw [weight]

@[simp] theorem weight_fLS (θ : Params) (l : Derivation .L) (s : Derivation .S) :
    weight θ (.fLS l s) = θ.q₃ * weight θ l * weight θ s := by
  rw [weight]

@[simp] theorem size_sLS (l : Derivation .L) (s : Derivation .S) :
    size (.sLS l s) = size l + size s := by
  rw [size]

@[simp] theorem size_sL (l : Derivation .L) : size (.sL l) = size l := by
  rw [size]

@[simp] theorem size_lPair (f : Derivation .F) : size (.lPair f) = size f + 2 := by
  rw [size]

@[simp] theorem size_lUnpaired : size Derivation.lUnpaired = 1 := by
  rw [size]

@[simp] theorem size_fPair (f : Derivation .F) : size (.fPair f) = size f + 2 := by
  rw [size]

@[simp] theorem size_fLS (l : Derivation .L) (s : Derivation .S) :
    size (.fLS l s) = size l + size s := by
  rw [size]

-- Unfolds `ruleCount` on each rule.
@[simp] theorem ruleCount_sLS (r : Rule) (l : Derivation .L) (s : Derivation .S) :
    ruleCount r (.sLS l s) = (if r = .sLS then 1 else 0) + ruleCount r l + ruleCount r s := by
  rw [ruleCount]

@[simp] theorem ruleCount_sL (r : Rule) (l : Derivation .L) :
    ruleCount r (.sL l) = (if r = .sL then 1 else 0) + ruleCount r l := by
  rw [ruleCount]

@[simp] theorem ruleCount_lPair (r : Rule) (f : Derivation .F) :
    ruleCount r (.lPair f) = (if r = .lPair then 1 else 0) + ruleCount r f := by
  rw [ruleCount]

@[simp] theorem ruleCount_lUnpaired (r : Rule) :
    ruleCount r .lUnpaired = if r = .lUnpaired then 1 else 0 := by
  rw [ruleCount]

@[simp] theorem ruleCount_fPair (r : Rule) (f : Derivation .F) :
    ruleCount r (.fPair f) = (if r = .fPair then 1 else 0) + ruleCount r f := by
  rw [ruleCount]

@[simp] theorem ruleCount_fLS (r : Rule) (l : Derivation .L) (s : Derivation .S) :
    ruleCount r (.fLS l s) = (if r = .fLS then 1 else 0) + ruleCount r l + ruleCount r s := by
  rw [ruleCount]

-- Unfolds `basePairs` and `helices`.
theorem basePairs_def {N : Nonterminal} (t : Derivation N) :
    basePairs t = ruleCount .lPair t + ruleCount .fPair t := by
  rw [basePairs]

theorem helices_def {N : Nonterminal} (t : Derivation N) : helices t = ruleCount .lPair t := by
  rw [helices]

-- Unfolds `components`, `isHelix` and `loopType`.
@[simp] theorem components_sLS (l : Derivation .L) (s : Derivation .S) :
    components (.sLS l s) = l :: components s := by
  rw [components]

@[simp] theorem components_sL (l : Derivation .L) : components (.sL l) = [l] := by
  rw [components]

@[simp] theorem isHelix_lPair (f : Derivation .F) : isHelix (.lPair f) = true := by
  rw [isHelix]

@[simp] theorem isHelix_lUnpaired : isHelix .lUnpaired = false := by
  rw [isHelix]

theorem loopType_def (cs : List (Derivation .L)) :
    loopType cs =
      if cs.countP isHelix = 0 then .hairpin
      else if cs.countP isHelix = 1 then
        if cs.head?.map isHelix = some true then .rightBulge
        else if cs.getLast?.map isHelix = some true then .leftBulge
        else .internal
      else .multiBranch (cs.countP isHelix) := by
  rw [loopType]

-- Unfolds `loopCount` on each rule.
@[simp] theorem loopCount_sLS (P : LoopType → Bool) (l : Derivation .L) (s : Derivation .S) :
    loopCount P (.sLS l s) = loopCount P l + loopCount P s := by
  rw [loopCount]

@[simp] theorem loopCount_sL (P : LoopType → Bool) (l : Derivation .L) :
    loopCount P (.sL l) = loopCount P l := by
  rw [loopCount]

@[simp] theorem loopCount_lPair (P : LoopType → Bool) (f : Derivation .F) :
    loopCount P (.lPair f) = loopCount P f := by
  rw [loopCount]

@[simp] theorem loopCount_lUnpaired (P : LoopType → Bool) : loopCount P .lUnpaired = 0 := by
  rw [loopCount]

@[simp] theorem loopCount_fPair (P : LoopType → Bool) (f : Derivation .F) :
    loopCount P (.fPair f) = loopCount P f := by
  rw [loopCount]

@[simp] theorem loopCount_fLS (P : LoopType → Bool) (l : Derivation .L) (s : Derivation .S) :
    loopCount P (.fLS l s) =
      (if P (loopType (l :: components s)) then 1 else 0) + loopCount P l + loopCount P s := by
  rw [loopCount]

/-- **The number of nucleotides from the rule counts.** The number of nucleotides of a derivation
is the number of applications of `L → s` plus twice the number of base pairs.

Source: derived here. -/
theorem size_eq_ruleCount {N : Nonterminal} (t : Derivation N) :
    size t = ruleCount .lUnpaired t + 2 * basePairs t := by
  unfold basePairs
  induction t with
  | sLS l s ihl ihs => simp only [size, ruleCount, ihl, ihs]; simp; ring
  | sL l ih => simp only [size, ruleCount, ih]; simp
  | lPair f ih => simp only [size, ruleCount, ih]; simp; ring
  | lUnpaired => simp [size, ruleCount]
  | fPair f ih => simp only [size, ruleCount, ih]; simp; ring
  | fLS l s ihl ihs => simp only [size, ruleCount, ihl, ihs]; simp; ring

/-- **The quadratic equation of `S(z)`.** In a commutative ring, if `S`, `L` and `F` satisfy the
system `S = p₁LS + q₁L`, `L = p₂z²F + q₂z`, `F = p₃z²F + q₃LS` of the generating functions of the
grammar, then `p₂q₃z²S² - (1 - p₁q₂z)(1 - p₃z²)S + q₁q₂z(1 - p₃z²) = 0`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, eq. (1) and the equation after
it)][poznanovic2012asymptotic]. -/
theorem quadratic_of_system {R : Type*} [CommRing R] {p₁ p₂ p₃ q₁ q₂ q₃ z S L F : R}
    (hS : S = p₁ * L * S + q₁ * L) (hL : L = p₂ * z ^ 2 * F + q₂ * z)
    (hF : F = p₃ * z ^ 2 * F + q₃ * L * S) :
    p₂ * q₃ * z ^ 2 * S ^ 2 - (1 - p₁ * q₂ * z) * (1 - p₃ * z ^ 2) * S +
      q₁ * q₂ * z * (1 - p₃ * z ^ 2) = 0 := by
  linear_combination (p₂ * q₃ * z ^ 2 * S - (1 - p₃ * z ^ 2)) * hS -
    (p₁ * S + q₁) * (1 - p₃ * z ^ 2) * hL - (p₁ * S + q₁) * p₂ * z ^ 2 * hF

/-- **The value of `R` at `1`.** If `pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`, then
`R(1) = q₃ (p₂ - q₁q₂)²`. The hypothesis `pᵢ, qᵢ > 0` is kept from the page; the proof here does
not use it.

Source: the ATLAS roadmap page *Asymptotic normality of motif counts under the Knudsen–Hein RNA
grammar*, which states it for `pᵢ, qᵢ > 0` with `pᵢ + qᵢ = 1`; the form with `pᵢ + qᵢ = 1` only is
derived here. -/
theorem polyR_one {θ : Params} (h₁ : θ.p₁ + θ.q₁ = 1) (h₂ : θ.p₂ + θ.q₂ = 1)
    (h₃ : θ.p₃ + θ.q₃ = 1)
    (_hpos : 0 < θ.p₁ ∧ 0 < θ.p₂ ∧ 0 < θ.p₃ ∧ 0 < θ.q₁ ∧ 0 < θ.q₂ ∧ 0 < θ.q₃) :
    polyR θ 1 = θ.q₃ * (θ.p₂ - θ.q₁ * θ.q₂) ^ 2 := by
  obtain ⟨p₁, p₂, p₃, q₁, q₂, q₃⟩ := θ
  simp only at h₁ h₂ h₃ ⊢
  rw [polyR]
  obtain rfl : p₁ = 1 - q₁ := by linarith
  obtain rfl : p₂ = 1 - q₂ := by linarith
  obtain rfl : p₃ = 1 - q₃ := by linarith
  ring

/-- **The polynomial of the base pairs at `u = 1`.** `C^{bp}(z, 1) = R(z) (1 - p₃z²)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.2, p. 9)][poznanovic2012asymptotic].
-/
theorem cBasePair_one (θ : Params) (z : ℝ) :
    cBasePair θ z 1 = polyR θ z * (1 - θ.p₃ * z ^ 2) := by
  rw [cBasePair, polyR]
  ring

/-- **The polynomial of the helices at `u = 1`.** `C^{h}(z, 1) = R(z) (1 - p₃z²)`.

Source: derived here. -/
theorem cHelix_one (θ : Params) (z : ℝ) :
    cHelix θ z 1 = polyR θ z * (1 - θ.p₃ * z ^ 2) := by
  rw [cHelix, polyR]
  ring

/-- **The polynomial of the hairpin loops at `x = 1`.**
`C^{hp}(z, 1) = R(z) (1 - p₁q₂z)² (1 - p₃z²)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 12)][poznanovic2012asymptotic].
-/
theorem cHairpin_one (θ : Params) (z : ℝ) :
    cHairpin θ z 1 = polyR θ z * (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) := by
  rw [cHairpin, polyR]
  ring

/-- **The polynomial of the bulges at `u = 1`.** `C^{lb}(z, 1) = R(z) (1 - p₁q₂z)² (1 - p₃z²)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 13)][poznanovic2012asymptotic].
-/
theorem cBulge_one (θ : Params) (z : ℝ) :
    cBulge θ z 1 = polyR θ z * (1 - θ.p₁ * θ.q₂ * z) ^ 2 * (1 - θ.p₃ * z ^ 2) := by
  rw [cBulge, polyR]
  ring

/-- **The polynomial of the internal loops at `w = 1`.**
`C^{i}(z, 1) = R(z) (1 - p₁q₂z)⁴ (1 - p₃z²)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 13)][poznanovic2012asymptotic].
-/
theorem cInternal_one (θ : Params) (z : ℝ) :
    cInternal θ z 1 = polyR θ z * (1 - θ.p₁ * θ.q₂ * z) ^ 4 * (1 - θ.p₃ * z ^ 2) := by
  rw [cInternal, polyR]
  ring

/-- **The polynomial of the multi-branch loops at `y = 1`.**
`C^{m}(z, 1) = R(z) (1 - p₁q₂z)⁴ (1 - p₃z²)`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (proof of Theorem 4.4, p. 14)][poznanovic2012asymptotic].
-/
theorem cMulti_one (θ : Params) (z : ℝ) :
    cMulti θ z 1 = polyR θ z * (1 - θ.p₁ * θ.q₂ * z) ^ 4 * (1 - θ.p₃ * z ^ 2) := by
  rw [cMulti, polyR]
  ring

end Domains.Biology.ComputationalBiology.KnudsenHeinMotifs
