/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AffineHash
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Coverage of a fixed output by a sparse hash image

For each input, consider the seeds that send it to the prescribed output. Adding an input to
the set increases the hit probability by its marginal mass minus the mass already covered.
Charging this overlap to pairs of distinct inputs gives a second-order union bound; no higher
joint probabilities are needed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
January 2007 web draft, Claim 8.13.1 and its proof, p. 155 (p. 8.9),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

namespace MathlibExt.Complexity.AffineHash

variable {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype Y] [DecidableEq Y]

private def cell (f : K → X → Y) (x : X) (y : Y) : Finset K :=
  Finset.univ.filter fun k ↦ f k x = y

/-- **Probability of covering one specified hash value.**
For a finite seed set $K$, each seed selects a map $f_k:X\to Y$ into
an alphabet $Y$ with decidable equality. For a finite set $S\subseteq X$ and fixed $y\in Y$,
this is the fraction of seeds for which $y\in f_k(S)$, counting each seed once. This fraction
is zero for an empty seed set and a uniform-seed probability otherwise.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book
gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The
rational finite-seed density, including the zero convention for an empty seed set, is defined
here. -/
@[expose] public def hitProbability (f : K → X → Y) (S : Finset X) (y : Y) : ℚ :=
  ((Finset.univ.filter fun k ↦ y ∈ S.image (f k)).dens : ℚ)

omit [Nonempty K] in
private theorem union_lower [DecidableEq K] (E : X → Finset K) (p : ℚ)
    (hm : ∀ x, (E x).dens = p) (hp : ∀ a b, a ≠ b → ((E a ∩ E b).dens : ℚ) = p ^ 2)
    (S : Finset X) :
    (S.card : ℚ) * p - S.card * ((S.card : ℚ) - 1) / 2 * p ^ 2 ≤ (S.biUnion E).dens := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hb : ((E x ∩ S.biUnion E).dens : ℚ) ≤ S.card * p ^ 2 := calc
      _ = ((S.biUnion fun z ↦ E x ∩ E z).dens : ℚ) := by rw [Finset.inter_biUnion]
      _ ≤ ∑ z ∈ S, ((E x ∩ E z).dens : ℚ) := by exact_mod_cast Finset.dens_biUnion_le
      _ = _ := by
        rw [Finset.sum_congr rfl (fun z hz ↦ hp x z (fun he ↦ hx (he ▸ hz)))]
        simp
    have hu : ((E x ∪ S.biUnion E).dens : ℚ) + (E x ∩ S.biUnion E).dens =
        (E x).dens + (S.biUnion E).dens := by exact_mod_cast Finset.dens_union_add_dens_inter _ _
    rw [hm] at hu
    rw [Finset.card_insert_of_notMem hx, Finset.biUnion_insert]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [ih, hb, hu]

/-- **Second-order lower bound on hash-image coverage.**
Let $S$ contain $t$ distinct inputs and let $y$ be a fixed member of a finite output alphabet
of size $q>0$. A uniformly drawn seed from a nonempty finite set selects a hash. Suppose every
input hashes uniformly marginally and every two distinct inputs hash uniformly as an ordered
pair. The probability of hitting $y$ on $S$ is at least $t/q-t(t-1)/(2q^2)$ (rational
subtraction). No independence among triples is assumed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book
gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The bound
$t/q-t(t-1)/(2q^2)$ with the exact unordered-pair count, arbitrary finite output alphabet and
separately assumed uniform marginals is proved here. -/
public theorem hitProbability_second_order (f : K → X → Y) (hi : IsPairwiseIndependent f)
    (hm : ∀ x y, ((Finset.univ.filter fun k ↦ f k x = y).dens : ℚ) = (Fintype.card Y : ℚ)⁻¹)
    (S : Finset X) (y : Y) :
    let t : ℚ := S.card
    let q : ℚ := Fintype.card Y
    t / q - t * (t - 1) / (2 * q ^ 2) ≤ hitProbability f S y := by
  classical
  let E := fun x ↦ cell f x y
  have hpair (x z : X) (hxz : x ≠ z) : ((E x ∩ E z).dens : ℚ) = (Fintype.card Y : ℚ)⁻¹ ^ 2 := by
    have heq : E x ∩ E z = Finset.univ.filter (fun k ↦ (f k x, f k z) = (y, y)) := by
      ext; simp [E, cell, Prod.mk.injEq]
    rw [heq, Finset.nnratCast_dens]
    simpa [jointProbability, jointCount, Fintype.card_prod, sq] using hi hxz y y
  have heq : S.biUnion E = Finset.univ.filter (fun k ↦ y ∈ S.image (f k)) := by
    ext; simp [E, cell]
  have h := union_lower E (Fintype.card Y : ℚ)⁻¹ (fun x ↦ hm x y) hpair S
  rw [heq] at h
  simpa [hitProbability, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-- **A sparse set hits each target with probability at least three quarters of its load.**
In a uniformly seeded hash family on a domain with at least two elements, assume that distinct
inputs have uniform joint output on $Y^2$, where $q=|Y|>0$ is finite. For any $t$-element input
set $S$ with $2t\le q$ and any fixed $y\in Y$, the probability that some member of $S$ maps to
$y$ is at least $3t/(4q)$. The seed set is finite and nonempty; $S$ may be empty.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book
gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The
fixed-target bound for arbitrary output size $q$, deriving marginals from a nontrivial domain,
is proved here. -/
public theorem sparse_hitProbability [Nontrivial X] (f : K → X → Y) (hi : IsPairwiseIndependent f)
    (S : Finset X) (hs : 2 * S.card ≤ Fintype.card Y) (y : Y) :
    3 * S.card / (4 * (Fintype.card Y : ℚ)) ≤ hitProbability f S y := by
  classical
  have : Nonempty Y := ⟨y⟩
  have hm (x : X) (v : Y) : ((cell f x v).dens : ℚ) = (Fintype.card Y : ℚ)⁻¹ := by
    obtain ⟨z, hzx⟩ := exists_ne x
    have he (b : Y) : (cell f x v).filter (fun k ↦ f k z = b) =
        Finset.univ.filter (fun k ↦ (f k x, f k z) = (v, b)) := by
      ext; simp [cell, Prod.mk.injEq]
    have hsplit := Finset.dens_eq_sum_dens_fiberwise (s := Finset.univ) (t := cell f x v)
      (f := fun k ↦ f k z) (fun _ _ ↦ Finset.mem_univ _)
    have hh (b : Y) : (((cell f x v).filter fun k ↦ f k z = b).dens : ℚ) =
        (Fintype.card (Y × Y) : ℚ)⁻¹ := by
      rw [he, Finset.nnratCast_dens]; exact hi hzx.symm v b
    calc
      _ = ∑ b : Y, (((cell f x v).filter fun k ↦ f k z = b).dens : ℚ) := by exact_mod_cast hsplit
      _ = _ := by simp [hh, Fintype.card_prod, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  apply le_trans _ (hitProbability_second_order f hi hm S y)
  have hq : (0 : ℚ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have ht : 2 * (S.card : ℚ) ≤ Fintype.card Y := by exact_mod_cast hs
  field_simp
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ S.card by positivity) (sub_nonneg.mpr ht)]

/-- **Sparse coverage for an independent uniform target.** Let a uniformly random seed from
a nonempty finite set select a map on a domain with at least two points. Assume every pair
of distinct inputs has uniform joint output in a finite $q$-element alphabet, $q>0$, with
decidable equality. If an input set has $t$ members and $2t\le q$, then the mean hit
probability over an independently uniform target is at least $3t/(4q)$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.4, Claim 8.13.1 and its proof, p. 155,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a set of $t\le 2^{k-1}$ bitstrings and an independent uniform $k$-bit target, the book
gives hit probability at least $3t/(4\cdot2^k)$ and argues first for fixed targets. The
averaged bound for arbitrary finite output alphabets of size $q$ rather than $k$-bit targets
is proved here. -/
public theorem sparse_average_hitProbability [Nontrivial X] [Nonempty Y] (f : K → X → Y)
    (hi : IsPairwiseIndependent f) (S : Finset X) (hs : 2 * S.card ≤ Fintype.card Y) :
    3 * S.card / (4 * (Fintype.card Y : ℚ)) ≤
      (∑ y : Y, hitProbability f S y) / Fintype.card Y := by
  have hq : (0 : ℚ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  apply (le_div_iff₀ hq).mpr
  calc
    _ = ∑ _y : Y, 3 * S.card / (4 * (Fintype.card Y : ℚ)) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun y _ => sparse_hitProbability f hi S hs y

end MathlibExt.Complexity.AffineHash
