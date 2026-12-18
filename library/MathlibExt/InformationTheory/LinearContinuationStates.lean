/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Continuations and minimum deterministic trellis width

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161.
Vadhan asks about distance, dimension and systematic encodings of linear codes. The continuation
equivalence, layer counts and deterministic state lower bound are derived here, without a
coordinate-order optimization claim. -/

@[expose] public section

namespace InformationTheory.LinearTrellis

open Finset Module
variable {K J : Type*} [Field K] [DecidableEq J]
local notation "W" => (J → K)

/-- **Coordinate restriction with zero padding.**
Keep coordinates in the read set $S$ and zero the others. This represents a prefix without
choosing an ordering of its coordinates; the complement operator is the future projection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161;
the exercise uses coordinate restriction for systematic encoding. Zero padding here keeps all
layers in a common ambient space. -/
def mask (S : Finset J) : W →ₗ[K] W where
  toFun x j := if j ∈ S then x j else 0
  map_add' := by intro x y; funext j; split_ifs <;> simp_all
  map_smul' := by intro a x; funext j; split_ifs <;> simp_all

private lemma idem (S : Finset J) (x : W) : mask S (mask S x) = mask S x := by
  funext j; by_cases h : j ∈ S <;> simp [mask, h]
private lemma rest (S : Finset J) (x : W) : mask S (x - mask S x) = 0 := by
  rw [map_sub, idem, sub_self]

/-- **Live syndrome map on accepted words.**
Send a codeword to its past part modulo the entire code. The image is the live state
space: unlike an arbitrary quotient syndrome, every member occurs along an accepted word.
Two words on the same path prefix yield the same state regardless of their future parts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; this syndrome representation of deterministic states is derived here using both sides of a cut. -/
def state (C : Submodule K W) (S : Finset J) : C →ₗ[K] (W ⧸ C) := C.mkQ ∘ₗ mask S ∘ₗ C.subtype

/-- **Legal suffixes following a prefix.**
Keep exactly the future-supported words $y$ such that adjoining $y$ to the given past
makes a codeword. Input outside $S$ is ignored. An empty set means this prefix is dead.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; the language of continuations is introduced here, not part of the systematic encoding exercise. -/
def suffixes (C : Submodule K W) (S : Finset J) (x : W) : Set W :=
  {y | mask S y = 0 ∧ mask S x + y ∈ C}

private def fiber (C : Submodule K W) (S : Finset J) (z : W ⧸ C) : Set W :=
  {y | mask S y = 0 ∧ C.mkQ y = -z}
private lemma fiber_eq (C : Submodule K W) (S : Finset J) (x : W) :
    suffixes C S x = fiber C S (C.mkQ (mask S x)) := by
  ext y; change (_ ∧ _ ∈ C) ↔ _ ∧ _; rw [← Submodule.Quotient.mk_eq_zero]; change
    (_ ∧ C.mkQ (mask S x + y) = 0) ↔ _; rw [map_add, add_comm, add_eq_zero_iff_eq_neg]
private lemma complete (C : Submodule K W) (S : Finset J) (c : C) :
    c.val - mask S c.val ∈ suffixes C S c.val := ⟨rest .., by simp⟩

/-- **Continuation cosets and the equal-or-disjoint dichotomy.**
Given one valid completion $y_0$, all completions are obtained by adding to it a codeword
supported in the future. At a live prefix $x$, another prefix has precisely those same
completions iff their padded pasts have equal syndromes. Otherwise the sets are disjoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161;
the coset statement and its implications for deterministic states are local linear-code results.
-/
theorem continuation (C : Submodule K W) (S : Finset J) (x z y₀ : W) (hy : y₀ ∈ suffixes C S x) :
    (∀ y, y ∈ suffixes C S x ↔ mask S (y - y₀) = 0 ∧ y - y₀ ∈ C) ∧
    (suffixes C S x = suffixes C S z ↔ C.mkQ (mask S x) = C.mkQ (mask S z)) ∧
    (C.mkQ (mask S x) ≠ C.mkQ (mask S z) → Disjoint (suffixes C S x) (suffixes C S z)) := by
  obtain ⟨zero, mem⟩ := hy
  have clash (y) (hx : y ∈ suffixes C S x) (hz : y ∈ suffixes C S z) :
      C.mkQ (mask S x) = C.mkQ (mask S z) := by
    rw [fiber_eq] at hx hz; exact neg_injective (hx.2.symm.trans hz.2)
  refine ⟨fun y ↦ ?_, ⟨fun h ↦ clash y₀ ⟨zero, mem⟩ (h ▸ And.intro zero mem), fun h ↦ ?_⟩,
    fun h ↦ Set.disjoint_left.mpr fun _ hy hz ↦ h (clash _ hy hz)⟩
  · change (_ ∧ _ ∈ C) ↔ _; rw [map_sub, zero, sub_zero]; apply and_congr_right; intro _
    constructor
    · intro h; simpa using C.sub_mem h mem
    · intro h; convert C.add_mem mem h using 1; abel
  · simp only [fiber_eq, h]

/-- **Which syndromes are live.**
A prefix is extendible iff its syndrome belongs to the image of the state map on codewords.
In particular every state in this image has a nonempty continuation set. A prefix failing
this test gets a single common dead state in a total deterministic implementation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; liveness is derived here for the cut language. -/
theorem live (C : Submodule K W) (S : Finset J) (x : W) :
    (suffixes C S x).Nonempty ↔ C.mkQ (mask S x) ∈ (state C S).range := by
  constructor
  · rintro ⟨y, hy, mem⟩; refine ⟨⟨_, mem⟩, ?_⟩
    change C.mkQ (mask S (mask S x + y)) = _; simp only [map_add, idem, hy, add_zero]
  · rintro ⟨c, h⟩; have eq := (continuation C S c.val x _ (complete C S c)).2.1.mpr h
    exact ⟨_, eq ▸ complete C S c⟩

/-- **Direct sum of the two shortened codes and the live quotient.**
On $C$ project to the past and future. Their kernels are respectively the codewords
supported entirely in the future and entirely in the past. They have trivial intersection,
and their sum is exactly the kernel of the state map. Quotienting by that sum therefore
gives a linear equivalence with the space of live states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3)–(4), p. 161; these two shortened subcodes and the state-space quotient are identified here, not in the source. -/
theorem quotient (C : Submodule K W) (S : Finset J) :
    let p := mask S ∘ₗ C.subtype; let f := C.subtype - p
    Disjoint p.ker f.ker ∧ (state C S).ker = p.ker ⊔ f.ker ∧
      Nonempty ((C ⧸ (p.ker ⊔ f.ker)) ≃ₗ[K] (state C S).range) := by
  intro p f
  have dis : Disjoint p.ker f.ker := Submodule.disjoint_def.mpr fun c hp hf ↦ by
    apply Subtype.ext; change mask S c.val = 0 at hp; change c.val - mask S c.val = 0 at hf
    rwa [hp, sub_zero] at hf
  have eq : (state C S).ker = p.ker ⊔ f.ker := by
    apply le_antisymm
    · intro c hc; have h : mask S c.val ∈ C := (Submodule.Quotient.mk_eq_zero C).mp hc
      let b : C := ⟨mask S c.val, h⟩
      refine Submodule.mem_sup.mpr ⟨c - b, ?_, b, ?_, sub_add_cancel ..⟩
      · exact rest S c.val
      · change mask S c.val - mask S (mask S c.val) = 0; rw [idem, sub_self]
    · apply sup_le
      · intro c hc; change mask S c.val = 0 at hc
        change C.mkQ (mask S c.val) = 0; rw [hc, map_zero]
      · intro c hc; change c.val - mask S c.val = 0 at hc
        apply (Submodule.Quotient.mk_eq_zero C).mpr
        change mask S c.val ∈ C; rw [← sub_eq_zero.mp hc]; exact c.property
  exact ⟨dis, eq, ⟨(Submodule.quotEquivOfEq _ _ eq.symm).trans (state C S).quotKerEquivRange⟩⟩

private lemma realizable (C : Submodule K W) (S : Finset J) (x : W) :
    (suffixes C S x).Nonempty ↔ ∃ c : C, mask S c.val = mask S x := by
  rw [live]; constructor
  · intro h; obtain ⟨y, hy, mem⟩ := (live C S x).mpr h
    exact ⟨⟨_, mem⟩, by change mask S (mask S x + y) = _; simp [idem, hy]⟩
  · rintro ⟨c, h⟩; exact ⟨c, congrArg C.mkQ h⟩

/-- **Canonical deterministic state with one dead marker.**
Store the past syndrome if it is live, and `none` otherwise. The argument is a padded
prefix: changing any unread coordinate does not affect the result. A live syndrome is
reachable at this layer by definition; the dead marker need not be reachable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; the coordinate-prefix machine is constructed here. -/
noncomputable def record (C : Submodule K W) (S : Finset J) (x : W) : Option (W ⧸ C) := by
  classical exact if C.mkQ (mask S x) ∈ (state C S).range then some (C.mkQ (mask S x)) else none

/-- **Read one new symbol without referring to the old prefix.**
Add its one-coordinate syndrome to the stored state and keep the result only if it is
live at the new cut. A dead state stays dead. This is a mathematical deterministic
transition; no performance bound for testing membership in the live subspace is intended.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; this transition is a local trellis result beyond coordinate projection. -/
noncomputable def step (C : Submodule K W) (S : Finset J) (j : J) (v : K)
    (q : Option (W ⧸ C)) : Option (W ⧸ C) := by
  classical exact q.bind fun z ↦ let t := z + C.mkQ (Pi.single j v)
                                 if t ∈ (state C (insert j S)).range then some t else none

open Classical in
/-- **One machine realizes all cuts of any ordering.**
The initial state is the zero syndrome. Each fresh coordinate advances the canonical state
to the canonical state at the enlarged cut. Upon reading the entire word the only live
state is zero, reached exactly by members of the code. Inducting these transitions along
any ordering therefore realizes all of its layers at once, not just a different machine
for each cut in isolation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3)–(4), p. 161; the deterministic syndrome updates and acceptance criterion are derived here. -/
theorem transitions [Fintype J] (C : Submodule K W) (x : W) : record C ∅ x = some 0 ∧
    (∀ S j, j ∉ S → step C S j (x j) (record C S x) = record C (insert j S) x) ∧
    record C univ x = (if x ∈ C then some 0 else none) := by
  classical
  have empty : mask ∅ x = 0 := by ext; simp [mask]
  have full (u : W) : mask univ u = u := by ext; simp [mask]
  refine ⟨by simp [record, empty], ?_, ?_⟩
  · intro S j hj
    have inc : mask (insert j S) x = mask S x + Pi.single j (x j) := by
      funext k; by_cases e : k = j <;> by_cases h : k ∈ S <;> simp_all [mask]
    by_cases h : C.mkQ (mask S x) ∈ (state C S).range
    · simp only [record, step, ite_eq_left h, Option.bind_some, inc, map_add]
    · have new : C.mkQ (mask (insert j S) x) ∉ (state C (insert j S)).range := by
        intro q; obtain ⟨c, hc⟩ := (realizable ..).mp ((live ..).mpr q)
        apply h; refine (live ..).mp ((realizable ..).mpr ⟨c, ?_⟩)
        funext k; have eq := congrFun hc k; by_cases hk : k ∈ S <;> simp_all [mask]
      simp only [step, record, ite_eq_right h, ite_eq_right new, Option.bind_none]
  · have h : C.mkQ x ∈ (state C univ).range ↔ x ∈ C := by
      constructor
      · rintro ⟨c, hc⟩; change C.mkQ (mask univ c.val) = _ at hc
        rw [full, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr c.property] at hc
        exact (Submodule.Quotient.mk_eq_zero C).mp hc.symm
      · intro hx; exact ⟨⟨x, hx⟩, congrArg C.mkQ (full x)⟩
    simp only [record, full, h]; split_ifs with hx
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hx]
    · rfl

/-- **Exact state count in two equivalent rank forms.**
For a finite alphabet field with $q$ elements and a finite coordinate set $J$, the live width
is $q^d$, where $d$ is the dimension of the live syndrome image. To compute $d$, subtract both
shortened dimensions from the code dimension, or add both projection ranks and subtract the
code dimension. These are absolute state counts for a fixed cut.

Sources: N. Kashyap, arXiv:0705.1384, §§2.1–2.2 (not read; unverified), for the rank expression
$r(S)+r(S^c)-r(E)$ of the state dimension at a fixed cut. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161;
the exercise concerns systematic projections. The live count $q^d$ and its identification with
continuation classes, and the extra reachable reject state, are proved here. -/
theorem width [Finite J] (C : Submodule K W) (S : Finset J) :
    let p := mask S ∘ₗ C.subtype; let f := C.subtype - p; let d := finrank K (state C S).range
    Nat.card (state C S).range = Nat.card K ^ d ∧
    d = finrank K C - finrank K p.ker - finrank K f.ker ∧
    d = finrank K p.range + finrank K f.range - finrank K C := by
  intro p f d; obtain ⟨dis, ker, _⟩ := quotient C S
  have H := (state C S).finrank_range_add_finrank_ker; rw [ker] at H
  have sum := p.ker.finrank_sup_add_finrank_inf_eq f.ker; rw [dis.eq_bot] at sum; simp at sum
  have pDim := p.finrank_range_add_finrank_ker; have fDim := f.finrank_range_add_finrank_ker
  change d + finrank K ↥(p.ker ⊔ f.ker) = _ at H
  exact ⟨Module.natCard_eq_pow_finrank, by omega, by omega⟩

/-- **Live continuation classes are in bijection with live syndromes.**
On accepted paths, two prefixes merge precisely when they allow the same suffixes. The
nonempty suffix sets are in one-to-one correspondence with the image of the state map.
Consequently their cardinality, not just a bound on it, is the live syndrome count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; this counting correspondence is derived here for the trellis interpretation. -/
theorem classes (C : Submodule K W) (S : Finset J) :
    (Set.range fun c : C ↦ suffixes C S c.val).ncard = Nat.card (state C S).range := by
  let f (z : (state C S).range) := fiber C S z.val
  have lift (c : C) : f ((state C S).rangeRestrict c) = suffixes C S c.val := (fiber_eq ..).symm
  have onto (z : (state C S).range) : ∃ c, (state C S).rangeRestrict c = z := by
    obtain ⟨c, h⟩ := z.property; exact ⟨c, Subtype.ext h⟩
  have eq : (Set.range fun c : C ↦ suffixes C S c.val) = Set.range f := by
    ext t; constructor
    · rintro ⟨c, rfl⟩; exact ⟨_, lift c⟩
    · rintro ⟨z, rfl⟩; obtain ⟨c, rfl⟩ := onto z; exact ⟨c, (lift c).symm⟩
  rw [eq]; apply Set.ncard_range_of_injective; intro x y h
  obtain ⟨c, rfl⟩ := onto x; obtain ⟨b, rfl⟩ := onto y; rw [lift, lift] at h
  exact Subtype.ext ((continuation C S c.val b.val _ (complete C S c)).2.1.mp h)

open Classical in
/-- **Exact total layer count, with a dead state only when needed.**
Over a finite field with finitely many coordinates, allow all prefixes, whether extendible or
not. Their distinct suffix sets consist of all live classes and exactly one more class iff some
prefix cannot be completed. In particular, adding a dead state at every cut needlessly overcounts
layers where every prefix is live.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161;
the distinction between trim and total deterministic recognition is made here for the coordinate
cut. -/
theorem total [Finite K] [Finite J] (C : Submodule K W) (S : Finset J) :
    (Set.range (suffixes C S)).ncard = Nat.card (state C S).range +
      (if ∃ x, suffixes C S x = ∅ then 1 else 0) := by
  classical
  let L := Set.range fun c : C ↦ suffixes C S c.val
  have sub : L ⊆ Set.range (suffixes C S) := by rintro _ ⟨c, rfl⟩; exact ⟨c.val, rfl⟩
  have ne : ∅ ∉ L := by rintro ⟨c, h⟩; exact Set.nonempty_iff_ne_empty.mp ⟨_, complete C S c⟩ h
  have dich (x : W) : suffixes C S x = ∅ ∨ suffixes C S x ∈ L := by
    by_cases h : (suffixes C S x).Nonempty
    · obtain ⟨c, hc⟩ := (live ..).mp h
      exact Or.inr ⟨c, (continuation C S c.val x _ (complete C S c)).2.1.mpr hc⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)
  split_ifs with h
  · have eq : Set.range (suffixes C S) = insert ∅ L := by
      apply Set.Subset.antisymm _ (Set.insert_subset h sub); rintro _ ⟨x, rfl⟩; exact dich x
    rw [eq, Set.ncard_insert_of_notMem ne, classes]
  · have eq : Set.range (suffixes C S) = L := by
      apply Set.Subset.antisymm _ sub; rintro _ ⟨x, rfl⟩
      exact (dich x).resolve_left (fun hx ↦ h ⟨x, hx⟩)
    rw [eq, classes, add_zero]

private lemma readout_bound {A T U : Type*} [Finite A] (g : A → T) (r : T → U) :
    (Set.range (r ∘ g)).ncard ≤ (Set.range g).ncard := by
  rw [Set.range_comp]; exact Set.ncard_image_le (Set.finite_range _)

/-- **Deterministic lower bound for both trimmed and total trellises.**
Over a finite field with finitely many coordinates, any state reached after reading a prefix
determines the set of accepted future strings; this property is the only assumption on the state
encoder and readout. Count only states reached by codeword prefixes for the trimmed bound, and
all reachable states for the total bound. Taking the continuation set itself as the state attains
each bound; `transitions` gives compatible incremental syndrome representatives across layers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3)–(4), p. 161;
these deterministic minimality assertions concern state counts, not systematic encoder
construction or optimization over permutations. -/
theorem minimal [Finite K] [Finite J] {T : Type*} (C : Submodule K W) (S : Finset J)
    (encode : W → T) (readout : T → Set W) :
    ((∀ c : C, readout (encode (mask S c.val)) = suffixes C S c.val) →
      Nat.card (state C S).range ≤ (Set.range fun c : C ↦ encode (mask S c.val)).ncard) ∧
    ((∀ x, readout (encode (mask S x)) = suffixes C S x) →
      (Set.range (suffixes C S)).ncard ≤ (Set.range fun x ↦ encode (mask S x)).ncard) := by
  constructor
  · intro ok; rw [← classes]; simp_rw [← ok]
    exact readout_bound (fun c : C ↦ encode (mask S c.val)) readout
  · intro ok; rw [show suffixes C S = (fun x ↦ readout (encode (mask S x))) from
      funext fun x ↦ (ok x).symm]; exact readout_bound (fun x ↦ encode (mask S x)) readout

/-- **A state merges exactly the prefixes with identical continuations.**
At any cut the deterministic syndrome machine identifies two prefixes iff their sets of
acceptable suffixes coincide. This includes dead prefixes, all represented by `none`.
Hence no extra state distinctions beyond those required by the lower bound are stored.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; exact attainment by these syndrome states is proved here for deterministic trellises. -/
theorem canonical (C : Submodule K W) (S : Finset J) (x y : W) :
    record C S x = record C S y ↔ suffixes C S x = suffixes C S y := by
  classical
  simp only [record, ← live]; split_ifs with hx hy hy
  · obtain ⟨v, hv⟩ := hx; simpa only [Option.some.injEq] using
      (continuation C S x y v hv).2.1.symm
  · simp [Set.not_nonempty_iff_eq_empty.mp hy, Set.nonempty_iff_ne_empty.mp hx]
  · simp [Set.not_nonempty_iff_eq_empty.mp hx, Ne.symm (Set.nonempty_iff_ne_empty.mp hy)]
  · simp [Set.not_nonempty_iff_eq_empty.mp hx, Set.not_nonempty_iff_eq_empty.mp hy]

/-- **A path run from the empty prefix.**
Process the listed coordinates from right to left, starting at the empty cut. With no
repetition the result is the canonical state on those coordinates; reverse a left-to-right schedule.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; the layer run for any order is established here. -/
theorem run [Finite J] (C : Submodule K W) (x : W) (l : List J) (h : l.Nodup) :
    l.foldr (fun j (z : Finset J × Option (W ⧸ C)) ↦ (insert j z.1, step C z.1 j (x j) z.2))
      (∅, some 0) = (l.toFinset, record C l.toFinset x) := by
  let := Fintype.ofFinite J
  induction l with
  | nil => simp [(transitions C x).1]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp h
    simp only [List.foldr_cons, ih hl, List.toFinset_cons, Prod.mk.injEq, true_and]
    exact (transitions C x).2.1 l.toFinset j (by simpa using hj)

end InformationTheory.LinearTrellis
