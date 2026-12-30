/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.PeriodicityLemma
import MathlibExt.Combinatorics.Words.ConjugateWords
import MathlibExt.Data.List.EquivalentDeletions

/-!
# Equivalent indels and their UPS coordinates

An indel inserts a nonempty word `d` into a reference sequence `R` after its first `p` letters,
or deletes the `|d|` letters of `R` that follow its first `p` letters, which must then spell `d`.
Two indels of the same type and length are equivalent when they produce the same alternate
sequence, so that in a repeat one variant can be written at many positions. The indels equivalent
to a given one occupy one contiguous region of positions, their region of equivalence, along
which their indel strings are cyclic permutations of one another (Hasan, Wu, Watson and Zhang,
Theorem 1). The UPS-indel algorithm of Hasan, Wu, Watson and Zhang extends the region from a call
as far as possible, and their Universal Positioning System (UPS) coordinate records the type of
an indel, its indel string and the range of the region. Here the string is the one at the left
end of the range, as in their reading of `+ CTTC [62298 − 62302]` as an insertion of `CTTC` at
the first position of the range, and two indel calls describe the same variant exactly when
their UPS coordinates agree.

## Main definitions

* `Cslib.Bioinformatics.Variants.IndelCall`: an indel call `(t, p, d)`, made of a type,
  insertion or deletion, a position and an indel string.
* `IndelCall.IsValid`, `IndelCall.alt` and `IndelCall.Equivalent`: the calls that are valid on a
  reference, their alternate sequences, and equivalent calls.
* `regionOfEquivalence`: the positions of the calls equivalent to a call.
* `upsCoordinate`: the UPS coordinate `(t, d₁, a, b)` of a call.

## Main results

* `equivalent_indels_are_cyclic_permutations`: for a valid call `x`, the region of equivalence is
  an interval `[a, b]` around its position; the calls equivalent to `x` are the calls of its type
  at the positions `q` of `[a, b]` whose strings are `d₁.rotate (q - a)`, where `d₁` is the string
  at `a`; their strings are cyclic permutations of one another, through
  `MetaMathlibExt.tupleRotationOrbit`; two of them at positions `i ≤ j` have strings `u ++ v` and
  `v ++ u`, and the stretch of the reference between them is `(u v)^k u`; and a valid call is
  equivalent to `x` exactly when it has the same UPS coordinate.

The proof reads the calls of one type as the deletions of length `|d|` from one word, the
reference for deletions and the alternate sequence for insertions, and takes their contiguity
from `List.contiguity_of_equivalent_deletions`; along a region that word has period `|d|`
(`List.HasPeriod`), and the conjugacy step is `MetaMathlibExt.append_eq_append_iff_conjugate`,
whose forward direction is Lemma 2 of Lyndon and Schützenberger.

## References

* M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for
  Indels", Scientific Reports 7 (2017), 14106, Materials and Methods: the definitions, Theorem 1
  with its proof, the UPS-indel algorithm (Table 2) and the reading of the UPS-coordinate.
* R. C. Lyndon and M.-P. Schützenberger, "The equation `a^M = b^N c^P` in a free group",
  Michigan Mathematical Journal 9 (1962), 289–298, §2, Lemma 2 (p. 290).
-/

namespace Cslib.Bioinformatics.Variants

@[expose] public section

variable {α : Type*}

/-! ### Indel calls -/

-- The type of an indel: an insertion or a deletion.
inductive IndelType where
  | insertion
  | deletion
  deriving DecidableEq

/-- **Indel call.** An indel call over an alphabet `α` (any type) is a triple `(t, p, d)` of a
type `t`, insertion or deletion, a natural number `p`, its position, and a word `d : List α`, its
indel string. On a reference sequence, the position counts the letters before the indel
(`IndelCall.alt`).

Source: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System
for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Alternate Sequence": an
indel is an insertion or a deletion of a given length that occurs at a given position in the
reference sequence. -/
structure IndelCall (α : Type*) where
  -- The type: insertion or deletion.
  type : IndelType
  -- The position: the number of letters of the reference before the indel.
  pos : ℕ
  -- The indel string: the inserted or deleted word.
  str : List α

namespace IndelCall

/-- **Indel call valid on a reference.** Let `R` be a word over `α`, read as a reference
sequence. An indel call `(t, p, d)` is valid on `R` when its indel string `d` is nonempty and
either `t` is insertion and `p ≤ |R|`, or `t` is deletion, `p + |d| ≤ |R|` and `d` is the word
`(R.drop p).take |d|` of the `|d|` letters of `R` that follow its first `p` letters, which is
`R[p+1..p+|d|]` when the letters of `R` are numbered from `1`.

Source: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System
for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Alternate Sequence": an
indel is an insertion or a deletion that occurs at a given position in the reference
sequence. -/
def IsValid (R : List α) (x : IndelCall α) : Prop :=
  x.str ≠ [] ∧
    match x.type with
    | .insertion => x.pos ≤ R.length
    | .deletion => x.pos + x.str.length ≤ R.length ∧ (R.drop x.pos).take x.str.length = x.str

/-- **Alternate sequence of an indel call.** Let `R` be a word over `α`, read as a reference
sequence, and `(t, p, d)` an indel call. Its alternate sequence on `R` is
`R.take p ++ d ++ R.drop p`, obtained by inserting `d` after the first `p` letters of `R`, when
`t` is insertion, and `R.take p ++ R.drop (p + |d|)`, obtained by deleting the `|d|` letters that
follow the first `p` letters of `R`, when `t` is deletion. With the letters of `R` numbered from
`1`, these are `R[1..p] d R[p+1..]` and `R[1..p] R[p+|d|+1..]`. Here `R.take p` keeps and
`R.drop p` removes the first `min p |R|` letters of `R`, so the formula applies to every call.

Source: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System
for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Alternate Sequence":
the alternate sequence `R′_I = R + p` of an insertion `p` and `R′_D = R − p` of a deletion
`p`. -/
def alt (R : List α) (x : IndelCall α) : List α :=
  match x.type with
  | .insertion => R.take x.pos ++ x.str ++ R.drop x.pos
  | .deletion => R.take x.pos ++ R.drop (x.pos + x.str.length)

/-- **Equivalent indel calls.** Let `R` be a word over `α`, read as a reference sequence. Two
indel calls `x` and `y` are equivalent on `R` when both are valid on `R` (`IndelCall.IsValid`),
they have the same type, their indel strings have the same length, and they have the same
alternate sequence on `R` (`IndelCall.alt`).

Source: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System
for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Equivalent Indels": two
indels are equivalent if and only if they produce the same alternate sequence, and equivalent
indels have the same type and the same length. -/
def Equivalent (R : List α) (x y : IndelCall α) : Prop :=
  x.IsValid R ∧ y.IsValid R ∧ x.type = y.type ∧ x.str.length = y.str.length ∧ x.alt R = y.alt R

-- Validity is decidable over an alphabet with decidable equality.
instance [DecidableEq α] (R : List α) (x : IndelCall α) : Decidable (x.IsValid R) := by
  rcases x with ⟨_ | _, p, d⟩ <;> dsimp only [IsValid] <;> infer_instance

-- Equivalence is decidable over an alphabet with decidable equality.
instance [DecidableEq α] (R : List α) (x y : IndelCall α) : Decidable (x.Equivalent R y) := by
  dsimp only [Equivalent]
  infer_instance

end IndelCall

/-- **Region of equivalence of an indel call.** Let `R` be a word over `α`, read as a reference
sequence, and `x` an indel call. The region of equivalence of `x` on `R` is the set of the
positions of the indel calls that are equivalent to `x` on `R` (`IndelCall.Equivalent`).

Source: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System
for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Region of Equivalence":
the range of positions in the reference sequence where equivalent indels occur. -/
def regionOfEquivalence (R : List α) (x : IndelCall α) : Set ℕ :=
  {q | ∃ y : IndelCall α, x.Equivalent R y ∧ y.pos = q}

/-- **UPS coordinate of an indel call.** Let `R` be a word over `α`, read as a reference
sequence, and `x = (t, p, d)` an indel call. Let `a` and `b` be the infimum and the supremum in
`ℕ` of the region of equivalence of `x` (`regionOfEquivalence`), where `sInf ∅ = 0` and the
supremum of an empty or unbounded set is `0`. The UPS (Universal Positioning System) coordinate
of `x` is the quadruple `(t, d₁, a, b)`, where `d₁ = ((x.alt R).drop a).take |d|`, the first
`|d|` letters after the first `a` letters of the alternate sequence of `x` (`IndelCall.alt`), when
`t` is insertion, and `d₁ = (R.drop a).take |d|`, the first `|d|` letters after the first `a`
letters of `R`, when `t` is deletion (fewer letters when the word ends earlier).

Source: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System
for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods: the UPS-coordinate, the
sign of the type followed by the indel string and by the range of the region of equivalence that
the UPS-indel algorithm (Table 2) finds, as the reading of the UPS-coordinate in the UVCF file
takes it, where `+ CTTC [62298 − 62302]` means an insertion of `CTTC` at the first position of
the range. -/
noncomputable def upsCoordinate (R : List α) (x : IndelCall α) : IndelType × List α × ℕ × ℕ :=
  let a := sInf (regionOfEquivalence R x)
  let b := sSup (regionOfEquivalence R x)
  match x.type with
  | .insertion => (.insertion, ((x.alt R).drop a).take x.str.length, a, b)
  | .deletion => (.deletion, (R.drop a).take x.str.length, a, b)

/-! ### Blocks along a periodic stretch -/

/- When `W[k] = W[k + ℓ]` for `i ≤ k < j`, the stretch `W[i], …, W[j + ℓ - 1]` has period `ℓ`. -/
private theorem hasPeriod_stretch {W : List α} {ℓ i j : ℕ} (hij : i ≤ j)
    (hj : j + ℓ ≤ W.length) (h : ∀ k (_ : i ≤ k) (_ : k < j), W[k] = W[k + ℓ]) :
    ((W.drop i).take (j - i + ℓ)).HasPeriod ℓ := by
  rw [List.hasPeriod_iff_getElem?]
  intro t ht
  simp only [List.length_take, List.length_drop] at ht
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, List.getElem?_drop, show i + (t + ℓ) = i + t + ℓ by omega,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    h (i + t) (by omega) (by omega)]

/- Along a stretch with period `ℓ`, the length-`ℓ` block at `j` is the block at `i` rotated
`j - i` times. -/
private theorem drop_take_eq_rotate {W : List α} {ℓ i j : ℕ} (hij : i ≤ j)
    (hj : j + ℓ ≤ W.length) (h : ∀ k (_ : i ≤ k) (_ : k < j), W[k] = W[k + ℓ]) :
    (W.drop j).take ℓ = ((W.drop i).take ℓ).rotate (j - i) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_rotate]
    omega
  · intro t h₁ h₂
    simp only [List.length_take, List.length_drop] at h₁
    have hℓ : 0 < ℓ := by omega
    have hmod : (t + (j - i)) % ℓ < ℓ := Nat.mod_lt _ hℓ
    -- The stretch from `i` has period `ℓ`, so its letter at `t + (j - i)` is its letter at
    -- `(t + (j - i)) % ℓ`.
    have key := (hasPeriod_stretch hij hj h).getElem?_mod ℓ (t + (j - i)) _
      (by simp only [List.length_take, List.length_drop]; omega)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, show i + (t + (j - i)) = j + t by omega,
      List.getElem?_eq_getElem (by omega : i + (t + (j - i)) % ℓ < W.length),
      List.getElem?_eq_getElem (by omega : j + t < W.length), Option.some_inj] at key
    rw [List.getElem_rotate]
    simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop,
      show min ℓ (W.length - i) = ℓ by omega]
    exact key.symm

/- Along a stretch with period `ℓ`, the length-`ℓ` block at `i` followed by the stretch `S` from
`i` to `j` is `S` followed by the block at `j`: the stretch is a prefix of its first `ℓ` letters
followed by itself, which is what its period `ℓ` means. -/
private theorem drop_take_append_eq {W : List α} {ℓ i j : ℕ} (hij : i ≤ j)
    (hj : j + ℓ ≤ W.length) (h : ∀ k (_ : i ≤ k) (_ : k < j), W[k] = W[k + ℓ]) :
    (W.drop i).take ℓ ++ (W.drop i).take (j - i) =
      (W.drop i).take (j - i) ++ (W.drop j).take ℓ := by
  have hP := hasPeriod_stretch hij hj h
  set V := (W.drop i).take (j - i + ℓ) with hV
  have hlen : V.length = j - i + ℓ := by
    simp only [hV, List.length_take, List.length_drop]
    omega
  have h₁ : V.take ℓ = (W.drop i).take ℓ := by
    rw [hV, List.take_take, Nat.min_eq_left (by omega)]
  have h₂ : V.take (j - i) = (W.drop i).take (j - i) := by
    rw [hV, List.take_take, Nat.min_eq_left (by omega)]
  have h₃ : V.drop (j - i) = (W.drop j).take ℓ := by
    rw [hV, List.drop_take, List.drop_drop, show j - i + ℓ - (j - i) = ℓ by omega,
      show i + (j - i) = j by omega]
  have hpre : V = (V.take ℓ ++ V).take V.length := List.prefix_iff_eq_take.mp hP
  have hlt : (V.take ℓ).length = ℓ := by
    rw [List.length_take]
    omega
  rw [List.take_append, hlt, List.take_of_length_le (by omega), hlen,
    show j - i + ℓ - ℓ = j - i by omega] at hpre
  rw [← h₁, ← h₂, ← h₃, ← hpre, List.take_append_drop]

/- A rotation of a list is the list of a tuple in the rotation orbit of the tuple of its
entries. -/
private theorem rotate_mem_image_tupleRotationOrbit (l : List α) (n : ℕ) :
    l.rotate n ∈ List.ofFn '' MetaMathlibExt.tupleRotationOrbit l.get := by
  by_cases hl : l = []
  · subst hl
    exact ⟨_, MetaMathlibExt.self_mem_tupleRotationOrbit _, by simp⟩
  · have hpos : 0 < l.length := List.length_pos_iff.mpr hl
    rw [MetaMathlibExt.tupleRotationOrbit_eq_shifts hpos]
    refine ⟨fun t => l.get ⟨(t.val + n % l.length) % l.length, Nat.mod_lt _ hpos⟩,
      ⟨n % l.length, Nat.mod_lt _ hpos, fun t => rfl⟩, ?_⟩
    apply List.ext_getElem
    · simp
    · intro t h₁ h₂
      simp [List.getElem_rotate, Nat.add_mod_mod]

/-! ### Equivalent calls as blocks of one word -/

namespace IndelCall

/-- For a reference word $R$ over any alphabet and an indel call $x$, select the alternate
word `x.alt R` for an insertion and $R$ for a deletion. This choice does not require $x$ to
be valid. -/
def longer (R : List α) (x : IndelCall α) : List α :=
  match x.type with
  | .insertion => x.alt R
  | .deletion => R

/- A valid call has a nonempty string, which is the block of `longer R x` at its position. -/
private theorem IsValid.block {R : List α} {x : IndelCall α} (hx : x.IsValid R) :
    0 < x.str.length ∧ x.pos + x.str.length ≤ (longer R x).length ∧
      ((longer R x).drop x.pos).take x.str.length = x.str := by
  obtain ⟨t, p, d⟩ := x
  obtain ⟨hd, hx⟩ := hx
  refine ⟨List.length_pos_iff.mpr hd, ?_⟩
  cases t with
  | insertion =>
    simp only [longer, alt] at hx ⊢
    have := ((List.contiguity_of_equivalent_deletions R d.length).2.2.2.2.2.2 p d
      (R.take p ++ d ++ R.drop p) hx rfl).1 rfl
    exact ⟨this.1, this.2.2⟩
  | deletion =>
    simp only [longer] at hx ⊢
    exact hx

/-- Let $x = (t,p,d)$ be an indel call on a reference word $R$ over any alphabet, with $n = |d|$.
Assume $x$ is valid: $n > 0$ and either $t$ is insertion with $p \le |R|$, or $t$ is deletion
with $p + n \le |R|$ and the $n$ letters after the first $p$ letters of $R$ spell $d$.
Let $W$ be the alternate word of $x$ for an insertion and $R$ for a deletion.
Then $x$ is equivalent on $R$ to a call $y = (u,q,e)$ if and only if $u = t$, $q + n \le |W|$,
deleting the $n$ letters of $W$ after its first $q$ letters leaves the same word as deleting
$n$ letters after its first $p$ letters, and $e$ is the block deleted at $q$. -/
theorem equivalent_iff {R : List α} {x : IndelCall α} (hx : x.IsValid R)
    (y : IndelCall α) :
    x.Equivalent R y ↔ y.type = x.type ∧ y.pos + x.str.length ≤ (longer R x).length ∧
      (longer R x).take y.pos ++ (longer R x).drop (y.pos + x.str.length) =
        (longer R x).take x.pos ++ (longer R x).drop (x.pos + x.str.length) ∧
      y.str = ((longer R x).drop y.pos).take x.str.length := by
  obtain ⟨hℓ, -, -⟩ := hx.block
  obtain ⟨t, p, d⟩ := x
  obtain ⟨u, q, e⟩ := y
  obtain ⟨hd, hx'⟩ := hx
  simp only [Equivalent, IsValid, alt, longer] at hx' ⊢
  cases t with
  | insertion =>
    simp only at hx' ⊢
    have hcd := List.contiguity_of_equivalent_deletions R d.length
    have hp := (hcd.2.2.2.2.2.2 p d (R.take p ++ d ++ R.drop p) hx' rfl).1 rfl
    constructor
    · rintro ⟨-, ⟨he, hu⟩, htu, hlen, halt⟩
      subst htu
      simp only at hu halt
      have hq := (hcd.2.2.2.2.2.2 q e (R.take p ++ d ++ R.drop p) hu hlen.symm).1 halt.symm
      exact ⟨rfl, hq.1, hq.2.1.trans hp.2.1.symm, hq.2.2.symm⟩
    · rintro ⟨rfl, hq, hD, he⟩
      have hlen : e.length = d.length := by
        rw [he, List.length_take, List.length_drop]
        omega
      have hqR : q ≤ R.length := by
        simp only [List.length_append, List.length_take, List.length_drop] at hq
        omega
      refine ⟨⟨hd, hx'⟩, ⟨?_, hqR⟩, rfl, hlen.symm, ?_⟩
      · rw [← List.length_pos_iff, hlen]
        exact hℓ
      · exact ((hcd.2.2.2.2.2.2 q e (R.take p ++ d ++ R.drop p) hqR hlen).2
          ⟨hq, hD.trans hp.2.1, he.symm⟩).symm
  | deletion =>
    simp only at hx' ⊢
    constructor
    · rintro ⟨-, ⟨he, hu⟩, htu, hlen, halt⟩
      subst htu
      simp only at hu halt
      rw [← hlen] at hu halt
      exact ⟨rfl, hu.1, halt.symm, hu.2.symm⟩
    · rintro ⟨rfl, hq, hD, he⟩
      have hlen : e.length = d.length := by
        rw [he, List.length_take, List.length_drop]
        omega
      refine ⟨⟨hd, hx'⟩, ⟨?_, ?_⟩, rfl, hlen.symm, ?_⟩
      · rw [← List.length_pos_iff, hlen]
        exact hℓ
      · rw [hlen]
        exact ⟨hq, he.symm⟩
      · rw [hlen]
        exact hD.symm

theorem Equivalent.symm {R : List α} {x y : IndelCall α} (h : x.Equivalent R y) :
    y.Equivalent R x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem Equivalent.trans {R : List α} {x y z : IndelCall α} (h : x.Equivalent R y)
    (h' : y.Equivalent R z) : x.Equivalent R z :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

end IndelCall

/-! ### The region of equivalence and the UPS coordinate -/

/- For a valid call `x`, the calls equivalent to `x` are the calls of its type at the positions of
an interval `[a, b]` around its position whose strings are the blocks of `longer R x` there, and
`longer R x` has period `|d|` along the stretch of these blocks. -/
private theorem exists_interval {R : List α} {x : IndelCall α} (hx : x.IsValid R) :
    ∃ (a b : ℕ) (_ : b + x.str.length ≤ (IndelCall.longer R x).length), a ≤ x.pos ∧ x.pos ≤ b ∧
      (∀ y : IndelCall α, x.Equivalent R y ↔ y.type = x.type ∧ a ≤ y.pos ∧ y.pos ≤ b ∧
        y.str = ((IndelCall.longer R x).drop y.pos).take x.str.length) ∧
      ∀ k (_ : a ≤ k) (_ : k < b),
        (IndelCall.longer R x)[k] = (IndelCall.longer R x)[k + x.str.length] := by
  obtain ⟨-, hp, -⟩ := hx.block
  obtain ⟨a, b, hb, hap, hpb, hcls, hper⟩ :=
    (List.contiguity_of_equivalent_deletions (IndelCall.longer R x) x.str.length).2.2.2.2.1
      x.pos hp
  refine ⟨a, b, hb, hap, hpb, fun y => ?_, hper⟩
  rw [IndelCall.equivalent_iff hx]
  constructor
  · rintro ⟨ht, hy, hD, he⟩
    exact ⟨ht, ((hcls y.pos hy).1 hD).1, ((hcls y.pos hy).1 hD).2, he⟩
  · rintro ⟨ht, hay, hyb, he⟩
    exact ⟨ht, by omega, (hcls y.pos (by omega)).2 ⟨hay, hyb⟩, he⟩

/- For a valid call `x`, the UPS coordinate is `(t, d₁, a, b)`, where `[a, b]` is the region of
equivalence, which contains the position of `x`, and the calls equivalent to `x` are the calls of
its type at the positions `q` of `[a, b]` whose strings are `d₁` rotated `q - a` times. -/
private theorem upsCoordinate_spec {R : List α} {x : IndelCall α} (hx : x.IsValid R) :
    ∃ (a b : ℕ) (d₁ : List α), upsCoordinate R x = (x.type, d₁, a, b) ∧
      a ≤ x.pos ∧ x.pos ≤ b ∧ regionOfEquivalence R x = Set.Icc a b ∧
      ∀ y : IndelCall α, x.Equivalent R y ↔
        y.type = x.type ∧ a ≤ y.pos ∧ y.pos ≤ b ∧ y.str = d₁.rotate (y.pos - a) := by
  obtain ⟨a, b, hb, hap, hpb, hcls, hper⟩ := exists_interval hx
  set W := IndelCall.longer R x with hW
  set ℓ := x.str.length with hℓ
  -- The blocks of `W` along `[a, b]` are the rotations of the block at `a`.
  have hrot : ∀ q, a ≤ q → q ≤ b → (W.drop q).take ℓ = ((W.drop a).take ℓ).rotate (q - a) :=
    fun q haq hqb => drop_take_eq_rotate haq (by omega) fun k hak hkq => hper k hak (by omega)
  have hcls' : ∀ y : IndelCall α, x.Equivalent R y ↔
      y.type = x.type ∧ a ≤ y.pos ∧ y.pos ≤ b ∧ y.str = ((W.drop a).take ℓ).rotate (y.pos - a) := by
    intro y
    rw [hcls y]
    constructor
    · rintro ⟨ht, hay, hyb, he⟩
      exact ⟨ht, hay, hyb, he.trans (hrot _ hay hyb)⟩
    · rintro ⟨ht, hay, hyb, he⟩
      exact ⟨ht, hay, hyb, he.trans (hrot _ hay hyb).symm⟩
  have hreg : regionOfEquivalence R x = Set.Icc a b := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨-, hay, hyb, -⟩ := (hcls y).1 hy
      exact ⟨hay, hyb⟩
    · rintro ⟨haq, hqb⟩
      exact ⟨⟨x.type, q, (W.drop q).take ℓ⟩, (hcls _).2 ⟨rfl, haq, hqb, rfl⟩, rfl⟩
  refine ⟨a, b, (W.drop a).take ℓ, ?_, hap, hpb, hreg, hcls'⟩
  have hab : a ≤ b := hap.trans hpb
  obtain ⟨t, p, d⟩ := x
  cases t <;>
    simp only [upsCoordinate, hreg, csInf_Icc hab, csSup_Icc hab, hW, hℓ, IndelCall.longer]

/-- **Equivalent indels are cyclic permutations.** Let `R` be a word over a type `α`, read as a
reference sequence, and let `x = (t, p, d)` be an indel call valid on `R` (`IndelCall.IsValid`):
`d` is nonempty, and either `t` is insertion and `p ≤ |R|`, or `t` is deletion and
`d = R[p+1..p+|d|]`. Positions count the letters of `R` before an indel; the source prints one
more, the position, counted from `1`, of the first inserted or deleted letter. With the letters
of `R` numbered from `1`, `R[p+1..p+|d|]` is `(R.drop p).take |d|`, as Lean's list indices start
at `0`. Two calls are equivalent (`IndelCall.Equivalent`) when both are valid, they have the same
type and length, and they give the same alternate sequence (`IndelCall.alt`). Then there are
natural numbers `a ≤ p ≤ b` and a word `d₁` such that:

1. the UPS coordinate of `x` (`upsCoordinate`) is `(t, d₁, a, b)`, and the region of equivalence
   of `x` (`regionOfEquivalence`), the set of the positions of the calls equivalent to `x`, is
   the interval `[a, b]`: all calls equivalent to `x` lie in one contiguous region, the canonical
   interval reached from `p` by moving the call left and right as long as it stays equivalent;
2. a call `y` is equivalent to `x` if and only if its type is `t`, its position `q` satisfies
   `a ≤ q ≤ b`, and its indel string is `d₁.rotate (q - a)`, the word `d₁` rotated left `q - a`
   times; so `d₁` is the indel string at the left end `a`, and every intermediate placement
   spells a rotation of `d₁`, one step further for each position to the right;
3. the indel strings of any two calls `y` and `z` equivalent to `x` are cyclic permutations of
   one another: `z.str` is the list of the entries of a tuple in the rotation orbit
   (`MetaMathlibExt.tupleRotationOrbit`) of the tuple `y.str.get` of the letters of `y.str`;
4. if `y` and `z` are equivalent to `x`, at positions `i ≤ j`, and `S = (R.drop i).take (j - i)`
   is the stretch `R[i+1..j]` of `R` between them, then `y.str ++ S = S ++ z.str`, and there are
   words `u`, `v` and a natural number `k` with `y.str = u ++ v`, `z.str = v ++ u` and
   `S = (List.replicate k (u ++ v)).flatten ++ u`, that is, `S = (u v)^k u`; in particular
   this holds for the calls at the two ends `a` and `b` of the region;
5. a call `y` valid on `R` is equivalent to `x` if and only if `y` and `x` have the same UPS
   coordinate, that is, the same type, the same interval and the same indel string when placed
   at the left end of the interval.

Item 4 solves `y.str ++ S = S ++ z.str` with `MetaMathlibExt.append_eq_append_iff_conjugate`,
whose forward direction is Lemma 2 of Lyndon and Schützenberger.

Sources: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning
System for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, for the
definitions "Alternate Sequence", "Equivalent Indels", "Region of Equivalence" and "Cyclic
Permutation", for Theorem 1 (equivalent indels in the region of equivalence are cyclic
permutations of each other) with its proof, which derives `d₁ S = S d₂` (item 3 and the
equation of item 4), and for the UPS-indel algorithm (Table 2), which extends the region one
position at a time and rotates the indel string by one step at each, with the reading of the
UPS-coordinate in the UVCF file (items 1, 2 and 5); R. C. Lyndon and M.-P. Schützenberger, "The
equation `a^M = b^N c^P` in a free group", Michigan Mathematical Journal 9 (1962), 289–298, §2,
Lemma 2 (p. 290), for the decomposition `y.str = u ++ v`, `z.str = v ++ u` and `S = (u v)^k u`
of item 4. -/
theorem equivalent_indels_are_cyclic_permutations (R : List α) (x : IndelCall α)
    (hx : x.IsValid R) :
    ∃ (a b : ℕ) (d₁ : List α), upsCoordinate R x = (x.type, d₁, a, b) ∧
      a ≤ x.pos ∧ x.pos ≤ b ∧ regionOfEquivalence R x = Set.Icc a b ∧
      (∀ y : IndelCall α, x.Equivalent R y ↔
        y.type = x.type ∧ a ≤ y.pos ∧ y.pos ≤ b ∧ y.str = d₁.rotate (y.pos - a)) ∧
      (∀ y z : IndelCall α, x.Equivalent R y → x.Equivalent R z →
        z.str ∈ List.ofFn '' MetaMathlibExt.tupleRotationOrbit y.str.get) ∧
      (∀ y z : IndelCall α, x.Equivalent R y → x.Equivalent R z → y.pos ≤ z.pos →
        y.str ++ (R.drop y.pos).take (z.pos - y.pos) =
            (R.drop y.pos).take (z.pos - y.pos) ++ z.str ∧
          ∃ (u v : List α) (k : ℕ), y.str = u ++ v ∧ z.str = v ++ u ∧
            (R.drop y.pos).take (z.pos - y.pos) = (List.replicate k (u ++ v)).flatten ++ u) ∧
      ∀ y : IndelCall α, y.IsValid R →
        (x.Equivalent R y ↔ upsCoordinate R x = upsCoordinate R y) := by
  obtain ⟨a, b, d₁, hups, hap, hpb, hreg, hcls⟩ := upsCoordinate_spec hx
  refine ⟨a, b, d₁, hups, hap, hpb, hreg, hcls, fun y z hy hz => ?_, fun y z hy hz hyz => ?_,
    fun y hy => ?_⟩
  · -- Both strings are rotations of `d₁`, hence rotations of each other.
    obtain ⟨-, -, -, hye⟩ := (hcls y).1 hy
    obtain ⟨-, -, -, hze⟩ := (hcls z).1 hz
    have hrot : y.str ~r z.str := by
      rw [hye, hze]
      exact (List.IsRotated.forall d₁ _).trans (List.IsRotated.forall d₁ _).symm
    obtain ⟨n, hn⟩ := hrot
    rw [← hn]
    exact rotate_mem_image_tupleRotationOrbit y.str n
  · -- The block at `y.pos` and then the stretch to `z.pos` is that stretch and then the block
    -- at `z.pos`.
    obtain ⟨a', b', hb', -, -, hcls', hper'⟩ := exists_interval hx
    obtain ⟨hyt, hay, hyb, hye⟩ := (hcls' y).1 hy
    obtain ⟨hzt, haz, hzb, hze⟩ := (hcls' z).1 hz
    set W := IndelCall.longer R x with hW
    have hS : (W.drop y.pos).take (z.pos - y.pos) = (R.drop y.pos).take (z.pos - y.pos) := by
      obtain ⟨t, p, d⟩ := x
      cases t with
      | deletion => rfl
      | insertion =>
        -- `W` is also the alternate sequence of `z`, which agrees with `R` before `z.pos`.
        have hzalt : W = R.take z.pos ++ z.str ++ R.drop z.pos := by
          have := hz.2.2.2.2
          obtain ⟨u, q, e⟩ := z
          simp only at hzt
          subst hzt
          simpa [hW, IndelCall.longer, IndelCall.alt] using this
        have hzR : z.pos ≤ R.length := by
          have := hz.2.1.2
          obtain ⟨u, q, e⟩ := z
          simp only at hzt
          subst hzt
          simpa [IndelCall.IsValid] using this
        rw [← List.drop_take, ← List.drop_take, hzalt, List.append_assoc,
          List.take_left' (List.length_take_of_le hzR)]
    have hconj : y.str ++ (R.drop y.pos).take (z.pos - y.pos) =
        (R.drop y.pos).take (z.pos - y.pos) ++ z.str := by
      rw [hye, hze, ← hS]
      exact drop_take_append_eq hyz (by omega) fun k hk hk' => hper' k (by omega) (by omega)
    refine ⟨hconj, ?_⟩
    have hne : y.str ≠ [] := hy.2.1.1
    exact (MetaMathlibExt.append_eq_append_iff_conjugate hne).1 hconj
  · -- The UPS coordinate determines the class.
    constructor
    · intro h
      have hreg' : regionOfEquivalence R x = regionOfEquivalence R y := by
        ext q
        exact ⟨fun ⟨z, hz, hq⟩ => ⟨z, h.symm.trans hz, hq⟩,
          fun ⟨z, hz, hq⟩ => ⟨z, h.trans hz, hq⟩⟩
      obtain ⟨-, -, ht, hl, halt⟩ := h
      simp only [upsCoordinate, hreg', ht, hl, halt]
    · intro h
      obtain ⟨a', b', d₁', hups', hap', hpb', -, hcls'⟩ := upsCoordinate_spec hy
      rw [hups, hups'] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨ht, rfl, rfl, rfl⟩ := h
      have hx₀ := (hcls ⟨x.type, a, d₁⟩).2 ⟨rfl, le_rfl, hap.trans hpb, by simp⟩
      have hy₀ := (hcls' ⟨y.type, a, d₁⟩).2 ⟨rfl, le_rfl, hap'.trans hpb', by simp⟩
      rw [ht] at hx₀
      exact hx₀.trans hy₀.symm

end

end Cslib.Bioinformatics.Variants
