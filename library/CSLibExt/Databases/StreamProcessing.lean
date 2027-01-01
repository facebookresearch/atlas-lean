/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.BagRelationalAlgebra
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Stream.Init

/-!
# Streams and time-varying relations

Time starts at zero. The timestamp accompanies an exact-schema tuple as a separate
coordinate. At each time only finitely many tuples have nonzero multiplicity, even when
the stream as a whole has infinite support.
-/

@[expose] public section

namespace Cslib.Databases.StreamProcessing

variable {A D : Type*} {U : Finset A}

/-- A stream over a finite schema `U` assigns multiplicities to pairs of tuples and natural
timestamps. Support is finite at each time. The attribute and value types may be infinite.

Source: A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic
foundations and query execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1
and 2, p. 124) and §5 (p. 125), doi:10.1007/s00778-004-0147-z.
<https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
(not read; unverified).

Source: A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams
and relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
doi:10.1145/1031570.1031572 (not read; unverified). -/
structure Stream (D : Type*) (U : Finset A) where
  /-- Multiplicity of an exact-schema tuple at a timestamp. -/
  count : Tuple.Over D U × ℕ → ℕ
  /-- Only finitely many tuples occur at any one time. -/
  finite_slice : ∀ t, {s | count (s, t) ≠ 0}.Finite

/-- A time-varying relation assigns an instantaneous finite bag `R t` on the same
schema to every natural time `t`.

Source: A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic
foundations and query execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1
and 2, p. 124) and §5 (p. 125), doi:10.1007/s00778-004-0147-z.
<https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
(not read; unverified).

Source: A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams
and relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
doi:10.1145/1031570.1031572 (not read; unverified). -/
abbrev TimeVaryingRelation (D : Type*) (U : Finset A) := ℕ → BagRelation D U

/-- The stream at time `t` contains each tuple with its multiplicity at that time.

Source: A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic
foundations and query execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1
and 2, p. 124) and §5 (p. 125), doi:10.1007/s00778-004-0147-z.
<https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
(not read; unverified).

Source: A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams
and relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
doi:10.1145/1031570.1031572 (not read; unverified). -/
noncomputable def Stream.atTime (S : Stream D U) (t : ℕ) : BagRelation D U :=
  Finsupp.ofSupportFinite (fun s => S.count (s, t)) (S.finite_slice t)

/-- The stream up to time `t` retains the multiplicity of every timed tuple through
`t` inclusive and assigns zero multiplicity to every later pair.

Source: A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic
foundations and query execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1
and 2, p. 124) and §5 (p. 125), doi:10.1007/s00778-004-0147-z.
<https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
(not read; unverified).

Source: A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams
and relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
doi:10.1145/1031570.1031572 (not read; unverified). -/
def Stream.upTo (S : Stream D U) (t : ℕ) (p : Tuple.Over D U × ℕ) : ℕ :=
  if p.2 ≤ t then S.count p else 0

/-- Every stream prefix has finite support on pairs of tuples and timestamps. -/
theorem Stream.finite_support_upTo (S : Stream D U) (t : ℕ) :
    (Function.support (S.upTo t)).Finite := by
  apply ((Finset.range (t + 1)).finite_toSet.biUnion
    (fun i _ => (S.finite_slice i).image (fun s => (s, i)))).subset
  rintro ⟨s, i⟩ h
  change (if i ≤ t then S.count (s, i) else 0) ≠ 0 at h
  by_cases hi : i ≤ t
  · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), s,
      by simpa [hi] using h, rfl⟩
  · simp [hi] at h

/-- The relation up to time `t` is its finite family of instantaneous bags indexed
by the times from zero through `t`, including both endpoints.

Source: A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic
foundations and query execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1
and 2, p. 124) and §5 (p. 125), doi:10.1007/s00778-004-0147-z.
<https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
(not read; unverified).

Source: A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams
and relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
doi:10.1145/1031570.1031572 (not read; unverified). -/
def TimeVaryingRelation.upTo (R : TimeVaryingRelation D U) (t : ℕ) :
    Fin (t + 1) → BagRelation D U := fun i => R i.val

/-- Listing the bags of the finite family gives the first `t + 1` terms of the
corresponding sequence, in chronological order. The sequence uses `Stream'.length_take`
and `Stream'.take_get`. -/
theorem TimeVaryingRelation.ofFn_upTo (R : TimeVaryingRelation D U) (t : ℕ) :
    List.ofFn (R.upTo t) = Stream'.take (t + 1) R := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans (Stream'.length_take (t + 1) R).symm
  · intro i hi hi'
    rw [List.getElem_ofFn]
    exact (Stream'.take_get i (t + 1) R hi').symm

/-- Taking the instantaneous bags of a stream is an equivalence. Its inverse assigns
the multiplicity `R t s` to each pair `(s, t)`. The equivalence is derived here from the
stream and relation definitions.

Source: A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic
foundations and query execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1
and 2, p. 124) and §5 (p. 125), doi:10.1007/s00778-004-0147-z.
<https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
(not read; unverified).

Source: A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams
and relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
doi:10.1145/1031570.1031572 (not read; unverified). -/
noncomputable def Stream.equivTimeVaryingRelation :
    Stream D U ≃ TimeVaryingRelation D U where
  toFun := Stream.atTime
  invFun R := ⟨fun p => R p.2 p.1, fun t => (R t).hasFiniteSupport⟩
  left_inv S := rfl
  right_inv R := by
    funext t
    ext s
    rfl

/-- At every time in the finite family, the instantaneous bag has the same tuple
multiplicities as the timed prefix at that timestamp. This is the `ite_eq_left` case of
the cutoff test, with the bound given by `Nat.le_of_lt_succ`. -/
theorem Stream.upTo_agrees (S : Stream D U) (t : ℕ) (i : Fin (t + 1)) (s : Tuple.Over D U) :
    (equivTimeVaryingRelation S).upTo t i s = S.upTo t (s, i.val) := by
  change S.count (s, i.val) = if i.val ≤ t then S.count (s, i.val) else 0
  exact (ite_eq_left (Nat.le_of_lt_succ i.isLt)).symm

end Cslib.Databases.StreamProcessing
