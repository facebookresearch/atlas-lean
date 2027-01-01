/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PID
import Mathlib.Tactic

/-!
# The trace of an endomorphism with finite-dimensional range

An endomorphism of a vector space, of any dimension, whose range is finite-dimensional has a trace:
the trace of its restriction to its range. On the endomorphisms with finite-dimensional range this
trace is linear and cyclic. It computes, in the field of scalars, the index of a linear map with an
inverse up to maps of finite-dimensional range. It vanishes on the commutator of two endomorphisms
that correspond, up to such maps and under a map with finite-dimensional kernel and cokernel, to
commuting endomorphisms.

## Main definitions

* `LinearMap.finiteRangeTrace`: the trace of an endomorphism with finite-dimensional range.

## Main results

* `LinearMap.finiteRangeTrace_comp_comm`: `tr (g ∘ f) = tr (f ∘ g)` when `f` has finite-dimensional
  range.
* `LinearMap.index_eq_finiteRangeTrace_sub`: if `s ∘ u - 1` and `u ∘ s - 1` have finite-dimensional
  range, the index of `u` is, in the field of scalars, `tr (u ∘ s - 1) - tr (s ∘ u - 1)`.
* `LinearMap.finiteRangeTrace_commutator_eq_zero`: the vanishing of the trace of such a commutator.
-/

@[expose] public section

open Module

namespace LinearMap

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The trace of an endomorphism of a vector space, possibly infinite-dimensional, whose range is
finite-dimensional: the trace of its restriction to its range. It is zero when the range is
infinite-dimensional, by the convention for `LinearMap.trace`. -/
noncomputable def finiteRangeTrace (f : V →ₗ[k] V) : k :=
  trace k (range f) (f.restrict fun x _ ↦ mem_range_self f x)

private theorem HasFiniteRange.finiteDimensional {f : V →ₗ[k] W} (hf : f.HasFiniteRange) :
    FiniteDimensional k (range f) := Module.Finite.of_fg hf

private theorem hasFiniteRange_of_range_le {f : V →ₗ[k] W} {U : Submodule k W}
    [FiniteDimensional k U] (h : range f ≤ U) : f.HasFiniteRange :=
  have := Submodule.finiteDimensional_of_le h
  hasFiniteRange_iff_range.mpr (Submodule.fg_iff_finiteDimensional _ |>.mpr inferInstance)

/-- The trace of an endomorphism with finite-dimensional range is the trace of its restriction to
any finite-dimensional subspace that contains the range. -/
theorem finiteRangeTrace_eq_of_range_le {f : V →ₗ[k] V} {U : Submodule k V}
    [FiniteDimensional k U] (h : range f ≤ U) :
    f.finiteRangeTrace = trace k U (f.restrict fun x _ ↦ h (mem_range_self f x)) := by
  have := Submodule.finiteDimensional_of_le h
  let i : range f →ₗ[k] U := Submodule.inclusion h
  let g : U →ₗ[k] range f := f.rangeRestrict ∘ₗ U.subtype
  exact trace_comp_comm' i g

/-- On a finite-dimensional space the trace is the usual one. -/
theorem finiteRangeTrace_eq_trace [FiniteDimensional k V] (f : V →ₗ[k] V) :
    f.finiteRangeTrace = trace k V f :=
  trace_restrict_eq_of_forall_mem (range f) f (mem_range_self f)

/-- The trace of the sum of two endomorphisms with finite-dimensional range is the sum of their
traces. -/
theorem finiteRangeTrace_add {f g : V →ₗ[k] V} (hf : f.HasFiniteRange) (hg : g.HasFiniteRange) :
    (f + g).finiteRangeTrace = f.finiteRangeTrace + g.finiteRangeTrace := by
  have := hf.finiteDimensional
  have := hg.finiteDimensional
  rw [finiteRangeTrace_eq_of_range_le (U := range f ⊔ range g) (range_add_le f g),
    finiteRangeTrace_eq_of_range_le (U := range f ⊔ range g) (f := f) le_sup_left,
    finiteRangeTrace_eq_of_range_le (U := range f ⊔ range g) (f := g) le_sup_right, ← map_add]
  rfl

/-- The trace of a scalar multiple of an endomorphism with finite-dimensional range is the same
multiple of its trace. -/
theorem finiteRangeTrace_smul (c : k) {f : V →ₗ[k] V} (hf : f.HasFiniteRange) :
    (c • f).finiteRangeTrace = c * f.finiteRangeTrace := by
  have := hf.finiteDimensional
  rw [finiteRangeTrace_eq_of_range_le (U := range f) (f := c • f) (by
      rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (mem_range_self f x)),
    finiteRangeTrace, ← smul_eq_mul, ← map_smul]
  rfl

/-- The trace of the opposite of an endomorphism with finite-dimensional range is the opposite of
its trace. -/
theorem finiteRangeTrace_neg {f : V →ₗ[k] V} (hf : f.HasFiniteRange) :
    (-f).finiteRangeTrace = -f.finiteRangeTrace := by
  rw [← neg_one_smul k f, finiteRangeTrace_smul _ hf, neg_one_mul]

/-- The trace of the difference of two endomorphisms with finite-dimensional range is the difference
of their traces. -/
theorem finiteRangeTrace_sub {f g : V →ₗ[k] V} (hf : f.HasFiniteRange) (hg : g.HasFiniteRange) :
    (f - g).finiteRangeTrace = f.finiteRangeTrace - g.finiteRangeTrace := by
  rw [sub_eq_add_neg, finiteRangeTrace_add hf hg.neg, finiteRangeTrace_neg hg, sub_eq_add_neg]

/-- The trace of zero is zero. -/
@[simp]
theorem finiteRangeTrace_zero : (0 : V →ₗ[k] V).finiteRangeTrace = 0 := by
  simpa using finiteRangeTrace_smul (0 : k) (f := (0 : V →ₗ[k] V)) HasFiniteRange.zero

/-- The trace is cyclic: if `f` has finite-dimensional range, then `g ∘ f` and `f ∘ g` have the same
trace for every linear map `g` in the other direction, whatever its range. -/
theorem finiteRangeTrace_comp_comm {f : V →ₗ[k] W} (hf : f.HasFiniteRange) (g : W →ₗ[k] V) :
    (g ∘ₗ f).finiteRangeTrace = (f ∘ₗ g).finiteRangeTrace := by
  have := hf.finiteDimensional
  have hU : range (g ∘ₗ f) ≤ (range f).map g := (range_comp f g).le
  rw [finiteRangeTrace_eq_of_range_le hU,
    finiteRangeTrace_eq_of_range_le (f := f ∘ₗ g) (U := range f) (range_comp_le_range g f)]
  let a : (range f).map g →ₗ[k] range f := f.rangeRestrict ∘ₗ Submodule.subtype _
  let b : range f →ₗ[k] (range f).map g := g.restrict fun x hx ↦ Submodule.mem_map_of_mem hx
  exact trace_comp_comm' a b

/-- The trace of a projection onto a finite-dimensional subspace is the dimension of the subspace,
in the field of scalars. -/
theorem finiteRangeTrace_of_isProj {f : V →ₗ[k] V} {U : Submodule k V} [FiniteDimensional k U]
    (h : IsProj U f) : f.finiteRangeTrace = (finrank k U : k) := by
  rw [finiteRangeTrace_eq_of_range_le (U := U) (by rintro _ ⟨x, rfl⟩; exact h.map_mem x),
    ← trace_id]
  congr 1
  ext x
  exact h.map_id x x.2

/-- A finite sum of linear maps with finite-dimensional range has finite-dimensional range. -/
theorem HasFiniteRange.sum {ι : Type*} {s : Finset ι} {f : ι → V →ₗ[k] W}
    (hf : ∀ i ∈ s, (f i).HasFiniteRange) : (∑ i ∈ s, f i).HasFiniteRange :=
  mem_finiteRange_iff_hasFiniteRange.mp
    (sum_mem fun i hi ↦ mem_finiteRange_iff_hasFiniteRange.mpr (hf i hi))

/-- The trace of a finite sum of endomorphisms with finite-dimensional range is the sum of their
traces. -/
theorem finiteRangeTrace_sum {ι : Type*} {s : Finset ι} {f : ι → V →ₗ[k] V}
    (hf : ∀ i ∈ s, (f i).HasFiniteRange) :
    (∑ i ∈ s, f i).finiteRangeTrace = ∑ i ∈ s, (f i).finiteRangeTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      finiteRangeTrace_add (hf i (Finset.mem_insert_self i s))
        (HasFiniteRange.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- The commutator of an endomorphism with an endomorphism of finite-dimensional range has trace
zero. -/
private theorem finiteRangeTrace_comp_sub_comp_eq_zero {f : V →ₗ[k] V} (hf : f.HasFiniteRange)
    (g : V →ₗ[k] V) : (f ∘ₗ g - g ∘ₗ f).finiteRangeTrace = 0 := by
  rw [finiteRangeTrace_sub (hf.comp_right g) (hf.comp_left g), finiteRangeTrace_comp_comm hf,
    sub_self]

/-- Let `a` and `b` differ from `a'` and `b'` by endomorphisms with finite-dimensional range, and
suppose that the commutator of `a'` and `b'` has finite-dimensional range. Then the commutator of
`a` and `b` has finite-dimensional range too, and the same trace as that of `a'` and `b'`. -/
theorem finiteRangeTrace_commutator_congr {a a' b b' : V →ₗ[k] V} (ha : (a - a').HasFiniteRange)
    (hb : (b - b').HasFiniteRange) (h : (a' ∘ₗ b' - b' ∘ₗ a').HasFiniteRange) :
    (a ∘ₗ b - b ∘ₗ a).HasFiniteRange ∧
      (a ∘ₗ b - b ∘ₗ a).finiteRangeTrace = (a' ∘ₗ b' - b' ∘ₗ a').finiteRangeTrace := by
  set r := a - a' with hr
  set s := b - b' with hs
  have e : a ∘ₗ b - b ∘ₗ a = (a' ∘ₗ b' - b' ∘ₗ a') + (r ∘ₗ b - b ∘ₗ r) - (s ∘ₗ a' - a' ∘ₗ s) := by
    simp only [hr, hs, comp_sub, sub_comp]
    abel
  have h1 : (r ∘ₗ b - b ∘ₗ r).HasFiniteRange := (ha.comp_right b).sub (ha.comp_left b)
  have h2 : (s ∘ₗ a' - a' ∘ₗ s).HasFiniteRange := (hb.comp_right a').sub (hb.comp_left a')
  refine ⟨e ▸ (h.add h1).sub h2, ?_⟩
  rw [e, finiteRangeTrace_sub (h.add h1) h2, finiteRangeTrace_add h h1,
    finiteRangeTrace_comp_sub_comp_eq_zero ha, finiteRangeTrace_comp_sub_comp_eq_zero hb,
    add_zero, sub_zero]

-- A linear generalized inverse for a linear map between vector spaces.
theorem Internal.exists_comp_comp_eq (u : V →ₗ[k] W) : ∃ s : W →ₗ[k] V, ∀ x, u (s (u x)) = u x := by
  obtain ⟨g, hg⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨p, hp⟩ := (range u).subtype.exists_leftInverse_of_injective (range u).ker_subtype
  refine ⟨g ∘ₗ p, fun x ↦ ?_⟩
  have h1 : p (u x) = ⟨u x, mem_range_self u x⟩ := LinearMap.congr_fun hp ⟨u x, mem_range_self u x⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨u x, mem_range_self u x⟩)
  simpa [h1] using h2

/-- A linear map with an inverse up to maps of finite-dimensional range has finite-dimensional
kernel and cokernel. -/
theorem finiteDimensional_ker_coker_of_quasiInverse {u : V →ₗ[k] W} {s : W →ₗ[k] V}
    (h : (s ∘ₗ u - .id).HasFiniteRange) (h' : (u ∘ₗ s - .id).HasFiniteRange) :
    FiniteDimensional k (ker u) ∧ FiniteDimensional k (W ⧸ range u) := by
  have := h.finiteDimensional
  have h1 : ker u ≤ range (s ∘ₗ u - .id : V →ₗ[k] V) := by
    intro x hx
    refine ⟨-x, ?_⟩
    simp [mem_ker.mp hx]
  have h2 : ker (u ∘ₗ s - .id : W →ₗ[k] W) ≤ range u := by
    intro y hy
    refine ⟨s y, ?_⟩
    simpa [sub_eq_zero] using hy
  exact ⟨Submodule.finiteDimensional_of_le h1, Submodule.CoFG.of_le h2 h'.cofg_ker⟩

/-- If `s` is an inverse of `u` up to maps of finite-dimensional range, the index of `u` (dimension
of the kernel minus dimension of the cokernel) is, in the field of scalars, the difference of the
traces of `u ∘ s - 1` and `s ∘ u - 1`. -/
theorem index_eq_finiteRangeTrace_sub {u : V →ₗ[k] W} {s : W →ₗ[k] V}
    (h : (s ∘ₗ u - .id).HasFiniteRange) (h' : (u ∘ₗ s - .id).HasFiniteRange) :
    (u.index : k) = (u ∘ₗ s - .id).finiteRangeTrace - (s ∘ₗ u - .id).finiteRangeTrace := by
  obtain ⟨hker, hcoker⟩ := finiteDimensional_ker_coker_of_quasiInverse h h'
  obtain ⟨t, ht⟩ := Internal.exists_comp_comp_eq u
  -- the generalized inverse `t` gives projections onto the kernel and along the range
  have h1 : (.id - t ∘ₗ u : V →ₗ[k] V).finiteRangeTrace = (finrank k (ker u) : k) :=
    finiteRangeTrace_of_isProj ⟨fun x ↦ by simp [ht], fun x hx ↦ by simp [mem_ker.mp hx]⟩
  have hk : ker (.id - u ∘ₗ t : W →ₗ[k] W) = range u := by
    apply le_antisymm
    · intro y hy
      refine ⟨t y, ?_⟩
      have h3 : y - u (t y) = 0 := hy
      exact (sub_eq_zero.mp h3).symm
    · rintro _ ⟨x, rfl⟩; simp [ht]
  have hfin : (.id - u ∘ₗ t : W →ₗ[k] W).HasFiniteRange :=
    ker_coFG_iff_hasFiniteRange.mp (by rw [hk]; exact hcoker)
  have := hfin.finiteDimensional
  have h2 : (.id - u ∘ₗ t : W →ₗ[k] W).finiteRangeTrace = (finrank k (W ⧸ range u) : k) := by
    rw [finiteRangeTrace_of_isProj ⟨mem_range_self _, by rintro _ ⟨x, rfl⟩; simp [ht]⟩, ← hk,
      (quotKerEquivRange _).finrank_eq]
  have hfin' : (.id - t ∘ₗ u : V →ₗ[k] V).HasFiniteRange :=
    hasFiniteRange_of_range_le (U := ker u) (by rintro _ ⟨x, rfl⟩; simp [ht])
  -- the two inverses differ by a map with finite-dimensional range
  have hr : (s - t).HasFiniteRange := by
    have e : s - t = s ∘ₗ (.id - u ∘ₗ t) + (s ∘ₗ u - .id) ∘ₗ t := by
      ext y; simp
    rw [e]
    exact (hfin.comp_left s).add (h.comp_right t)
  have e1 : u ∘ₗ s - .id = u ∘ₗ (s - t) - (.id - u ∘ₗ t) := by ext y; simp
  have e2 : s ∘ₗ u - .id = (s - t) ∘ₗ u - (.id - t ∘ₗ u) := by ext y; simp
  rw [e1, e2, finiteRangeTrace_sub (hr.comp_left u) hfin,
    finiteRangeTrace_sub (hr.comp_right u) hfin', h1, h2, finiteRangeTrace_comp_comm hr u,
    index_eq_finrank_sub]
  push_cast
  ring

/-- A linear map with finite-dimensional kernel and cokernel has an inverse up to maps of
finite-dimensional range. -/
private theorem exists_quasiInverse (u : V →ₗ[k] W) [FiniteDimensional k (ker u)]
    [FiniteDimensional k (W ⧸ range u)] :
    ∃ s : W →ₗ[k] V, (s ∘ₗ u - .id).HasFiniteRange ∧ (u ∘ₗ s - .id).HasFiniteRange := by
  obtain ⟨s, hs⟩ := Internal.exists_comp_comp_eq u
  refine ⟨s, hasFiniteRange_of_range_le (U := ker u) ?_, ker_coFG_iff_hasFiniteRange.mp
    (Submodule.CoFG.of_le (S := range u) ?_ ‹FiniteDimensional k (W ⧸ range u)›)⟩
  · rintro _ ⟨x, rfl⟩; simp [hs]
  · rintro _ ⟨x, rfl⟩; simp [hs]

/-- Let `u` have finite-dimensional kernel and cokernel, let `p` and `q` be inverse to each other up
to maps of finite-dimensional range, and let `v` differ from `u ∘ p` by such a map. Then the
difference of the indices of `v` and `u` is, in the field of scalars, the trace of the commutator of
`p` and `q`. -/
theorem index_sub_index_eq_finiteRangeTrace {u v : V →ₗ[k] W} [FiniteDimensional k (ker u)]
    [FiniteDimensional k (W ⧸ range u)] {p q : V →ₗ[k] V} (hv : (v - u ∘ₗ p).HasFiniteRange)
    (hqp : (q ∘ₗ p - .id).HasFiniteRange) (hpq : (p ∘ₗ q - .id).HasFiniteRange) :
    ((v.index - u.index : ℤ) : k) = (p ∘ₗ q - q ∘ₗ p).finiteRangeTrace := by
  obtain ⟨hp, hp'⟩ := finiteDimensional_ker_coker_of_quasiInverse hqp hpq
  obtain ⟨s, h, h'⟩ := exists_quasiInverse u
  -- `q ∘ s` is an inverse of `u ∘ p` and of `v`
  have h1 : ((q ∘ₗ s) ∘ₗ (u ∘ₗ p) - .id).HasFiniteRange := by
    have e : (q ∘ₗ s) ∘ₗ (u ∘ₗ p) - .id = q ∘ₗ (s ∘ₗ u - .id) ∘ₗ p + (q ∘ₗ p - .id) := by
      ext x; simp
    rw [e]
    exact ((h.comp_right p).comp_left q).add hqp
  have h2 : ((u ∘ₗ p) ∘ₗ (q ∘ₗ s) - .id).HasFiniteRange := by
    have e : (u ∘ₗ p) ∘ₗ (q ∘ₗ s) - .id = u ∘ₗ (p ∘ₗ q - .id) ∘ₗ s + (u ∘ₗ s - .id) := by
      ext x; simp
    rw [e]
    exact ((hpq.comp_right s).comp_left u).add h'
  have e1 : (q ∘ₗ s) ∘ₗ v - .id = (q ∘ₗ s) ∘ₗ (v - u ∘ₗ p) + ((q ∘ₗ s) ∘ₗ (u ∘ₗ p) - .id) := by
    ext x; simp
  have e2 : v ∘ₗ (q ∘ₗ s) - .id = (v - u ∘ₗ p) ∘ₗ (q ∘ₗ s) + ((u ∘ₗ p) ∘ₗ (q ∘ₗ s) - .id) := by
    ext x; simp
  have hvu : (v.index : k) = (u ∘ₗ p).index := by
    rw [index_eq_finiteRangeTrace_sub h1 h2, index_eq_finiteRangeTrace_sub (s := q ∘ₗ s)
      (e1 ▸ (hv.comp_left _).add h1) (e2 ▸ (hv.comp_right _).add h2), e1, e2,
      finiteRangeTrace_add (hv.comp_right _) h2, finiteRangeTrace_add (hv.comp_left _) h1,
      finiteRangeTrace_comp_comm hv]
    ring
  have e3 : p ∘ₗ q - q ∘ₗ p = (p ∘ₗ q - .id) - (q ∘ₗ p - .id) := by abel
  rw [Int.cast_sub, hvu, index_comp, e3, finiteRangeTrace_sub hpq hqp,
    ← index_eq_finiteRangeTrace_sub hqp hpq]
  push_cast
  ring

/-- Two endomorphisms that correspond, up to maps of finite-dimensional range, to commuting
endomorphisms under a map with finite-dimensional kernel and cokernel have a commutator of trace
zero. -/
theorem finiteRangeTrace_commutator_eq_zero (u : V →ₗ[k] W) [FiniteDimensional k (ker u)]
    [FiniteDimensional k (W ⧸ range u)] {a b : V →ₗ[k] V} {a' b' : W →ₗ[k] W}
    (ha : (u ∘ₗ a - a' ∘ₗ u).HasFiniteRange) (hb : (u ∘ₗ b - b' ∘ₗ u).HasFiniteRange)
    (hc : a' ∘ₗ b' = b' ∘ₗ a') : (a ∘ₗ b - b ∘ₗ a).finiteRangeTrace = 0 := by
  obtain ⟨s, h1, h2⟩ := exists_quasiInverse u
  set e := u ∘ₗ s - .id with he
  have key : ∀ {c : V →ₗ[k] V} {c' : W →ₗ[k] W}, (u ∘ₗ c - c' ∘ₗ u).HasFiniteRange →
      (c - s ∘ₗ c' ∘ₗ u).HasFiniteRange := by
    intro c c' hc
    have : c - s ∘ₗ c' ∘ₗ u = s ∘ₗ (u ∘ₗ c - c' ∘ₗ u) - (s ∘ₗ u - .id) ∘ₗ c := by
      simp only [comp_sub, sub_comp, id_comp, comp_assoc]
      abel
    rw [this]
    exact (hc.comp_left s).sub (h1.comp_right c)
  have hab : ∀ a' b' : W →ₗ[k] W, (s ∘ₗ a' ∘ₗ u) ∘ₗ (s ∘ₗ b' ∘ₗ u) =
      s ∘ₗ (a' ∘ₗ b') ∘ₗ u + s ∘ₗ (a' ∘ₗ e ∘ₗ b' ∘ₗ u) := by
    intro a' b'
    simp only [he, comp_sub, sub_comp, id_comp, comp_assoc]
    abel
  have hfin : ∀ a' b' : W →ₗ[k] W, (a' ∘ₗ e ∘ₗ b' ∘ₗ u).HasFiniteRange := fun a' b' ↦
    (h2.comp_right (b' ∘ₗ u)).comp_left a'
  have hcomm : (s ∘ₗ a' ∘ₗ u) ∘ₗ (s ∘ₗ b' ∘ₗ u) - (s ∘ₗ b' ∘ₗ u) ∘ₗ (s ∘ₗ a' ∘ₗ u) =
      s ∘ₗ (a' ∘ₗ e ∘ₗ b' ∘ₗ u) - s ∘ₗ (b' ∘ₗ e ∘ₗ a' ∘ₗ u) := by
    rw [hab, hab, hc]
    abel
  have htr : ∀ a' b' : W →ₗ[k] W, (s ∘ₗ (a' ∘ₗ e ∘ₗ b' ∘ₗ u)).finiteRangeTrace =
      (e ∘ₗ b' ∘ₗ a').finiteRangeTrace + ((a' ∘ₗ e) ∘ₗ (b' ∘ₗ e)).finiteRangeTrace := by
    intro a' b'
    rw [finiteRangeTrace_comp_comm (hfin a' b')]
    have : (a' ∘ₗ e ∘ₗ b' ∘ₗ u) ∘ₗ s = a' ∘ₗ (e ∘ₗ b') + (a' ∘ₗ e) ∘ₗ (b' ∘ₗ e) := by
      simp only [he, comp_sub, sub_comp, id_comp, comp_id, comp_assoc]
      abel
    rw [this, finiteRangeTrace_add ((h2.comp_right b').comp_left a')
      ((h2.comp_left b').comp_left (a' ∘ₗ e)), finiteRangeTrace_comp_comm (h2.comp_right b')]
    rfl
  obtain ⟨-, h⟩ := finiteRangeTrace_commutator_congr (key ha) (key hb)
    (hcomm ▸ ((hfin a' b').comp_left s).sub ((hfin b' a').comp_left s))
  rw [h, hcomm, finiteRangeTrace_sub ((hfin a' b').comp_left s) ((hfin b' a').comp_left s), htr,
    htr, hc, finiteRangeTrace_comp_comm (f := b' ∘ₗ e) (h2.comp_left b') (a' ∘ₗ e)]
  ring

end LinearMap
