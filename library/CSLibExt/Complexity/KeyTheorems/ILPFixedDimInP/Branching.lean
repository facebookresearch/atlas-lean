/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: one branching step
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.Substitution
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.BoxRows
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.FlatDirection
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Integer linear programming in fixed dimension: one branching step

A branching step replaces a valid instance in dimension `n + 1` by finitely many valid instances in
dimension `n` such that the instance is feasible exactly when at least one of them is
(`exists_branch`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

-- The statement of `exists_flatDir` for a solution in the box: if the flag is false and the
-- instance has an integer solution of length `n + 1` whose coordinates have absolute value below
-- `2^w`, `w = boxW (n + 1) i`, then it has a solution `W z` with `k₀ ≤ z₀ ≤ k₀ + K`.
private theorem exists_flatDir_box (n : ℕ) : ∃ K : ℕ,
    ∃ fd : Inst → Bool × (List (List (ℕ × Bool)) × (ℕ × Bool)), IsPolyTime fd ∧
      ∀ i, Valid (n + 1) i →
        ((fd i).1 = true → Feas (n + 1) i) ∧
        ((fd i).1 = false → ∀ x : List ℤ, x.length = n + 1 → Sat (n + 1) i x →
          (∀ z ∈ x, z.natAbs < 2 ^ boxW (n + 1) i) →
          ∃ t ≤ K, ∃ y : List ℤ, y.length = n ∧
            Sat (n + 1) i (matVec (n + 1) (fd i).2.1 ((decodeIntILP (fd i).2.2 + t) :: y))) := by
  obtain ⟨K, h, hh, hspec⟩ := exists_flatCore n
  have hg : IsPolyTime (fun i => h (vertexList (n + 1) (augRows (n + 1) i))) :=
    ((isPolyTime_augRows (n + 1)).comp (isPolyTime_vertexList (n + 1))).comp hh
  refine ⟨K, fun i => (satB (n + 1) (i, (h (vertexList (n + 1) (augRows (n + 1) i))).1),
    (h (vertexList (n + 1) (augRows (n + 1) i))).2), ?_,
    fun i hi => ⟨fun hflag => ?_, fun hflag x hx hsat hsmall => ?_⟩⟩
  · exact PolyTime.pair ((PolyTime.pair PolyTime.polyId (hg.comp PolyTime.fst)).comp
      (isPolyTime_satB (n + 1))) (hg.comp PolyTime.snd)
  · exact ⟨_, by simp, sat_range_getD ((satB_iff hi _).1 hflag)⟩
  · set V := vertexList (n + 1) (augRows (n + 1) i) with hVdef
    have hV := vertexList_spec (n + 1) (augRows (n + 1) i) (augRows_shape hi)
      (isBounded_polyOf_augRows _ i)
    have hconv : convexHull ℝ (toPt (n + 1) '' {v | v ∈ V}) ⊆
        polyOf (n + 1) (augRows (n + 1) i) :=
      convexHull_min (by rintro _ ⟨v, hv, rfl⟩; exact hV.1 v hv) (convex_polyOf _ _)
    have hint : ∀ x : List ℤ, (fun j : Fin (n + 1) => ((x.getD j 0 : ℤ) : ℝ)) ∈
        convexHull ℝ (toPt (n + 1) '' {v | v ∈ V}) →
        (fun j : Fin (n + 1) => ((x.getD j 0 : ℤ) : ℝ)) ∈
          interior (convexHull ℝ (toPt (n + 1) '' {v | v ∈ V})) := by
      intro x hx
      have hP := hconv hx
      let x' := (List.range (n + 1)).map fun j => x.getD j 0
      have hx' : (fun j : Fin (n + 1) => ((x'.getD j 0 : ℤ) : ℝ)) =
          fun j : Fin (n + 1) => ((x.getD j 0 : ℤ) : ℝ) := by
        funext j
        have hj : (j : ℕ) < ((List.range (n + 1)).map fun j => x.getD j 0).length := by
          simp only [List.length_map, List.length_range]
          exact j.isLt
        simp only [x']
        rw [List.getD_eq_getElem _ _ hj, List.getElem_map, List.getElem_range]
      have hsat' : Sat (n + 1) i x' := sat_of_mem_polyOf_augRows hi (hx' ▸ hP)
      have hsmall' := small_of_mem_polyOf_augRows hP
      have := mem_interior_polyOf_augRows hi hsat' hsmall'
      rw [hx'] at this
      exact interior_mono hV.2 this
    rcases hspec V hint with h1 | h2
    · exfalso
      have hz := sat_of_mem_polyOf_augRows hi (x := (h V).1.map decodeIntILP) (by
        simpa only [getD_map_decode] using hconv h1)
      have := (satB_iff hi _).2 hz
      simp only at hflag
      rw [this] at hflag
      exact Bool.noConfusion hflag
    · obtain ⟨t, ht, y, hy, hxy⟩ := h2 x hx (hV.2 (interior_subset
        (mem_interior_polyOf_augRows hi hsat hsmall)))
      exact ⟨t, ht, y, hy, hxy ▸ hsat⟩

/-- **A thin direction or a solution (polynomial-time).** For every natural number $n$ there are a
natural number $K$ and a polynomial-time map sending an instance to a flag, a list of rows, read as
an integer square matrix $W$ of size $n + 1$ with missing entries $0$, and an integer $k_0$, all
integers given by magnitude and sign, such that the following holds for every instance that is valid
in dimension $n + 1$. If the flag is true, the instance is feasible in dimension $n + 1$. If the
flag is false and the instance is feasible in dimension $n + 1$, then some integer vector $z$ of
length $n + 1$ with $k_0 \le z_0 \le k_0 + K$ makes $W z$ satisfy every constraint of the
instance. -/
theorem exists_flatDir (n : ℕ) : ∃ K : ℕ,
    ∃ fd : Inst → Bool × (List (List (ℕ × Bool)) × (ℕ × Bool)), IsPolyTime fd ∧
      ∀ i, Valid (n + 1) i →
        ((fd i).1 = true → Feas (n + 1) i) ∧
        ((fd i).1 = false → Feas (n + 1) i →
          ∃ t ≤ K, ∃ y : List ℤ, y.length = n ∧
            Sat (n + 1) i (matVec (n + 1) (fd i).2.1 ((decodeIntILP (fd i).2.2 + t) :: y))) := by
  obtain ⟨K, fd, hfd, hspec⟩ := exists_flatDir_box n
  refine ⟨K, fd, hfd, fun i hi => ⟨(hspec i hi).1, fun hb hfeas => ?_⟩⟩
  obtain ⟨x, hx, hsat, hsmall⟩ := exists_small_solution hfeas
  exact (hspec i hi).2 hb x hx hsat hsmall

/-! ### One branching step -/

/-- **One branching step.** For every natural number $n$ there is a polynomial-time map from
instances to lists of instances such that, for every instance that is valid in dimension $n + 1$,
every member of its list is valid in dimension $n$, and the instance is feasible in dimension
$n + 1$ exactly when some member of its list is feasible in dimension $n$. -/
theorem exists_branch (n : ℕ) : ∃ br : Inst → List Inst, IsPolyTime br ∧
    ∀ i, Valid (n + 1) i → (∀ j ∈ br i, Valid n j) ∧ (Feas (n + 1) i ↔ ∃ j ∈ br i, Feas n j) := by
  obtain ⟨K, fd, hfd, hspec⟩ := exists_flatDir n
  let br : Inst → List Inst := fun i =>
    if (fd i).1 then [([], [])] else
      (List.range (K + 1)).map fun t : ℕ =>
        subst n (fd i).2.1 (encodeIntILP (decodeIntILP (fd i).2.2 + t)) i
  refine ⟨br, ?_, fun i hi => ?_⟩
  · have hstep : ∀ t : ℕ, IsPolyTime
        (fun i => subst n (fd i).2.1 (encodeIntILP (decodeIntILP (fd i).2.2 + t)) i) := fun t =>
      (PolyTime.pair (PolyTime.pair (hfd.comp (PolyTime.snd.comp PolyTime.fst)) ((polyAddInt
        ((hfd.comp (PolyTime.snd.comp PolyTime.snd)).comp isPolyTime_decodeIntILP)
          (PolyTime.const (t : ℤ))).comp isPolyTime_encodeIntILP)) PolyTime.polyId).comp
            (isPolyTime_subst n)
    exact PolyTime.ite (hfd.comp PolyTime.fst) (PolyTime.const _)
      (PolyRaw.map_const _ fun t _ => exists_raw (hstep t)).isPolyTime
  · obtain ⟨h1, h2⟩ := hspec i hi
    by_cases hb : (fd i).1 = true
    · have hbr : br i = [([], [])] := by simp [br, hb]
      rw [hbr]
      refine ⟨fun j hj => ?_, ⟨fun _ => ⟨([], []), List.mem_singleton_self _,
        List.replicate n 0, by simp, fun r hr => by simp at hr⟩, fun _ => h1 hb⟩⟩
      rw [List.mem_singleton] at hj
      subst hj
      exact ⟨by simp, by simp⟩
    · have hb' : (fd i).1 = false := by simpa using hb
      have hbr : br i = (List.range (K + 1)).map
          fun t : ℕ => subst n (fd i).2.1 (encodeIntILP (decodeIntILP (fd i).2.2 + t)) i := by
        simp [br, hb']
      rw [hbr]
      refine ⟨fun j hj => ?_, ⟨fun hfeas => ?_, fun ⟨j, hj, y, _, hsat⟩ => ?_⟩⟩
      · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hj
        exact valid_subst hi _ _
      · obtain ⟨t, ht, y, hy, hsat⟩ := h2 hb' hfeas
        refine ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩, y, hy,
          (sat_subst hi _ _ y).1 ?_⟩
        rw [decode_encodeIntILP]
        exact hsat
      · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hj
        have := (sat_subst hi _ _ y).2 hsat
        rw [decode_encodeIntILP] at this
        exact ⟨_, length_matVec _ _ _, this⟩

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
