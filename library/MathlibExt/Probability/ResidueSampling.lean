/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Fin
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sampling residues by reducing uniform bit strings

For every positive modulus and every bit length (including zero), the reduction of a uniform
integer encoded by the bits has explicitly determined residue masses and total variation from the
uniform law on the residue representatives. In particular, adding `n` bits to the ceiling of the
binary logarithm of the modulus gives distance at most $2^{-n}$.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
  version 0.6, January 2023, §3.11, Example 3.2 (p. 86) and Remark 23.5 (p. 1059),
  https://toc.cryptobook.us/book.pdf. The former gives the distance bound for sample spaces at
  least as large as the modulus; the latter describes sampling from fair bits. Here we count the
  fibers directly, also allowing fewer inputs than residues.
-/

namespace MathlibExt.Probability.TotalVariationDistance

open MeasureTheory
open scoped ENNReal

-- The quotient indexes the representatives of a fixed residue in the input interval.
private def residueFiberEquiv (N m : ℕ) [NeZero m] (j : Fin m) :
    {x : Fin N // Fin.ofNat m x.val = j} ≃ Fin (N / m + if j.val < N % m then 1 else 0) := by
  have hN : N % m + N / m * m = N := by simpa [Nat.mul_comm] using Nat.mod_add_div N m
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt (i : ℕ) : j.val + i * m < N ↔ i < N / m + if j.val < N % m then 1 else 0 := by
    by_cases hj : j.val < N % m
    · rw [ite_eq_left hj]
      constructor
      · intro hi
        by_contra! h
        have hmul := Nat.mul_le_mul_right m h
        rw [Nat.add_mul, one_mul] at hmul
        have hr := Nat.mod_lt N hm
        omega
      · intro hi
        have hmul := Nat.mul_le_mul_right m (show i ≤ N / m by omega)
        omega
    · rw [ite_eq_right hj, add_zero]
      constructor
      · intro hi
        by_contra! h
        have hmul := Nat.mul_le_mul_right m h
        omega
      · intro hi
        have hmul := Nat.mul_le_mul_right m (show i + 1 ≤ N / m by omega)
        rw [Nat.add_mul, one_mul] at hmul
        have hjm := j.isLt
        omega
  refine
    { toFun := fun x => ⟨x.val.val / m, (hlt _).mp ?_⟩
      invFun := fun i => ⟨⟨j.val + i.val * m, (hlt _).mpr i.isLt⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hx := congrArg Fin.val x.property
    change x.val.val % m = j.val at hx
    rw [← hx, Nat.mul_comm, Nat.mod_add_div]
    exact x.val.isLt
  · apply Fin.ext
    change (j.val + i.val * m) % m = j.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  · intro x
    apply Subtype.ext
    apply Fin.ext
    have hx := congrArg Fin.val x.property
    change x.val.val % m = j.val at hx
    change j.val + x.val.val / m * m = x.val.val
    rw [← hx, Nat.mul_comm, Nat.mod_add_div]
  · intro i
    apply Fin.ext
    change (j.val + i.val * m) / m = i.val
    rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]

private theorem toReal_map_uniform_residue (N m : ℕ) [NeZero N] [NeZero m] (j : Fin m) :
    (((PMF.uniformFintype (Fin N)).map (fun x => Fin.ofNat m x.val)) j).toReal =
      ((N / m + if j.val < N % m then 1 else 0 : ℕ) : ℝ) / N := by
  classical
  let f (x : Fin N) := Fin.ofNat m x.val
  have hf : Measurable f := Measurable.of_discrete
  have hj : MeasurableSet ({j} : Set (Fin m)) := MeasurableSet.singleton j
  have hcard : Fintype.card (f ⁻¹' ({j} : Set (Fin m)) : Set (Fin N)) =
      N / m + if j.val < N % m then 1 else 0 := by
    rw [← Fintype.card_fin (n := N / m + if j.val < N % m then 1 else 0)]
    exact Fintype.card_congr (residueFiberEquiv N m j)
  change ((PMF.uniformFintype (Fin N)).map f j).toReal = _
  rw [← PMF.toMeasure_apply_singleton _ j hj, PMF.toMeasure_map_apply _ _ _ hf hj,
    PMF.toMeasure_uniformFintype_apply _ (hf hj), hcard, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private theorem totalVariationDist_map_uniform_residue (N m : ℕ) [NeZero N] [NeZero m] :
    let p := (PMF.uniformFintype (Fin N)).map (fun x => Fin.ofNat m x.val)
    let u := PMF.uniformFintype (Fin m)
    let r := N % m
    totalVariationDist p.toMeasure u.toMeasure = (r : ℝ) * ((m : ℝ) - r) / (m * N) := by
  classical
  dsimp only
  let p := (PMF.uniformFintype (Fin N)).map (fun x => Fin.ofNat m x.val)
  let u := PMF.uniformFintype (Fin m)
  let r := N % m
  let c : ℝ := ((m : ℝ) - r) / (m * N)
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr : r < m := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hr' : (r : ℝ) < m := by exact_mod_cast hr
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hr'.le) (by positivity)
  have hdiv : (r : ℝ) + (m : ℝ) * ((N / m : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.mod_add_div N m
  let A : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < r)
  have hA : A.card = r := Fin.card_filter_val_lt.trans (min_eq_right hr.le)
  have hatom (j : Fin m) : (p j).toReal - (u j).toReal =
      if j.val < r then c else -(r : ℝ) / (m * N) := by
    change ((PMF.uniformFintype (Fin N)).map (fun x => Fin.ofNat m x.val) j).toReal -
      (PMF.uniformFintype (Fin m) j).toReal = _
    rw [toReal_map_uniform_residue, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hj : j.val < r
    · simp only [r] at hj
      simp only [r, hj, ite_true, Nat.cast_add, Nat.cast_one, c]
      field_simp
      linarith
    · simp only [r] at hj
      simp only [r, hj, ite_false, add_zero]
      field_simp
      linarith
  have hsum (q : PMF (Fin m)) (s : Finset (Fin m)) :
      q.toMeasure.real (s : Set (Fin m)) = ∑ j ∈ s, (q j).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_finset, ENNReal.toReal_sum]
    exact fun j _ => q.apply_ne_top j
  have hsub (s : Finset (Fin m)) :
      p.toMeasure.real (s : Set (Fin m)) - u.toMeasure.real (s : Set (Fin m)) =
        ∑ j ∈ s, ((p j).toReal - (u j).toReal) := by
    rw [hsum, hsum, Finset.sum_sub_distrib]
  have hevent (s : Set (Fin m)) : p.toMeasure.real s - u.toMeasure.real s ≤ (r : ℝ) * c := by
    rw [← Set.coe_toFinset s, hsub]
    calc
      _ ≤ ∑ j ∈ s.toFinset, if j ∈ A then c else 0 := by
        apply Finset.sum_le_sum
        intro j _
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hatom]
        split_ifs
        · exact le_rfl
        · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)
      _ ≤ ∑ j : Fin m, if j ∈ A then c else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
          intro j _ _
          split_ifs <;> positivity)
      _ = (r : ℝ) * c := by simp [hA]
  have habs (s : Set (Fin m)) (hs : MeasurableSet s) :
      |p.toMeasure.real s - u.toMeasure.real s| ≤ (r : ℝ) * c := by
    rw [abs_le]
    refine ⟨?_, hevent s⟩
    have h := hevent sᶜ
    rw [probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs] at h
    linarith
  have hwitness : p.toMeasure.real (A : Set (Fin m)) - u.toMeasure.real (A : Set (Fin m)) =
      (r : ℝ) * c := by
    rw [hsub, Finset.sum_congr rfl (g := fun _ => c)]
    · simp [hA]
    · intro j hj
      exact (hatom j).trans (ite_eq_left (Finset.mem_filter.mp hj).2)
  have htv : totalVariationDist p.toMeasure u.toMeasure = (r : ℝ) * c := by
    unfold totalVariationDist
    refine le_antisymm (ciSup_le fun s => habs s.1 s.2) ?_
    have h := le_ciSup (f := fun s : {s : Set (Fin m) // MeasurableSet s} =>
      |p.toMeasure.real s.1 - u.toMeasure.real s.1|)
      ⟨(r : ℝ) * c, Set.forall_mem_range.mpr fun s => habs s.1 s.2⟩
      ⟨(A : Set (Fin m)), A.measurableSet⟩
    exact hwitness.symm.le.trans ((le_abs_self _).trans h)
  exact htv.trans (mul_div_assoc _ _ _).symm

/-- **Sampling residues by reducing uniform bit strings.** For each positive modulus $m$ and
natural bit length $k$, let $N=2^k$ and let $p_k$ be the reduction modulo $m$ of a uniform integer
in $\{0,\ldots,N-1\}$, the integer encoding of $k$ fair bits. Use `Fin m` as the standard residue
representatives, with every subset measurable, and let $U$ be the uniform law on them.

Writing $N=am+r$ with $0\le r<m$, the mass of residue $j$ is $(a+1)/N$ if $j<r$ and $a/N$
otherwise, hence always at least $\lfloor N/m\rfloor/N$. The total variation distance is
$r(m-r)/(mN)\le m/N$. For every natural $n$, using $k=\lceil\log_2 m\rceil+n$ gives distance at
most $2^{-n}$ (and thus at most $2^{1-n}$); taking $m=q$ gives this bound when sampling exponents
modulo a group order $q$. The bit length $k=0$ is included, with a single input integer $0$.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
§3.11, Example 3.2 (p. 86) and Remark 23.5 (p. 1059), https://toc.cryptobook.us/book.pdf.
The direct fiber count also covers $N<m$. -/
public theorem uniform_residue_bounds (m : ℕ) [NeZero m] :
    let p (k : ℕ) := (PMF.uniformFintype (Fin (2 ^ k))).map (fun x => Fin.ofNat m x.val)
    let u := PMF.uniformFintype (Fin m)
    (∀ k : ℕ,
      let N : ℕ := 2 ^ k
      let r := N % m
      totalVariationDist (p k).toMeasure u.toMeasure = (r : ℝ) * ((m : ℝ) - r) / (m * N) ∧
      totalVariationDist (p k).toMeasure u.toMeasure ≤ (m : ℝ) / N ∧
      ∀ j : Fin m,
        ((p k) j).toReal = ((N / m + if j.val < r then 1 else 0 : ℕ) : ℝ) / N ∧
        ((N / m : ℕ) : ℝ) / N ≤ ((p k) j).toReal) ∧
    ∀ n : ℕ,
      totalVariationDist (p (Nat.clog 2 m + n)).toMeasure u.toMeasure ≤ 1 / (2 : ℝ) ^ n ∧
      totalVariationDist (p (Nat.clog 2 m + n)).toMeasure u.toMeasure ≤ 2 / (2 : ℝ) ^ n := by
  dsimp only
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hdist (k : ℕ) := totalVariationDist_map_uniform_residue (2 ^ k) m
  have hle (k : ℕ) :
      totalVariationDist ((PMF.uniformFintype (Fin (2 ^ k))).map
        (fun x => Fin.ofNat m x.val)).toMeasure (PMF.uniformFintype (Fin m)).toMeasure ≤
        (m : ℝ) / (2 : ℝ) ^ k := by
    rw [hdist, Nat.cast_pow, Nat.cast_ofNat]
    have hr : ((2 ^ k % m : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (Nat.mod_lt (2 ^ k) (Nat.pos_of_ne_zero (NeZero.ne m))).le
    calc
      _ ≤ (m : ℝ) * m / (m * 2 ^ k) := by
        gcongr
        exact sub_le_self _ (Nat.cast_nonneg _)
      _ = (m : ℝ) / 2 ^ k := by field_simp
  constructor
  · intro k
    refine ⟨hdist k, by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle k, fun j => ?_⟩
    refine ⟨toReal_map_uniform_residue (2 ^ k) m j, ?_⟩
    rw [toReal_map_uniform_residue]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_add_right _ _
  · intro n
    have hclog : (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 m := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) m
    have hn := calc
      _ ≤ (m : ℝ) / (2 : ℝ) ^ (Nat.clog 2 m + n) := hle _
      _ ≤ (2 : ℝ) ^ Nat.clog 2 m / ((2 : ℝ) ^ Nat.clog 2 m * 2 ^ n) := by
        rw [pow_add]
        exact div_le_div_of_nonneg_right hclog (by positivity)
      _ = 1 / (2 : ℝ) ^ n := by field_simp
    exact ⟨hn, hn.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

end MathlibExt.Probability.TotalVariationDistance
