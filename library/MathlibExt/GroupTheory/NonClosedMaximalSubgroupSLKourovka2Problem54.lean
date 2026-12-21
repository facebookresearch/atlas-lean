/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Atoms
public import MathlibExt.GroupTheory.NonClosedMaximalSubgroupSL
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nonclosed maximal subgroups of `SL(2, k)` in characteristic zero

This module proves `algClosedSLHasNonClosedMaximalSubgroup_holds`: for every algebraically closed
field `k` of characteristic `0`, the group `SL(2, k)` has a maximal subgroup that is not Zariski
closed (Kourovka Notebook Problem 2.54, Romanovskii's answer).

The argument works for every field of characteristic `0`. Pick a transcendence basis `T` of `k`
over `ℤ` and let `R` be the set of `z ∈ k` such that `g * z` is integral over `ℤ[T]` for some
`g ∈ ℤ[T]` that is nonzero modulo `2`. Then `R` is a subring of `k` that does not contain `1/2`,
and every element of `k` becomes an element of `R` after multiplication by a power of `2`. The
matrices with entries in `R`, together with the diagonal matrix with entries `1/2, 2`, generate
`SL(2, k)`. So a subgroup that contains these matrices and is maximal among subgroups avoiding
the diagonal matrix is a maximal subgroup. It is not Zariski closed: it contains the upper
unipotent matrices with natural number parameters, and a polynomial vanishing there vanishes on
the whole upper unipotent line.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.54 (V. P.
Platonov) (not read; unverified). UnsolvedMath record UM-00700126 (`KOU-2.54`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A subset of `SL(n, k)` is Zariski closed when it is the set of common zeros in `SL(n, k)` of a
family of polynomials in the `n²` matrix entries; maximal subgroups are coatoms of the subgroup
lattice. The Archive's answer covers `k = ℚ` and algebraically closed fields of characteristic `0`
and does not specify `n`; each case is stated as existence of some `n ≥ 2` (for `n = 1` the group is
trivial).
-/

/-- Kourovka 2.54 over algebraically closed fields of characteristic `0`: for every such field
`k`, some `SL(n, k)`, `n ≥ 2`, has a maximal subgroup that is not Zariski closed. -/
def algClosedSLHasNonClosedMaximalSubgroup : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∃ n : ℕ, 2 ≤ n ∧
    HasNonClosedMaximalSubgroup k n

open Matrix

section Helpers

/-! ### A subring of `k` that misses `1/2` but generates `k` after inverting `2` -/

-- A nonzero integer polynomial is a power of `2` times a polynomial that is nonzero mod `2`.
private theorem exists_two_pow_mul {ι : Type*} (f : MvPolynomial ι ℤ) (hf : f ≠ 0) :
    ∃ (m : ℕ) (h : MvPolynomial ι ℤ),
      f = 2 ^ m * h ∧ MvPolynomial.map (Int.castRingHom (ZMod 2)) h ≠ 0 := by
  obtain ⟨i, hi⟩ := MvPolynomial.ne_zero_iff.mp hf
  obtain ⟨n, hn⟩ : ∃ n, (f.coeff i).natAbs = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h0 : MvPolynomial.map (Int.castRingHom (ZMod 2)) f = 0
    · obtain ⟨g, rfl⟩ : MvPolynomial.C 2 ∣ f := by
        rw [MvPolynomial.C_dvd_iff_dvd_coeff]
        intro j
        have hj : ((f.coeff j : ℤ) : ZMod 2) = 0 := by
          simpa [MvPolynomial.coeff_map] using congrArg (fun p => p.coeff j) h0
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hj
      rw [MvPolynomial.coeff_C_mul] at hi hn
      have hg : g.coeff i ≠ 0 := right_ne_zero_of_mul hi
      have hlt : (g.coeff i).natAbs < n := by
        rw [← hn, Int.natAbs_mul]
        have := Int.natAbs_pos.mpr hg
        simp only [Int.reduceAbs]
        omega
      obtain ⟨m, h, rfl, hh⟩ := ih _ hlt g (fun h => by simp [h] at hg) hg rfl
      refine ⟨m + 1, h, ?_, hh⟩
      rw [map_ofNat]
      ring
    · exact ⟨0, f, by simp, h0⟩

private theorem exists_subring_of_reduction {k : Type} [Field k] [CharZero k] {S D : Type*}
    [CommRing S] [CommRing D] [IsDomain D] [Algebra S k] [Algebra.IsAlgebraic S k]
    (ψ : S →+* D) (hinj : Function.Injective (algebraMap S k)) (h2 : ψ 2 = 0)
    (hdec : ∀ g : S, g ≠ 0 → ∃ (m : ℕ) (h : S), g = 2 ^ m * h ∧ ψ h ≠ 0) :
    ∃ R : Subring k, (2 : k)⁻¹ ∉ R ∧ ∀ z : k, ∃ m : ℕ, (2 : k) ^ m * z ∈ R := by
  let R : Subring k :=
    { carrier := {z | ∃ g : S, ψ g ≠ 0 ∧ IsIntegral S (algebraMap S k g * z)}
      mul_mem' := by
        rintro x y ⟨g, hg, hx⟩ ⟨h, hh, hy⟩
        refine ⟨g * h, by rw [map_mul]; exact mul_ne_zero hg hh, ?_⟩
        have e : algebraMap S k (g * h) * (x * y) =
            (algebraMap S k g * x) * (algebraMap S k h * y) := by
          rw [map_mul]
          ring
        rw [e]
        exact hx.mul hy
      one_mem' := ⟨1, by simp, by simpa using isIntegral_one⟩
      add_mem' := by
        rintro x y ⟨g, hg, hx⟩ ⟨h, hh, hy⟩
        refine ⟨g * h, by rw [map_mul]; exact mul_ne_zero hg hh, ?_⟩
        have e : algebraMap S k (g * h) * (x + y) =
            algebraMap S k h * (algebraMap S k g * x) +
              algebraMap S k g * (algebraMap S k h * y) := by
          rw [map_mul]
          ring
        rw [e]
        exact (isIntegral_algebraMap.mul hx).add (isIntegral_algebraMap.mul hy)
      zero_mem' := ⟨1, by simp, by simpa using isIntegral_zero⟩
      neg_mem' := by
        rintro x ⟨g, hg, hx⟩
        exact ⟨g, hg, by simpa using hx.neg⟩ }
  refine ⟨R, ?_, ?_⟩
  · rintro ⟨g, hg, p, hp, hpe⟩
    have e1 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap S k) (s := 2) hpe
    have hk : algebraMap S k 2 * (algebraMap S k g * 2⁻¹) = algebraMap S k g := by
      rw [map_ofNat]
      field_simp
    rw [hk, Polynomial.eval₂_at_apply, ← map_zero (algebraMap S k)] at e1
    have e2 := congrArg ψ (hinj e1)
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map] at e2
    have hq : (Polynomial.scaleRoots p 2).map ψ = Polynomial.X ^ p.natDegree := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, Polynomial.coeff_X_pow, map_mul,
        map_pow, h2]
      rcases lt_trichotomy i p.natDegree with hi | rfl | hi
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hi), hi.ne]
      · simp [hp.coeff_natDegree]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi, hi.ne']
    rw [hq, Polynomial.eval_pow, Polynomial.eval_X] at e2
    exact hg (pow_eq_zero_iff'.mp e2).1
  · intro z
    obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := S) z).exists_integral_multiple
    obtain ⟨m, h, rfl, hh⟩ := hdec y hy
    refine ⟨m, h, hh, ?_⟩
    rw [Algebra.smul_def, map_mul, map_pow, map_ofNat] at hint
    convert hint using 1
    ring

private theorem exists_subring (k : Type) [Field k] [CharZero k] :
    ∃ R : Subring k, (2 : k)⁻¹ ∉ R ∧ ∀ z : k, ∃ m : ℕ, (2 : k) ^ m * z ∈ R := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℤ k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hx.isAlgebraic
  let e := hx.1.aevalEquiv
  refine exists_subring_of_reduction
    ((MvPolynomial.map (Int.castRingHom (ZMod 2))).comp e.symm.toRingEquiv.toRingHom)
    (fun _ _ h => Subtype.ext h) ?_ ?_
  · rw [map_ofNat, ← map_ofNat (MvPolynomial.C (σ := ι)) 2, show (2 : ZMod 2) = 0 from rfl,
      map_zero]
  · intro g hg
    obtain ⟨m, h, hgh, hh⟩ := exists_two_pow_mul (e.symm g) (by simpa using hg)
    refine ⟨m, e h, ?_, by simpa using hh⟩
    apply e.symm.injective
    rw [hgh, map_mul, map_pow, map_ofNat, AlgEquiv.symm_apply_apply]

/-! ### Elementary matrices in `SL(2, k)` -/

variable {k : Type} [Field k]

private def unipU (t : k) : SpecialLinearGroup (Fin 2) k :=
  ⟨!![1, t; 0, 1], by simp [det_fin_two_of]⟩

private def unipL (t : k) : SpecialLinearGroup (Fin 2) k :=
  ⟨!![1, 0; t, 1], by simp [det_fin_two_of]⟩

private def weylElt : SpecialLinearGroup (Fin 2) k :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

private def torusElt (s : k) (hs : s ≠ 0) : SpecialLinearGroup (Fin 2) k :=
  ⟨!![s⁻¹, 0; 0, s], by simp [det_fin_two_of, hs]⟩

private theorem weylElt_mul_unipU (t : k) : weylElt * unipU (-t) = unipL t * weylElt := by
  apply Subtype.ext
  change !![0, -1; 1, 0] * !![1, -t; 0, 1] = !![1, 0; t, 1] * !![0, -1; 1, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem torusElt_mul_unipU (s : k) (hs : s ≠ 0) (t : k) :
    torusElt s hs * unipU (s ^ 2 * t) = unipU t * torusElt s hs := by
  apply Subtype.ext
  change !![s⁻¹, 0; 0, s] * !![1, s ^ 2 * t; 0, 1] = !![1, t; 0, 1] * !![s⁻¹, 0; 0, s]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

-- Off the Borel subgroup, an element is a product of three elementary matrices.
private theorem unip_mul_unip_mul_unip (g : SpecialLinearGroup (Fin 2) k) (hc : g.1 1 0 ≠ 0) :
    unipU ((g.1 0 0 - 1) / g.1 1 0) * unipL (g.1 1 0) * unipU ((g.1 1 1 - 1) / g.1 1 0) = g := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.2
  apply Subtype.ext
  change !![1, (g.1 0 0 - 1) / g.1 1 0; 0, 1] * !![1, 0; g.1 1 0, 1] *
    !![1, (g.1 1 1 - 1) / g.1 1 0; 0, 1] = g.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · ring
  · linear_combination hdet
  · ring

private theorem eq_top_of_unipU_mem {K : Subgroup (SpecialLinearGroup (Fin 2) k)}
    (hw : weylElt ∈ K) (hu : ∀ t, unipU t ∈ K) : K = ⊤ := by
  have hl (t : k) : unipL t ∈ K := by
    have h := K.mul_mem (K.mul_mem hw (hu (-t))) (K.inv_mem hw)
    rwa [weylElt_mul_unipU, mul_inv_cancel_right] at h
  have hcell (g : SpecialLinearGroup (Fin 2) k) (hc : g.1 1 0 ≠ 0) : g ∈ K := by
    rw [← unip_mul_unip_mul_unip g hc]
    exact K.mul_mem (K.mul_mem (hu _) (hl _)) (hu _)
  refine eq_top_iff.mpr fun g _ => ?_
  by_cases hc : g.1 1 0 = 0
  · have ha : g.1 0 0 ≠ 0 := by
      intro ha
      have hd := g.2
      rw [det_fin_two, ha, hc] at hd
      simp at hd
    have hwg : (weylElt * g).1 1 0 ≠ 0 := by
      change (!![0, -1; 1, 0] * g.1 : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using ha
    have h := K.mul_mem (K.inv_mem hw) (hcell _ hwg)
    rwa [inv_mul_cancel_left] at h
  · exact hcell g hc

/-! ### The subgroup of matrices with entries in a subring -/

private def entrywise (R : Subring k) : Subgroup (SpecialLinearGroup (Fin 2) k) where
  carrier := {g | ∀ i j, g.1 i j ∈ R}
  one_mem' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [R.one_mem, R.zero_mem]
  mul_mem' := by
    intro a b ha hb i j
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact R.add_mem (R.mul_mem (ha _ _) (hb _ _)) (R.mul_mem (ha _ _) (hb _ _))
  inv_mem' := by
    intro a ha i j
    simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [ha _ _, R.neg_mem]

private theorem weylElt_mem (R : Subring k) : weylElt ∈ entrywise R := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weylElt, R.one_mem, R.zero_mem]

private theorem unipU_mem {R : Subring k} {t : k} (ht : t ∈ R) : unipU t ∈ entrywise R := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipU, R.one_mem, R.zero_mem, ht]

private theorem torusElt_not_mem {R : Subring k} (h2 : (2 : k) ≠ 0) (hR : (2 : k)⁻¹ ∉ R) :
    torusElt 2 h2 ∉ entrywise R :=
  fun h => hR (by simpa [torusElt] using h 0 0)

private theorem eq_top_of_torusElt_mem {R : Subring k} (h2 : (2 : k) ≠ 0)
    (hR : ∀ z : k, ∃ m : ℕ, (2 : k) ^ m * z ∈ R) {K : Subgroup (SpecialLinearGroup (Fin 2) k)}
    (hK : entrywise R ≤ K) (hd : torusElt 2 h2 ∈ K) : K = ⊤ := by
  have step (j : ℕ) : ∀ t : k, ((2 : k) ^ 2) ^ j * t ∈ R → unipU t ∈ K := by
    induction j with
    | zero => exact fun t ht => hK (unipU_mem (by simpa using ht))
    | succ j ih =>
      intro t ht
      have hu := ih (2 ^ 2 * t) (by rw [← mul_assoc, ← pow_succ]; exact ht)
      rw [eq_mul_inv_of_mul_eq (torusElt_mul_unipU 2 h2 t).symm]
      exact K.mul_mem (K.mul_mem hd hu) (K.inv_mem hd)
  refine eq_top_of_unipU_mem (hK (weylElt_mem R)) fun t => ?_
  obtain ⟨m, hm⟩ := hR t
  refine step m t ?_
  rw [← pow_mul, two_mul, pow_add, mul_assoc]
  exact R.mul_mem (R.pow_mem (ofNat_mem R 2) m) hm

/-! ### Maximality and nonclosedness -/

private theorem exists_coatom_of_eq_top {G : Type*} [Group G] (H : Subgroup G) (d : G)
    (hd : d ∉ H) (htop : ∀ K : Subgroup G, H ≤ K → d ∈ K → K = ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  obtain ⟨M, hHM, hM⟩ := zorn_le_nonempty₀ {K : Subgroup G | d ∉ K}
    (fun c hc hchain K hK => ⟨sSup c, fun h => by
      obtain ⟨L, hL, hdL⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K, hK⟩ hchain.directedOn).mp h
      exact hc hL hdL, fun L hL => le_sSup hL⟩) H hd
  refine ⟨M, hHM, fun h => hM.1 (h ▸ Subgroup.mem_top d), fun K hK => ?_⟩
  refine htop K (hHM.trans hK.le) ?_
  by_contra hdK
  exact hK.not_ge (hM.2 hdK hK.le)

-- The upper unipotent line, with polynomial entries.
private noncomputable def unipLine : Fin 2 × Fin 2 → Polynomial k :=
  fun ij => !![1, Polynomial.X; 0, 1] ij.1 ij.2

private theorem eval_unipLine (f : MvPolynomial (Fin 2 × Fin 2) k) (t : k) :
    (MvPolynomial.eval₂Hom Polynomial.C unipLine f).eval t =
      MvPolynomial.eval (fun ij => (unipU t).1 ij.1 ij.2) f := by
  have h : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C unipLine) =
      MvPolynomial.eval (fun ij => (unipU t).1 ij.1 ij.2) := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) ?_
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [unipLine, unipU]
  exact DFunLike.congr_fun h f

private theorem not_isZariskiClosed [CharZero k] {R : Subring k}
    {M : Subgroup (SpecialLinearGroup (Fin 2) k)} (hRM : entrywise R ≤ M) (hM : M ≠ ⊤) :
    ¬ IsZariskiClosed (M : Set (SpecialLinearGroup (Fin 2) k)) := by
  rintro ⟨P, hP⟩
  have mem (g : SpecialLinearGroup (Fin 2) k) :
      g ∈ M ↔ ∀ f ∈ P, MvPolynomial.eval (fun ij => g.1 ij.1 ij.2) f = 0 :=
    Set.ext_iff.mp hP g
  refine hM (eq_top_of_unipU_mem (hRM (weylElt_mem R)) fun t => (mem _).mpr fun f hf => ?_)
  have hzero : MvPolynomial.eval₂Hom Polynomial.C unipLine f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n : ℕ => ?_)
    change Polynomial.eval _ _ = 0
    rw [eval_unipLine]
    exact (mem _).mp (hRM (unipU_mem (natCast_mem R n))) f hf
  rw [← eval_unipLine, hzero, Polynomial.eval_zero]

private theorem hasNonClosedMaximalSubgroup_two (k : Type) [Field k] [CharZero k] :
    HasNonClosedMaximalSubgroup k 2 := by
  obtain ⟨R, h2, hR⟩ := exists_subring k
  have h2k : (2 : k) ≠ 0 := two_ne_zero
  obtain ⟨M, hHM, hM⟩ := exists_coatom_of_eq_top (entrywise R) (torusElt 2 h2k)
    (torusElt_not_mem h2k h2) fun K hK hd => eq_top_of_torusElt_mem h2k hR hK hd
  exact ⟨M, hM, not_isZariskiClosed hHM hM.1⟩

end Helpers

/--
Resolved true: the Kourovka Archive answers 2.54 "Yes, it can if `k` is either `ℚ` or an
algebraically closed field of characteristic zero" (Romanovskii, 1967-1968); this is the
algebraically closed case. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 2.54 (V. P. Platonov); resolution: N. S. Romanovskii, Algebra i Logika 6 (1967),
no. 4, 75-82; 7 (1968), no. 3, 123, Kourovka Archive, Problem 2.54: Yes, it can if k is either Q or
an algebraically closed field of characteristic zero (Romanovskii),
arXiv:1401.0300v49 (not read; unverified).
-/
public theorem algClosedSLHasNonClosedMaximalSubgroup_holds :
    algClosedSLHasNonClosedMaximalSubgroup := by
  intro k _ _ _
  exact ⟨2, le_rfl, hasNonClosedMaximalSubgroup_two k⟩

end MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54Wanted
