/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Atoms
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A nonclosed maximal subgroup of the rational special linear group

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.54 (V. P.
Platonov). UnsolvedMath record UM-00700126 (`KOU-2.54`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The matrices with entries integral at 2 form a proper subgroup of `SL(2, ℚ)`. Adjoining the
single diagonal matrix with entries `1/2, 2` generates the whole group: conjugation divides an
upper unipotent parameter by four. Hence a subgroup maximal among those avoiding this diagonal,
and containing the integral matrices, is a maximal proper subgroup. It cannot be Zariski closed:
on the upper unipotent line every defining polynomial already vanishes at all natural numbers.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54Wanted

/-- A set of matrices of determinant `1` is closed in the Zariski topology on `SL(n, k)`: it is
the set of common zeros in `SL(n, k)` of some family of polynomials in the `n²` matrix entries. -/
def IsZariskiClosed {k : Type} [Field k] {n : ℕ}
    (S : Set (Matrix.SpecialLinearGroup (Fin n) k)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin n × Fin n) k),
    S = {A : Matrix.SpecialLinearGroup (Fin n) k |
      ∀ f ∈ P, MvPolynomial.eval (fun ij => (A : Matrix (Fin n) (Fin n) k) ij.1 ij.2) f = 0}

/-- `SL(n, k)` has a maximal subgroup that is not closed in the Zariski topology. -/
def HasNonClosedMaximalSubgroup (k : Type) [Field k] (n : ℕ) : Prop :=
  ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) k), IsCoatom M ∧
    ¬ IsZariskiClosed (M : Set (Matrix.SpecialLinearGroup (Fin n) k))

/-- Kourovka 2.54 (V. P. Platonov) over `ℚ`: some `SL(n, ℚ)`, `n ≥ 2`, has a maximal subgroup that
is not Zariski closed. -/
def rationalSLHasNonClosedMaximalSubgroup : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ HasNonClosedMaximalSubgroup ℚ n

open Matrix

private abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℚ

private def upper (t : ℚ) : G := ⟨!![1, t; 0, 1], by simp [det_fin_two_of]⟩

private def lower (t : ℚ) : G := ⟨!![1, 0; t, 1], by simp [det_fin_two_of]⟩

private def weyl : G := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

private def dilation : G := ⟨!![1 / 2, 0; 0, 2], by norm_num [det_fin_two_of]⟩

-- Odd denominators need not be in lowest terms.
private def atTwo : Subring ℚ where
  carrier := {q | ∃ a b : ℤ, Odd b ∧ q * b = a}
  one_mem' := ⟨1, 1, by decide, by norm_num⟩
  zero_mem' := ⟨0, 1, by decide, by norm_num⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * d + c * b, b * d, hb.mul hd, ?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * c, b * d, hb.mul hd, ?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    exact ⟨-a, b, hb, by simp [neg_mul, hx]⟩

private def integral : Subgroup G where
  carrier := {g | ∀ i j, g.val i j ∈ atTwo}
  one_mem' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  mul_mem' := by
    intro a b ha hb i j
    change (a.val * b.val) i j ∈ atTwo
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact atTwo.add_mem (atTwo.mul_mem (ha _ _) (hb _ _)) (atTwo.mul_mem (ha _ _) (hb _ _))
  inv_mem' := by
    intro a ha i j
    change a.val.adjugate i j ∈ atTwo
    rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact ha 1 1
    · exact atTwo.neg_mem (ha 0 1)
    · exact atTwo.neg_mem (ha 1 0)
    · exact ha 0 0

private theorem weyl_integral : weyl ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weyl]

private theorem upper_integral {x : ℚ} (hx : x ∈ atTwo) : upper x ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper, hx]

private theorem dilation_not_integral : dilation ∉ integral := by
  intro hd
  obtain ⟨a, b, ⟨k, hk⟩, he⟩ := hd (0 : Fin 2) (0 : Fin 2)
  change (1 / 2 : ℚ) * b = a at he
  have h : (b : ℚ) = 2 * a := by linarith
  have : b = 2 * a := by exact_mod_cast h
  omega

private theorem weyl_conj (x : ℚ) : weyl * upper (-x) * weyl⁻¹ = lower x := by
  apply Subtype.ext
  change (!![0, -1; 1, 0] * !![1, -x; 0, 1]) * (!![0, -1; 1, 0]).adjugate = !![1, 0; x, 1]
  rw [adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem dilation_conj (x : ℚ) : dilation * upper x * dilation⁻¹ = upper (x / 4) := by
  apply Subtype.ext
  change (!![1 / 2, 0; 0, 2] * !![1, x; 0, 1]) * (!![1 / 2, 0; 0, 2]).adjugate =
    !![1, x / 4; 0, 1]
  rw [adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  ring

-- On the cell where the lower-left entry is nonzero, three unipotents suffice.
private theorem bigCell (g : G) (hc : g.val 1 0 ≠ 0) :
    upper ((g.val 0 0 - 1) / g.val 1 0) * lower (g.val 1 0) *
      upper ((g.val 1 1 - 1) / g.val 1 0) = g := by
  have hdet := g.prop
  rw [det_fin_two] at hdet
  let x := (g.val 0 0 - 1) / g.val 1 0
  let z := (g.val 1 1 - 1) / g.val 1 0
  have hx : 1 + x * g.val 1 0 = g.val 0 0 := by
    dsimp [x]
    field_simp
    ring
  have hz : g.val 1 0 * z + 1 = g.val 1 1 := by
    dsimp [z]
    field_simp
    ring
  have hb : g.val 0 0 * z + x = g.val 0 1 := by
    dsimp [x, z]
    field_simp
    linear_combination hdet
  apply Subtype.ext
  change !![1, x; 0, 1] * !![1, 0; g.val 1 0, 1] * !![1, z; 0, 1] = g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hz, hb]

private theorem generate (K : Subgroup G) (hw : weyl ∈ K) (hu : ∀ t, upper t ∈ K) : K = ⊤ := by
  have hl (x : ℚ) : lower x ∈ K := weyl_conj x ▸ K.mul_mem (K.mul_mem hw (hu _)) (K.inv_mem hw)
  have cell (g : G) (hc : g.val 1 0 ≠ 0) : g ∈ K :=
    bigCell g hc ▸ K.mul_mem (K.mul_mem (hu _) (hl _)) (hu _)
  apply top_unique
  intro g _
  by_cases hc : g.val 1 0 = 0
  · have ha : g.val 0 0 ≠ 0 := by
      intro h
      have hd := g.prop
      rw [det_fin_two] at hd
      simp [h, hc] at hd
    have hwa : (weyl * g).val 1 0 ≠ 0 := by
      change (weyl.val * g.val) 1 0 ≠ 0
      simpa [weyl, Matrix.mul_apply, Fin.sum_univ_two] using ha
    simpa using K.mul_mem (K.inv_mem hw) (cell (weyl * g) hwa)
  · exact cell g hc

-- Induction on the denominator: an odd denominator is already allowed, and conjugation
-- divides a parameter by four, so one step also removes a factor of two.
private theorem generate_with_dilation (K : Subgroup G) (hi : integral ≤ K) (hd : dilation ∈ K) :
    K = ⊤ := by
  have allFrac (n : ℕ) (hn : n ≠ 0) (a : ℤ) : upper ((a : ℚ) / n) ∈ K := by
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases ho : Odd n
      · apply hi <| upper_integral ?_
        refine ⟨a, (n : ℤ), ?_, ?_⟩
        · obtain ⟨k, hk⟩ := ho
          exact ⟨k, by exact_mod_cast hk⟩
        · simpa using div_mul_cancel₀ (a : ℚ) (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)
      · have he : n = 2 * (n / 2) := by
          by_contra h
          exact ho ⟨n / 2, by omega⟩
        have hp : n / 2 ≠ 0 := by omega
        have hm := ih (n / 2) (by omega) hp (2 * a)
        have hh := dilation_conj ((↑(2 * a) : ℚ) / (n / 2 : ℕ)) ▸
          K.mul_mem (K.mul_mem hd hm) (K.inv_mem hd)
        have hfrac : ((↑(2 * a) : ℚ) / (n / 2 : ℕ)) / 4 = (a : ℚ) / n := by
          have hn' : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast he
          rw [hn']
          push_cast
          ring
        rwa [hfrac] at hh
  apply generate K (hi weyl_integral)
  intro x
  simpa only [Rat.num_div_den] using allFrac x.den x.den_nz x.num

private theorem exists_maximal : ∃ M : Subgroup G, integral ≤ M ∧ IsCoatom M := by
  classical
  let S : Set (Subgroup G) := {K | dilation ∉ K}
  have hex : ∃ M, integral ≤ M ∧ Maximal (· ∈ S) M := by
    refine zorn_le_nonempty₀ S (fun c hcs hc y hy => ?_) integral dilation_not_integral
    let : Nonempty c := ⟨⟨y, hy⟩⟩
    have hd : Directed (· ≤ ·) (fun t : c => t.val) := by
      intro i j
      rcases hc.total i.property j.property with hij | hji
      · exact ⟨j, hij, le_rfl⟩
      · exact ⟨i, le_rfl, hji⟩
    refine ⟨⨆ t : c, t.val, ?_, fun z hz => le_iSup (fun t : c => t.val) ⟨z, hz⟩⟩
    intro h
    obtain ⟨t, ht⟩ := (Subgroup.mem_iSup_of_directed hd).mp h
    exact hcs t.property ht
  obtain ⟨M, hi, hM⟩ := hex
  refine ⟨M, hi, ?_, ?_⟩
  · intro h
    exact hM.1 (h ▸ Subgroup.mem_top dilation)
  · intro K hK
    apply generate_with_dilation K (hi.trans hK.le)
    by_contra hn
    exact hK.not_ge (hM.2 (show K ∈ S from hn) hK.le)

-- Restrict a polynomial in matrix entries to the upper unipotent line.
private noncomputable def line : Fin 2 × Fin 2 → Polynomial ℚ :=
  fun ij => !![1, Polynomial.X; 0, 1] ij.1 ij.2

private theorem eval_line (f : MvPolynomial (Fin 2 × Fin 2) ℚ) (t : ℚ) :
    (MvPolynomial.eval₂Hom Polynomial.C line f).eval t =
      MvPolynomial.eval (fun ij => (upper t).val ij.1 ij.2) f := by
  let φ := (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C line)
  have h : φ = MvPolynomial.eval (fun ij => (upper t).val ij.1 ij.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [φ, line, upper]
  exact DFunLike.congr_fun h f

private theorem closed_overgroup (M : Subgroup G) (hi : integral ≤ M)
    (h : IsZariskiClosed (M : Set G)) : M = ⊤ := by
  obtain ⟨P, hP⟩ := h
  have mem (g : G) : g ∈ M ↔ ∀ f ∈ P, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) f = 0 :=
    Set.ext_iff.mp hP g
  apply generate M (hi weyl_integral)
  intro t
  apply (mem _).mpr
  intro f hf
  let p := MvPolynomial.eval₂Hom Polynomial.C line f
  have zero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n, rfl⟩
    change (MvPolynomial.eval₂Hom Polynomial.C line f).eval (n : ℚ) = 0
    rw [eval_line]
    have hn : (n : ℚ) ∈ atTwo := ⟨(n : ℤ), 1, by decide, by simp⟩
    exact (mem _).mp (hi (upper_integral hn)) f hf
  rw [← eval_line]
  change p.eval t = 0
  simp [zero]

/--
Resolved true: the Kourovka Archive answers 2.54 "Yes, it can if `k` is either `ℚ` or an
algebraically closed field of characteristic zero" (Romanovskii, 1967-1968); this is the case `k =
ℚ`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.54 (V. P.
Platonov); resolution: N. S. Romanovskii, Algebra i Logika 6 (1967), no. 4, 75-82; 7 (1968), no. 3,
123, Kourovka Archive, Problem 2.54: Yes, it can if k is either Q or an algebraically closed field
of characteristic zero (Romanovskii), https://arxiv.org/abs/1401.0300v49.
-/
public theorem rationalSLHasNonClosedMaximalSubgroup_holds :
    rationalSLHasNonClosedMaximalSubgroup := by
  obtain ⟨M, hi, hmax⟩ := exists_maximal
  exact ⟨2, le_rfl, M, hmax, fun h => hmax.1 (closed_overgroup M hi h)⟩

end MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54Wanted
