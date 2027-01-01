/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAXIMUM SATISFYING LINEAR SUBSYSTEM belongs to NP

Let `(n, eqs, K)` be a well-formed instance, so every row has `n` entries and `0 < K`, and suppose
that some `x : Fin n → ℚ` satisfies at least `K` of the equations. Splitting each variable into its
positive and negative parts turns the equations that `x` satisfies into an integer equality system
with a nonnegative solution, so
`MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le` gives a nonnegative
rational solution whose numerators and denominators have polynomially many bits. The product `D` of
those `2 n` denominators is a positive common denominator, and the solution is `y / D` for an
integer vector `y`.

A certificate is a pair `(D, y)`. The check on the decoded instance and certificate tests that the
instance is well formed, that `0 < D`, that `y` has `n` entries, and that at least `K` equations
`a · x = b` satisfy `a · y = b D`. Integers are pairs of naturals, so each equation is compared in
`ℕ` by adding the negative parts to the other side. Membership in NP follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open scoped Matrix

private abbrev Instance := MinimumWeightSolutionToLinearEquationsInstance
private abbrev ZPair := ℕ × ℕ
private abbrev EqRow := List ZPair × ZPair
private abbrev Cert := ℕ × List ZPair

/-! ### The check on decoded values -/

/-- The part of the dot product of `a` and `y` that comes from products of two positive parts or
of two negative parts. -/
private def posPart (a y : List ZPair) : ℕ :=
  ((a.zip y).map fun p => p.1.1 * p.2.1 + p.1.2 * p.2.2).sum

/-- The part of the dot product of `a` and `y` that comes from products of a positive part and a
negative part. -/
private def negPart (a y : List ZPair) : ℕ :=
  ((a.zip y).map fun p => p.1.1 * p.2.2 + p.1.2 * p.2.1).sum

/-- Whether the equation `e` holds at `y / D`, tested as an equation in `ℕ`. -/
private def holds (D : ℕ) (y : List ZPair) (e : EqRow) : Bool :=
  decide (posPart e.1 y + e.2.2 * D = negPart e.1 y + e.2.1 * D)

/-- The check of a certificate `(D, y)` against an instance `(n, eqs, K)`: every row has `n`
entries, `0 < K`, `0 < D`, `y` has `n` entries, and at least `K` equations pass `holds`. -/
private def check (z : Instance × Cert) : Bool :=
  decide (0 < z.1.2.2) && decide (0 < z.2.1) && decide (z.2.2.length = z.1.1) &&
    z.1.2.1.all (fun e => decide (e.1.length = z.1.1)) &&
    decide (z.1.2.2 ≤ (z.1.2.1.filter fun e => holds z.2.1 z.2.2 e).length)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check holds posPart negPart
  fun_prop

/-! ### The point of a certificate -/

/-- The point `y / D` of a certificate. -/
private def point (n : ℕ) (c : Cert) (j : Fin n) : ℚ := (intOf (c.2.getD j (0, 0)) : ℚ) / c.1

private theorem posPart_sub_negPart : ∀ {n : ℕ} {a y : List ZPair}, a.length = n → y.length = n →
    (posPart a y : ℤ) - negPart a y =
      ∑ j : Fin n, intOf (a.getD j (0, 0)) * intOf (y.getD j (0, 0))
  | 0, a, y, ha, hy => by simp [posPart, negPart, List.length_eq_zero_iff.1 ha]
  | n + 1, a₀ :: a, y₀ :: y, ha, hy => by
    have ih := posPart_sub_negPart (Nat.succ.inj ha) (Nat.succ.inj hy)
    simp only [posPart, negPart, intOf] at ih
    simp only [Fin.sum_univ_succ, posPart, negPart, intOf, List.zip_cons_cons, List.map_cons,
      List.sum_cons, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ← ih]
    push_cast
    ring

/-- For `0 < D` and rows and `y` of length `n`, the test `holds` is the equation at `y / D`. -/
private theorem holds_iff {n : ℕ} {c : Cert} {e : EqRow} (hD : 0 < c.1) (hy : c.2.length = n)
    (he : e.1.length = n) : holds c.1 c.2 e = true ↔
      ∑ j : Fin n, (intOf (e.1.getD j (0, 0)) : ℚ) * point n c j = intOf e.2 := by
  have hD' : (c.1 : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [point, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hD', holds, decide_eq_true_eq]
  have h := posPart_sub_negPart he hy
  have hc : (∑ j : Fin n, (intOf (e.1.getD j (0, 0)) : ℚ) * intOf (c.2.getD j (0, 0)) =
      intOf e.2 * c.1) ↔ (posPart e.1 c.2 : ℤ) - negPart e.1 c.2 = intOf e.2 * c.1 := by
    rw [h]
    exact_mod_cast Iff.rfl
  rw [hc, intOf, ← @Nat.cast_inj ℤ]
  push_cast
  constructor <;> intro h <;> linarith

private theorem check_iff {i : Instance} {c : Cert} : check (i, c) = true ↔
    WellFormed i ∧ 0 < c.1 ∧ c.2.length = i.1 ∧ i.2.2 ≤ i.2.1.countP fun e =>
      decide (∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) * point i.1 c j = intOf e.2) := by
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    ← List.countP_eq_length_filter]
  have h (hD : 0 < c.1) (hy : c.2.length = i.1) (hw : ∀ e ∈ i.2.1, e.1.length = i.1) :
      i.2.1.countP (holds c.1 c.2) = i.2.1.countP fun e =>
        decide (∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) * point i.1 c j = intOf e.2) :=
    List.countP_congr fun e he => by rw [holds_iff hD hy (hw e he), decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hK, hD⟩, hy⟩, hw⟩, hc⟩
    exact ⟨⟨hw, hK⟩, hD, hy, h hD hy hw ▸ hc⟩
  · rintro ⟨⟨hw, hK⟩, hD, hy, hc⟩
    exact ⟨⟨⟨⟨hK, hD⟩, hy⟩, hw⟩, h hD hy hw ▸ hc⟩

/-! ### A solution with a short common denominator -/

/-- Suppose that at most `L` equations in `n ≤ L` variables have right-hand sides and coefficients
of absolute value at most `2 ^ L`, where the coefficient of a variable is `0` if the row is too
short, and that they have a common rational solution. Then they have a common solution `y / D` with
`0 < D` in which `D` and both parts of each of the `n` entries of `y` have at most
`(2 * L + 1) * (4 * L + 2) ^ 2` bits. -/
private theorem exists_short_solution {n L : ℕ} (hn : n ≤ L) (eqs : List EqRow)
    (hm : eqs.length ≤ L) (hb : ∀ e ∈ eqs, |intOf e.2| ≤ 2 ^ L)
    (ha : ∀ e ∈ eqs, ∀ j : Fin n, |intOf (e.1.getD j (0, 0))| ≤ 2 ^ L) (x : Fin n → ℚ)
    (hx : ∀ e ∈ eqs, ∑ j : Fin n, (intOf (e.1.getD j (0, 0)) : ℚ) * x j = intOf e.2) :
    ∃ c : Cert, 0 < c.1 ∧ c.2.length = n ∧ c.1.size ≤ (2 * L + 1) * (4 * L + 2) ^ 2 ∧
      (∀ p ∈ c.2, p.1.size ≤ (2 * L + 1) * (4 * L + 2) ^ 2 ∧
        p.2.size ≤ (2 * L + 1) * (4 * L + 2) ^ 2) ∧
      ∀ e ∈ eqs, ∑ j : Fin n, (intOf (e.1.getD j (0, 0)) : ℚ) * point n c j = intOf e.2 := by
  let A : Matrix eqs.toFinset (Fin n ⊕ Fin n) ℤ := fun e =>
    Sum.elim (fun j => intOf (e.1.1.getD j (0, 0))) fun j => -intOf (e.1.1.getD j (0, 0))
  let v : Fin n ⊕ Fin n → ℝ := Sum.elim (fun j => max (x j : ℝ) 0) fun j => max (-(x j : ℝ)) 0
  have hAv : A.map (Int.cast : ℤ → ℝ) *ᵥ v = fun e => (intOf e.1.2 : ℝ) := by
    funext e
    have h := congrArg (Rat.cast : ℚ → ℝ) (hx e.1 (List.mem_toFinset.1 e.2))
    push_cast at h
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type]
    simp only [A, v, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    linear_combination
      (intOf (e.1.1.getD j (0, 0)) : ℝ) * max_zero_sub_max_neg_zero_eq_self (x j : ℝ)
  obtain ⟨q, hq, hAq, hqs⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A
      (fun e => intOf e.1.2) L
      (fun e t => by
        have := ha e.1 (List.mem_toFinset.1 e.2)
        cases t with
        | inl j => exact this j
        | inr j => exact (abs_neg _).trans_le (this j))
      (fun e => hb e.1 (List.mem_toFinset.1 e.2))
      (fun t => by cases t <;> exact le_max_right _ _) hAv
  obtain ⟨S, hS⟩ : ∃ S, S = (4 * L + 2) ^ 2 := ⟨_, rfl⟩
  have hqS (t) : (q t).num.natAbs < 2 ^ S ∧ (q t).den ≤ 2 ^ S := by
    have hS' : (Fintype.card (Fin n ⊕ Fin n) + Fintype.card eqs.toFinset + L + 2) ^ 2 ≤ S := by
      have := (List.toFinset_card_le eqs).trans hm
      rw [hS, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      exact Nat.pow_le_pow_left (by omega) 2
    exact ⟨Nat.size_le.1 ((hqs t).1.trans hS'), (Nat.size_le.1 ((hqs t).2.trans hS')).le⟩
  -- The common denominator `D` and the scaled solution `w = D q`.
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ t, (q t).den := ⟨_, rfl⟩
  have hDpos : 0 < D := hD ▸ Finset.prod_pos fun t _ => (q t).den_pos
  have hDle : D ≤ 2 ^ (2 * L * S) := by
    rw [hD]
    refine (Finset.prod_le_pow_card _ _ _ fun t _ => (hqS t).2).trans ?_
    rw [← pow_mul, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, mul_comm]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))
  have hW {m k : ℕ} (hm : m ≤ D * k) (hk : k < 2 ^ S) : m.size ≤ (2 * L + 1) * S := by
    rw [Nat.size_le, add_mul, one_mul, pow_add]
    exact hm.trans_lt (Nat.mul_lt_mul_of_le_of_lt hDle hk (by positivity))
  let w (t : Fin n ⊕ Fin n) : ℕ := D / (q t).den * (q t).num.natAbs
  have hw (t) : (w t : ℚ) = D * q t := by
    obtain ⟨k, hk⟩ : (q t).den ∣ D := hD ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
    have h₁ : ((q t).num.natAbs : ℚ) = q t * (q t).den := by
      rw [Rat.mul_den_eq_num, ← Int.cast_natCast,
        Int.natAbs_of_nonneg (Rat.num_nonneg.2 (hq t))]
    simp only [w, hk, Nat.mul_div_cancel_left _ (q t).den_pos]
    push_cast
    rw [h₁]
    ring
  have hws (t) : (w t).size ≤ (2 * L + 1) * S :=
    hW (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)) (hqS t).1
  have hpt (j : Fin n) : point n (D, List.ofFn fun j => (w (.inl j), w (.inr j))) j =
      q (.inl j) - q (.inr j) := by
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    simp [point, intOf, hw, ← mul_sub, hD']
  rw [← hS]
  refine ⟨(D, List.ofFn fun j => (w (.inl j), w (.inr j))), hDpos, by simp, ?_, ?_, fun e he => ?_⟩
  · refine hW (k := 1) (by simp) (Nat.one_lt_two_pow ?_)
    rw [hS]
    positivity
  · intro p hp
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
    exact ⟨hws _, hws _⟩
  · have h := congrFun hAq ⟨e, List.mem_toFinset.2 he⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type] at h
    simp only [A, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpt]
    push_cast
    ring

/-! ### Completeness -/

/-- A pair of naturals with an encoding of at most `L` bits represents an integer of absolute value
at most `2 ^ L`. -/
private theorem abs_intOf_le {p : ZPair} {L : ℕ} (h : (bitEncode p).length ≤ L) :
    |intOf p| ≤ 2 ^ L := by
  have h₁ := (PolyRaw.length_encode_fst_le p).trans h
  have h₂ := (PolyRaw.length_encode_snd_le p).trans h
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le] at h₁ h₂
  have h₁' : (p.1 : ℤ) < 2 ^ L := by exact_mod_cast h₁
  have h₂' : (p.2 : ℤ) < 2 ^ L := by exact_mod_cast h₂
  rw [abs_le, intOf]
  omega

/-- A well-formed yes-instance whose encoding has `Y` bits has a certificate that passes the check
and whose encoding has at most `200 * (Y + 1) ^ 4` bits. -/
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MaximumSatisfyingLinearSubsystemFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ 200 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨L, hL⟩ : ∃ L, L = (bitEncode i).length := ⟨_, rfl⟩
  have hi : (bitEncode i.2.1).length ≤ L :=
    hL ▸ (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have he {e} (h : e ∈ i.2.1) : (bitEncode e).length ≤ L :=
    (PolyRaw.length_encode_mem_le h).trans hi
  have hrow {e : EqRow} (h : e ∈ i.2.1) : (bitEncode e.1).length ≤ L :=
    (PolyRaw.length_encode_fst_le e).trans (he h)
  have hn : i.1 ≤ L := by
    obtain ⟨e, h, -⟩ := List.countP_pos_iff.1 (hw.2.trans_le hx)
    exact hw.1 e h ▸ (PolyRaw.length_le_encode_list e.1).trans (hrow h)
  obtain ⟨c, hD, hy, hDs, hys, hc⟩ := exists_short_solution hn (i.2.1.filter fun e =>
      decide (∑ j : Fin i.1, (intOf (e.1.getD j (0, 0)) : ℚ) * x j = intOf e.2))
    ((List.length_filter_le _ _).trans ((PolyRaw.length_le_encode_list _).trans hi))
    (fun e h => abs_intOf_le
      ((PolyRaw.length_encode_snd_le e).trans (he (List.mem_filter.1 h).1)))
    (fun e h j => by
      have h := (List.mem_filter.1 h).1
      rw [List.getD_eq_getElem _ _ ((hw.1 e h).symm ▸ j.2)]
      exact abs_intOf_le ((PolyRaw.length_encode_mem_le (List.getElem_mem _)).trans (hrow h)))
    x (fun e h => by simpa using (List.mem_filter.1 h).2)
  refine ⟨c, check_iff.2 ⟨hw, hD, hy, hx.trans (List.countP_mono_left fun e h hs => ?_)⟩, ?_⟩
  · exact decide_eq_true (hc e (List.mem_filter.2 ⟨h, hs⟩))
  · rw [← hL]
    have h := PolyRaw.length_encode_list_le c.2 (3 * ((2 * L + 1) * (4 * L + 2) ^ 2) + 1)
      fun p hp => by
        have := hys p hp
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        omega
    have h' := h.trans (Nat.mul_le_mul_right _ (hy.trans_le hn))
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith

/-- **MAXIMUM SATISFYING LINEAR SUBSYSTEM belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumSatisfyingLinearSubsystem_mem_NP :
    maximumSatisfyingLinearSubsystemDec ∈ Cslib.Complexity.NP := by
  have cz := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dz := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i : Instance => WellFormed i ∧ MaximumSatisfyingLinearSubsystemFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod (polyCanonical_list cz) cz)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod (polyDecodable_list dz) dz)) polyDecodable_nat))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list cz))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list dz)) (fun x => ?_) polyRaw_check
    (fun i c h => ?_) (Polynomial.C 200 * (Polynomial.X + 1) ^ 4) fun i h => ?_
  · unfold maximumSatisfyingLinearSubsystemDec
    cases bitDecode (α := Instance) x <;> simp
  · obtain ⟨hw, -, -, hc⟩ := check_iff.1 h
    exact ⟨hw, _, hc⟩
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem
