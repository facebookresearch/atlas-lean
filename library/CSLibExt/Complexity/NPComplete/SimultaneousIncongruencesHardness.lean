/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimultaneousIncongruencesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to SIMULTANEOUS INCONGRUENCES

Compose the SAT-to-3-COLOR reduction and edge-list transducer from `GraphColoring.Hardness` with
a prime-modulus encoding of 3-coloring.

Given a loop-free graph on at most `m` vertices, set `B = 16 * (m + 2)^2`. By Chebyshev's lower
bound `Chebyshev.pi_ge_of_four_le`, there are at least `m` odd primes below `B`, listed in order
as `p₀, p₁, ...`. Assign the prime `pᵢ` to vertex `i`. For every odd prime `p < B` and every
`a` with `4 ≤ a ≤ p`, emit the incongruence `x ≢ a (mod p)`; this restricts the canonical
representative of `x` modulo `p` in `{1, ..., p}` to `{1, 2, 3}`, representing the three colors.
For every edge `(u, v)`, emit `(1, p_u * p_v)`, `(2, p_u * p_v)`, and `(3, p_u * p_v)`; since
`p_u` and `p_v` are distinct primes, these forbid `u` and `v` from sharing any color in
`{1, 2, 3}`. Conversely, the Chinese remainder theorem realizes any proper 3-coloring as an
integer avoiding all emitted incongruences.

The reduction and proof are derived here.

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [AN2] SIMULTANEOUS INCONGRUENCES
  (not read; unverified).
- L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time (preliminary
  report)", Proceedings of the 5th Annual ACM Symposium on Theory of Computing (STOC 1973),
  1-9, Theorem 6.1, doi:10.1145/800125.804029 (not read; unverified).
- E. Bach and J. Shallit, *Algorithmic Number Theory*, vol. 1, Theorem 5.5.7
  (not read; unverified).
- M. Défossez, C. Haase, A. Mansutti and G. A. Pérez, *Integer Programming with GCD Constraints*
  (2024), §1, after Theorem 1.1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability

/-! ### Odd primes below a quadratic bound -/

private def primeBound (m : ℕ) : ℕ := 16 * (m + 2) ^ 2

private def oddPrimes (B : ℕ) : List ℕ :=
  (List.range B).flatMap fun p => if 3 ≤ p ∧ p.Prime then [p] else []

private theorem mem_oddPrimes {B p : ℕ} :
    p ∈ oddPrimes B ↔ p < B ∧ 3 ≤ p ∧ p.Prime := by
  simp only [oddPrimes, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨q, hq, h⟩
    split at h
    · rename_i h'
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨hq, h'⟩
    · simp at h
  · rintro ⟨hp, h3, hpr⟩
    exact ⟨p, hp, by simp [h3, hpr]⟩

private theorem nodup_oddPrimes (B : ℕ) : (oddPrimes B).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => by split <;> simp, ?_⟩
  apply List.nodup_range.imp_of_mem
  intro p q _ _ hne a hp hq
  dsimp only at hp hq
  split at hp
  · split at hq
    · simp only [List.mem_singleton] at hp hq
      exact hne (hp.symm.trans hq)
    · simp at hq
  · simp at hp

private theorem length_oddPrimes_primeBound (m : ℕ) : m ≤ (oddPrimes (primeBound m)).length := by
  let N := primeBound m
  have hN4 : 4 ≤ N := by
    have : 4 ≤ (m + 2) ^ 2 := by rw [sq]; nlinarith
    dsimp only [N, primeBound]
    omega
  have hpi := Chebyshev.pi_ge_of_four_le hN4
  have hpos4 : (0 : ℝ) < 4 * ((m : ℝ) + 2) := by positivity
  have hlogN : Real.log (N : ℝ) < 8 * ((m : ℝ) + 2) := by
    have hsq : (N : ℝ) = (4 * ((m : ℝ) + 2)) ^ 2 := by
      dsimp only [N, primeBound]
      push_cast
      ring
    rw [hsq, Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos hpos4
    push_cast
    linarith
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul : ((m : ℝ) + 2) * Real.log (N : ℝ) < (N : ℝ) * Real.log 2 := by
    have hN_cast : (N : ℝ) = 16 * ((m : ℝ) + 2) ^ 2 := by
      dsimp only [N, primeBound]
      push_cast
      ring
    have h1 : ((m : ℝ) + 2) * Real.log (N : ℝ) < 8 * ((m : ℝ) + 2) ^ 2 := by
      nlinarith [show (0 : ℝ) < (m : ℝ) + 2 by positivity]
    have h2 : 8 * ((m : ℝ) + 2) ^ 2 < (N : ℝ) * Real.log 2 := by
      rw [hN_cast]
      nlinarith [show (0 : ℝ) < ((m : ℝ) + 2) ^ 2 by positivity]
    linarith
  have hdiv : ((m : ℝ) + 2) < (Nat.primeCounting N : ℝ) := by
    have hlt : ((m : ℝ) + 2) < (N : ℝ) * Real.log 2 / Real.log (N : ℝ) :=
      (lt_div_iff₀ hlog_pos).mpr hmul
    linarith
  have hpiN : m + 3 ≤ Nat.primeCounting N := by
    have : (m + 2 : ℕ) < Nat.primeCounting N := by exact_mod_cast hdiv
    omega
  have hpi' : m + 2 ≤ Nat.primeCounting' N := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ] at hpiN
    rw [Nat.primeCounting']
    split at hpiN <;> omega
  have hcard : ((Finset.range N).filter Nat.Prime).card = Nat.primeCounting' N := by
    rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range N).filter Nat.Prime ⊆
      insert 2 ((oddPrimes N).toFinset) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    by_cases h2 : p = 2
    · subst h2; exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rw [List.mem_toFinset, mem_oddPrimes]
      have hge2 := hp.2.two_le
      exact ⟨hp.1, by omega, hp.2⟩
  have hle := Finset.card_le_card hsub
  have hins := Finset.card_insert_le 2 (oddPrimes N).toFinset
  have hlen : (oddPrimes N).toFinset.card = (oddPrimes N).length :=
    List.toFinset_card_of_nodup (nodup_oddPrimes N)
  change m ≤ (oddPrimes N).length
  omega

/-! ### Prime-modulus reduction from 3-coloring -/

private def vertexRow (p : ℕ) : List (ℕ × ℕ) :=
  if 3 ≤ p ∧ p.Prime then
    (List.range (p + 1)).flatMap fun a => if 4 ≤ a then [(a, p)] else []
  else []

private def vertexPairs (B : ℕ) : List (ℕ × ℕ) :=
  (List.range B).flatMap vertexRow

private def edgeTriples (P : List ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  let prod := P.getD e.1 0 * P.getD e.2 0
  [(1, prod), (2, prod), (3, prod)]

private def edgePairs (P : List ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.flatMap (edgeTriples P)

private def target (B : ℕ) (es : List (ℕ × ℕ)) : SimultaneousIncongruencesInstance :=
  vertexPairs B ++ edgePairs (oddPrimes B) es

private theorem mem_vertexPairs {B a b : ℕ} :
    (a, b) ∈ vertexPairs B ↔ b < B ∧ 3 ≤ b ∧ b.Prime ∧ 4 ≤ a ∧ a ≤ b := by
  simp only [vertexPairs, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, h⟩
    unfold vertexRow at h
    split at h
    · rename_i h3
      simp only [List.mem_flatMap, List.mem_range] at h
      rcases h with ⟨k, hk, hmem⟩
      split at hmem
      · rename_i h4
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨hp, h3.1, h3.2, h4, by omega⟩
      · simp at hmem
    · simp at h
  · rintro ⟨hb, h3, hpr, h4, hab⟩
    refine ⟨b, hb, ?_⟩
    simp only [vertexRow, h3, hpr, and_self, ↓reduceIte, List.mem_flatMap, List.mem_range]
    exact ⟨a, by omega, by simp [h4]⟩

private theorem wellFormed_target {B : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < (oddPrimes B).length ∧ e.2 < (oddPrimes B).length) :
    WellFormed (target B es) := by
  rintro ⟨a, b⟩ h
  rcases List.mem_append.mp h with hv | he
  · obtain ⟨-, -, -, h4, hab⟩ := mem_vertexPairs.mp hv
    exact ⟨by omega, hab⟩
  · simp only [edgePairs, edgeTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at he
    rcases he with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    · obtain ⟨hu, hv⟩ := hb e he
      have hpu : 3 ≤ (oddPrimes B).getD e.1 0 := by
        rw [List.getD_eq_getElem _ _ hu]
        exact (mem_oddPrimes.mp (List.getElem_mem hu)).2.1
      have hpv : 3 ≤ (oddPrimes B).getD e.2 0 := by
        rw [List.getD_eq_getElem _ _ hv]
        exact (mem_oddPrimes.mp (List.getElem_mem hv)).2.1
      exact ⟨by omega, by nlinarith⟩

private theorem eq_of_modEq_colors {a b p : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) (hp : 3 ≤ p) (h : a ≡ b [MOD p]) : a = b := by
  unfold Nat.ModEq at h
  by_cases hp3 : p = 3
  · subst hp3; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h

private theorem feasible_of_coloring {B : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < (oddPrimes B).length ∧ e.2 < (oddPrimes B).length ∧ e.1 ≠ e.2)
    (c : ℕ → Fin 3) (hc : ColProper c es) :
    SimultaneousIncongruencesFeasible (target B es) := by
  let P := oddPrimes B
  have hcop :
      (List.range P.length).Pairwise (Function.onFun Nat.Coprime (fun i => P.getD i 0)) := by
    apply List.nodup_range.imp_of_mem
    intro i j hi hj hne
    rw [List.mem_range] at hi hj
    change Nat.Coprime (P.getD i 0) (P.getD j 0)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact (Nat.coprime_primes (mem_oddPrimes.mp (List.getElem_mem hi)).2.2
      (mem_oddPrimes.mp (List.getElem_mem hj)).2.2).mpr
      (fun h => hne (((nodup_oddPrimes B).getElem_inj_iff).mp h))
  let crt := Nat.chineseRemainderOfList (fun i => (c i).val + 1) (fun i => P.getD i 0)
    (List.range P.length) hcop
  refine ⟨(crt.val : ℤ), fun pair hpair => ?_⟩
  rcases pair with ⟨a, b⟩
  rcases List.mem_append.mp hpair with hv | he
  · obtain ⟨hbB, h3, hpr, h4, hab⟩ := mem_vertexPairs.mp hv
    have hmem : b ∈ P := mem_oddPrimes.mpr ⟨hbB, h3, hpr⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    intro hmod
    have hnat : crt.val ≡ a [MOD P[i]] := Int.natCast_modEq_iff.mp hmod
    have hci : crt.val ≡ (c i).val + 1 [MOD P[i]] := by
      have h := crt.prop i (List.mem_range.mpr hi)
      rwa [List.getD_eq_getElem _ _ hi] at h
    have hEq : (c i).val + 1 ≡ a [MOD P[i]] := hci.symm.trans hnat
    unfold Nat.ModEq at hEq
    have hlt1 : (c i).val + 1 < P[i] := by omega
    rw [Nat.mod_eq_of_lt hlt1] at hEq
    by_cases hap : a < P[i]
    · rw [Nat.mod_eq_of_lt hap] at hEq; omega
    · have : a = P[i] := by omega
      subst this
      rw [Nat.mod_self] at hEq; omega
  · simp only [edgePairs, edgeTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at he
    obtain ⟨e, he, hcases⟩ := he
    have ⟨ha1, ha3, hbEq⟩ : 1 ≤ a ∧ a ≤ 3 ∧ b = P.getD e.1 0 * P.getD e.2 0 := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by omega, by omega, rfl⟩
    subst hbEq
    intro hmod
    obtain ⟨hu, hv, -⟩ := hb e he
    have hnat : crt.val ≡ a [MOD P.getD e.1 0 * P.getD e.2 0] := Int.natCast_modEq_iff.mp hmod
    have hpu : 3 ≤ P.getD e.1 0 := by
      rw [List.getD_eq_getElem _ _ hu]
      exact (mem_oddPrimes.mp (List.getElem_mem hu)).2.1
    have hpv : 3 ≤ P.getD e.2 0 := by
      rw [List.getD_eq_getElem _ _ hv]
      exact (mem_oddPrimes.mp (List.getElem_mem hv)).2.1
    have hcu : (c e.1).val + 1 ≡ a [MOD P.getD e.1 0] :=
      (crt.prop e.1 (List.mem_range.mpr hu)).symm.trans (hnat.of_mul_right _)
    have hcv : (c e.2).val + 1 ≡ a [MOD P.getD e.2 0] :=
      (crt.prop e.2 (List.mem_range.mpr hv)).symm.trans (hnat.of_mul_left _)
    have hau := eq_of_modEq_colors (by omega) (by omega) ha1 ha3 hpu hcu
    have hav := eq_of_modEq_colors (by omega) (by omega) ha1 ha3 hpv hcv
    exact hc e he (Fin.ext (by omega))

private def canonRep (x : ℤ) (p : ℕ) : ℕ :=
  if x % (p : ℤ) = 0 then p else (x % (p : ℤ)).toNat

private theorem canonRep_bounds {x : ℤ} {p : ℕ} (hp : 0 < p) :
    1 ≤ canonRep x p ∧ canonRep x p ≤ p := by
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hnn : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (ne_of_gt hpz)
  have hlt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x hpz
  unfold canonRep
  split
  · omega
  · next hne => omega

private theorem canonRep_modEq {x : ℤ} {p : ℕ} (hp : 0 < p) :
    x ≡ (canonRep x p : ℤ) [ZMOD (p : ℤ)] := by
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hnn : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (ne_of_gt hpz)
  unfold Int.ModEq canonRep
  split
  · next hz => simp [hz]
  · rw [Int.toNat_of_nonneg hnn, Int.emod_emod]

private theorem coloring_of_feasible {B : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < (oddPrimes B).length ∧ e.2 < (oddPrimes B).length ∧ e.1 ≠ e.2)
    (h : SimultaneousIncongruencesFeasible (target B es)) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  obtain ⟨x, hx⟩ := h
  let P := oddPrimes B
  have hrep : ∀ i (hi : i < P.length),
      1 ≤ canonRep x (P.getD i 0) ∧ canonRep x (P.getD i 0) ≤ 3 := by
    intro i hi
    have hmem : P.getD i 0 ∈ oddPrimes B := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    obtain ⟨hpB, h3, hpr⟩ := mem_oddPrimes.mp hmem
    obtain ⟨h1, hle⟩ := canonRep_bounds (x := x) (show 0 < P.getD i 0 by omega)
    refine ⟨h1, ?_⟩
    by_contra hgt
    have h4 : 4 ≤ canonRep x (P.getD i 0) := by omega
    have hv : (canonRep x (P.getD i 0), P.getD i 0) ∈ target B es :=
      List.mem_append_left _ (mem_vertexPairs.mpr ⟨hpB, h3, hpr, h4, hle⟩)
    exact hx _ hv (canonRep_modEq (show 0 < P.getD i 0 by omega))
  refine ⟨fun i => if hi : i < P.length then ⟨canonRep x (P.getD i 0) - 1, by
    have := (hrep i hi).2; omega⟩ else 0, ?_⟩
  intro e he hcol
  obtain ⟨hu, hv, hne⟩ := hb e he
  dsimp only at hcol
  rw [dite_eq_left hu, dite_eq_left hv, Fin.mk.injEq] at hcol
  obtain ⟨hu1, hu3⟩ := hrep e.1 hu
  obtain ⟨hv1, hv3⟩ := hrep e.2 hv
  have heq : canonRep x (P.getD e.1 0) = canonRep x (P.getD e.2 0) := by omega
  let t := canonRep x (P.getD e.1 0)
  have hpu_mem : P.getD e.1 0 ∈ oddPrimes B := by
    rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
  have hpv_mem : P.getD e.2 0 ∈ oddPrimes B := by
    rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv
  have hpu_pr := (mem_oddPrimes.mp hpu_mem).2.2
  have hpv_pr := (mem_oddPrimes.mp hpv_mem).2.2
  have hpu_pos : 0 < P.getD e.1 0 := hpu_pr.pos
  have hpv_pos : 0 < P.getD e.2 0 := hpv_pr.pos
  have hmu : x ≡ (t : ℤ) [ZMOD (P.getD e.1 0 : ℤ)] := canonRep_modEq hpu_pos
  have hmv : x ≡ (t : ℤ) [ZMOD (P.getD e.2 0 : ℤ)] := by
    change x ≡ (canonRep x (P.getD e.1 0) : ℤ) [ZMOD _]
    rw [heq]
    exact canonRep_modEq hpv_pos
  have hcop : Nat.Coprime (P.getD e.1 0) (P.getD e.2 0) := by
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
    exact (Nat.coprime_primes (mem_oddPrimes.mp (List.getElem_mem hu)).2.2
      (mem_oddPrimes.mp (List.getElem_mem hv)).2.2).mpr
      (fun h => hne (((nodup_oddPrimes B).getElem_inj_iff).mp h))
  have hmul : x ≡ (t : ℤ) [ZMOD ((P.getD e.1 0 * P.getD e.2 0 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hmu hmv ⊢
    rw [Nat.cast_mul]
    exact hcop.isCoprime.mul_dvd hmu hmv
  have hmem_e : (t, P.getD e.1 0 * P.getD e.2 0) ∈ target B es := by
    apply List.mem_append_right
    simp only [edgePairs, edgeTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    refine ⟨e, he, ?_⟩
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with ht | ht | ht
    · exact Or.inl ⟨ht, rfl⟩
    · exact Or.inr (Or.inl ⟨ht, rfl⟩)
    · exact Or.inr (Or.inr ⟨ht, rfl⟩)
  exact hx _ hmem_e hmul

/-! ### Polynomial-time primality test and target emission -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private def hasFactor (allNums p d : Bits) : Bool :=
  decide (1 < decodeNat d) && decide (decodeNat d < decodeNat p) &&
    anyF (fun dp q => decide (decodeNat (firstFrame dp) * decodeNat q = decodeNat (afterFrame dp)))
      (delimit d ++ p) allNums

private def isOddPrimeRaw (allNums p : Bits) : Bool :=
  decide (2 < decodeNat p) &&
    !(anyF (fun c d => hasFactor (firstFrame c) (afterFrame c) d)
      (delimit allNums ++ p) allNums)

private theorem polyHasFactor :
    IsPolyTime fun s => hasFactor (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s) := by
  have hmul : IsPolyTime fun t =>
      decide (decodeNat (firstFrame (firstFrame t)) * decodeNat (afterFrame t) =
        decodeNat (afterFrame (firstFrame t))) := by
    simpa only [Function.comp_def, decode_encodeNat] using
      polyNatEq (polyEncodeMul (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
        (polyFirstFrame.comp polyAfterFrame)
  have hdp := polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame)
  exact combine Bool.and
    (combine Bool.and (polyNatLt (polyConst (encodeNat 1)) polyAfterFrame)
      (polyNatLt polyAfterFrame (polyFirstFrame.comp polyAfterFrame)))
    (polyAnyF hmul hdp (polyFirstFrame.comp polyFirstFrame))

private theorem polyIsOddPrimeRaw {allNums p : Bits → Bits} (ha : IsPolyTime allNums)
    (hp : IsPolyTime p) : IsPolyTime fun s => isOddPrimeRaw (allNums s) (p s) :=
  combine Bool.and (polyNatLt (polyConst (encodeNat 2)) hp)
    (polyNotB (polyAnyF polyHasFactor (polyPack ha hp) ha))

private theorem isOddPrimeRaw_range {B p : ℕ} (hp : p < B) :
    isOddPrimeRaw (bitEncode (List.range B)) (encodeNat p) = decide (3 ≤ p ∧ p.Prime) := by
  have hdec : bitDecode (α := List ℕ) (bitEncode (List.range B)) = some (List.range B) :=
    bitDecode_bitEncode _
  have houter :
      anyF (fun c d => hasFactor (firstFrame c) (afterFrame c) d)
        (delimit (bitEncode (List.range B)) ++ encodeNat p) (bitEncode (List.range B)) =
      (List.range B).any fun d =>
        decide (1 < d) && decide (d < p) && (List.range B).any fun q => decide (d * q = p) := by
    apply anyF_decode hdec
    intro b d hd
    have hdb : decodeNat b = d := Option.some.inj hd
    simp only [hasFactor, firstFrame_delimit, afterFrame_delimit, hdb, decode_encodeNat]
    congr 1
    apply anyF_decode hdec
    intro b' q hq
    have hqb : decodeNat b' = q := Option.some.inj hq
    simp [hdb, hqb, decode_encodeNat]
  simp only [isOddPrimeRaw, decode_encodeNat, houter]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨h2, hno⟩
    refine ⟨by omega, ?_⟩
    by_contra hnp
    obtain ⟨d, hd, h2d, hdp⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    obtain ⟨q, rfl⟩ := hd
    have hqlt : q < B := by nlinarith
    exact hno d (by omega) ⟨by omega, hdp⟩ q hqlt rfl
  · rintro ⟨h3, hpr⟩
    refine ⟨by omega, fun d _ ⟨h1d, hdp⟩ q _ hmul => ?_⟩
    rcases hpr.eq_one_or_self_of_dvd d ⟨q, hmul.symm⟩ with rfl | rfl <;> omega

private def allNumsBits (u : Bits) : Bits :=
  (List.range u.length).flatMap fun d => delimit (encodeNat d)

private theorem allNumsBits_eq (u : Bits) : allNumsBits u = bitEncode (List.range u.length) := by
  simpa [allNumsBits] using (Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap
    (List.range u.length)).symm

private theorem polyAllNumsBits {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => allNumsBits (u s) :=
  polyRange (f := fun _ d => delimit (encodeNat d))
    (polyAfterFrame.comp (polyLength.comp polyDelimit)) (polyConst []) hu

private def oddPrimesBits (u : Bits) : Bits :=
  let all := allNumsBits u
  (List.range u.length).flatMap fun p =>
    if isOddPrimeRaw all (encodeNat p) then delimit (encodeNat p) else []

private theorem oddPrimesBits_eq (u : Bits) :
    oddPrimesBits u = bitEncode (oddPrimes u.length) := by
  rw [oddPrimesBits, allNumsBits_eq, oddPrimes]
  conv_rhs => rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro p hp
  rw [List.mem_range] at hp
  rw [isOddPrimeRaw_range hp]
  by_cases h : 3 ≤ p ∧ p.Prime <;> simp [h]

private theorem polyOddPrimesBits {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => oddPrimesBits (u s) :=
  polyRange (f := fun all p =>
      if isOddPrimeRaw all (encodeNat p) then delimit (encodeNat p) else [])
    (polyIte (polyIsOddPrimeRaw polyFirstFrame (polyAfterFrame.comp polyLength))
      ((polyAfterFrame.comp polyLength).comp polyDelimit) (polyConst []))
    (polyAllNumsBits hu) hu

private def vertexRowBits (p : ℕ) : Bits :=
  (List.range (p + 1)).flatMap fun a =>
    if decide (3 < a) then delimit (delimit (encodeNat a) ++ encodeNat p) else []

private def vertexPairsBits (u : Bits) : Bits :=
  let all := allNumsBits u
  (List.range u.length).flatMap fun p =>
    if isOddPrimeRaw all (encodeNat p) then vertexRowBits p else []

private theorem vertexPairsBits_eq (u : Bits) :
    vertexPairsBits u = bitEncode (vertexPairs u.length) := by
  rw [vertexPairsBits, allNumsBits_eq, vertexPairs]
  conv_rhs => rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro p hp
  rw [List.mem_range] at hp
  rw [isOddPrimeRaw_range hp]
  by_cases h : 3 ≤ p ∧ p.Prime
  · simp only [h, and_self, decide_true, ↓reduceIte, vertexRowBits, vertexRow, List.flatMap_assoc]
    apply List.flatMap_congr
    intro a _
    by_cases h4 : 4 ≤ a
    · have h3 : 3 < a := by omega
      simp only [h3, decide_true, h4, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rfl
    · have h3 : ¬ 3 < a := by omega
      simp [h3, h4]
  · simp [h, vertexRow]

private theorem polyVertexPairsBits {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => vertexPairsBits (u s) := by
  have hrow : IsPolyTime fun s => vertexRowBits (afterFrame s).length := by
    have hinner : IsPolyTime fun t =>
        if decide (3 < decodeNat (encodeNat (afterFrame t).length)) then
          delimit (delimit (encodeNat (afterFrame t).length) ++ firstFrame t)
        else [] :=
      polyIte (polyNatLt (polyConst (encodeNat 3)) (polyAfterFrame.comp polyLength))
        ((polyPack (polyAfterFrame.comp polyLength) polyFirstFrame).comp polyDelimit)
        (polyConst [])
    have hr := polyRange (f := fun pBits a =>
        if decide (3 < a) then delimit (delimit (encodeNat a) ++ pBits) else [])
      (by simpa only [decode_encodeNat] using hinner)
      (polyAfterFrame.comp polyLength)
      (polyAppend (polyConst [false]) polyAfterFrame)
    convert hr using 2 with s
    simp [vertexRowBits]
  exact polyRange (f := fun all p =>
      if isOddPrimeRaw all (encodeNat p) then vertexRowBits p else [])
    (polyIte (polyIsOddPrimeRaw polyFirstFrame (polyAfterFrame.comp polyLength))
      hrow (polyConst []))
    (polyAllNumsBits hu) hu

private def edgeTripleBits (prod : Bits) : Bits :=
  delimit (delimit (encodeNat 1) ++ prod) ++
    (delimit (delimit (encodeNat 2) ++ prod) ++ delimit (delimit (encodeNat 3) ++ prod))

private def edgeStepBits (c : Bits) (i : ℕ) : Bits :=
  let P := firstFrame c
  let E := afterFrame c
  let idx := encodeNat i
  if frameLt idx E then
    let e := frameAt idx E
    let pu := frameAt (firstFrame e) P
    let pv := frameAt (afterFrame e) P
    edgeTripleBits (encodeNat (decodeNat pu * decodeNat pv))
  else []

private def edgePairsBits (P E : Bits) : Bits :=
  (List.range E.length).flatMap (edgeStepBits (delimit P ++ E))

private theorem polyEdgePairsBits {P E : Bits → Bits} (hP : IsPolyTime P) (hE : IsPolyTime E) :
    IsPolyTime fun s => edgePairsBits (P s) (E s) := by
  have hPi := polyFirstFrame.comp polyFirstFrame
  have hEi := polyFirstFrame.comp polyAfterFrame
  have hIdx := polyAfterFrame.comp polyLength
  have he := polyFrameAt hIdx hEi
  have hpu := polyFrameAt (he.comp polyFirstFrame) hPi
  have hpv := polyFrameAt (he.comp polyAfterFrame) hPi
  have hprod := polyEncodeMul hpu hpv
  have htri : IsPolyTime fun s =>
      let e := frameAt (encodeNat (afterFrame s).length) (afterFrame (firstFrame s))
      let P := firstFrame (firstFrame s)
      edgeTripleBits (encodeNat (decodeNat (frameAt (firstFrame e) P) *
        decodeNat (frameAt (afterFrame e) P))) :=
    polyAppend ((polyPack (polyConst (encodeNat 1)) hprod).comp polyDelimit)
      (polyAppend ((polyPack (polyConst (encodeNat 2)) hprod).comp polyDelimit)
        ((polyPack (polyConst (encodeNat 3)) hprod).comp polyDelimit))
  exact polyRange (f := edgeStepBits) (polyIte (polyFrameLt hIdx hEi) htri (polyConst []))
    (polyPack hP hE) hE

private theorem edgePairsBits_eq {P : List ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < P.length ∧ e.2 < P.length) :
    edgePairsBits (bitEncode P) (bitEncode es) = bitEncode (edgePairs P es) := by
  have hdecE : bitDecode (α := List (ℕ × ℕ)) (bitEncode es) = some es := bitDecode_bitEncode _
  have hdecP : bitDecode (α := List ℕ) (bitEncode P) = some P := bitDecode_bitEncode _
  have hlen : es.length ≤ (bitEncode es).length := decoded_list_length_le hdecE
  have hsplit : List.range (bitEncode es).length =
      List.range es.length ++
        (List.range ((bitEncode es).length - es.length)).map (es.length + ·) := by
    have h := List.range_add (n := es.length) (m := (bitEncode es).length - es.length)
    rwa [Nat.add_sub_of_le hlen] at h
  rw [edgePairsBits, hsplit, List.flatMap_append]
  have htail : ((List.range ((bitEncode es).length - es.length)).map (es.length + ·)).flatMap
      (edgeStepBits (delimit (bitEncode P) ++ bitEncode es)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    rcases hi with ⟨j, -, rfl⟩
    simp only [edgeStepBits, afterFrame_delimit, frameLt_decode hdecE, decode_encodeNat,
      show ¬ (es.length + j < es.length) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [htail, List.append_nil]
  conv_rhs => rw [edgePairs, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_assoc]
  have hrange : (List.finRange es.length).map Fin.val = List.range es.length :=
    List.ext_getElem (by simp) (by simp)
  have hfin : (List.range es.length).flatMap
      (edgeStepBits (delimit (bitEncode P) ++ bitEncode es)) =
      (List.finRange es.length).flatMap fun j =>
        edgeStepBits (delimit (bitEncode P) ++ bitEncode es) j.val := by
    rw [← hrange, List.flatMap_map]
  have hes : es = (List.finRange es.length).map fun j => es[j.val] :=
    List.ext_getElem (by simp) (by simp)
  rw [hfin]
  conv_rhs => rw [hes, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have hj : j.val < es.length := j.isLt
  have hlt : frameLt (encodeNat j.val) (bitEncode es) = true := by
    rw [frameLt_decode hdecE, decode_encodeNat, decide_eq_true hj]
  have heDec := frameAt_decode hdecE (j := encodeNat j.val) (by simp [hj])
  simp only [decode_encodeNat] at heDec
  obtain ⟨huDec, hvDec⟩ := decode_pair_fields heDec
  have huEq : decodeNat (firstFrame (frameAt (encodeNat j.val) (bitEncode es))) = es[j.val].1 :=
    Option.some.inj huDec
  have hvEq : decodeNat (afterFrame (frameAt (encodeNat j.val) (bitEncode es))) = es[j.val].2 :=
    Option.some.inj hvDec
  obtain ⟨huB, hvB⟩ := hb es[j.val] (List.getElem_mem hj)
  have hpuDec := frameAt_decode hdecP
    (j := firstFrame (frameAt (encodeNat j.val) (bitEncode es))) (by simpa [huEq] using huB)
  have hpvDec := frameAt_decode hdecP
    (j := afterFrame (frameAt (encodeNat j.val) (bitEncode es))) (by simpa [hvEq] using hvB)
  have hpuEq : decodeNat (frameAt (firstFrame (frameAt (encodeNat j.val) (bitEncode es)))
      (bitEncode P)) = P.getD es[j.val].1 0 := by
    rw [List.getD_eq_getElem _ _ huB]
    simpa [huEq] using Option.some.inj hpuDec
  have hpvEq : decodeNat (frameAt (afterFrame (frameAt (encodeNat j.val) (bitEncode es)))
      (bitEncode P)) = P.getD es[j.val].2 0 := by
    rw [List.getD_eq_getElem _ _ hvB]
    simpa [hvEq] using Option.some.inj hpvDec
  simp only [edgeStepBits, firstFrame_delimit, afterFrame_delimit, hlt, ↓reduceIte, hpuEq, hpvEq,
    edgeTripleBits, edgeTriples, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hpair (k m : ℕ) : bitEncode (k, m) = delimit (encodeNat k) ++ encodeNat m := rfl
  simp only [hpair]

/-! ### Assembling the reduction from SAT -/

private noncomputable def boundPoly : Polynomial ℕ :=
  Polynomial.C 64 * (Polynomial.X + Polynomial.C 1) ^ 2

private theorem boundPoly_eval (x : Bits) :
    boundPoly.eval x.length = primeBound (x ++ x).length := by
  simp only [boundPoly, primeBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, List.length_append]
  ring

private def reduce (x : Bits) : Bits :=
  let u := List.replicate (primeBound (x ++ x).length) false
  let E := firstFrame (afterFrame (GraphColoring.Transducer.convF x))
  vertexPairsBits u ++ edgePairsBits (oddPrimesBits u) E

private theorem polyReduce : IsPolyTime reduce := by
  have hu : IsPolyTime fun x : Bits => List.replicate (primeBound (x ++ x).length) false := by
    simpa only [boundPoly_eval] using polySize boundPoly
  have hE : IsPolyTime fun x : Bits =>
      firstFrame (afterFrame (GraphColoring.Transducer.convF x)) :=
    (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  exact polyAppend (polyVertexPairsBits hu) (polyEdgePairsBits (polyOddPrimesBits hu) hE)

private theorem reduce_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = simultaneousIncongruencesDec (reduce (encodeE n es)) := by
  let x := encodeE n es
  let m := (x ++ x).length
  let B := primeBound m
  let gs := GraphColoring.Hardness.gad n es
  have hsize : n + 3 * es.length ≤ m := by
    have he : 2 * es.length ≤ (edgeBits es).length := by
      clear hb
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    simp only [m, x, List.length_append, encodeE_eq, List.length_replicate, List.length_cons]
    omega
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (GraphColoring.Hardness.gad_good n es n le_rfl hr).2
  have hgs : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨-, hu, hv, hne, -⟩ := hg e he
    exact ⟨hu, hv, hne⟩
  have hPm : m ≤ (oddPrimes B).length := length_oddPrimes_primeBound m
  have hgsP : ∀ e ∈ gs, e.1 < (oddPrimes B).length ∧ e.2 < (oddPrimes B).length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hgs e he).1.trans_le (hsize.trans hPm),
      (hgs e he).2.1.trans_le (hsize.trans hPm), (hgs e he).2.2⟩
  have hE : firstFrame (afterFrame (GraphColoring.Transducer.convF x)) = bitEncode gs := by
    rw [GraphColoring.Hardness.convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode gs) ++ bitEncode (3 : ℕ)))) = _
    simp
  have hred : reduce x = bitEncode (target B gs) := by
    have huLen : (List.replicate B false).length = B := List.length_replicate
    dsimp only [reduce]
    rw [hE, vertexPairsBits_eq, oddPrimesBits_eq, huLen,
      edgePairsBits_eq (fun e he => ⟨(hgsP e he).1, (hgsP e he).2.1⟩), target]
    change bitEncode (vertexPairs B) ++ bitEncode (edgePairs (oddPrimes B) gs) = _
    simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb, hred]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hgs]
  have hwf : WellFormed (target B gs) :=
    wellFormed_target (fun e he => ⟨(hgsP e he).1, (hgsP e he).2.1⟩)
  simp only [simultaneousIncongruencesDec, bitDecode_bitEncode, decide_eq_true_eq, hwf, true_and]
  exact ⟨fun ⟨c, hc⟩ => feasible_of_coloring hgsP c hc, coloring_of_feasible hgsP⟩

/-- **SAT reduces to SIMULTANEOUS INCONGRUENCES.** The reduction is polynomial-time and preserves
the decision on every bit string.

Underlying noncongruence hardness: Bach and Shallit, *Algorithmic Number Theory*, vol. 1, Theorem
5.5.7, as stated in Défossez, Haase, Mansutti and Pérez, *Integer Programming with GCD Constraints*
(2024), §1, after Theorem 1.1; compare the residue construction in the proof of Stockmeyer and Meyer
(1973), Theorem 6.1. -/
public theorem satDec_polyManyOneRed_simultaneousIncongruences :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simultaneousIncongruencesDec := by
  refine ⟨reduce ∘ reduceCol, isPolyTime_reduceCol.comp polyReduce, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact reduce_correct hb

end MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences
