/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP

A certificate for an instance `(d, P, m, D)` with `n` jobs is a triple `(ord, s, μ)` of lists: an
order of the jobs, their start times and their machines. The test `check` asks that `ord` is a
permutation of `0, …, n - 1`; that every pair `(a, b)` of `P` names two different jobs, `a` before
`b` in `ord`; and that `s` and `μ` have `n` entries and form a feasible schedule: every job runs on
a machine below `m` and finishes by `D`, `a` finishes by the start of `b` for every `(a, b)` in `P`,
and any two jobs on the same machine run one after the other.

* `check_iff`: what `check` accepts, as a proposition.
* `complete`: a well-formed feasible instance whose canonical encoding has length `L` has an
  accepted certificate of encoded length at most `5 L (2 L + 1) + 2`.
* `precedenceMultiprocessorScheduling_mem_NP`: PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING
  belongs to NP, by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The test of an instance `z.1 = (d, P, m, D)` against a certificate `z.2 = (ord, s, μ)`: the
order `ord` and the pairs of `P`, then the start times `s` and the machines `μ`. -/
private def check
    (z : PrecedenceMultiprocessorSchedulingInstance × List ℕ × List ℕ × List ℕ) : Bool :=
  let n := z.1.1.length
  let d := fun j => z.1.1.getD j 0
  let s := fun j => z.2.2.1.getD j 0
  let μ := fun j => z.2.2.2.getD j 0
  decide (z.2.1.dedup = z.2.1) && decide (z.2.1.length = n) &&
    (z.2.1.all fun a => decide (a < n)) &&
    (z.1.2.1.all fun p => decide (p.1 < n) && decide (p.2 < n) && !decide (p.1 = p.2) &&
      decide (z.2.1.idxOf p.1 < z.2.1.idxOf p.2)) &&
    decide (z.2.2.1.length = n) && decide (z.2.2.2.length = n) &&
    ((List.range n).all fun j => decide (μ j < z.1.2.2.1)) &&
    ((List.range n).all fun j => decide (s j + d j ≤ z.1.2.2.2)) &&
    (z.1.2.1.all fun p => decide (s p.1 + d p.1 ≤ s p.2)) &&
    (List.range n).all fun a => (List.range n).all fun b =>
      !decide (a < b) || (!decide (μ a = μ b) ||
        (decide (s a + d a ≤ s b) || decide (s b + d b ≤ s a)))

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  dsimp only
  fun_prop

/-- The test accepts `(ord, s, μ)` exactly when `ord` is a permutation of the jobs that lists the
first job of every pair before its second, every pair names two different jobs, and `s` and `μ`,
with one entry per job, are the start times and the machines of a feasible schedule. -/
private theorem check_iff {i : PrecedenceMultiprocessorSchedulingInstance} {ord s μ : List ℕ} :
    check (i, ord, s, μ) = true ↔ ord.Perm (List.range i.1.length) ∧
      (∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length ∧ p.1 ≠ p.2 ∧
        ord.idxOf p.1 < ord.idxOf p.2) ∧
      s.length = i.1.length ∧ μ.length = i.1.length ∧
      (∀ j < i.1.length, μ.getD j 0 < i.2.2.1) ∧
      (∀ j < i.1.length, s.getD j 0 + i.1.getD j 0 ≤ i.2.2.2) ∧
      (∀ p ∈ i.2.1, s.getD p.1 0 + i.1.getD p.1 0 ≤ s.getD p.2 0) ∧
      ∀ a < i.1.length, ∀ b < i.1.length, a < b → μ.getD a 0 = μ.getD b 0 →
        s.getD a 0 + i.1.getD a 0 ≤ s.getD b 0 ∨ s.getD b 0 + i.1.getD b 0 ≤ s.getD a 0 := by
  have hperm : ord.Perm (List.range i.1.length) ↔
      ord.Nodup ∧ ord.length = i.1.length ∧ ∀ a ∈ ord, a < i.1.length := by
    refine ⟨fun h => ⟨h.nodup_iff.mpr List.nodup_range, by simpa using h.length_eq,
      fun a ha => List.mem_range.mp (h.subset ha)⟩, fun ⟨h, hl, hlt⟩ => ?_⟩
    exact (h.subperm fun a ha => List.mem_range.mpr (hlt a ha)).perm_of_length_le (by simp [hl])
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, hperm,
    or_iff_not_imp_left (a := ¬_), not_not, and_assoc, ne_eq]

/-- A well-formed feasible instance `i` has an accepted certificate of encoded length at most
`5 L (2 L + 1) + 2`, where `L` is the length of the canonical encoding of `i`. -/
private theorem complete {i : PrecedenceMultiprocessorSchedulingInstance} (hw : WellFormed i)
    (hf : PrecedenceMultiprocessorSchedulingFeasible i) : ∃ c, check (i, c) = true ∧
      (bitEncode c).length ≤
        5 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 2 := by
  obtain ⟨s, hs, μ, hμ, hm, hD, h⟩ := hf
  obtain ⟨ord, hord, hP⟩ : ∃ ord : List ℕ, ord.Perm (List.range i.1.length) ∧
      ∀ p ∈ i.2.1, ord.idxOf p.1 < ord.idxOf p.2 := by
    cases hP : i.2.1 with
    | nil => exact ⟨_, .refl _, by simp⟩
    | cons p P => simpa only [hP] using (hw p (by simp [hP])).2.2.2
  refine ⟨(ord, s, μ), check_iff.mpr ⟨hord, fun p hp =>
    ⟨(hw p hp).1, (hw p hp).2.1, (hw p hp).2.2.1, hP p hp⟩, hs, hμ, hm, hD, h⟩, ?_⟩
  have hn := PolyRaw.length_le_encode_list i.1
  have h₁ := PolyRaw.length_encode_prod i
  have h₂ := PolyRaw.length_encode_prod i.2
  have h₃ := PolyRaw.length_encode_prod i.2.2
  -- A list of `n` numbers, each at most `n`, `m` or `D`.
  have bound {l : List ℕ} (hl : l.length = i.1.length)
      (hb : ∀ x ∈ l, x ≤ i.1.length ∨ x ≤ i.2.2.1 ∨ x ≤ i.2.2.2) : (bitEncode l).length ≤
        (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
    refine (PolyRaw.length_encode_list_le l _ fun x hx => ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    rcases hb x hx with hx | hx | hx
    · rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (show x ≤ _ by omega)
    · exact (PolyRaw.length_encode_nat_mono hx).trans (by omega)
    · exact (PolyRaw.length_encode_nat_mono hx).trans (by omega)
  have b₁ := bound (by simpa using hord.length_eq) fun x hx =>
    .inl (List.mem_range.mp (hord.subset hx)).le
  have b₂ := bound hs fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := hD j (hs ▸ hj)
    rw [List.getD_eq_getElem _ _ hj] at this
    omega
  have b₃ := bound hμ fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := hm j (hμ ▸ hj)
    rw [List.getD_eq_getElem _ _ hj] at this
    omega
  simp only [PolyRaw.length_encode_prod (ord, s, μ), PolyRaw.length_encode_prod (s, μ)]
  omega

/-- **PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceMultiprocessorScheduling_mem_NP :
    precedenceMultiprocessorSchedulingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := PrecedenceMultiprocessorSchedulingInstance)
    (P := fun i => WellFormed i ∧ PrecedenceMultiprocessorSchedulingFeasible i)
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
        (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
        (polyDecodable_prod dn dn)))
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn)))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn)))
    (fun x => ?_) polyRaw_check (fun i c hc => ?_)
    (5 * (Polynomial.X * (2 * Polynomial.X + 1)) + 2) fun i hi => ?_
  · unfold precedenceMultiprocessorSchedulingDec
    cases bitDecode (α := PrecedenceMultiprocessorSchedulingInstance) x <;> simp
  · obtain ⟨hord, hP, hs, hμ, h⟩ := check_iff.mp hc
    exact ⟨fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1, _, hord,
      fun q hq => (hP q hq).2.2.2⟩, _, hs, _, hμ, h⟩
  · simpa using complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
