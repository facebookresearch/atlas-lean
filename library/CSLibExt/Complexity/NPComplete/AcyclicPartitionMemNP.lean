/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AcyclicPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# ACYCLIC PARTITION belongs to NP

A certificate for an instance `(n, ws, arcs, B, K)` is a list `cs` of natural numbers that gives
the vertex `v` the block label `cs[v]`, with the label `0` for a missing entry. `check` tests that
the instance is well formed, that `cs[u] ≤ cs[v]` for every arc `(u, v, c)`, that the block of
every vertex has weight at most `B`, and that the arcs between different blocks have total cost at
most `K`.

* If `cs[u] ≤ cs[v]` for every arc `(u, v, c)`, then every `quotientArc` strictly increases the
  block label, so the quotient digraph has no directed cycle (`check_sound`).
* The quotient digraph of a feasible partition, on the blocks that meet `{0, ..., n - 1}`, is finite
  and acyclic, so its blocks can be numbered in a topological order
  (`Digraph.IsAcyclic.exists_isTopologicalOrder`). For a well-formed instance these numbers form a
  certificate of length `n` with every entry below `n`, and its encoding has length at most
  `N * (2 * N + 1)`, where `N` is the length of the encoding of the instance (`check_complete`).
* The check is polynomial-time on decoded values (`polyRaw_check`), and `mem_NP_of_polyRaw` gives
  membership in NP.

Source: derived here, for ACYCLIC PARTITION, problem [ND15] of M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979)
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-! ### The check on decoded instances -/

/-- The check of a list `z.2` of block labels against the instance `z.1`: the instance is well
formed, no arc goes to a smaller label, the block of every vertex has weight at most `B`, and the
arcs between different labels have total cost at most `K`. -/
private def check (z : AcyclicPartitionInstance × List ℕ) : Bool :=
  decide (z.1.2.1.length = z.1.1) && z.1.2.1.all (fun w => decide (0 < w)) &&
    decide ((z.1.2.2.1.map fun a => (a.1, a.2.1)).dedup = z.1.2.2.1.map fun a => (a.1, a.2.1)) &&
    z.1.2.2.1.all (fun a => decide (a.1 < z.1.1) && decide (a.2.1 < z.1.1) &&
      !decide (a.1 = a.2.1) && decide (0 < a.2.2)) &&
    decide (0 < z.1.2.2.2.1) && decide (0 < z.1.2.2.2.2) &&
    z.1.2.2.1.all (fun a => decide (z.2.getD a.1 0 ≤ z.2.getD a.2.1 0)) &&
    (List.range z.1.2.1.length).all (fun v =>
      decide ((((List.range z.1.2.1.length).filter fun u =>
        decide (z.2.getD u 0 = z.2.getD v 0)).map fun u => z.1.2.1.getD u 0).sum ≤ z.1.2.2.2.1)) &&
    decide (((z.1.2.2.1.filter fun a => !decide (z.2.getD a.1 0 = z.2.getD a.2.1 0)).map
      fun a => a.2.2).sum ≤ z.1.2.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- The check accepts exactly when the instance is well formed and the labelling `v ↦ cs[v]` does
not decrease along any arc and meets the block weight and cut cost bounds. -/
private theorem check_iff {i : AcyclicPartitionInstance} {cs : List ℕ} :
    check (i, cs) = true ↔ WellFormed i ∧
      (∀ a ∈ i.2.2.1, cs.getD a.1 0 ≤ cs.getD a.2.1 0) ∧
      (∀ v < i.1, ∑ u ∈ (Finset.range i.1).filter (fun u => cs.getD u 0 = cs.getD v 0),
        i.2.1.getD u 0 ≤ i.2.2.2.1) ∧
      ((i.2.2.1.filter fun a => decide (cs.getD a.1 0 ≠ cs.getD a.2.1 0)).map
        fun a => a.2.2).sum ≤ i.2.2.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, List.mem_range, decide_not,
    and_assoc, ne_eq]
  refine and_congr_right fun hn => ?_
  rw [hn]
  rfl

/-- **Soundness.** An accepted certificate witnesses a well-formed, feasible instance. -/
private theorem check_sound {i : AcyclicPartitionInstance} {cs : List ℕ}
    (h : check (i, cs) = true) : WellFormed i ∧ AcyclicPartitionFeasible i := by
  obtain ⟨hw, harc, hblk, hcut⟩ := check_iff.mp h
  refine ⟨hw, fun v => cs.getD v 0, fun b hb => ?_, fun b => ?_, hcut⟩
  · have hlt : ∀ c, Relation.TransGen (quotientArc i fun v => cs.getD v 0) b c → b < c := by
      have hstep : ∀ c d, quotientArc i (fun v => cs.getD v 0) c d → c < d := by
        rintro _ _ ⟨hne, a, ha, rfl, rfl⟩
        exact lt_of_le_of_ne (harc a ha) hne
      intro c hc
      induction hc with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact ih.trans (hstep _ _ h)
    exact lt_irrefl b (hlt b hb)
  · by_cases hb : ∃ v < i.1, cs.getD v 0 = b
    · obtain ⟨v, hv, rfl⟩ := hb
      exact hblk v hv
    · rw [Finset.filter_eq_empty_iff.mpr fun v hv h => hb ⟨v, Finset.mem_range.mp hv, h⟩,
        Finset.sum_empty]
      exact Nat.zero_le _

/-! ### Certificates of feasible instances -/

/-- Let `n` be the number of vertices of the instance. If the quotient digraph of a labelling `p`
has no directed cycle and every arc has both ends below `n`, then the vertices below `n` have labels
below `n` that are equal exactly when the values of `p` are, and that do not decrease along any
arc. -/
private theorem exists_label {i : AcyclicPartitionInstance} {p : ℕ → ℕ}
    (hp : ∀ b, ¬ Relation.TransGen (quotientArc i p) b b)
    (ha : ∀ a ∈ i.2.2.1, a.1 < i.1 ∧ a.2.1 < i.1) :
    ∃ f : ℕ → ℕ, (∀ v < i.1, f v < i.1) ∧ (∀ u < i.1, ∀ v < i.1, f u = f v ↔ p u = p v) ∧
      ∀ a ∈ i.2.2.1, f a.1 ≤ f a.2.1 := by
  classical
  let S : Finset ℕ := (Finset.range i.1).image p
  have hS : ∀ v < i.1, p v ∈ S := fun v hv => Finset.mem_image_of_mem p (Finset.mem_range.mpr hv)
  let G : Digraph S := { Adj := fun u v => quotientArc i p u v }
  have hG : G.IsAcyclic := fun u hu =>
    hp u (Relation.TransGen.lift Subtype.val (fun _ _ h => h) u u hu)
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ v (hv : v < i.1), f v = σ ⟨p v, hS v hv⟩ :=
    ⟨fun v => if h : p v ∈ S then σ ⟨p v, h⟩ else 0, fun v hv => dite_eq_left (hS v hv)⟩
  have hinj : ∀ u < i.1, ∀ v < i.1, f u = f v ↔ p u = p v := fun u hu v hv => by
    rw [hf u hu, hf v hv, Fin.val_inj, σ.injective.eq_iff, Subtype.mk.injEq]
  refine ⟨f, fun v hv => ?_, hinj, fun a h => ?_⟩
  · rw [hf v hv]
    exact (σ _).isLt.trans_le (by simpa using Finset.card_image_le (s := Finset.range i.1) (f := p))
  · obtain ⟨hu, hv⟩ := ha a h
    by_cases he : p a.1 = p a.2.1
    · exact ((hinj _ hu _ hv).mpr he).le
    · rw [hf _ hu, hf _ hv]
      exact (Fin.lt_def.mp (hσ ⟨he, a, h, rfl, rfl⟩)).le

/-- **Completeness.** A well-formed, feasible instance has an accepted certificate whose encoding
has length at most `N * (2 * N + 1)`, where `N` is the length of the encoding of the instance. -/
private theorem check_complete {i : AcyclicPartitionInstance} (hw : WellFormed i)
    (hf : AcyclicPartitionFeasible i) : ∃ cs : List ℕ, check (i, cs) = true ∧
      (bitEncode cs).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨p, hp, hwt, hcut⟩ := hf
  have harcs := hw.2.2.2.1
  obtain ⟨f, hlt, hinj, hle⟩ := exists_label hp fun a ha => ⟨(harcs a ha).1, (harcs a ha).2.1⟩
  have hget : ∀ v < i.1, ((List.range i.1).map f).getD v 0 = f v := fun v hv => by simp [hv]
  refine ⟨(List.range i.1).map f, check_iff.mpr ⟨hw, fun a ha => ?_, fun v hv => ?_, ?_⟩, ?_⟩
  · rw [hget _ (harcs a ha).1, hget _ (harcs a ha).2.1]
    exact hle a ha
  · refine (Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl).trans_le
      (hwt (p v))
    rw [hget u (Finset.mem_range.mp hu), hget v hv, hinj u (Finset.mem_range.mp hu) v hv]
  · rw [List.filter_congr (q := fun a => decide (p a.1 ≠ p a.2.1)) fun a ha => ?_]
    · exact hcut
    · rw [hget _ (harcs a ha).1, hget _ (harcs a ha).2.1, decide_eq_decide, ne_eq, ne_eq,
        hinj _ (harcs a ha).1 _ (harcs a ha).2.1]
  · have hn : i.1 ≤ (bitEncode i).length := hw.1 ▸ (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact (PolyRaw.length_encode_nat_mono (hlt v (List.mem_range.mp hv)).le).trans
      (PolyRaw.length_encode_fst_le i)

/-! ### Membership in NP -/

/-- **ACYCLIC PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem acyclicPartition_mem_NP :
    acyclicPartitionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hn)))
      (polyCanonical_prod hn hn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod dn dn))))
    (polyCanonical_list hn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ AcyclicPartitionFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := AcyclicPartitionInstance) x <;> simp [acyclicPartitionDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartition
