/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestDirectedCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# LONGEST DIRECTED CIRCUIT belongs to NP

A certificate lists the vertices of the circuit in order. The verifier checks that the instance is
well formed, that the vertices are distinct, that each listed vertex is joined to the next one and
the last to the first by an arc of the instance, and that the lengths of these arcs, looked up in
the arc list, sum to at least the bound.

The check is a Boolean list program on the decoded instance and certificate, and membership follows
from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`. The certificate that the proof builds
from a circuit has at most as many entries as there are arcs, even when the binary vertex count is
much larger than the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit

open MetaMathlibExt BitstringEncoding
open Cslib.Algorithms.Lean DirectedAdjacency TopologicalSort
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop

/-! ### The arcs of a closed walk -/

-- The pairs of consecutive entries of `c`, and the pair of its last and first entries.
private def arcs {V : Type} (c : List V) : List (V × V) := c.zip (c.drop 1 ++ c.take 1)

private theorem map_fst_arcs {V : Type} (c : List V) : (arcs c).map Prod.fst = c :=
  List.map_fst_zip (by cases c <;> simp)

private theorem arcs_map {V W : Type} (f : V → W) (c : List V) :
    arcs (c.map f) = (arcs c).map (Prod.map f f) := by
  simp only [arcs, ← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]

private theorem pathWeight_eq {V : Type} (w : V → V → ℕ) (c : List V) :
    pathWeight w (c ++ c.take 1) = ((arcs c).map fun p => w p.1 p.2).sum := by
  cases c with
  | nil => rfl
  | cons r l =>
    suffices h : ∀ u, pathWeight w (u :: l ++ [r]) =
        (((u :: l).zip (l ++ [r])).map fun p => w p.1 p.2).sum from h r
    induction l with
    | nil => simp [pathWeight]
    | cons v l ih => intro u; simpa [pathWeight] using ih v

variable {i : LongestDirectedCircuitInstance}

private theorem directedCycleIn_iff_arcs {c : List (Fin i.1)} :
    DirectedCycleIn (Graph i) (Graph i).vertices c ↔
      c ≠ [] ∧ c.Nodup ∧ ∀ p ∈ arcs c, (Graph i).Edge p.1 p.2 := by
  cases c with
  | nil => simp [directedCycleIn_iff]
  | cons r l =>
    have h : (r :: l ++ [r]).IsChain (Graph i).Edge ↔
        ∀ p ∈ arcs (r :: l), (Graph i).Edge p.1 p.2 := by
      rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
      simp [arcs]
    rw [← h, List.isChain_append, directedCycleIn_iff]
    simp [List.getLast?_eq_some_getLast, (Graph i).vertices_complete, and_assoc]

/-! ### The check on decoded data -/

-- The length recorded by the first entry of the arc list `E` with endpoints `p`, or 0 if there is
-- no such entry.
private def weight (E : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  ((E.filter fun a => a.1 = p.1 ∧ a.2.1 = p.2).map fun a => a.2.2).headD 0

-- The check of a certificate, a list `c` of vertices: the instance is well formed, the vertices are
-- distinct, every arc of the closed walk along `c` is in the arc list, and the lengths of these
-- arcs sum to at least the bound.
private def Check (i : LongestDirectedCircuitInstance) (c : List ℕ) : Prop :=
  WellFormed i ∧ c.Nodup ∧ (∀ p ∈ arcs c, p ∈ i.2.1.map fun a => (a.1, a.2.1)) ∧
    i.2.2 ≤ ((arcs c).map (weight i.2.1)).sum

private theorem check_map_iff {c : List (Fin i.1)} : Check i (c.map Fin.val) ↔
    WellFormed i ∧ DirectedCycleIn (Graph i) (Graph i).vertices c ∧
      i.2.2 ≤ pathWeight (arcLength i) (c ++ c.take 1) := by
  have hw : arcLength i = fun u v => weight i.2.1 (u.val, v.val) := by
    funext u v
    simp [arcLength, weight, List.headD_eq_head?_getD]
  have he (u v : Fin i.1) :
      (Graph i).Edge u v ↔ (u.val, v.val) ∈ i.2.1.map fun a => (a.1, a.2.1) := by
    simp [Edge, Graph]
  rw [Check, arcs_map, List.nodup_map_iff Fin.val_injective, pathWeight_eq,
    directedCycleIn_iff_arcs, hw]
  simp only [List.forall_mem_map, List.map_map, he]
  refine and_congr_right fun h => ⟨fun ⟨hd, ha, hk⟩ => ⟨⟨?_, hd, ha⟩, hk⟩,
    fun ⟨⟨_, hd, ha⟩, hk⟩ => ⟨hd, ha, hk⟩⟩
  rintro rfl
  exact absurd (h.2.2.trans_le hk) (by simp [arcs])

private theorem Check.exists_arc {c : List ℕ} (h : Check i c) {v : ℕ} (hv : v ∈ c) :
    ∃ a ∈ i.2.1, a.1 = v := by
  rw [← map_fst_arcs c] at hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h.2.2.1 p hp)
  exact ⟨a, ha, rfl⟩

private theorem Check.feasible {c : List ℕ} (h : Check i c) :
    WellFormed i ∧ LongestDirectedCircuitFeasible i := by
  lift c to List (Fin i.1) using fun v hv => by
    obtain ⟨a, ha, rfl⟩ := h.exists_arc hv
    exact (h.1.2.1 a ha).1
  obtain ⟨hw, hc⟩ := check_map_iff.mp h
  exact ⟨hw, c, hc⟩

-- A yes-instance has an accepted certificate of encoded length at most `n * (2 * n + 1)`, where `n`
-- is the length of the encoding of the instance.
private theorem exists_check (h : WellFormed i ∧ LongestDirectedCircuitFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, c, hc⟩ := h
  have hC := check_map_iff.mpr ⟨hw, hc⟩
  refine ⟨_, hC, ?_⟩
  have hi := length_bitEncode_prod i
  have hi' := length_bitEncode_prod i.2
  have hE := length_le_length_bitEncode i.2.1
  have hl : (c.map Fin.val).length ≤ i.2.1.length := by
    rw [← List.length_map (f := Prod.fst) (as := i.2.1)]
    exact (hC.2.1.subperm fun v hv => List.mem_map.mpr (hC.exists_arc hv)).length_le
  refine (length_bitEncode_list_le (m := (bitEncode i).length) fun v hv => ?_).trans ?_
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    have := Nat.size_le_size u.2.le
    simp only [BinaryNatEncoding.length_bitEncode] at hi ⊢
    omega
  · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    exact Nat.mul_le_mul_right _ (by omega)

open Classical in
attribute [local fun_prop] PolyRaw.zip PolyRaw.listSum in
private theorem polyRaw_check :
    PolyRaw fun z : LongestDirectedCircuitInstance × List ℕ => decide (Check z.1 z.2) := by
  unfold Check WellFormed arcs weight
  simp only [ne_eq, ← List.dedup_eq_self, ← Nat.not_lt, List.decide_forall_mem, Bool.decide_and,
    decide_not]
  fun_prop

/-- **LONGEST DIRECTED CIRCUIT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem longestDirectedCircuit_mem_NP :
    longestDirectedCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ LongestDirectedCircuitFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun _ _ h => (of_decide_eq_true h).feasible) _
    fun _ h => by simpa only [decide_eq_true_eq] using exists_check h
  unfold longestDirectedCircuitDec
  cases bitDecode (α := LongestDirectedCircuitInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit
