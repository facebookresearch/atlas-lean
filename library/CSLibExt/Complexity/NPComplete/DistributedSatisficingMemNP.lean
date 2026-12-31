/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DistributedSatisficingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP

An instance `(a, b, c, d, Q)` has observations `0, …, a - 1` and `0, …, b - 1` and decisions
`0, …, c - 1` and `0, …, d - 1` for agents I and II, and a list `Q` of allowed quadruples. The four
counts are binary numbers, so they can be exponential in the length of the input. If an agent has
no observation, the condition on pairs is vacuous, and decision rules exist exactly when every agent
with an observation has a decision; `check` reads no certificate in this case. Otherwise each
observation of each agent appears in some quadruple of a yes-instance, so `a, b ≤ |Q|`.

A certificate is a pair `(G₁, G₂)` of lists of decisions, where the entry at position `y` is the
decision taken on the observation `y`. In both cases `check` asks that the instance is well formed
and that each agent with an observation has a decision. In the second case it also asks that `G₁`
has `a` entries and `G₂` has `b`, and that `(y₁, y₂, u₁, u₂)` is listed in `Q` for every entry `u₁`
of `G₁` at position `y₁` and every entry `u₂` of `G₂` at position `y₂`.

* `check_sound`: an instance with a passing certificate is well formed and has decision rules.
* `check_complete`: a well-formed instance with decision rules has a passing certificate of
  encoded length at most `3 n² + 1`, where `n` is the length of the encoding of the instance.
* `distributedSatisficing_mem_NP`: ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A certificate: the decisions of agent I on its observations `0, 1, …`, and those of agent II
on its observations. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The check of a certificate `(G₁, G₂)` for an instance `(a, b, c, d, Q)`: the instance is well
formed, each agent with an observation has a decision, and, when both agents have an observation,
`G₁` has `a` entries, `G₂` has `b`, and every pair of entries is allowed at its positions. -/
private def check (z : DistributedSatisficingInstance × Certificate) : Bool :=
  (z.1.2.2.2.2.all fun q => decide (q.1 < z.1.1 ∧ q.2.1 < z.1.2.1 ∧ q.2.2.1 < z.1.2.2.1 ∧
      q.2.2.2 < z.1.2.2.2.1)) &&
    (decide (z.1.1 = 0) || decide (0 < z.1.2.2.1)) &&
    (decide (z.1.2.1 = 0) || decide (0 < z.1.2.2.2.1)) &&
    (decide (z.1.1 = 0) || decide (z.1.2.1 = 0) ||
      decide (z.2.1.length = z.1.1 ∧ z.2.2.length = z.1.2.1) &&
        z.2.1.zipIdx.all fun p => z.2.2.zipIdx.all fun r =>
          decide ((p.2, r.2, p.1, r.1) ∈ z.1.2.2.2.2))

private theorem rawCheck : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff (a b c d : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (G₁ G₂ : List ℕ) :
    check ((a, b, c, d, Q), G₁, G₂) = true ↔
      WellFormed (a, b, c, d, Q) ∧ (a = 0 ∨ 0 < c) ∧ (b = 0 ∨ 0 < d) ∧
        ((a = 0 ∨ b = 0) ∨ (G₁.length = a ∧ G₂.length = b) ∧
          ∀ p ∈ G₁.zipIdx, ∀ r ∈ G₂.zipIdx, (p.2, r.2, p.1, r.1) ∈ Q) := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

/-- **Soundness.** An instance with a passing certificate is well formed and has decision rules. -/
private theorem check_sound {i : DistributedSatisficingInstance} {w : Certificate}
    (h : check (i, w) = true) : WellFormed i ∧ DistributedSatisficingFeasible i := by
  obtain ⟨a, b, c, d, Q⟩ := i
  obtain ⟨G₁, G₂⟩ := w
  obtain ⟨hw, hc, hd, h⟩ := (check_iff ..).1 h
  refine ⟨hw, ?_⟩
  by_cases h₀ : a = 0 ∨ b = 0
  · exact ⟨fun y => ⟨0, hc.resolve_left y.pos.ne'⟩, fun y => ⟨0, hd.resolve_left y.pos.ne'⟩,
      fun y z => absurd h₀ (not_or.2 ⟨y.pos.ne', z.pos.ne'⟩)⟩
  obtain ⟨⟨rfl, rfl⟩, hp⟩ := h.resolve_left h₀
  have hQ (y : Fin G₁.length) (z : Fin G₂.length) : ((y : ℕ), (z : ℕ), G₁[y], G₂[z]) ∈ Q :=
    hp (G₁[y], y) (List.mk_mem_zipIdx_iff_getElem?.2 (by simp))
      (G₂[z], z) (List.mk_mem_zipIdx_iff_getElem?.2 (by simp))
  have h₁ : 0 < G₁.length ∧ 0 < G₂.length := by omega
  exact ⟨fun y => ⟨G₁[y], (hw _ (hQ y ⟨0, h₁.2⟩)).2.2.1⟩,
    fun z => ⟨G₂[z], (hw _ (hQ ⟨0, h₁.1⟩ z)).2.2.2⟩, hQ⟩

-- A list that contains `n` distinct elements has at least `n` entries.
private theorem le_length {α : Type} {n : ℕ} {f : Fin n → α} (hf : Function.Injective f)
    {l : List α} (h : ∀ y, f y ∈ l) : n ≤ l.length := by
  have hs : List.ofFn f ⊆ l := by simpa [List.subset_def] using h
  simpa using ((List.nodup_ofFn.2 hf).subperm hs).length_le

/-- **Completeness.** A well-formed instance with decision rules has a passing certificate of
encoded length at most `3 n² + 1`, where `n` is the length of the encoding of the instance. -/
private theorem check_complete {i : DistributedSatisficingInstance} (hw : WellFormed i)
    (hf : DistributedSatisficingFeasible i) : ∃ w : Certificate, check (i, w) = true ∧
      (bitEncode w).length ≤ 3 * (bitEncode i).length ^ 2 + 1 := by
  obtain ⟨a, b, c, d, Q⟩ := i
  obtain ⟨gI, gII, hg⟩ := hf
  dsimp only at gI gII hg
  have hc : a = 0 ∨ 0 < c := a.eq_zero_or_pos.imp_right fun h => (gI ⟨0, h⟩).pos
  have hd : b = 0 ∨ 0 < d := b.eq_zero_or_pos.imp_right fun h => (gII ⟨0, h⟩).pos
  by_cases h₀ : a = 0 ∨ b = 0
  · exact ⟨([], []), (check_iff ..).2 ⟨hw, hc, hd, .inl h₀⟩, by
      simp [PolyRaw.length_encode_prod, PolyRaw.encode_nil]⟩
  refine ⟨(List.ofFn fun y => (gI y : ℕ), List.ofFn fun z => (gII z : ℕ)),
    (check_iff ..).2 ⟨hw, hc, hd, .inr ⟨by simp, ?_⟩⟩, ?_⟩
  · rintro ⟨u, y⟩ hy ⟨v, z⟩ hz
    simp only [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_ofFn, Option.dite_none_right_eq_some,
      Option.some.injEq] at hy hz
    obtain ⟨hy, rfl⟩ := hy
    obtain ⟨hz, rfl⟩ := hz
    exact hg ⟨y, hy⟩ ⟨z, hz⟩
  · have hab : 0 < a ∧ 0 < b := by omega
    have ha : a ≤ Q.length := le_length (fun y z h => Fin.ext (congrArg Prod.fst h))
      fun y => hg y ⟨0, hab.2⟩
    have hb : b ≤ Q.length := le_length (fun y z h => Fin.ext (congrArg (fun q => q.2.1) h))
      fun z => hg ⟨0, hab.1⟩ z
    have hQ := PolyRaw.length_le_encode_list Q
    have h₁ := list_nat_encode_length_le (List.ofFn fun y => (gI y : ℕ)) c.size (by
      simpa using fun y => Nat.size_le_size (gI y).2.le)
    have h₂ := list_nat_encode_length_le (List.ofFn fun z => (gII z : ℕ)) d.size (by
      simpa using fun z => Nat.size_le_size (gII z).2.le)
    simp only [List.length_ofFn] at h₁ h₂
    generalize hn : (bitEncode (a, b, c, d, Q)).length = n
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hn ⊢
    have h₃ : a * (2 * c.size + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    have h₄ : b * (2 * d.size + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_two]
    omega

/-- **ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem distributedSatisficing_mem_NP :
    distributedSatisficingDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := DistributedSatisficingInstance) (β := Certificate) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ DistributedSatisficingFeasible i) (fun x => ?_) rawCheck
    (fun _ _ => check_sound) (3 * Polynomial.X ^ 2 + 1) fun i hi => ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := DistributedSatisficingInstance) x <;>
      simp [distributedSatisficingDec, h]
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing
