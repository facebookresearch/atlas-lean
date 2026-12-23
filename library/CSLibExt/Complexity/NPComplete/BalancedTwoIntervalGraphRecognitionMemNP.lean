/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionDefs
import CSLibExt.Complexity.IntegralWitness
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BALANCED 2-INTERVAL GRAPH RECOGNITION belongs to NP

A certificate has one row for each vertex that lies on an edge: the vertex, the common length of its
two intervals and their left endpoints, all natural numbers in binary. The other vertices need no
row, so the check never runs through the binary vertex count.

The graph of a real representation depends only on the comparisons `x p ≤ x q + d q` between left
endpoints `x` and right endpoints, where `d` are the lengths. Scaling and rounding makes the
numbers integral without changing any comparison, and
`Cslib.Complexity.IntegralWitness.small_equalities` replaces them by numbers with polynomially many
bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open DominatingSetGirthNineHX85K14Free (Bits Edges Link Reads Test readsId testSimple)

/-! ### Comparing endpoints -/

/-- The intervals `[x, x + d]` and `[y, y + e]` meet. -/
private abbrev Meet {K : Type} [Add K] [LE K] (x d y e : K) : Prop := x ≤ y + e ∧ y ≤ x + d

/-- In terms of left endpoints `x v j` and common lengths `d v`, a balanced representation is
described by comparisons of left endpoints with right endpoints. -/
private theorem representation_iff {n : ℕ} {E : Edges} {x : Fin n → Fin 2 → ℝ} {d : Fin n → ℝ} :
    IsBalancedTwoIntervalRepresentation (Graph (n, E)) x (fun v j => x v j + d v) ↔
      (∀ v, 0 ≤ d v) ∧ (∀ v, ¬Meet (x v 0) (d v) (x v 1) (d v)) ∧
        ∀ u v : Fin n, u ≠ v → (Link E u v ↔ ∃ j k, Meet (x u j) (d u) (x v k) (d v)) := by
  have adj (u v : Fin n) : (Graph (n, E)).Adj u v ↔ Link E u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, Link, Fin.ext_iff]
  simp only [IsBalancedTwoIntervalRepresentation, le_add_iff_nonneg_right, forall_const,
    add_sub_cancel_left, implies_true, true_and, adj]
  refine and_congr_right fun hd => ?_
  have meet (u v : Fin n) (j k) : (Set.Icc (x u j) (x u j + d u) ∩
      Set.Icc (x v k) (x v k + d v)).Nonempty ↔ Meet (x u j) (d u) (x v k) (d v) := by
    simp [Set.Icc_inter_Icc, hd, and_comm]
  simp_rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty, Set.iUnion_inter,
    Set.inter_iUnion, Set.nonempty_iUnion, meet]

/-! ### Short coordinates -/

section Short

variable {V : Type}

private abbrev Slot (V : Type) := V × Fin 2

/-- Scaling and rounding gives natural left endpoints and lengths with the same comparisons. -/
private theorem exists_nat [Finite V] (x : Slot V → ℝ) {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) :
    ∃ (a : Slot V → ℕ) (c : V → ℕ), ∀ p q, a p ≤ a q + c q.1 ↔ x p ≤ x q + d q.1 := by
  cases nonempty_fintype V
  -- Scaling by `M` makes every positive gap at least `2`, more than rounding can lose.
  let gap (k : Slot V × Slot V) := x k.1 - (x k.2 + d k.2.1)
  let M := 2 * ∑ k, |gap k|⁻¹
  have hM : 0 ≤ M := by positivity
  obtain ⟨S, hS⟩ : ∃ S, ∀ p, ⌊M * x p⌋.natAbs ≤ S := ⟨_, fun p =>
    single_le_sum (f := fun p => ⌊M * x p⌋.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ p)⟩
  refine ⟨fun p => (⌊M * x p⌋ + S).toNat, fun v => ⌊M * d v⌋.toNat + 1, fun p q => ?_⟩
  have h₀ : 0 ≤ ⌊M * d q.1⌋ := Int.floor_nonneg.mpr (mul_nonneg hM (hd _))
  have h₁ := Int.le_floor_add (M * x q) (M * d q.1)
  have h₂ := Int.le_floor_add_floor (M * x q) (M * d q.1)
  have hp := hS p
  have hq := hS q
  by_cases h : x p ≤ x q + d q.1
  · have : ⌊M * x p⌋ ≤ ⌊M * x q + M * d q.1⌋ := Int.floor_mono (by rw [← mul_add]; gcongr)
    exact iff_of_true (by dsimp only; omega) h
  · have hk : 0 < gap (p, q) := sub_pos.mpr (not_le.mp h)
    have hs : |gap (p, q)|⁻¹ ≤ ∑ k, |gap k|⁻¹ :=
      single_le_sum (f := fun k => |gap k|⁻¹) (fun _ _ => by positivity) (mem_univ (p, q))
    rw [abs_of_pos hk, inv_le_iff_one_le_mul₀ hk] at hs
    have : ⌊M * x q + M * d q.1⌋ + 2 ≤ ⌊M * x p⌋ := by
      have e : M * x p = M * x q + M * d q.1 + 2 * ((∑ k, |gap k|⁻¹) * gap (p, q)) := by
        simp only [M, gap]
        ring
      refine Int.le_floor.mpr ?_
      push_cast
      linarith [Int.floor_le (M * x q + M * d q.1)]
    exact iff_of_false (by dsimp only; omega) h

/-- Natural left endpoints and lengths with polynomially many bits and the same comparisons. -/
private theorem exists_short [Fintype V] (x : Slot V → ℝ) {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) :
    ∃ (a : Slot V → ℕ) (c : V → ℕ), (∀ p q, a p ≤ a q + c q.1 ↔ x p ≤ x q + d q.1) ∧
      (∀ p, (a p).size ≤ 32 * (Fintype.card V + 1) ^ 4) ∧
      ∀ v, (c v).size ≤ 32 * (Fintype.card V + 1) ^ 4 := by
  classical
  obtain ⟨a, c, h⟩ := exists_nat x hd
  simp only [← h]
  -- One equation with a slack for each comparison.
  let σ (k : Slot V × Slot V) : ℤ := if a k.1 ≤ a k.2 + c k.2.1 then 1 else -1
  let b (k : Slot V × Slot V) : ℤ := if a k.1 ≤ a k.2 + c k.2.1 then 0 else 1
  let A (k) : (Slot V ⊕ V) ⊕ (Slot V × Slot V) → ℤ := Sum.elim (Sum.elim
    (fun p => σ k * ((if p = k.2 then 1 else 0) - if p = k.1 then 1 else 0))
    fun v => if v = k.2.1 then σ k else 0) fun j => if j = k then -1 else 0
  have sum (y : (Slot V ⊕ V) ⊕ (Slot V × Slot V) → ℕ) (k) : ∑ j, A k j * (y j : ℤ) =
      σ k * (y (.inl (.inl k.2)) + y (.inl (.inr k.2.1)) - y (.inl (.inl k.1))) - y (.inr k) := by
    simp [Fintype.sum_sum_type, A, mul_sub, sub_mul, sum_sub_distrib]
    ring
  obtain ⟨y, hy, hb⟩ := Cslib.Complexity.IntegralWitness.small_equalities A b 1
    (by rintro k ((p | v) | j) <;> simp only [A, σ, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> simp)
    (fun k => by simp only [b]; split_ifs <;> simp)
    ⟨Sum.elim (Sum.elim a c) fun k => if a k.1 ≤ a k.2 + c k.2.1 then a k.2 + c k.2.1 - a k.1
      else a k.1 - (a k.2 + c k.2.1) - 1, fun k => by
        rw [sum]
        by_cases h : a k.1 ≤ a k.2 + c k.2.1 <;> simp [σ, b, h]
        omega⟩
  have small (j) : (y j).size ≤ 32 * (Fintype.card V + 1) ^ 4 := by
    refine Nat.size_le.mpr ((hb j).trans_le ?_)
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    generalize Fintype.card V = m
    calc
      _ ≤ (8 * (m + 1) ^ 2) * (4 * (m + 1) ^ 2) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
      _ = _ := by ring
  refine ⟨fun p => y (.inl (.inl p)), fun v => y (.inl (.inr v)), fun p q => ?_,
    fun _ => small _, fun _ => small _⟩
  have := hy (p, q)
  rw [sum] at this
  by_cases h : a p ≤ a q + c q.1 <;>
    simp only [σ, b, h, ite_true, ite_false, iff_true, iff_false] at this ⊢ <;> omega

end Short

/-! ### Certificates -/

/-- A row `(v, d, a, b)` gives the vertex `v` the intervals `[a, a + d]` and `[b, b + d]`. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ

/-- The left endpoints of the intervals of a row. -/
private def left (r : Row) (j : Fin 2) : ℕ := if j = 0 then r.2.2.1 else r.2.2.2

/-- The rows draw the edges `E`: both endpoints of every edge have rows, the two intervals of a
row are disjoint, and rows of different vertices meet exactly when an edge joins the vertices. -/
private def Draws (E : Edges) (R : List Row) : Prop :=
  (∀ e ∈ E, ∃ r ∈ R, ∃ s ∈ R, r.1 = e.1 ∧ s.1 = e.2) ∧
  ∀ r ∈ R, ¬Meet (left r 0) r.2.1 (left r 1) r.2.1 ∧
    ∀ s ∈ R, r.1 = s.1 ∨ (Link E r.1 s.1 ↔ ∃ j k, Meet (left r j) r.2.1 (left s k) s.2.1)

/-- Rows that draw the edges give a balanced representation of the graph on all `n` vertices. -/
private theorem Draws.feasible {n : ℕ} {E : Edges} {R : List Row} (h : Draws E R) :
    BalancedTwoIntervalGraphRecognitionFeasible (n, E) := by
  -- A vertex without a row is isolated. Give it two negative points of its own.
  have place (v : Fin n) : ∃ (x : Fin 2 → ℤ) (d : ℤ),
      (∃ r ∈ R, r.1 = v ∧ (∀ j, x j = left r j) ∧ d = r.2.1) ∨
        (¬∃ r ∈ R, r.1 = v) ∧ (∀ j, x j = -(2 * v + j + 1)) ∧ d = 0 := by
    by_cases hv : ∃ r ∈ R, r.1 = v
    · obtain ⟨r, hr, e⟩ := hv
      exact ⟨_, _, .inl ⟨r, hr, e, fun _ => rfl, rfl⟩⟩
    · exact ⟨_, _, .inr ⟨hv, fun _ => rfl, rfl⟩⟩
  choose x d hx using place
  have apart {u v : Fin n} (huv : u ≠ v) (hv : ¬∃ r ∈ R, r.1 = v) (j k) :
      ¬Meet (x u j) (d u) (x v k) (d v) := by
    obtain ⟨-, ev, dv⟩ := (hx v).resolve_left fun ⟨r, hr, e, _⟩ => hv ⟨r, hr, e⟩
    rcases hx u with ⟨r, -, -, eu, du⟩ | ⟨-, eu, du⟩ <;> rw [eu, ev, du, dv] <;> omega
  have listed {u v : ℕ} (he : Link E u v) : (∃ r ∈ R, r.1 = u) ∧ ∃ r ∈ R, r.1 = v := by
    obtain ⟨-, he | he⟩ := he <;> obtain ⟨r, hr, s, hs, e₁, e₂⟩ := h.1 _ he
    exacts [⟨⟨r, hr, e₁⟩, s, hs, e₂⟩, ⟨⟨s, hs, e₂⟩, r, hr, e₁⟩]
  refine ⟨fun v j => x v j, _, (representation_iff (d := fun v => (d v : ℝ))).mpr
    ⟨fun v => ?_, fun v => ?_, fun u v huv => ?_⟩⟩
  · rcases hx v with ⟨r, -, -, -, e⟩ | ⟨-, -, e⟩ <;> simp [e]
  · simp only [Meet, ← Int.cast_add, Int.cast_le]
    rcases hx v with ⟨r, hr, -, ev, dv⟩ | ⟨-, ev, dv⟩ <;> rw [ev, ev, dv]
    · exact_mod_cast (h.2 r hr).1
    · simp
  · simp only [Meet, ← Int.cast_add, Int.cast_le]
    rcases hx u with ⟨r, hr, er, eu, du⟩ | ⟨hu, -⟩
    · rcases hx v with ⟨s, hs, es, ev, dv⟩ | ⟨hv, -⟩
      · have := ((h.2 r hr).2 s hs).resolve_left (by rw [er, es]; exact Fin.val_ne_of_ne huv)
        rw [er, es] at this
        simp only [this, eu, ev, du, dv]
        norm_cast
      · exact iff_of_false (fun he => hv (listed he).2) fun ⟨j, k, m⟩ => apart huv hv j k m
    · exact iff_of_false (fun he => hu (listed he).1) fun ⟨j, k, m⟩ => apart huv.symm hu k j m.symm

/-- A balanced representation gives short rows for the endpoints of the edges. -/
private theorem exists_draws {n : ℕ} {E : Edges} (hw : WellFormed (n, E))
    (hf : BalancedTwoIntervalGraphRecognitionFeasible (n, E)) :
    ∃ R : List Row, Draws E R ∧ R.length ≤ 2 * E.length ∧ ∀ r ∈ R, r.1 < n ∧
      ∀ y ∈ [r.2.1, r.2.2.1, r.2.2.2], y.size ≤ 32 * (2 * E.length + 1) ^ 4 := by
  obtain ⟨l, r, h⟩ := hf
  have hr : r = fun v j => l v j + (r v 0 - l v 0) :=
    funext₂ fun v => Fin.forall_fin_two.mpr ⟨by ring, by linarith [h.2.2.1 v]⟩
  obtain ⟨hd, hdis, hadj⟩ := representation_iff.mp (hr ▸ h)
  -- The vertices on an edge. The last entry `0` of the triple is not used.
  let V := DominatingSetPartialGrid.active (n, E, 0)
  have hV : Fintype.card V ≤ 2 * E.length := by
    simpa [V] using DominatingSetPartialGrid.active_card (n, E, 0)
  obtain ⟨a, c, hac, ha, hc⟩ :=
    exists_short (V := V) (fun p => l p.1 p.2) (d := fun v => r v 0 - l v 0) fun v => hd v
  let row (v : V) : Row := (v.val.val, c v, a (v, 0), a (v, 1))
  have hrow (u v : V) (j k) : Meet (left (row u) j) (row u).2.1 (left (row v) k) (row v).2.1 ↔
      Meet (l u j) (r u 0 - l u 0) (l v k) (r v 0 - l v 0) := by
    have hl (v : V) (j) : left (row v) j = a (v, j) := by fin_cases j <;> rfl
    rw [hl, hl]
    exact and_congr (hac (u, j) (v, k)) (hac (v, k) (u, j))
  have mem (v : V) : row v ∈ univ.toList.map row :=
    List.mem_map_of_mem (mem_toList.mpr (mem_univ v))
  refine ⟨univ.toList.map row, ⟨fun e he => ?_, ?_⟩, by simpa using hV, ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := hw.2 e he
    obtain ⟨hu, hv⟩ :=
      DominatingSetPartialGrid.ends (i := (n, E, 0)) (u := ⟨e.1, h₁⟩) (v := ⟨e.2, h₂⟩) he
    exact ⟨_, mem ⟨_, hu⟩, _, mem ⟨_, hv⟩, rfl, rfl⟩
  · simp only [List.forall_mem_map, hrow]
    refine fun u _ => ⟨hdis u, fun v _ => or_iff_not_imp_left.mpr fun huv => ?_⟩
    exact hadj u v fun h => huv (congrArg Fin.val h)
  · have hB : 32 * (Fintype.card V + 1) ^ 4 ≤ 32 * (2 * E.length + 1) ^ 4 := by gcongr
    simp only [List.forall_mem_map]
    exact fun u _ => ⟨u.val.isLt, by simp [row, (hc u).trans hB, (ha _).trans hB]⟩

/-- The rows of `exists_draws` have a code of polynomial length. -/
private theorem length_rows_le {x : Bits} {n : ℕ} {E : Edges} (hx : bitDecode x = some (n, E))
    {R : List Row} (hl : R.length ≤ 2 * E.length) (hR : ∀ r ∈ R, r.1 < n ∧
      ∀ y ∈ [r.2.1, r.2.2.1, r.2.2.2], y.size ≤ 32 * (2 * E.length + 1) ^ 4) :
    (bitEncode R).length ≤ 2 ^ 14 * (x.length + 1) ^ 5 := by
  have hE := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at h
    simp only [List.length_append, length_delimit]
    omega
  generalize x.length = N at hE hn ⊢
  have hB : 32 * (2 * E.length + 1) ^ 4 ≤ 512 * (N + 1) ^ 4 := calc
    _ ≤ 32 * (2 * (N + 1)) ^ 4 := by gcongr; omega
    _ = _ := by ring
  have hrow (r) (hr : r ∈ R) : (bitEncode r).length ≤ 2 * N + 5 * (512 * (N + 1) ^ 4) + 3 := by
    obtain ⟨hv, hy⟩ := hR r hr
    simp only [List.forall_mem_cons] at hy
    have := (Nat.size_le_size hv.le).trans hn
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hT : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  calc
    _ ≤ R.length * _ := MinimumEquivalentDigraph.length_encode_list_le R _ hrow
    _ ≤ (2 * (N + 1)) * (2 ^ 13 * (N + 1) ^ 4) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-! ### The verifier -/

private theorem reads_add {X : Type} [BitstringEncoding X] {f g : X → ℕ} :
    Reads f → Reads g → Reads fun x => f x + g x
  | ⟨_, hF, eF⟩, ⟨_, hG, eG⟩ => ⟨_, polyEncodeAdd hF hG, fun s x hs =>
      (bitDecode_bitEncode _).trans (congrArg some (congrArg₂ (· + ·)
        (Option.some.inj (eF s x hs)) (Option.some.inj (eG s x hs))))⟩

private abbrev Input := BalancedTwoIntervalGraphRecognitionInstance × List Row

/-- The verifier's condition on a decoded instance and certificate can be tested in polynomial
time. -/
private theorem test_input : Test fun z : Input => WellFormed z.1 ∧ Draws z.1.2 z.2 := by
  refine (testSimple readsId.fst.fst readsId.fst.snd).both ?_
  simp only [Draws, Meet, left, Fin.exists_fin_two, iff_iff_and_or_not_and_not, ← not_lt,
    ite_true, one_ne_zero, ite_false]
  repeat' first
    | apply Reads.link
    | apply Test.both
    | apply Test.either
    | apply Test.neg
    | apply Reads.allEntries
    | apply Reads.someEntry
    | apply Reads.eq
    | apply Reads.lt
    | apply reads_add
    | apply Reads.weaken
    | apply Reads.fst
    | apply Reads.snd
    | exact readsId

private theorem polyDecodable_input : PolyDecodable Input := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  exact polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_list pair))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat pair)))

/-- **BALANCED 2-INTERVAL GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem balancedTwoIntervalGraphRecognition_mem_NP :
    balancedTwoIntervalGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, et⟩ := test_input
  -- The verifier reads its two arguments as one framed pair.
  let run (s : Bits) := (bitDecode (α := Input) s).isSome && t s
  refine ⟨Polynomial.C (2 ^ 14) * (Polynomial.X + 1) ^ 5, fun q => run (delimit q.1 ++ q.2),
    (PolyTime.comp2 (PolyTime.fst.comp StreamScan.polyDelimit) PolyTime.snd PolyTime.append).comp
      (IsPolyTime.combine Bool.and (polyDecodable_input _ PolyTime.polyId) ht), fun x => ?_⟩
  have pair (w : Bits) : bitDecode (α := Input) (delimit x ++ w) =
      (bitDecode x).bind fun i => (bitDecode w).map fun R => (i, R) := by
    rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
  cases hx : bitDecode (α := BalancedTwoIntervalGraphRecognitionInstance) x with
  | none => simp [balancedTwoIntervalGraphRecognitionDec, run, pair, hx]
  | some i =>
    obtain ⟨n, E⟩ := i
    have key (w : Bits) : run (delimit x ++ w) = true ↔
        ∃ R, bitDecode w = some R ∧ WellFormed (n, E) ∧ Draws E R := by
      cases hw : bitDecode (α := List Row) w with
      | none => simp [run, pair, hx, hw]
      | some R =>
        have hz : bitDecode (delimit x ++ w) = some ((n, E), R) := by simp [pair, hx, hw]
        simp [run, hz, et _ _ hz]
    simp only [balancedTwoIntervalGraphRecognitionDec, hx, decide_eq_true_eq, key]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, hR, hl, hb⟩ := exists_draws hw hf
      exact ⟨_, by simpa using length_rows_le hx hl hb, R, bitDecode_bitEncode R, hw, hR⟩
    · rintro ⟨_, -, R, -, hw, hR⟩
      exact ⟨hw, hR.feasible⟩

end MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition
