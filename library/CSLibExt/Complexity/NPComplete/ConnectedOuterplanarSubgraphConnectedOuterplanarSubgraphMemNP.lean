/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONNECTED OUTERPLANAR SUBGRAPH belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT27] PLANAR SUBGRAPH, comment:
"The related problem in which we ask if `G` contains a connected "outerplanar" subgraph with
`K` or more edges is also NP-complete";
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 10 and the closing remark of Section 4).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraphDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# CONNECTED OUTERPLANAR SUBGRAPH belongs to NP

This module proves `connectedOuterplanarSubgraph_mem_NP`.

A certificate has five parts. The list `[0, …, |E| - 1]` of edge positions lets the verifier
check that the edge list has no duplicates. A `0/1` flag per edge selects the sublist `E'`; the
verifier checks that the flags sum to at least `K`. One row `(v, p, d)` per endpoint of a selected
edge gives the spine position `p` of `v` and a depth `d`; equal vertices have equal positions and
distinct vertices distinct ones, and no two selected edges have interleaving positions, which is
a one-page book embedding of the selected subgraph. A root vertex follows: every row is the root
or is joined by a selected edge to a row of smaller depth, so the selected subgraph is connected.
Finally the edge count `m`: the verifier checks that the edge list and the flag list both have
length `m` and that `K ≤ m`.
Conversely, for a feasible instance `m` is `|E|`, the flags mark the sublist, the positions are
the ranks of the spine positions among the endpoints, and the depths are the distances to a chosen
vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph

open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (HasBookEmbedding)

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (IsCrossing)

private abbrev Bits := List Bool

private def carry (c b : Bool) : Bool × Bits := (c && b, [xor c b])

private def finish (c : Bool) : Bits := if c then [true] else []

private theorem copyBits (x : Bits) : scan carry finish false x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, carry, ih]

private theorem addOne (n : ℕ) :
    scan carry finish true (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    rw [TM2Recursive.encodeNat_eq_cons hn, TM2Recursive.encodeNat_eq_cons (Nat.succ_ne_zero n)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [scan, carry, h, show (n + 1) % 2 = 1 by omega, copyBits,
        show (n + 1) / 2 = n / 2 by omega]
    · simp [scan, carry, h, show (n + 1) % 2 = 0 by omega,
        ih (n / 2) (by omega), show (n + 1) / 2 = n / 2 + 1 by omega]

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  simpa only [show scan carry finish false = (fun x => x) from funext copyBits] using
    polyScan carry finish false

section Operations

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

/-- A raw polynomial-time operation correct on every successful decoding. -/
private def Computes (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

/-- A raw polynomial-time test correct on every successful decoding. -/
private def Checks (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem input : Computes (fun a : A => a) :=
  ⟨_, polySelf, fun _ _ h => h⟩

private theorem fixed (b : B) : Computes (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem left {f : A → B × C} (h : Computes f) : Computes (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (e x a ha)).1⟩

private theorem right {f : A → B × C} (h : Computes f) : Computes (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (e x a ha)).2⟩

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem nextNat {f : A → ℕ} (h : Computes f) : Computes (fun a => f a + 1) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (hg.comp NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyScan carry finish true), fun x a ha => ?_⟩
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, natRead (e x a ha), addOne]
  exact bitDecode_bitEncode (f a + 1)

private theorem total {l : A → List ℕ} (h : Computes l) : Computes (fun a => (l a).sum) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, hg.comp (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    polyFirstFrame), fun x a ha => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, e x a ha,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode (l a).sum

private theorem lookup {l : A → List B} {i : A → ℕ} {b : B}
    (hl : Computes l) (hi : Computes i) : Computes (fun a => (l a).getD (i a) b) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨j, hj, d⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hj hg) (polyFrameAt hj hg) (polyConst (bitEncode b)),
    fun x a ha => ?_⟩
  dsimp only
  rw [frameLt_decode (e x a ha), ← natRead (d x a ha)]
  split
  · rename_i h
    have lt := of_decide_eq_true h
    rw [List.getD_eq_getElem _ _ lt]
    exact frameAt_decode (e x a ha) lt
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    exact bitDecode_bitEncode b

private theorem below {i : A → ℕ} {l : A → List B} (hi : Computes i) (hl : Computes l) :
    Checks (fun a => i a < (l a).length) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨j, hj, d⟩ := hi
  exact ⟨_, polyFrameLt hj hg, fun x a ha => by
    rw [frameLt_decode (e x a ha), natRead (d x a ha), decide_eq_true_eq]⟩

private theorem count {l : A → List B} {i : A → ℕ} (hl : Computes l) (hi : Computes i) :
    Checks (fun a => (l a).length = i a) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨j, hj, d⟩ := hi
  exact ⟨_, polyFrameCountEq hj hg, fun x a ha => by
    rw [frameCountEq_decode (e x a ha), natRead (d x a ha), decide_eq_true_eq]⟩

private theorem equal {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun x a ha => by
    rw [natRead (eu x a ha), natRead (ev x a ha), decide_eq_true_eq]⟩

private theorem less {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun x a ha => by
    rw [natRead (eu x a ha), natRead (ev x a ha), decide_eq_true_eq]⟩

private theorem both {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  exact ⟨_, combine Bool.and hu hv, fun x a ha => by
    rw [Bool.and_eq_true, eu x a ha, ev x a ha]⟩

private theorem neg {P : A → Prop} (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨u, hu, eu⟩ := hp
  exact ⟨_, polyNotB hu, fun x a ha => by simp [← eu x a ha]⟩

private theorem atMost {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a ≤ g a) := by
  simpa only [not_lt] using neg (less hg hf)

private theorem implies {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using neg (both hp (neg hq))

private theorem either {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∨ Q a) := by
  simpa only [not_and_or, not_not] using neg (both (neg hp) (neg hq))

private theorem joinRead {x y : Bits} {a : A} {b : B}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (s, t) => match bitDecode (α := A) s, bitDecode (α := B) t with
      | some r, some v => some (r, v)
      | _, _ => none) = _
  simp [undelimit_delimit, ha, hb]

private theorem every {l : A → List B} {P : A → B → Prop} (hl : Computes l)
    (hp : Checks (fun z : A × B => P z.1 z.2)) :
    Checks (fun a => ∀ b ∈ l a, P a b) := by
  classical
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨u, hu, d⟩ := hp
  refine ⟨_, polyAllF (P := fun x y => u (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) polySelf hg, fun x a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (e x a ha), List.all_eq_true]
  · simp
  intro y b hb
  have h := joinRead ha hb
  exact Bool.eq_iff_iff.mpr (by simpa using d _ _ h)

private theorem existsIn {l : A → List B} {P : A → B → Prop} (hl : Computes l)
    (hp : Checks (fun z : A × B => P z.1 z.2)) :
    Checks (fun a => ∃ b ∈ l a, P a b) := by
  classical
  simpa using neg (every (P := fun a b => ¬ P a b) hl (neg hp))

end Operations

private abbrev Instance := ConnectedOuterplanarSubgraphInstance

/-- A certificate row `(v, p, d)`: vertex `v` has spine position `p` and depth `d`. -/
private abbrev Row := ℕ × ℕ × ℕ

/-- A certificate: the edge positions, the selection flags, the rows, the root and the number of
edges. -/
private abbrev Cert := List ℕ × List ℕ × List Row × ℕ × ℕ

/-- Positions `v, w` of one edge and `x, y` of another interleave as `v < x < w < y` or
`x < v < y < w`. -/
private def pat (v w x y : ℕ) : Prop := (v < x ∧ x < w ∧ w < y) ∨ (x < v ∧ v < y ∧ y < w)

/-- The edges with end positions `a, b` and `c, d` cross, in some orientation. -/
private def cross (a b c d : ℕ) : Prop :=
  pat a b c d ∨ pat b a c d ∨ pat a b d c ∨ pat b a d c

/-- The edges whose flag is `1`. -/
private def pick : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | _ :: _, [] => []
  | e :: E, b :: F => if b = 1 then e :: pick E F else pick E F

private theorem pick_sublist (E : List (ℕ × ℕ)) (F : List ℕ) : (pick E F).Sublist E := by
  induction E generalizing F with
  | nil => simp [pick]
  | cons e E ih =>
    cases F with
    | nil => simp [pick]
    | cons b F =>
      simp only [pick]
      split
      · exact (ih F).cons_cons e
      · exact (ih F).cons e

private theorem pick_length (E : List (ℕ × ℕ)) (F : List ℕ) (hl : F.length = E.length)
    (hb : ∀ b ∈ F, b ≤ 1) : (pick E F).length = F.sum := by
  induction E generalizing F with
  | nil =>
    cases F with
    | nil => simp [pick]
    | cons => simp at hl
  | cons e E ih =>
    cases F with
    | nil => simp at hl
    | cons b F =>
      have hb0 : b ≤ 1 := hb b List.mem_cons_self
      have h := ih F (by simpa using hl) (fun c hc => hb c (List.mem_cons_of_mem _ hc))
      simp only [pick, List.sum_cons]
      split
      · simp only [List.length_cons, h]
        omega
      · rw [h]
        omega

private theorem mem_pick (E : List (ℕ × ℕ)) (F : List ℕ) (e : ℕ × ℕ) :
    e ∈ pick E F ↔ ∃ k < E.length, E.getD k (0, 0) = e ∧ F.getD k 0 = 1 := by
  induction E generalizing F with
  | nil => simp [pick]
  | cons a E ih =>
    cases F with
    | nil => simp [pick]
    | cons b F =>
      constructor
      · intro h
        simp only [pick] at h
        split at h
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨0, by simp, rfl, by simpa⟩
          · obtain ⟨k, hk, h1, h2⟩ := (ih F).mp h
            exact ⟨k + 1, by simpa using hk, by simpa using h1, by simpa using h2⟩
        · obtain ⟨k, hk, h1, h2⟩ := (ih F).mp h
          exact ⟨k + 1, by simpa using hk, by simpa using h1, by simpa using h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        simp only [pick]
        cases k with
        | zero =>
          simp only [List.getD_cons_zero] at h1 h2
          subst h1
          simp [h2]
        | succ k =>
          have h := (ih F).mpr ⟨k, by simpa using hk, by simpa using h1, by simpa using h2⟩
          split
          · exact List.mem_cons_of_mem _ h
          · exact h

private theorem exists_flags {es E : List (ℕ × ℕ)} (h : es.Sublist E) :
    ∃ F : List ℕ, F.length = E.length ∧ (∀ b ∈ F, b ≤ 1) ∧ pick E F = es := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp [pick]⟩
  | cons x _ ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    refine ⟨0 :: F, by simp [h1], fun b hb => ?_, by simp [pick, h3]⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact h2 b hb
  | cons_cons x _ ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    refine ⟨1 :: F, by simp [h1], fun b hb => ?_, by simp [pick, h3]⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact h2 b hb

private theorem length_ends (l : List (ℕ × ℕ)) :
    (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- The conditions the verifier checks on an instance and a certificate. -/
private def valid (i : Instance) (c : Cert) : Prop :=
  (0 < i.2.1.length → ∃ k ∈ c.1, k = 0) ∧
  (∀ k ∈ c.1, k < i.2.1.length ∧ (k + 1 < i.2.1.length → ∃ l ∈ c.1, l = k + 1) ∧
    ∀ l ∈ c.1, (i.2.1.getD k (0, 0)).1 = (i.2.1.getD l (0, 0)).1 →
      (i.2.1.getD k (0, 0)).2 = (i.2.1.getD l (0, 0)).2 → k = l) ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ ¬ e.1 = e.2 ∧ ¬ ∃ f ∈ i.2.1, f.1 = e.2 ∧ f.2 = e.1) ∧
  0 < i.2.2 ∧ i.2.2 ≤ c.2.2.2.2 ∧ i.2.1.length = c.2.2.2.2 ∧
  c.2.1.length = c.2.2.2.2 ∧ (∀ b ∈ c.2.1, b ≤ 1) ∧ i.2.2 ≤ c.2.1.sum ∧
  (∀ k ∈ c.1, c.2.1.getD k 0 = 1 →
    (∃ r ∈ c.2.2.1, r.1 = (i.2.1.getD k (0, 0)).1) ∧
      ∃ r ∈ c.2.2.1, r.1 = (i.2.1.getD k (0, 0)).2) ∧
  (∀ r ∈ c.2.2.1, ∀ s ∈ c.2.2.1, (r.1 = s.1 → r.2.1 = s.2.1) ∧ (r.2.1 = s.2.1 → r.1 = s.1)) ∧
  (∀ r ∈ c.2.2.1, r.1 = c.2.2.2.1 ∨ ∃ k ∈ c.1, c.2.1.getD k 0 = 1 ∧ ∃ s ∈ c.2.2.1,
    s.2.2 < r.2.2 ∧ (((i.2.1.getD k (0, 0)).1 = r.1 ∧ (i.2.1.getD k (0, 0)).2 = s.1) ∨
      ((i.2.1.getD k (0, 0)).1 = s.1 ∧ (i.2.1.getD k (0, 0)).2 = r.1))) ∧
  ∀ k ∈ c.1, ∀ l ∈ c.1, c.2.1.getD k 0 = 1 → c.2.1.getD l 0 = 1 →
    ∀ ra ∈ c.2.2.1, ∀ rb ∈ c.2.2.1, ∀ rc ∈ c.2.2.1, ∀ rd ∈ c.2.2.1,
      ra.1 = (i.2.1.getD k (0, 0)).1 → rb.1 = (i.2.1.getD k (0, 0)).2 →
        rc.1 = (i.2.1.getD l (0, 0)).1 → rd.1 = (i.2.1.getD l (0, 0)).2 →
          ¬ cross ra.2.1 rb.2.1 rc.2.1 rd.2.1

set_option maxHeartbeats 4000000 in
-- The conjunction expands into a separate polynomial-time proof for each projection.
private theorem checkValid : Checks (fun z : Instance × Cert => valid z.1 z.2) := by
  unfold valid cross pat
  repeat' first
    | apply both
    | apply every
    | apply existsIn
    | apply neg
    | apply either
    | apply implies
    | apply count
    | apply equal
    | apply below
    | apply less
    | apply atMost
    | exact input
    | apply lookup
    | apply total
    | apply nextNat
    | apply left
    | apply right
    | apply fixed

private theorem verifier :
    ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w,
      R (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  obtain ⟨g, hg, he⟩ := checkValid
  let R := fun q : Bits × Bits => (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨R, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hn := polyDecodable_nat
    have hi : PolyDecodable Instance := polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
    have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_prod (polyDecodable_list hn)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn)))
          (polyDecodable_prod hn hn)))
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hg))
    rintro ⟨x, w⟩
    simp only [R, Function.comp_apply, show bitEncode (x, w) =
      delimit (bitEncode x) ++ bitEncode w from rfl, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · cases hx : bitDecode (α := Instance) x with
    | none => simp [R, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [R, hw]
      | some c =>
        have h := joinRead hx hw
        simpa [R, hx, hw] using he _ _ h

/-- A chain of successors starting at `0` covers every number below the bound. -/
private theorem cover_of_succ {α : Type} {l : List α} {g : α → ℕ} {m : ℕ}
    (h0 : 0 < m → ∃ a ∈ l, g a = 0) (hs : ∀ a ∈ l, g a + 1 < m → ∃ b ∈ l, g b = g a + 1) :
    ∀ j < m, ∃ a ∈ l, g a = j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro hj
    obtain ⟨a, ha, e⟩ := ih (by omega)
    obtain ⟨b, hb, e'⟩ := hs a ha (by omega)
    exact ⟨b, hb, by omega⟩

set_option maxHeartbeats 1000000 in
-- Each verifier condition is turned into the matching part of feasibility.
private theorem sound {i : Instance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ ConnectedOuterplanarSubgraphFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨Ix, F, R, z, m⟩ := c
  unfold valid at h
  dsimp only at h
  obtain ⟨hI0, hI, hE, hK0, hKm, hEm, hFm, hF1, hFs, hend, huniq, hconn, hcross⟩ := h
  have hFl : F.length = E.length := hFm.trans hEm.symm
  have covI := cover_of_succ (g := id) hI0 fun k hk => (hI k hk).2.1
  have nodup : E.Nodup := by
    rw [List.nodup_iff_injective_get]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨a', ha', ea⟩ := covI a ha
    obtain ⟨b', hb', eb⟩ := covI b hb
    rw [id] at ea eb
    subst ea eb
    simp only [List.get_eq_getElem] at e
    have key := (hI a' ha').2.2 b' hb'
    simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, e] at key
    exact Fin.ext (key trivial trivial)
  refine ⟨⟨⟨nodup, fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1,
    fun hm => (hE e he).2.2.2 ⟨_, hm, rfl, rfl⟩⟩⟩, hK0, hEm ▸ hKm⟩, ?_⟩
  have pickE {e : ℕ × ℕ} (he : e ∈ pick E F) : e ∈ E := (pick_sublist E F).subset he
  have pickIx {e : ℕ × ℕ} (he : e ∈ pick E F) :
      ∃ k ∈ Ix, F.getD k 0 = 1 ∧ E.getD k (0, 0) = e := by
    obtain ⟨k, hk, h1, h2⟩ := (mem_pick E F e).mp he
    obtain ⟨a, ha, ea⟩ := covI k hk
    rw [id] at ea
    subst ea
    exact ⟨a, ha, h2, h1⟩
  have Ixpick {k : ℕ} (hk : k ∈ Ix) (hs : F.getD k 0 = 1) : E.getD k (0, 0) ∈ pick E F :=
    (mem_pick E F _).mpr ⟨k, (hI k hk).1, rfl, hs⟩
  set G := Cslib.Complexity.Karp.edgeGraph n (pick E F) with hG
  have adjE {e : ℕ × ℕ} (he : e ∈ pick E F) :
      G.Adj ⟨e.1, (hE e (pickE he)).1⟩ ⟨e.2, (hE e (pickE he)).2.1⟩ := by
    simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
    exact ⟨(hE e (pickE he)).2.2.1, Or.inl he⟩
  have endpt (v : Fin n) (hv : v ∈ G.support) : ∃ k ∈ Ix, F.getD k 0 = 1 ∧
      ((E.getD k (0, 0)).1 = v.val ∨ (E.getD k (0, 0)).2 = v.val) := by
    obtain ⟨w, hw⟩ := (SimpleGraph.mem_support G).mp hv
    simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hw
    rcases hw.2 with h | h
    · obtain ⟨k, hk, hs, he⟩ := pickIx h
      exact ⟨k, hk, hs, Or.inl (by rw [he])⟩
    · obtain ⟨k, hk, hs, he⟩ := pickIx h
      exact ⟨k, hk, hs, Or.inr (by rw [he])⟩
  have hasRow (v : Fin n) (hv : v ∈ G.support) : ∃ r ∈ R, r.1 = v.val := by
    obtain ⟨k, hk, hs, h | h⟩ := endpt v hv
    · obtain ⟨r, hr, e⟩ := (hend k hk hs).1
      exact ⟨r, hr, e.trans h⟩
    · obtain ⟨r, hr, e⟩ := (hend k hk hs).2
      exact ⟨r, hr, e.trans h⟩
  refine ⟨pick E F, pick_sublist E F, by rw [pick_length E F hFl hF1]; exact hFs, ?_, ?_⟩
  · have claim (d : ℕ) : ∀ r ∈ R, ∀ (hv : r.1 < n) (hs : (⟨r.1, hv⟩ : Fin n) ∈ G.support),
        r.2.2 < d → ∃ t ∈ R, t.1 = z ∧ ∃ (ht : t.1 < n) (hts : (⟨t.1, ht⟩ : Fin n) ∈ G.support),
          (G.induce G.support).Reachable ⟨⟨r.1, hv⟩, hs⟩ ⟨⟨t.1, ht⟩, hts⟩ := by
      induction d with
      | zero =>
        intro r _ _ _ hlt
        omega
      | succ d ih =>
        intro r hr hv hs hlt
        rcases hconn r hr with hz | ⟨k, hk, hsel, s, hsR, hd, hor⟩
        · exact ⟨r, hr, hz, hv, hs, SimpleGraph.Reachable.refl _⟩
        · have hkE := Ixpick hk hsel
          have h1 := hE _ (pickE hkE)
          have hadj : ∃ hsv : s.1 < n, G.Adj ⟨r.1, hv⟩ ⟨s.1, hsv⟩ := by
            rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · refine ⟨e2 ▸ h1.2.1, ?_⟩
              simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
                Fin.ext_iff]
              refine ⟨fun e => h1.2.2.1 (by omega), Or.inl ?_⟩
              rw [← e1, ← e2]
              exact hkE
            · refine ⟨e1 ▸ h1.1, ?_⟩
              simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
                Fin.ext_iff]
              refine ⟨fun e => h1.2.2.1 (by omega), Or.inr ?_⟩
              rw [← e1, ← e2]
              exact hkE
          obtain ⟨hsv, hadj⟩ := hadj
          have hss : (⟨s.1, hsv⟩ : Fin n) ∈ G.support :=
            (SimpleGraph.mem_support G).mpr ⟨_, hadj.symm⟩
          obtain ⟨t, htR, htz, ht, hts, hreach⟩ := ih s hsR hsv hss (by omega)
          have hstep : (G.induce G.support).Adj ⟨⟨r.1, hv⟩, hs⟩ ⟨⟨s.1, hsv⟩, hss⟩ := hadj
          exact ⟨t, htR, htz, ht, hts, hstep.reachable.trans hreach⟩
    have toRoot (a : G.support) : ∃ t ∈ R, t.1 = z ∧ ∃ (ht : t.1 < n)
        (hts : (⟨t.1, ht⟩ : Fin n) ∈ G.support),
          (G.induce G.support).Reachable a ⟨⟨t.1, ht⟩, hts⟩ := by
      obtain ⟨r, hr, e⟩ := hasRow a.1 a.2
      have hv : r.1 < n := e ▸ a.1.isLt
      have hea : (⟨r.1, hv⟩ : Fin n) = a.1 := Fin.ext e
      have hs : (⟨r.1, hv⟩ : Fin n) ∈ G.support := hea ▸ a.2
      obtain ⟨t, htR, htz, ht, hts, hreach⟩ := claim _ r hr hv hs (Nat.lt_succ_self _)
      have hb : (⟨⟨r.1, hv⟩, hs⟩ : G.support) = a := Subtype.ext hea
      rw [hb] at hreach
      exact ⟨t, htR, htz, ht, hts, hreach⟩
    have hne : Nonempty G.support := by
      have hpos : 0 < (pick E F).length := by rw [pick_length E F hFl hF1]; omega
      obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
      exact ⟨⟨_, (SimpleGraph.mem_support G).mpr ⟨_, adjE he⟩⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨t, -, htz, ht, hts, h1⟩ := toRoot a
    obtain ⟨t', -, htz', ht', hts', h2⟩ := toRoot b
    have hb : (⟨⟨t.1, ht⟩, hts⟩ : G.support) = ⟨⟨t'.1, ht'⟩, hts'⟩ :=
      Subtype.ext (Fin.ext (htz.trans htz'.symm))
    rw [hb] at h1
    exact h1.trans h2.symm
  · choose row hrow using fun a : G.support => hasRow a.1 a.2
    refine ⟨fun a => (row a).2.1, fun a b hab => ?_, fun _ => 0, fun e₁ e₂ hc => ?_⟩
    · have e := (huniq _ (hrow a).1 _ (hrow b).1).2 hab
      exact Subtype.ext (Fin.ext ((hrow a).2.symm.trans (e.trans (hrow b).2)))
    · exfalso
      obtain ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hord⟩ := hc
      have edge (e : (G.induce G.support).edgeSet) (v w : G.support) (hv : v ∈ (e : Sym2 _))
          (hw : w ∈ (e : Sym2 _)) (hvw : v ≠ w) : ∃ k ∈ Ix, F.getD k 0 = 1 ∧
            (((E.getD k (0, 0)).1 = v.1.1 ∧ (E.getD k (0, 0)).2 = w.1.1) ∨
              ((E.getD k (0, 0)).1 = w.1.1 ∧ (E.getD k (0, 0)).2 = v.1.1)) := by
        have he : (e : Sym2 _) = s(v, w) := (Sym2.mem_and_mem_iff hvw).mp ⟨hv, hw⟩
        have hadj : (G.induce G.support).Adj v w := by
          have h2 := e.2
          rw [he] at h2
          exact h2
        have hadj' : G.Adj v.1 w.1 := hadj
        simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj'
        rcases hadj'.2 with h | h
        · obtain ⟨k, hk, hs, hke⟩ := pickIx h
          exact ⟨k, hk, hs, Or.inl ⟨by rw [hke], by rw [hke]⟩⟩
        · obtain ⟨k, hk, hs, hke⟩ := pickIx h
          exact ⟨k, hk, hs, Or.inr ⟨by rw [hke], by rw [hke]⟩⟩
      obtain ⟨k, hk, hks, hk'⟩ := edge e₁ v w hv hw hvw
      obtain ⟨l, hl, hls, hl'⟩ := edge e₂ x y hx hy hxy
      have go := hcross k hk l hl hks hls
      rcases hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hl' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact go (row v) (hrow v).1 (row w) (hrow w).1 (row x) (hrow x).1 (row y) (hrow y).1
          ((hrow v).2.trans h1.symm) ((hrow w).2.trans h2.symm) ((hrow x).2.trans h3.symm)
          ((hrow y).2.trans h4.symm) (Or.inl hord)
      · exact go (row v) (hrow v).1 (row w) (hrow w).1 (row y) (hrow y).1 (row x) (hrow x).1
          ((hrow v).2.trans h1.symm) ((hrow w).2.trans h2.symm) ((hrow y).2.trans h3.symm)
          ((hrow x).2.trans h4.symm) (Or.inr (Or.inr (Or.inl hord)))
      · exact go (row w) (hrow w).1 (row v) (hrow v).1 (row x) (hrow x).1 (row y) (hrow y).1
          ((hrow w).2.trans h1.symm) ((hrow v).2.trans h2.symm) ((hrow x).2.trans h3.symm)
          ((hrow y).2.trans h4.symm) (Or.inr (Or.inl hord))
      · exact go (row w) (hrow w).1 (row v) (hrow v).1 (row y) (hrow y).1 (row x) (hrow x).1
          ((hrow w).2.trans h1.symm) ((hrow v).2.trans h2.symm) ((hrow y).2.trans h3.symm)
          ((hrow x).2.trans h4.symm) (Or.inr (Or.inr (Or.inr hord)))

private theorem nat_size_le {b : Bits} {a : ℕ} (h : bitDecode b = some a) :
    a.size ≤ b.length + 1 := by
  rw [← natRead h, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le b

private theorem input_bounds {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.1.size ≤ x.length + 1 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts hx
  obtain ⟨e, _r, rfl, he, -⟩ := decoded_pair_parts hq
  have hE := decoded_list_length_le he
  have hn := nat_size_le hp
  simp only [List.length_append, length_delimit]
  constructor <;> omega

private theorem list_encode_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem size_lt {a N : ℕ} (h : a < 2 * N + 1) : a.size ≤ N + 1 := by
  refine Nat.size_le.mpr (lt_of_lt_of_le h ?_)
  have : N < 2 ^ N := Nat.lt_two_pow_self
  rw [pow_succ]
  omega

/-- The certificate length bound, in terms of the input length. -/
private def bnd (N : ℕ) : ℕ := 2 * (N * (2 * (N + 1) + 1)) + 1 +
  (2 * (N * 3) + 1 + (2 * (2 * N * (2 * (5 * (N + 1) + 2) + 1)) + 1 +
    (2 * (N + 1) + 1 + (N + 1))))

set_option maxHeartbeats 1000000 in
-- The certificate is checked against every verifier condition and its length is bounded.
private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ConnectedOuterplanarSubgraphFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ bnd x.length := by
  classical
  obtain ⟨hEb, hnb⟩ := input_bounds hx
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hnd, hE⟩, hK0, hKE⟩ := hw
  obtain ⟨es, hsub, hK, hconn, hbook⟩ := hf
  obtain ⟨F, hFl, hF1, rfl⟩ := exists_flags hsub
  dsimp only at *
  set G := Cslib.Complexity.Karp.edgeGraph n (pick E F) with hG
  obtain ⟨pos, hinj, col, hcol⟩ := hbook
  obtain ⟨z0⟩ := hconn.nonempty
  have pickE {e : ℕ × ℕ} (he : e ∈ pick E F) : e ∈ E := (pick_sublist E F).subset he
  have adjE {e : ℕ × ℕ} (he : e ∈ pick E F) :
      G.Adj ⟨e.1, (hE e (pickE he)).1⟩ ⟨e.2, (hE e (pickE he)).2.1⟩ := by
    simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
    exact ⟨(hE e (pickE he)).2.2.1, Or.inl he⟩
  obtain ⟨rank, hrank⟩ : ∃ rank : G.support → ℕ, ∀ w,
      rank w = (Finset.univ.filter fun u : G.support => pos u < pos w).card := ⟨_, fun _ => rfl⟩
  have rank_lt_iff (u w : G.support) : rank u < rank w ↔ pos u < pos w := by
    rw [hrank, hrank]
    constructor
    · intro h
      by_contra hn
      apply absurd h
      apply not_lt.mpr
      apply Finset.card_le_card
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      omega
    · intro h
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset (fun t ht => ?_) |>.mpr ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      · simpa using h
      · simp
  have rank_inj (u w : G.support) (h : rank u = rank w) : u = w := by
    apply hinj
    have h1 := (rank_lt_iff u w).not
    have h2 := (rank_lt_iff w u).not
    have h3 : ¬ rank u < rank w := by omega
    have h4 : ¬ rank w < rank u := by omega
    have h5 := h1.mp h3
    have h6 := h2.mp h4
    omega
  have card_le : Fintype.card G.support ≤ n :=
    (Fintype.card_le_of_injective (fun a : G.support => a.1) Subtype.val_injective).trans
      (Fintype.card_fin n).le
  have rank_le (w : G.support) : rank w ≤ n := by
    rw [hrank]
    exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le card_le)
  obtain ⟨dep, hdep⟩ : ∃ dep : G.support → ℕ, ∀ w,
      dep w = (G.induce G.support).dist w z0 := ⟨_, fun _ => rfl⟩
  have dep_le (w : G.support) : dep w ≤ n := by
    obtain ⟨p, hp, hl⟩ := hconn.exists_path_of_dist w z0
    rw [hdep, ← hl]
    exact (hp.length_lt).le.trans card_le
  have key (w : G.support) (hw : w ≠ z0) :
      ∃ y : G.support, (G.induce G.support).Adj w y ∧ dep y < dep w := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w z0
    obtain ⟨y, hy, q, rfl⟩ := p.exists_eq_cons_of_ne hw
    refine ⟨y, hy, lt_of_le_of_lt ((hdep y).trans_le (SimpleGraph.dist_le q)) ?_⟩
    have h3 : q.length + 1 = dep w := by
      rw [hdep w, ← hp, SimpleGraph.Walk.length_cons]
    omega
  obtain ⟨info, hinfo⟩ : ∃ info : ℕ → ℕ × ℕ, ∀ v, info v =
      if h : v < n then (if hs : (⟨v, h⟩ : Fin n) ∈ G.support then
        (rank ⟨_, hs⟩, dep ⟨_, hs⟩) else (0, 0)) else (0, 0) := ⟨_, fun _ => rfl⟩
  have info_eq (a : G.support) : info a.1.1 = (rank a, dep a) := by
    rw [hinfo]
    split_ifs with h1 h2
    · rfl
    · exact absurd a.2 h2
    · exact absurd a.1.isLt h1
  set Vs := (pick E F).flatMap fun e => [e.1, e.2] with hVs
  have memVs (v : ℕ) : v ∈ Vs ↔ ∃ e ∈ pick E F, v = e.1 ∨ v = e.2 := by
    simp [hVs, List.mem_flatMap]
  have inVs (v : ℕ) (hv : v ∈ Vs) : ∃ a : G.support, a.1.1 = v := by
    obtain ⟨e, he, h | h⟩ := (memVs v).mp hv
    · exact ⟨⟨_, (SimpleGraph.mem_support G).mpr ⟨_, adjE he⟩⟩, h.symm⟩
    · exact ⟨⟨_, (SimpleGraph.mem_support G).mpr ⟨_, (adjE he).symm⟩⟩, h.symm⟩
  have Rrow {r : Row} (hr : r ∈ Vs.map fun v => (v, info v)) :
      ∃ a : G.support, r = (a.1.1, rank a, dep a) ∧ a.1.1 ∈ Vs := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, rfl⟩ := inVs v hv
    exact ⟨a, by rw [info_eq], hv⟩
  have selPick {k : ℕ} (hk : k < E.length) (hs : F.getD k 0 = 1) : E.getD k (0, 0) ∈ pick E F :=
    (mem_pick E F _).mpr ⟨k, hk, rfl, hs⟩
  refine ⟨(List.range E.length, F, Vs.map fun v => (v, info v), z0.1.1, E.length), ?_, ?_⟩
  · unfold valid
    dsimp only
    refine ⟨fun h => ⟨0, List.mem_range.mpr h, rfl⟩, ?_, ?_, hK0, hKE, rfl, hFl, hF1,
      by rw [← pick_length E F hFl hF1]; exact hK, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [List.mem_range] at ha
      refine ⟨ha, fun h => ⟨a + 1, List.mem_range.mpr h, rfl⟩, fun b hb e1 e2 => ?_⟩
      rw [List.mem_range] at hb
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e1 e2
      exact hnd.getElem_inj_iff.mp (Prod.ext e1 e2)
    · intro e he
      refine ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1, ?_⟩
      rintro ⟨g, hg, h1, h2⟩
      apply (hE e he).2.2.2
      rwa [show (e.2, e.1) = g from Prod.ext h1.symm h2.symm]
    · intro k hk hs
      have hm := selPick (List.mem_range.mp hk) hs
      exact ⟨⟨_, List.mem_map.mpr ⟨_, (memVs _).mpr ⟨_, hm, Or.inl rfl⟩, rfl⟩, rfl⟩,
        ⟨_, List.mem_map.mpr ⟨_, (memVs _).mpr ⟨_, hm, Or.inr rfl⟩, rfl⟩, rfl⟩⟩
    · intro r hr s hs
      obtain ⟨a, rfl, -⟩ := Rrow hr
      obtain ⟨b, rfl, -⟩ := Rrow hs
      dsimp only
      refine ⟨fun e => ?_, fun e => ?_⟩
      · obtain rfl : a = b := Subtype.ext (Fin.ext e)
        rfl
      · rw [rank_inj a b e]
    · intro r hr
      obtain ⟨a, rfl, -⟩ := Rrow hr
      dsimp only
      by_cases ha : a = z0
      · left
        rw [ha]
      right
      obtain ⟨y, hy, hd⟩ := key a ha
      have hy' : G.Adj a.1 y.1 := hy
      simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hy'
      rcases hy'.2 with h | h
      · obtain ⟨k, hk, h1, h2⟩ := (mem_pick _ _ _).mp h
        refine ⟨k, List.mem_range.mpr hk, h2, (y.1.1, rank y, dep y), ?_, hd,
          Or.inl ⟨by rw [h1], by rw [h1]⟩⟩
        exact List.mem_map.mpr ⟨_, (memVs _).mpr ⟨_, h, Or.inr rfl⟩, by rw [info_eq]⟩
      · obtain ⟨k, hk, h1, h2⟩ := (mem_pick _ _ _).mp h
        refine ⟨k, List.mem_range.mpr hk, h2, (y.1.1, rank y, dep y), ?_, hd,
          Or.inr ⟨by rw [h1], by rw [h1]⟩⟩
        exact List.mem_map.mpr ⟨_, (memVs _).mpr ⟨_, h, Or.inl rfl⟩, by rw [info_eq]⟩
    · intro k hk l hl hks hls ra hra rb hrb rc hrc rd hrd e1 e2 e3 e4 hcr
      obtain ⟨A, rfl, -⟩ := Rrow hra
      obtain ⟨B, rfl, -⟩ := Rrow hrb
      obtain ⟨C, rfl, -⟩ := Rrow hrc
      obtain ⟨D, rfl, -⟩ := Rrow hrd
      dsimp only at e1 e2 e3 e4 hcr
      have hkm := selPick (List.mem_range.mp hk) hks
      have hlm := selPick (List.mem_range.mp hl) hls
      have hAB : A ≠ B := fun h => (hE _ (pickE hkm)).2.2.1 (by rw [← e1, ← e2, h])
      have hCD : C ≠ D := fun h => (hE _ (pickE hlm)).2.2.1 (by rw [← e3, ← e4, h])
      have adjAB : (G.induce G.support).Adj A B := by
        change G.Adj A.1 B.1
        simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun h => hAB (Subtype.ext h), Or.inl ?_⟩
        rw [e1, e2]
        exact hkm
      have adjCD : (G.induce G.support).Adj C D := by
        change G.Adj C.1 D.1
        simp only [hG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun h => hCD (Subtype.ext h), Or.inl ?_⟩
        rw [e3, e4]
        exact hlm
      have hcr' : cross (pos A) (pos B) (pos C) (pos D) := by
        unfold cross pat at hcr ⊢
        simpa only [rank_lt_iff] using hcr
      apply hcol ⟨s(A, B), adjAB⟩ ⟨s(C, D), adjCD⟩ ?_ (Subsingleton.elim _ _)
      rcases hcr' with h | h | h | h
      · exact ⟨A, B, C, D, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hAB,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hCD, h⟩
      · exact ⟨B, A, C, D, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, hAB.symm,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hCD, h⟩
      · exact ⟨A, B, D, C, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hAB,
          Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, hCD.symm, h⟩
      · exact ⟨B, A, D, C, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, hAB.symm,
          Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, hCD.symm, h⟩
  · set N := x.length
    have natb {a : ℕ} (h : a ≤ n) : (bitEncode a).length ≤ N + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size h).trans hnb
    have hIx : (bitEncode (List.range E.length)).length ≤ N * (2 * (N + 1) + 1) := by
      refine (list_encode_le _ (N + 1) fun a ha => ?_).trans ?_
      · rw [BinaryNatEncoding.length_bitEncode]
        rw [List.mem_range] at ha
        exact size_lt (by omega)
      · rw [List.length_range]
        exact Nat.mul_le_mul_right _ hEb
    have hF : (bitEncode F).length ≤ N * 3 := by
      refine (list_encode_le _ 1 fun b hb => ?_).trans ?_
      · rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le_size (hF1 b hb)).trans (by rw [Nat.size_one])
      · rw [hFl]
        exact Nat.mul_le_mul_right _ hEb
    have hR : (bitEncode (Vs.map fun v => (v, info v))).length ≤
        2 * N * (2 * (5 * (N + 1) + 2) + 1) := by
      refine (list_encode_le _ (5 * (N + 1) + 2) fun r hr => ?_).trans ?_
      · obtain ⟨a, rfl, -⟩ := Rrow hr
        change (delimit (bitEncode a.1.1) ++ (delimit (bitEncode (rank a)) ++
          bitEncode (dep a))).length ≤ _
        simp only [List.length_append, length_delimit]
        have h1 := natb a.1.isLt.le
        have h2 := natb (rank_le a)
        have h3 := natb (dep_le a)
        omega
      · rw [List.length_map, hVs, length_ends]
        have := (pick_sublist E F).length_le
        exact Nat.mul_le_mul_right _ (by omega)
    have hz := natb z0.1.isLt.le
    have hm : (bitEncode E.length).length ≤ N + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact size_lt (by omega)
    change (delimit (bitEncode _) ++ (delimit (bitEncode _) ++
      (delimit (bitEncode _) ++ (delimit (bitEncode _) ++ bitEncode _)))).length ≤ _
    simp only [List.length_append, length_delimit]
    unfold bnd
    omega

/-- The certificate length bound as a polynomial. -/
private noncomputable def bndPoly : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) +
    Polynomial.C 1)) + Polynomial.C 1 +
  (Polynomial.C 2 * (Polynomial.X * Polynomial.C 3) + Polynomial.C 1 +
    (Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * (Polynomial.C 5 *
      (Polynomial.X + Polynomial.C 1) + Polynomial.C 2) + Polynomial.C 1)) + Polynomial.C 1 +
      (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1 +
        (Polynomial.X + Polynomial.C 1))))

private theorem eval_bndPoly (N : ℕ) : bndPoly.eval N = bnd N := by
  simp only [bndPoly, bnd, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]

private theorem memNP : connectedOuterplanarSubgraphDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hR, hv⟩ := verifier
  refine ⟨bndPoly, R, hR, fun x => ?_⟩
  simp only [eval_bndPoly]
  cases hx : bitDecode (α := Instance) x with
  | none => simp [connectedOuterplanarSubgraphDec, hx, hv]
  | some i =>
    simp only [connectedOuterplanarSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨_, hl, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, t, hj, -, ht⟩ := (hv x w).mp h
      rw [hx] at hj
      cases hj
      exact sound ht

end Helpers

/-- **CONNECTED OUTERPLANAR SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedOuterplanarSubgraph_mem_NP :
    connectedOuterplanarSubgraphDec ∈ Cslib.Complexity.NP
    := by
  exact memNP

end MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph
