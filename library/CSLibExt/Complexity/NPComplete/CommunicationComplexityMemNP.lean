/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CommunicationComplexityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Quantum.QueryModel
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.CommunicationComplexity.Deterministic

/-!
# COMMUNICATION COMPLEXITY belongs to NP

A certificate is a protocol tree written as a list of nodes
`((kind, level), (rows, cols), (c₀, c₁))`.
The kind is `0` or `1` for a leaf with output `false` or `true`, `2` for a node at which the first
player sends a bit, and `3` for a node at which the second player does. Each node carries its
rectangle of inputs: for each row (resp. column) of the matrix, a pair of a flag saying whether the
row belongs to the rectangle and the bit sent at the node. An inner node points to its children
`c₀` (bit `false`) and `c₁` (bit `true`) by their positions in the list.

The check `check i L` asks that the instance be well formed and, unless the matrix has no rows,
that the first node have level `0` and the whole matrix as its rectangle, and that every node pass
a local test `nodeOk`: a leaf's rectangle contains only entries equal to its output; an inner node
has level below `K` and two children one level deeper, whose rectangles are the parts of its own
with bit `false` and `true` on the side of the player who sends.

* `check_sound`: a passing certificate unfolds (`build`) into a protocol of depth at most `K` that
  outputs every entry of the matrix.
* `check_complete`: for a well-formed instance, the certificate `certificateOf i P` of a protocol
  `P` of depth at most `K` that outputs every entry passes the check, and on an encoding `x` of the
  instance it has at most `1600 |x|² + 808 |x|` bits (`length_certificateOf_le`).
* `verify_eq`: on decoded inputs, the verifier `verify` is the check; it reads the nodes with the
  loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`: it is
  polynomial-time).
* `communicationComplexity_mem_NP`: COMMUNICATION COMPLEXITY belongs to NP.

Reused: `MathlibExt.Computability.CommunicationComplexity.Protocol.aliceSends`,
`Cslib.QueryModel.binaryEnc`, `Cslib.QueryModel.binaryEnc_injective`,
`MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.length_encode_list_le`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (length_encode_list_le)

-- A node `((kind, level), (rows, cols), (c₀, c₁))` of a certificate.
local notation "Node" => (ℕ × ℕ) × (List (Bool × Bool) × List (Bool × Bool)) × (ℕ × ℕ)

/-! ### The check on decoded instances -/

/-- The node at position `k` of `L`, or a dummy node past its end. -/
private def nodeAt (L : List Node) (k : ℕ) : Node :=
  L.getD k ((0, 0), ([], []), (0, 0))

/-- The leaf `v` with output `b` is correct: every entry of `rows` in its rectangle is `b`. -/
private def leafOk (rows : List (List Bool)) (v : Node) (b : Bool) : Bool :=
  decide (rows.length = v.2.1.1.length) && (rows.zip v.2.1.1).all fun z =>
    !z.2.1 || (decide (z.1.length = v.2.1.2.length) &&
      (z.1.zip v.2.1.2).all fun w => !w.2.1 || w.1 == b)

/-- The node `c` is the child on side `side` of a node `v` at which the first player sends: it is
one level deeper, its rows are the rows of `v` whose bit is `side`, and its columns are those of
`v`. -/
private def splitRows (v c : Node) (side : Bool) : Bool :=
  decide (c.1.2 = v.1.2 + 1) &&
    (decide (v.2.1.1.length = c.2.1.1.length) &&
      (v.2.1.1.zip c.2.1.1).all fun p => p.2.1 == (p.1.1 && p.1.2 == side)) &&
    (decide (v.2.1.2.length = c.2.1.2.length) &&
      (v.2.1.2.zip c.2.1.2).all fun p => p.2.1 == p.1.1)

/-- The node `c` is the child on side `side` of a node `v` at which the second player sends. -/
private def splitCols (v c : Node) (side : Bool) : Bool :=
  decide (c.1.2 = v.1.2 + 1) &&
    (decide (v.2.1.1.length = c.2.1.1.length) &&
      (v.2.1.1.zip c.2.1.1).all fun p => p.2.1 == p.1.1) &&
    (decide (v.2.1.2.length = c.2.1.2.length) &&
      (v.2.1.2.zip c.2.1.2).all fun p => p.2.1 == (p.1.1 && p.1.2 == side))

/-- The inner node `v` has level below `K`, and its children are in `L` and pass `split`. -/
private def innerOk (K : ℕ) (L : List Node) (v : Node) (split : Node → Node → Bool → Bool) :
    Bool :=
  decide (v.1.2 < K) && decide (v.2.2.1 < L.length) && decide (v.2.2.2 < L.length) &&
    split v (nodeAt L v.2.2.1) false && split v (nodeAt L v.2.2.2) true

/-- The local test of a node `v` of `L`. -/
private def nodeOk (i : CommunicationComplexityInstance) (L : List Node) (v : Node) : Bool :=
  decide (v.2.1.1.length = i.2.1.length) && decide (v.2.1.2.length = i.1) &&
    (decide (v.1.1 = 0) && leafOk i.2.1 v false || decide (v.1.1 = 1) && leafOk i.2.1 v true ||
      decide (v.1.1 = 2) && innerOk i.2.2 L v splitRows ||
      decide (v.1.1 = 3) && innerOk i.2.2 L v splitCols)

/-- The check of a certificate `L` on an instance `i`. -/
private def check (i : CommunicationComplexityInstance) (L : List Node) : Bool :=
  (i.2.1.all fun row => decide (row.length = i.1)) && decide (0 < i.2.2) &&
    (decide (i.2.1.length = 0) || decide (0 < L.length) && decide ((nodeAt L 0).1.2 = 0) &&
      (nodeAt L 0).2.1.1.all (·.1) && (nodeAt L 0).2.1.2.all (·.1) && L.all (nodeOk i L))

/-- An entry of a zipped list on which `all` holds. -/
private theorem all_zip_getD {α β : Type} {l : List α} {l' : List β} {P : α × β → Bool}
    (h : (l.zip l').all P = true) {k : ℕ} (hk : k < l.length) (hk' : k < l'.length) (a : α)
    (b : β) : P (l.getD k a, l'.getD k b) = true := by
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
  refine List.all_eq_true.1 h _ ?_
  have hz : k < (l.zip l').length := by simp [hk, hk']
  simpa using List.getElem_mem hz

/-! ### Soundness: unfolding the nodes into a protocol -/

/-- The protocol read off the nodes of `L` from position `j`, with `f` levels left. -/
private def build (m n : ℕ) (L : List Node) : ℕ → ℕ → Protocol m n
  | 0, j => .output (decide ((nodeAt L j).1.1 = 1))
  | f + 1, j =>
    if (nodeAt L j).1.1 = 2 then
      .alice (fun x => ((nodeAt L j).2.1.1.getD x (false, false)).2)
        (build m n L f (nodeAt L j).2.2.1) (build m n L f (nodeAt L j).2.2.2)
    else if (nodeAt L j).1.1 = 3 then
      .bob (fun y => ((nodeAt L j).2.1.2.getD y (false, false)).2)
        (build m n L f (nodeAt L j).2.2.1) (build m n L f (nodeAt L j).2.2.2)
    else .output (decide ((nodeAt L j).1.1 = 1))

private theorem depth_build (m n : ℕ) (L : List Node) (f j : ℕ) :
    (build m n L f j).depth ≤ f := by
  induction f generalizing j with
  | zero => simp [build, Protocol.depth]
  | succ f ih =>
    simp only [build]
    split_ifs
    · have h₁ := ih (nodeAt L j).2.2.1
      have h₂ := ih (nodeAt L j).2.2.2
      simp only [Protocol.depth]
      omega
    · have h₁ := ih (nodeAt L j).2.2.1
      have h₂ := ih (nodeAt L j).2.2.2
      simp only [Protocol.depth]
      omega
    · simp [Protocol.depth]

/-- On a leaf, the unfolded protocol is the leaf. -/
private theorem build_leaf (m n : ℕ) (L : List Node) (f j : ℕ) (h₂ : (nodeAt L j).1.1 ≠ 2)
    (h₃ : (nodeAt L j).1.1 ≠ 3) :
    build m n L f j = .output (decide ((nodeAt L j).1.1 = 1)) := by
  cases f <;> simp [build, h₂, h₃]

/-- If every node of `L` passes `nodeOk`, `j < L.length` and the level of the node at `j` plus `f`
is `K`, then on every input of that node's rectangle the protocol unfolded from it with `f` levels
left outputs the entry of the matrix. -/
private theorem eval_build {i : CommunicationComplexityInstance} {L : List Node}
    (hL : ∀ v ∈ L, nodeOk i L v = true) (f : ℕ) :
    ∀ j, j < L.length → (nodeAt L j).1.2 + f = i.2.2 →
      ∀ (x : Fin i.2.1.length) (y : Fin i.1),
        ((nodeAt L j).2.1.1.getD x (false, false)).1 = true →
        ((nodeAt L j).2.1.2.getD y (false, false)).1 = true →
        (build i.2.1.length i.1 L f j).eval x y = entry i x y := by
  induction f with
  | zero => ?_
  | succ f ih => ?_
  all_goals
    intro j hj hlev x y hx hy
    have hv := hL (nodeAt L j) (by
      rw [nodeAt, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj)
    simp only [nodeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hr, hc⟩, hk⟩ := hv
  -- A leaf outputs its value, which is every entry of its rectangle.
  all_goals
    have hleaf (b : Bool) (hb : leafOk i.2.1 (nodeAt L j) b = true)
        (hk₂ : (nodeAt L j).1.1 ≠ 2) (hk₃ : (nodeAt L j).1.1 ≠ 3)
        (hkb : decide ((nodeAt L j).1.1 = 1) = b) (g : ℕ) :
        (build i.2.1.length i.1 L g j).eval x y = entry i x y := by
      rw [build_leaf _ _ _ _ _ hk₂ hk₃, hkb]
      simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨hlen, hall⟩ := hb
      have hrow := all_zip_getD hall x.isLt (by omega) [] (false, false)
      simp only [hx, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hrow
      obtain ⟨hrl, hcols⟩ := hrow
      have hxy := all_zip_getD hcols (by rw [hrl, hc]; exact y.isLt) (by omega) false
        (false, false)
      simp only [hy, Bool.not_true, Bool.false_or, beq_iff_eq] at hxy
      rw [entry, List.get_eq_getElem, ← List.getD_eq_getElem _ [] x.isLt]
      exact hxy.symm
  · -- No levels left: the node is a leaf, since an inner node has level below `K`.
    rcases hk with ((⟨h0, hb⟩ | ⟨h1, hb⟩) | ⟨h2, hin⟩) | ⟨h3, hin⟩
    · exact hleaf false hb (by omega) (by omega) (by simp [h0]) 0
    · exact hleaf true hb (by omega) (by omega) (by simp [h1]) 0
    · simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq] at hin
      omega
    · simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq] at hin
      omega
  · rcases hk with ((⟨h0, hb⟩ | ⟨h1, hb⟩) | ⟨h2, hin⟩) | ⟨h3, hin⟩
    · exact hleaf false hb (by omega) (by omega) (by simp [h0]) _
    · exact hleaf true hb (by omega) (by omega) (by simp [h1]) _
    · -- The first player sends the bit of her row; follow the child on that side.
      simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨⟨⟨⟨_, hc₀⟩, hc₁⟩, hs₀⟩, hs₁⟩ := hin
      have hchild (side : Bool) (c : ℕ) (hcL : c < L.length)
          (hs : splitRows (nodeAt L j) (nodeAt L c) side = true)
          (hside : ((nodeAt L j).2.1.1.getD x (false, false)).2 = side) :
          (build i.2.1.length i.1 L f c).eval x y = entry i x y := by
        simp only [splitRows, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨hl, hrl, hrows⟩, hcl, hcols⟩ := hs
        have := x.isLt
        have := y.isLt
        refine ih c hcL (by omega) x y ?_ ?_
        · have := all_zip_getD (k := x) hrows (by omega) (by omega) (false, false) (false, false)
          simp only [beq_iff_eq] at this
          rw [this, hx, hside]
          simp
        · have := all_zip_getD (k := y) hcols (by omega) (by omega) (false, false) (false, false)
          simp only [beq_iff_eq] at this
          rw [this, hy]
      have hb2 : build i.2.1.length i.1 L (f + 1) j =
          .alice (fun x => ((nodeAt L j).2.1.1.getD x (false, false)).2)
            (build i.2.1.length i.1 L f (nodeAt L j).2.2.1)
            (build i.2.1.length i.1 L f (nodeAt L j).2.2.2) := by
        simp only [build, h2, ite_true]
      rw [hb2, Protocol.eval]
      cases hb : ((nodeAt L j).2.1.1.getD x (false, false)).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hchild false _ hc₀ hs₀ hb
      · simp only [↓reduceIte]
        exact hchild true _ hc₁ hs₁ hb
    · -- The second player sends the bit of his column.
      simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨⟨⟨⟨_, hc₀⟩, hc₁⟩, hs₀⟩, hs₁⟩ := hin
      have hchild (side : Bool) (c : ℕ) (hcL : c < L.length)
          (hs : splitCols (nodeAt L j) (nodeAt L c) side = true)
          (hside : ((nodeAt L j).2.1.2.getD y (false, false)).2 = side) :
          (build i.2.1.length i.1 L f c).eval x y = entry i x y := by
        simp only [splitCols, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨hl, hrl, hrows⟩, hcl, hcols⟩ := hs
        have := x.isLt
        have := y.isLt
        refine ih c hcL (by omega) x y ?_ ?_
        · have := all_zip_getD (k := x) hrows (by omega) (by omega) (false, false) (false, false)
          simp only [beq_iff_eq] at this
          rw [this, hx]
        · have := all_zip_getD (k := y) hcols (by omega) (by omega) (false, false) (false, false)
          simp only [beq_iff_eq] at this
          rw [this, hy, hside]
          simp
      have hb3 : build i.2.1.length i.1 L (f + 1) j =
          .bob (fun y => ((nodeAt L j).2.1.2.getD y (false, false)).2)
            (build i.2.1.length i.1 L f (nodeAt L j).2.2.1)
            (build i.2.1.length i.1 L f (nodeAt L j).2.2.2) := by
        simp only [build, h3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [hb3, Protocol.eval]
      cases hb : ((nodeAt L j).2.1.2.getD y (false, false)).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hchild false _ hc₀ hs₀ hb
      · simp only [↓reduceIte]
        exact hchild true _ hc₁ hs₁ hb

/-- A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : CommunicationComplexityInstance} {L : List Node}
    (h : check i L = true) : WellFormed i ∧ CommunicationComplexityFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨hrows, hK⟩, hroot⟩ := h
  refine ⟨⟨hrows, hK⟩, ?_⟩
  rcases hroot with h0 | ⟨⟨⟨⟨hpos, hlev⟩, hrf⟩, hcf⟩, hL⟩
  · -- No rows: the protocol that outputs `false` at once.
    exact ⟨.output false, Nat.zero_le _, fun x => absurd x.isLt (by omega)⟩
  · refine ⟨build i.2.1.length i.1 L i.2.2 0, depth_build _ _ _ _ _, fun x y => ?_⟩
    have hv := hL (nodeAt L 0) (by
      rw [nodeAt, List.getD_eq_getElem _ _ hpos]
      exact List.getElem_mem hpos)
    simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hr, hc⟩, -⟩ := hv
    refine eval_build hL i.2.2 0 hpos (by omega) x y ?_ ?_
    · rw [List.getD_eq_getElem _ _ (by omega)]
      exact hrf _ (List.getElem_mem _)
    · rw [List.getD_eq_getElem _ _ (by omega)]
      exact hcf _ (List.getElem_mem _)

/-! ### Completeness: the nodes of a protocol -/

/-- The number of nodes of a protocol tree. -/
private def nodes {m n : ℕ} : Protocol m n → ℕ
  | .output _ => 1
  | .alice _ p q => nodes p + nodes q + 1
  | .bob _ p q => nodes p + nodes q + 1

private theorem nodes_pos {m n : ℕ} (t : Protocol m n) : 0 < nodes t := by
  cases t <;> simp [nodes]

/-- A protocol tree of depth `d` has fewer than `2 ^ (d + 1)` nodes. -/
private theorem nodes_lt {m n : ℕ} (t : Protocol m n) : nodes t < 2 ^ (t.depth + 1) := by
  induction t with
  | output => simp [nodes, Protocol.depth]
  | alice _ p q ihp ihq | bob _ p q ihp ihq =>
    simp only [nodes, Protocol.depth]
    have hp : 2 ^ (p.depth + 1) ≤ 2 ^ (max p.depth q.depth + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq : 2 ^ (q.depth + 1) ≤ 2 ^ (max p.depth q.depth + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ 2 (max p.depth q.depth + 1)]
    omega

/-- The node at the top of the subtree `t`, with rectangle given by `ρ` and `γ`, at level `ℓ`, whose
subtree starts at position `o`. -/
private def top {m n : ℕ} : Protocol m n → (Fin m → Bool) → (Fin n → Bool) → ℕ → ℕ → Node
  | .output b, ρ, γ, ℓ, _ =>
    ((if b then 1 else 0, ℓ), (List.ofFn fun x => (ρ x, false), List.ofFn fun y => (γ y, false)),
      (0, 0))
  | .alice s p _, ρ, γ, ℓ, o =>
    ((2, ℓ), (List.ofFn fun x => (ρ x, s x), List.ofFn fun y => (γ y, false)),
      (o + 1, o + 1 + nodes p))
  | .bob s p _, ρ, γ, ℓ, o =>
    ((3, ℓ), (List.ofFn fun x => (ρ x, false), List.ofFn fun y => (γ y, s y)),
      (o + 1, o + 1 + nodes p))

/-- The nodes of the subtree `t` in preorder, starting at position `o`. -/
private def flat {m n : ℕ} : Protocol m n → (Fin m → Bool) → (Fin n → Bool) → ℕ → ℕ → List Node
  | .output b, ρ, γ, ℓ, o => [top (.output b) ρ γ ℓ o]
  | .alice s p q, ρ, γ, ℓ, o =>
    top (.alice s p q) ρ γ ℓ o :: (flat p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1) ++
      flat q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p))
  | .bob s p q, ρ, γ, ℓ, o =>
    top (.bob s p q) ρ γ ℓ o :: (flat p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1) ++
      flat q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p))

private theorem length_flat {m n : ℕ} (t : Protocol m n) (ρ : Fin m → Bool) (γ : Fin n → Bool)
    (ℓ o : ℕ) : (flat t ρ γ ℓ o).length = nodes t := by
  induction t generalizing ρ γ ℓ o with
  | output => rfl
  | alice _ p q ihp ihq | bob _ p q ihp ihq =>
    simp only [flat, List.length_cons, List.length_append, ihp, ihq, nodes]

private theorem flat_eq_cons {m n : ℕ} (t : Protocol m n) (ρ : Fin m → Bool) (γ : Fin n → Bool)
    (ℓ o : ℕ) : ∃ rest, flat t ρ γ ℓ o = top t ρ γ ℓ o :: rest := by
  cases t <;> exact ⟨_, rfl⟩

/-- The level and the rectangle of a top node. -/
private theorem top_fields {m n : ℕ} (t : Protocol m n) (ρ : Fin m → Bool) (γ : Fin n → Bool)
    (ℓ o : ℕ) :
    (top t ρ γ ℓ o).1.2 = ℓ ∧ (top t ρ γ ℓ o).2.1.1.length = m ∧
      (top t ρ γ ℓ o).2.1.2.length = n ∧
      (∀ x : Fin m, ((top t ρ γ ℓ o).2.1.1.getD x (false, false)).1 = ρ x) ∧
      ∀ y : Fin n, ((top t ρ γ ℓ o).2.1.2.getD y (false, false)).1 = γ y := by
  refine ⟨by cases t <;> rfl, by cases t <;> simp [top], by cases t <;> simp [top],
    fun x => ?_, fun y => ?_⟩
  all_goals cases t <;> simp [top]

/-- In `pre ++ v :: post`, the node at position `pre.length` is `v`. -/
private theorem nodeAt_append {L pre post : List Node} {v : Node}
    (h : L = pre ++ v :: post) : nodeAt L pre.length = v := by
  subst h
  rw [nodeAt, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
  simp

/-- `all` holds on a zipped list when it holds at every position. -/
private theorem all_zip_of_getD {α β : Type} {l : List α} {l' : List β} {P : α × β → Bool} (a : α)
    (b : β) (h : ∀ k, k < l.length → k < l'.length → P (l.getD k a, l'.getD k b) = true) :
    (l.zip l').all P = true := by
  refine List.all_eq_true.2 fun z hz => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have hk₁ : k < l.length := by simp at hk; omega
  have hk₂ : k < l'.length := by simp at hk; omega
  have := h k hk₁ hk₂
  rw [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂] at this
  rwa [List.getElem_zip]

/-- The top node of a subtree in which the first player sends, with rectangle `ρ × γ` and bits `s`,
passes `splitRows` against a node `c` one level deeper, with `m` row flags and `n` column flags,
whose rectangle is the part of `ρ × γ` on which she sends `side`. -/
private theorem splitRows_top {m n : ℕ} (s ρ : Fin m → Bool) (γ : Fin n → Bool) (ℓ : ℕ)
    (ptrs : ℕ × ℕ) (c : Node) (side : Bool) (hl : c.1.2 = ℓ + 1) (hr : c.2.1.1.length = m)
    (hc : c.2.1.2.length = n) (hρ : ∀ x : Fin m, (c.2.1.1.getD x (false, false)).1 =
      (ρ x && s x == side))
    (hγ : ∀ y : Fin n, (c.2.1.2.getD y (false, false)).1 = γ y) :
    splitRows ((2, ℓ), (List.ofFn fun x => (ρ x, s x), List.ofFn fun y => (γ y, false)), ptrs) c
      side = true := by
  simp only [splitRows, hl, List.length_ofFn, hr, hc, decide_true, Bool.true_and,
    Bool.and_eq_true]
  refine ⟨all_zip_of_getD (false, false) (false, false) fun k hk _ => ?_,
    all_zip_of_getD (false, false) (false, false) fun k hk _ => ?_⟩
  · rw [List.length_ofFn] at hk
    have h₁ := hρ ⟨k, hk⟩
    simp only at h₁ ⊢
    rw [h₁, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    simp
  · rw [List.length_ofFn] at hk
    have h₁ := hγ ⟨k, hk⟩
    simp only at h₁ ⊢
    rw [h₁, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    simp

/-- The top node of a subtree in which the second player sends, with rectangle `ρ × γ` and bits
`s`, passes `splitCols` against a node `c` one level deeper, with `m` row flags and `n` column
flags, whose rectangle is the part of `ρ × γ` on which he sends `side`. -/
private theorem splitCols_top {m n : ℕ} (ρ : Fin m → Bool) (s γ : Fin n → Bool) (ℓ : ℕ)
    (ptrs : ℕ × ℕ) (c : Node) (side : Bool) (hl : c.1.2 = ℓ + 1) (hr : c.2.1.1.length = m)
    (hc : c.2.1.2.length = n) (hρ : ∀ x : Fin m, (c.2.1.1.getD x (false, false)).1 = ρ x)
    (hγ : ∀ y : Fin n, (c.2.1.2.getD y (false, false)).1 = (γ y && s y == side)) :
    splitCols ((3, ℓ), (List.ofFn fun x => (ρ x, false), List.ofFn fun y => (γ y, s y)), ptrs) c
      side = true := by
  simp only [splitCols, hl, List.length_ofFn, hr, hc, decide_true, Bool.true_and,
    Bool.and_eq_true]
  refine ⟨all_zip_of_getD (false, false) (false, false) fun k hk _ => ?_,
    all_zip_of_getD (false, false) (false, false) fun k hk _ => ?_⟩
  · rw [List.length_ofFn] at hk
    have h₁ := hρ ⟨k, hk⟩
    simp only at h₁ ⊢
    rw [h₁, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    simp
  · rw [List.length_ofFn] at hk
    have h₁ := hγ ⟨k, hk⟩
    simp only at h₁ ⊢
    rw [h₁, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    simp

/-- **The preorder nodes pass the local test.** For an instance whose rows all have as many entries
as it has columns, let `L` contain the nodes of the subtree `t` from position `o` on. If the levels
below `ℓ` leave room for the depth of `t` and `t` outputs the entries of the rectangle `ρ × γ`,
each of these nodes passes `nodeOk`. -/
private theorem flat_ok {i : CommunicationComplexityInstance} (hW : ∀ row ∈ i.2.1, row.length = i.1)
    {L : List Node} (t : Protocol i.2.1.length i.1) :
    ∀ (ρ : Fin i.2.1.length → Bool) (γ : Fin i.1 → Bool) (ℓ o : ℕ),
      (∃ pre post, L = pre ++ flat t ρ γ ℓ o ++ post ∧ pre.length = o) →
      ℓ + t.depth ≤ i.2.2 →
      (∀ x y, ρ x = true → γ y = true → t.eval x y = entry i x y) →
      ∀ v ∈ flat t ρ γ ℓ o, nodeOk i L v = true := by
  induction t with
  | output b => ?_
  | alice s p q ihp ihq => ?_
  | bob s p q ihp ihq => ?_
  · -- A leaf: its rectangle contains only its output.
    intro ρ γ ℓ o _ _ he v hv
    simp only [flat, List.mem_singleton] at hv
    subst hv
    have hleaf : leafOk i.2.1 (top (.output b) ρ γ ℓ o) b = true := by
      simp only [leafOk, top, List.length_ofFn, decide_true, Bool.true_and, List.all_eq_true]
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      simp only [List.getElem_zip, List.getElem_ofFn, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      by_cases hρ : ρ ⟨k, by simpa using hk⟩
      · right
        have hrow := hW _ (List.getElem_mem (show k < i.2.1.length by simpa using hk))
        refine ⟨by simpa using hrow, fun w hw => ?_⟩
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hw
        simp only [List.getElem_zip, List.getElem_ofFn, beq_iff_eq]
        by_cases hγ : γ ⟨l, by simpa [hrow] using hl⟩
        · right
          have := he ⟨k, by simpa using hk⟩ ⟨l, by simpa [hrow] using hl⟩ hρ hγ
          simp only [Protocol.eval, entry, List.get_eq_getElem] at this
          rw [this, List.getD_eq_getElem]
        · left
          simpa using hγ
      · left
        simpa using hρ
    cases b
    · simp only [top, Bool.false_eq_true, ↓reduceIte] at hleaf ⊢
      simp [nodeOk, hleaf]
    · simp only [top, ↓reduceIte] at hleaf ⊢
      simp [nodeOk, hleaf]
  · -- The first player sends: the top node splits the rows, then the two subtrees.
    intro ρ γ ℓ o ⟨pre, post, hL, hpre⟩ hd he v hv
    have hdp : ℓ + 1 + p.depth ≤ i.2.2 := by simp only [Protocol.depth] at hd; omega
    have hdq : ℓ + 1 + q.depth ≤ i.2.2 := by simp only [Protocol.depth] at hd; omega
    simp only [flat, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · obtain ⟨rp, hrp⟩ := flat_eq_cons p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1)
      obtain ⟨rq, hrq⟩ := flat_eq_cons q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p)
      have hLen : L.length = o + 1 + nodes p + nodes q + post.length := by
        rw [hL]
        simp only [flat, List.length_append, List.length_cons, length_flat, hpre]
        omega
      have hc₀ : nodeAt L (o + 1) = top p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1) := by
        have := nodeAt_append (L := L) (pre := pre ++ [top (.alice s p q) ρ γ ℓ o])
          (v := top p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1))
          (post := rp ++ flat q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p) ++ post)
          (by rw [hL]; simp [flat, hrp])
        simpa [hpre] using this
      have hc₁ : nodeAt L (o + 1 + nodes p) =
          top q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p) := by
        have := nodeAt_append (L := L)
          (pre := pre ++ top (.alice s p q) ρ γ ℓ o ::
            flat p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1))
          (v := top q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p)) (post := rq ++ post)
          (by rw [hL]; simp [flat, hrq])
        rwa [show (pre ++ top (.alice s p q) ρ γ ℓ o ::
          flat p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1)).length = o + 1 + nodes p by
            simp [hpre, length_flat]; omega] at this
      have hp := top_fields p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1)
      have hq := top_fields q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p)
      have hnp := nodes_pos p
      have hnq := nodes_pos q
      have hin : innerOk i.2.2 L (top (.alice s p q) ρ γ ℓ o) splitRows = true := by
        simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simp only [top, Protocol.depth] at hd ⊢
          omega
        · simp only [top]
          omega
        · simp only [top]
          omega
        · rw [show (top (.alice s p q) ρ γ ℓ o).2.2.1 = o + 1 from rfl, hc₀]
          exact splitRows_top s ρ γ ℓ _ _ false hp.1 hp.2.1 hp.2.2.1
            (fun x => by rw [hp.2.2.2.1 x]; cases s x <;> simp) hp.2.2.2.2
        · rw [show (top (.alice s p q) ρ γ ℓ o).2.2.2 = o + 1 + nodes p from rfl, hc₁]
          exact splitRows_top s ρ γ ℓ _ _ true hq.1 hq.2.1 hq.2.2.1
            (fun x => by rw [hq.2.2.2.1 x]; cases s x <;> simp) hq.2.2.2.2
      have hk : (top (.alice s p q) ρ γ ℓ o).1.1 = 2 := rfl
      have hv := top_fields (.alice s p q) ρ γ ℓ o
      simp [nodeOk, hk, hv.2.1, hv.2.2.1, hin]
    · exact ihp _ γ (ℓ + 1) (o + 1)
        ⟨pre ++ [top (.alice s p q) ρ γ ℓ o],
          flat q (fun x => ρ x && s x) γ (ℓ + 1) (o + 1 + nodes p) ++ post,
          by rw [hL]; simp [flat], by simp [hpre]⟩ hdp
        (fun x y hx hy => by
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
          rw [← he x y hx.1 hy]
          simp [Protocol.eval, hx.2]) v hv
    · exact ihq _ γ (ℓ + 1) (o + 1 + nodes p)
        ⟨pre ++ top (.alice s p q) ρ γ ℓ o :: flat p (fun x => ρ x && !s x) γ (ℓ + 1) (o + 1),
          post, by rw [hL]; simp [flat], by simp [hpre, length_flat]; omega⟩ hdq
        (fun x y hx hy => by
          simp only [Bool.and_eq_true] at hx
          rw [← he x y hx.1 hy]
          simp [Protocol.eval, hx.2]) v hv
  · -- The second player sends: the top node splits the columns, then the two subtrees.
    intro ρ γ ℓ o ⟨pre, post, hL, hpre⟩ hd he v hv
    have hdp : ℓ + 1 + p.depth ≤ i.2.2 := by simp only [Protocol.depth] at hd; omega
    have hdq : ℓ + 1 + q.depth ≤ i.2.2 := by simp only [Protocol.depth] at hd; omega
    simp only [flat, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · obtain ⟨rp, hrp⟩ := flat_eq_cons p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1)
      obtain ⟨rq, hrq⟩ := flat_eq_cons q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p)
      have hLen : L.length = o + 1 + nodes p + nodes q + post.length := by
        rw [hL]
        simp only [flat, List.length_append, List.length_cons, length_flat, hpre]
        omega
      have hc₀ : nodeAt L (o + 1) = top p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1) := by
        have := nodeAt_append (L := L) (pre := pre ++ [top (.bob s p q) ρ γ ℓ o])
          (v := top p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1))
          (post := rp ++ flat q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p) ++ post)
          (by rw [hL]; simp [flat, hrp])
        simpa [hpre] using this
      have hc₁ : nodeAt L (o + 1 + nodes p) =
          top q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p) := by
        have := nodeAt_append (L := L)
          (pre := pre ++ top (.bob s p q) ρ γ ℓ o ::
            flat p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1))
          (v := top q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p)) (post := rq ++ post)
          (by rw [hL]; simp [flat, hrq])
        rwa [show (pre ++ top (.bob s p q) ρ γ ℓ o ::
          flat p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1)).length = o + 1 + nodes p by
            simp [hpre, length_flat]; omega] at this
      have hp := top_fields p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1)
      have hq := top_fields q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p)
      have hnp := nodes_pos p
      have hnq := nodes_pos q
      have hin : innerOk i.2.2 L (top (.bob s p q) ρ γ ℓ o) splitCols = true := by
        simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simp only [top, Protocol.depth] at hd ⊢
          omega
        · simp only [top]
          omega
        · simp only [top]
          omega
        · rw [show (top (.bob s p q) ρ γ ℓ o).2.2.1 = o + 1 from rfl, hc₀]
          exact splitCols_top ρ s γ ℓ _ _ false hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
            (fun y => by rw [hp.2.2.2.2 y]; cases s y <;> simp)
        · rw [show (top (.bob s p q) ρ γ ℓ o).2.2.2 = o + 1 + nodes p from rfl, hc₁]
          exact splitCols_top ρ s γ ℓ _ _ true hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1
            (fun y => by rw [hq.2.2.2.2 y]; cases s y <;> simp)
      have hk : (top (.bob s p q) ρ γ ℓ o).1.1 = 3 := rfl
      have hv := top_fields (.bob s p q) ρ γ ℓ o
      simp [nodeOk, hk, hv.2.1, hv.2.2.1, hin]
    · exact ihp ρ _ (ℓ + 1) (o + 1)
        ⟨pre ++ [top (.bob s p q) ρ γ ℓ o],
          flat q ρ (fun y => γ y && s y) (ℓ + 1) (o + 1 + nodes p) ++ post,
          by rw [hL]; simp [flat], by simp [hpre]⟩ hdp
        (fun x y hx hy => by
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hy
          rw [← he x y hx hy.1]
          simp [Protocol.eval, hy.2]) v hv
    · exact ihq ρ _ (ℓ + 1) (o + 1 + nodes p)
        ⟨pre ++ top (.bob s p q) ρ γ ℓ o :: flat p ρ (fun y => γ y && !s y) (ℓ + 1) (o + 1),
          post, by rw [hL]; simp [flat], by simp [hpre, length_flat]; omega⟩ hdq
        (fun x y hx hy => by
          simp only [Bool.and_eq_true] at hy
          rw [← he x y hx hy.1]
          simp [Protocol.eval, hy.2]) v hv

/-- For a well-formed instance, the preorder nodes of a protocol of depth at most `K` that outputs
every entry pass the check. -/
private theorem check_flat {i : CommunicationComplexityInstance} (hW : WellFormed i)
    (t : Protocol i.2.1.length i.1) (hd : t.depth ≤ i.2.2)
    (he : ∀ x y, t.eval x y = entry i x y) :
    check i (flat t (fun _ => true) (fun _ => true) 0 0) = true := by
  obtain ⟨hrows, hK⟩ := hW
  obtain ⟨rest, hrest⟩ := flat_eq_cons t (fun _ => true) (fun _ => true) 0 0
  have ht := top_fields t (fun _ => true) (fun _ => true) 0 0
  have hok := flat_ok hrows (L := flat t (fun _ => true) (fun _ => true) 0 0) t
    (fun _ => true) (fun _ => true) 0 0 ⟨[], [], by simp, rfl⟩ (by omega) fun x y _ _ => he x y
  have h0 : nodeAt (flat t (fun _ => true) (fun _ => true) 0 0) 0 =
      top t (fun _ => true) (fun _ => true) 0 0 := by
    rw [hrest]
    rfl
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hrows, hK⟩, Or.inr ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hok⟩⟩
  · rw [hrest]
    simp
  · rw [h0]
    exact ht.1
  · intro z hz
    rw [h0] at hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have := ht.2.2.2.1 ⟨k, by omega⟩
    rwa [List.getD_eq_getElem _ _ hk] at this
  · intro z hz
    rw [h0] at hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have := ht.2.2.2.2 ⟨k, by omega⟩
    rwa [List.getD_eq_getElem _ _ hk] at this

/-! ### A protocol with few nodes -/

/-- A protocol of `MathlibExt.Computability.CommunicationComplexity.Protocol` on `Fin m` and
`Fin n`, read as a protocol of the definitions. -/
private def ofDet {m n : ℕ} :
    MathlibExt.Computability.CommunicationComplexity.Protocol (Fin m) (Fin n) → Protocol m n
  | .output b => .output b
  | .alice f p q => .alice f (ofDet p) (ofDet q)
  | .bob g p q => .bob g (ofDet p) (ofDet q)

private theorem eval_ofDet {m n : ℕ}
    (t : MathlibExt.Computability.CommunicationComplexity.Protocol (Fin m) (Fin n)) (x : Fin m)
    (y : Fin n) : (ofDet t).eval x y = t.eval x y := by
  induction t with
  | output => rfl
  | alice f p q ihp ihq =>
    simp only [ofDet, Protocol.eval,
      MathlibExt.Computability.CommunicationComplexity.Protocol.eval, ihp, ihq]
  | bob g p q ihp ihq =>
    simp only [ofDet, Protocol.eval,
      MathlibExt.Computability.CommunicationComplexity.Protocol.eval, ihp, ihq]

private theorem depth_ofDet {m n : ℕ}
    (t : MathlibExt.Computability.CommunicationComplexity.Protocol (Fin m) (Fin n)) :
    (ofDet t).depth = t.depth := by
  induction t with
  | output => rfl
  | alice f p q ihp ihq =>
    simp only [ofDet, Protocol.depth,
      MathlibExt.Computability.CommunicationComplexity.Protocol.depth, ihp, ihq]
  | bob g p q ihp ihq =>
    simp only [ofDet, Protocol.depth,
      MathlibExt.Computability.CommunicationComplexity.Protocol.depth, ihp, ihq]

/-- The first player sends the binary digits of her row, then the second player sends the entry
of the matrix in that row and his column. -/
private def indexProtocol (i : CommunicationComplexityInstance) : Protocol i.2.1.length i.1 :=
  ofDet (MathlibExt.Computability.CommunicationComplexity.Protocol.aliceSends i.2.1.length.size
    (Cslib.QueryModel.binaryEnc i.2.1.length.size) fun msg =>
      .bob (fun y => decide (∃ x, Cslib.QueryModel.binaryEnc _ x = msg ∧ entry i x y = true))
        (.output false) (.output true))

private theorem eval_indexProtocol (i : CommunicationComplexityInstance) (x : Fin i.2.1.length)
    (y : Fin i.1) : (indexProtocol i).eval x y = entry i x y := by
  rw [indexProtocol, eval_ofDet,
    MathlibExt.Computability.CommunicationComplexity.Protocol.eval_aliceSends]
  simp only [MathlibExt.Computability.CommunicationComplexity.Protocol.eval]
  have hiff : (∃ x', Cslib.QueryModel.binaryEnc i.2.1.length.size x' =
      Cslib.QueryModel.binaryEnc _ x ∧ entry i x' y = true) ↔ entry i x y = true :=
    ⟨fun ⟨x', hx', he⟩ =>
      Cslib.QueryModel.binaryEnc_injective (Nat.lt_size_self _).le hx' ▸ he,
      fun he => ⟨x, rfl, he⟩⟩
  by_cases he : entry i x y = true
  · simp [hiff.2 he, he]
  · simp only [Bool.not_eq_true] at he
    simp [he, show ¬∃ x', Cslib.QueryModel.binaryEnc i.2.1.length.size x' =
      Cslib.QueryModel.binaryEnc _ x ∧ entry i x' y = true
      from fun h => by simp [hiff.1 h] at he]

private theorem depth_indexProtocol (i : CommunicationComplexityInstance) :
    (indexProtocol i).depth ≤ i.2.1.length.size + 1 := by
  rw [indexProtocol, depth_ofDet]
  exact MathlibExt.Computability.CommunicationComplexity.Protocol.depth_aliceSends_le _ _ _
    fun _ => by simp [MathlibExt.Computability.CommunicationComplexity.Protocol.depth]

/-- The protocol `P` if `K ≤ m.size`, for `m` the number of rows, and otherwise the protocol in
which the first player sends her row. When `P` has depth at most `K` and outputs every entry, it
has depth at most `K` and at most `m.size + 1` and outputs every entry (`small_spec`). -/
private def small (i : CommunicationComplexityInstance) (P : Protocol i.2.1.length i.1) :
    Protocol i.2.1.length i.1 :=
  if i.2.2 ≤ i.2.1.length.size then P else indexProtocol i

private theorem small_spec {i : CommunicationComplexityInstance} {P : Protocol i.2.1.length i.1}
    (hd : P.depth ≤ i.2.2) (he : ∀ x y, P.eval x y = entry i x y) :
    (small i P).depth ≤ i.2.2 ∧ (small i P).depth ≤ i.2.1.length.size + 1 ∧
      ∀ x y, (small i P).eval x y = entry i x y := by
  unfold small
  split_ifs with h
  · exact ⟨hd, by omega, he⟩
  · have := depth_indexProtocol i
    exact ⟨by omega, this, eval_indexProtocol i⟩

/-- The certificate of a feasible instance: no nodes if the matrix has no rows, and otherwise the
preorder nodes of `small i P`. -/
private def certificateOf (i : CommunicationComplexityInstance) (P : Protocol i.2.1.length i.1) :
    List Node :=
  if i.2.1.length = 0 then [] else flat (small i P) (fun _ => true) (fun _ => true) 0 0

/-- For a well-formed instance, the certificate of a protocol of depth at most `K` that outputs
every entry passes the check. -/
private theorem check_complete {i : CommunicationComplexityInstance} (hW : WellFormed i)
    {P : Protocol i.2.1.length i.1} (hd : P.depth ≤ i.2.2)
    (he : ∀ x y, P.eval x y = entry i x y) : check i (certificateOf i P) = true := by
  unfold certificateOf
  split_ifs with h0
  · obtain ⟨hrows, hK⟩ := hW
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hrows, hK⟩, Or.inl h0⟩
  · obtain ⟨h₁, -, h₃⟩ := small_spec hd he
    exact check_flat hW _ h₁ h₃

/-! ### Reading the check on bit strings -/

/-- The raw node `s` has kind `k`. -/
private def isKind (k : ℕ) (s : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame s)) = decodeNat (encodeNat k))

/-- The level of a raw node. -/
private def levelR (s : List Bool) : List Bool := afterFrame (firstFrame s)

/-- The row flags of a raw node. -/
private def rowsR (s : List Bool) : List Bool := firstFrame (firstFrame (afterFrame s))

/-- The column flags of a raw node. -/
private def colsR (s : List Bool) : List Bool := afterFrame (firstFrame (afterFrame s))

/-- The child of a raw node on the side `side`. -/
private def childR (side : Bool) (s : List Bool) : List Bool :=
  (if side then afterFrame else firstFrame) (afterFrame (afterFrame s))

/-- The flag of a raw pair of Booleans. -/
private def flagR (p : List Bool) : Bool := (firstFrame p).headD false

/-- The bit of a raw pair of Booleans. -/
private def bitR (p : List Bool) : Bool := (afterFrame p).headD false

private theorem node_fields {s : List Bool} {v : Node} (h : bitDecode s = some v) :
    bitDecode (firstFrame (firstFrame s)) = some v.1.1 ∧ bitDecode (levelR s) = some v.1.2 ∧
      bitDecode (rowsR s) = some v.2.1.1 ∧ bitDecode (colsR s) = some v.2.1.2 ∧
      bitDecode (childR false s) = some v.2.2.1 ∧ bitDecode (childR true s) = some v.2.2.2 := by
  have top := decode_pair_fields h
  have rest := decode_pair_fields top.2
  exact ⟨(decode_pair_fields top.1).1, (decode_pair_fields top.1).2,
    (decode_pair_fields rest.1).1, (decode_pair_fields rest.1).2,
    (decode_pair_fields rest.2).1, (decode_pair_fields rest.2).2⟩

private theorem flagR_bitR {p : List Bool} {q : Bool × Bool} (h : bitDecode p = some q) :
    flagR p = q.1 ∧ bitR p = q.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (b := q.2) (a := q.1) h
  simp [flagR, bitR, bool_eq_of_decode h₁, bool_eq_of_decode h₂]

/-- The leaf test on raw rows `X`, a raw node `s` and a raw output `b`. -/
private def leafR (X s b : List Bool) : Bool :=
  all2 (fun c row fl => !flagR fl ||
      all2 (fun b e cf => !flagR cf || (e.headD false == b.headD false)) (afterFrame c) row
        (firstFrame c))
    (delimit (colsR s) ++ b) X (rowsR s)

private theorem leafR_eq {X s : List Bool} {rows : List (List Bool)} {v : Node}
    (hX : bitDecode X = some rows) (hs : bitDecode s = some v) (b : Bool) :
    leafR X s [b] = leafOk rows v b := by
  obtain ⟨-, -, hr, hc, -, -⟩ := node_fields hs
  refine all2_decode (Q := fun row fl => !fl.1 || (decide (row.length = v.2.1.2.length) &&
    (row.zip v.2.1.2).all fun w => !w.2.1 || w.1 == b)) hX hr fun x y a q hx hy => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, (flagR_bitR hy).1]
  rw [all2_decode (Q := fun e cf => !cf.1 || e == b) hx hc fun e cf a' q' he hcf => by
    simp [(flagR_bitR hcf).1, bool_eq_of_decode he]]

/-- The child test `splitRows` on a raw node `s`, a raw child `c` and a raw side `d`. -/
private def splitRowsR (s c d : List Bool) : Bool :=
  decide (decodeNat (levelR c) = decodeNat (encodeNat (decodeNat (levelR s) +
      decodeNat (encodeNat 1)))) &&
    all2 (fun d vp cp => flagR cp == (flagR vp && bitR vp == d.headD false)) d (rowsR s)
      (rowsR c) &&
    all2 (fun _ vp cp => flagR cp == flagR vp) [] (colsR s) (colsR c)

/-- The child test `splitCols` on a raw node `s`, a raw child `c` and a raw side `d`. -/
private def splitColsR (s c d : List Bool) : Bool :=
  decide (decodeNat (levelR c) = decodeNat (encodeNat (decodeNat (levelR s) +
      decodeNat (encodeNat 1)))) &&
    all2 (fun _ vp cp => flagR cp == flagR vp) [] (rowsR s) (rowsR c) &&
    all2 (fun d vp cp => flagR cp == (flagR vp && bitR vp == d.headD false)) d (colsR s)
      (colsR c)

private theorem splitRowsR_eq {s c : List Bool} {v u : Node} (hs : bitDecode s = some v)
    (hc : bitDecode c = some u) (side : Bool) : splitRowsR s c [side] = splitRows v u side := by
  obtain ⟨-, hl, hr, hcol, -, -⟩ := node_fields hs
  obtain ⟨-, hl', hr', hcol', -, -⟩ := node_fields hc
  have hrows := all2_decode (P := fun d vp cp => flagR cp == (flagR vp && bitR vp == d.headD false))
    (Q := fun (p q : Bool × Bool) => q.1 == (p.1 && p.2 == side)) (c := [side]) hr hr'
    fun x y a b hx hy => by simp [(flagR_bitR hx).1, (flagR_bitR hx).2, (flagR_bitR hy).1]
  have hcols := all2_decode (P := fun _ vp cp => flagR cp == flagR vp)
    (Q := fun (p q : Bool × Bool) => q.1 == p.1) (c := []) hcol hcol'
    fun x y a b hx hy => by simp [(flagR_bitR hx).1, (flagR_bitR hy).1]
  simp only [splitRowsR, splitRows, hrows, hcols, decode_encodeNat, Option.some.inj hl,
    Option.some.inj hl']

private theorem splitColsR_eq {s c : List Bool} {v u : Node} (hs : bitDecode s = some v)
    (hc : bitDecode c = some u) (side : Bool) : splitColsR s c [side] = splitCols v u side := by
  obtain ⟨-, hl, hr, hcol, -, -⟩ := node_fields hs
  obtain ⟨-, hl', hr', hcol', -, -⟩ := node_fields hc
  have hrows := all2_decode (P := fun _ vp cp => flagR cp == flagR vp)
    (Q := fun (p q : Bool × Bool) => q.1 == p.1) (c := []) hr hr'
    fun x y a b hx hy => by simp [(flagR_bitR hx).1, (flagR_bitR hy).1]
  have hcols := all2_decode (P := fun d vp cp => flagR cp == (flagR vp && bitR vp == d.headD false))
    (Q := fun (p q : Bool × Bool) => q.1 == (p.1 && p.2 == side)) (c := [side]) hcol hcol'
    fun x y a b hx hy => by simp [(flagR_bitR hx).1, (flagR_bitR hx).2, (flagR_bitR hy).1]
  simp only [splitColsR, splitCols, hrows, hcols, decode_encodeNat, Option.some.inj hl,
    Option.some.inj hl']

/-- The inner test on a raw bound `K`, raw nodes `w` and a raw node `s`, with a raw child test. -/
private def innerR (K w s : List Bool) (split : List Bool → List Bool → List Bool → Bool) : Bool :=
  decide (decodeNat (levelR s) < decodeNat K) && frameLt (childR false s) w &&
    frameLt (childR true s) w && split s (frameAt (childR false s) w) [false] &&
    split s (frameAt (childR true s) w) [true]

private theorem innerR_eq {K w s : List Bool} {k : ℕ} {L : List Node} {v : Node}
    (hK : bitDecode K = some k) (hw : bitDecode w = some L) (hs : bitDecode s = some v)
    {splitR : List Bool → List Bool → List Bool → Bool} {split : Node → Node → Bool → Bool}
    (hsplit : ∀ c u, bitDecode c = some u → ∀ side, splitR s c [side] = split v u side) :
    innerR K w s splitR = innerOk k L v split := by
  obtain ⟨-, hl, -, -, h₀, h₁⟩ := node_fields hs
  have hlt₀ := frameLt_decode hw (childR false s)
  have hlt₁ := frameLt_decode hw (childR true s)
  rw [Option.some.inj h₀] at hlt₀
  rw [Option.some.inj h₁] at hlt₁
  unfold innerR innerOk
  rw [hlt₀, hlt₁, Option.some.inj hl, Option.some.inj hK]
  by_cases hc₀ : v.2.2.1 < L.length
  · by_cases hc₁ : v.2.2.2 < L.length
    · have hd₀ := frameAt_decode hw (j := childR false s) (by rw [Option.some.inj h₀]; exact hc₀)
      have hd₁ := frameAt_decode hw (j := childR true s) (by rw [Option.some.inj h₁]; exact hc₁)
      rw [hsplit _ _ hd₀, hsplit _ _ hd₁]
      simp only [Option.some.inj h₀, Option.some.inj h₁, nodeAt, List.getD_eq_getElem _ _ hc₀,
        List.getD_eq_getElem _ _ hc₁]
    · simp [hc₁]
  · simp [hc₀]

/-- The local test on a raw context `ctx` (the raw instance, then the raw nodes) and a raw
node `s`. -/
private def nodeR (ctx s : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (rowsR s) (firstFrame (afterFrame (firstFrame ctx))) &&
    frameCountEq (firstFrame (firstFrame ctx)) (colsR s) &&
    (isKind 0 s &&
        leafR (firstFrame (afterFrame (firstFrame ctx))) s [false] ||
      isKind 1 s &&
        leafR (firstFrame (afterFrame (firstFrame ctx))) s [true] ||
      isKind 2 s &&
        innerR (afterFrame (afterFrame (firstFrame ctx))) (afterFrame ctx) s splitRowsR ||
      isKind 3 s &&
        innerR (afterFrame (afterFrame (firstFrame ctx))) (afterFrame ctx) s splitColsR)

private theorem nodeR_eq {x w s : List Bool} {i : CommunicationComplexityInstance}
    {L : List Node} {v : Node} (hx : bitDecode x = some i) (hw : bitDecode w = some L)
    (hs : bitDecode s = some v) : nodeR (delimit x ++ w) s = nodeOk i L v := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hX, hK⟩ := decode_pair_fields hrest
  obtain ⟨hk, -, hr, hc, -, -⟩ := node_fields hs
  have hlen := all2_decode (P := fun _ _ _ => true) (Q := fun (_ : Bool × Bool) (_ : List Bool) =>
    true) (c := []) hr hX fun _ _ _ _ _ _ => rfl
  have htrue : ((v.2.1.1.zip i.2.1).all fun _ => true) = true :=
    List.all_eq_true.2 fun _ _ => rfl
  simp only [nodeR, nodeOk, isKind, firstFrame_delimit, afterFrame_delimit, hlen, htrue,
    Bool.and_true, frameCountEq_decode hc, Option.some.inj hn, decode_encodeNat,
    Option.some.inj hk, leafR_eq hX hs, innerR_eq hK hw hs fun c u hcu => splitRowsR_eq hs hcu,
    innerR_eq hK hw hs fun c u hcu => splitColsR_eq hs hcu]

/-- The verifier: both bit strings decode, and the check passes on the raw input. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CommunicationComplexityInstance) q.1).isSome &&
    (bitDecode (α := List Node) q.2).isSome &&
    (allF (fun n row => frameCountEq n row) (firstFrame q.1) (firstFrame (afterFrame q.1)) &&
      decide (decodeNat (encodeNat 0) < decodeNat (afterFrame (afterFrame q.1))) &&
      (frameCountEq (encodeNat 0) (firstFrame (afterFrame q.1)) ||
        frameLt (encodeNat 0) q.2 &&
          decide (decodeNat (levelR (frameAt (encodeNat 0) q.2)) = decodeNat (encodeNat 0)) &&
          allF (fun _ p => flagR p) [] (rowsR (frameAt (encodeNat 0) q.2)) &&
          allF (fun _ p => flagR p) [] (colsR (frameAt (encodeNat 0) q.2)) &&
          allF nodeR (delimit q.1 ++ q.2) q.2))

/-- On decoded inputs the verifier is the check. -/
private theorem verify_eq {x w : List Bool} {i : CommunicationComplexityInstance}
    {L : List Node} (hx : bitDecode x = some i) (hw : bitDecode w = some L) :
    verify (x, w) = check i L := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hX, hK⟩ := decode_pair_fields hrest
  have hwf : allF (fun n row => frameCountEq n row) (firstFrame x) (firstFrame (afterFrame x)) =
      i.2.1.all fun row => decide (row.length = i.1) :=
    allF_decode hX fun r row hr => by rw [frameCountEq_decode hr, Option.some.inj hn]
  have hnodes : allF nodeR (delimit x ++ w) w = L.all (nodeOk i L) :=
    allF_decode hw fun s v hs => nodeR_eq hx hw hs
  have hroot : (frameLt (encodeNat 0) w &&
      decide (decodeNat (levelR (frameAt (encodeNat 0) w)) = 0) &&
      allF (fun _ p => flagR p) [] (rowsR (frameAt (encodeNat 0) w)) &&
      allF (fun _ p => flagR p) [] (colsR (frameAt (encodeNat 0) w))) =
      (decide (0 < L.length) && decide ((nodeAt L 0).1.2 = 0) &&
        (nodeAt L 0).2.1.1.all (·.1) && (nodeAt L 0).2.1.2.all (·.1)) := by
    rw [frameLt_decode hw, decode_encodeNat]
    rcases L with _ | ⟨v₀, L'⟩
    · simp
    · have h₀ := frameAt_decode hw (j := encodeNat 0) (by simp [decode_encodeNat])
      simp only [decode_encodeNat, List.getElem_cons_zero] at h₀
      obtain ⟨-, hl, hr, hc, -, -⟩ := node_fields h₀
      rw [allF_decode (Q := fun (q : Bool × Bool) => q.1) hr fun p q hp => (flagR_bitR hp).1,
        allF_decode (Q := fun (q : Bool × Bool) => q.1) hc fun p q hp => (flagR_bitR hp).1]
      simp [nodeAt, Option.some.inj hl]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hwf, decode_encodeNat,
    Option.some.inj hK, frameCountEq_decode hX, hnodes, check]
  rw [← hroot]

/-! ### Polynomial time -/

section Poly

variable {f g h : List Bool → List Bool}

private theorem polyFlagR (hf : IsPolyTime f) : IsPolyTime fun s => flagR (f s) :=
  polyHead (hf.comp polyFirstFrame)

private theorem polyBitR (hf : IsPolyTime f) : IsPolyTime fun s => bitR (f s) :=
  polyHead (hf.comp polyAfterFrame)

private theorem polyLevelR (hf : IsPolyTime f) : IsPolyTime fun s => levelR (f s) :=
  (hf.comp polyFirstFrame).comp polyAfterFrame

private theorem polyRowsR (hf : IsPolyTime f) : IsPolyTime fun s => rowsR (f s) :=
  ((hf.comp polyAfterFrame).comp polyFirstFrame).comp polyFirstFrame

private theorem polyColsR (hf : IsPolyTime f) : IsPolyTime fun s => colsR (f s) :=
  ((hf.comp polyAfterFrame).comp polyFirstFrame).comp polyAfterFrame

private theorem polyLeafR (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime fun s => leafR (f s) (g s) (h s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hin : IsPolyTime fun t => !flagR (afterFrame (afterFrame t)) ||
      ((firstFrame (afterFrame t)).headD false == (firstFrame t).headD false) :=
    combine Bool.or (polyNotB (polyFlagR (A.comp A)))
      (combine (· == ·) (polyHead (A.comp F)) (polyHead F))
  have hout : IsPolyTime fun t => !flagR (afterFrame (afterFrame t)) ||
      all2 (fun b e cf => !flagR cf || (e.headD false == b.headD false))
        (afterFrame (firstFrame t)) (firstFrame (afterFrame t)) (firstFrame (firstFrame t)) :=
    combine Bool.or (polyNotB (polyFlagR (A.comp A)))
      (polyAll2 hin (F.comp A) (A.comp F) (F.comp F))
  exact polyAll2 hout (polyPack (polyColsR hg) hh) hf (polyRowsR hg)

private theorem polySplitRowsR (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime fun s => splitRowsR (f s) (g s) (h s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hrows : IsPolyTime fun t => flagR (afterFrame (afterFrame t)) ==
      (flagR (firstFrame (afterFrame t)) && bitR (firstFrame (afterFrame t)) ==
        (firstFrame t).headD false) :=
    combine (· == ·) (polyFlagR (A.comp A)) (combine Bool.and (polyFlagR (A.comp F))
      (combine (· == ·) (polyBitR (A.comp F)) (polyHead F)))
  have hcols : IsPolyTime fun t => flagR (afterFrame (afterFrame t)) ==
      flagR (firstFrame (afterFrame t)) :=
    combine (· == ·) (polyFlagR (A.comp A)) (polyFlagR (A.comp F))
  exact combine Bool.and (combine Bool.and
    (polyNatEq (polyLevelR hg) (polyEncodeAdd (polyLevelR hf) (polyConst (encodeNat 1))))
    (polyAll2 hrows hh (polyRowsR hf) (polyRowsR hg)))
    (polyAll2 hcols (polyConst []) (polyColsR hf) (polyColsR hg))

private theorem polySplitColsR (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime fun s => splitColsR (f s) (g s) (h s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hcols : IsPolyTime fun t => flagR (afterFrame (afterFrame t)) ==
      (flagR (firstFrame (afterFrame t)) && bitR (firstFrame (afterFrame t)) ==
        (firstFrame t).headD false) :=
    combine (· == ·) (polyFlagR (A.comp A)) (combine Bool.and (polyFlagR (A.comp F))
      (combine (· == ·) (polyBitR (A.comp F)) (polyHead F)))
  have hrows : IsPolyTime fun t => flagR (afterFrame (afterFrame t)) ==
      flagR (firstFrame (afterFrame t)) :=
    combine (· == ·) (polyFlagR (A.comp A)) (polyFlagR (A.comp F))
  exact combine Bool.and (combine Bool.and
    (polyNatEq (polyLevelR hg) (polyEncodeAdd (polyLevelR hf) (polyConst (encodeNat 1))))
    (polyAll2 hrows (polyConst []) (polyRowsR hf) (polyRowsR hg)))
    (polyAll2 hcols hh (polyColsR hf) (polyColsR hg))

private theorem polyInnerR {split : List Bool → List Bool → List Bool → Bool}
    (hsplit : ∀ {a b c : List Bool → List Bool}, IsPolyTime a → IsPolyTime b → IsPolyTime c →
      IsPolyTime fun s => split (a s) (b s) (c s))
    {K w v : List Bool → List Bool} (hK : IsPolyTime K) (hw : IsPolyTime w)
    (hv : IsPolyTime v) : IsPolyTime fun s => innerR (K s) (w s) (v s) split := by
  have h₀ : IsPolyTime fun s => childR false (v s) :=
    ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have h₁ : IsPolyTime fun s => childR true (v s) :=
    ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyLevelR hv) hK) (polyFrameLt h₀ hw)) (polyFrameLt h₁ hw))
    (hsplit hv (polyFrameAt h₀ hw) (polyConst [false])))
    (hsplit hv (polyFrameAt h₁ hw) (polyConst [true]))

private theorem polyNodeR : IsPolyTime fun t => nodeR (firstFrame t) (afterFrame t) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  -- The context `firstFrame t` holds the raw instance, then the raw nodes; the node is
  -- `afterFrame t`.
  have X := ((F.comp F).comp A).comp F
  have N := (F.comp F).comp F
  have K := ((F.comp F).comp A).comp A
  have W := F.comp A
  have yes := (polyConst []).comp polyIsEmpty
  have hk (k : ℕ) : IsPolyTime fun t => isKind k (afterFrame t) :=
    polyNatEq ((A.comp F).comp F) (polyConst (encodeNat k))
  exact combine Bool.and (combine Bool.and
    (polyAll2 (P := fun _ _ _ => true) yes (polyConst []) (polyRowsR A) X)
    (polyFrameCountEq N (polyColsR A)))
    (combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.and (hk 0) (polyLeafR X A (polyConst [false])))
      (combine Bool.and (hk 1) (polyLeafR X A (polyConst [true]))))
      (combine Bool.and (hk 2) (polyInnerR polySplitRowsR K W A)))
      (combine Bool.and (hk 3) (polyInnerR polySplitColsR K W A)))

end Poly

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have bool := polyDecodable_bool
  have dInst : PolyDecodable CommunicationComplexityInstance :=
    polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list (polyDecodable_list bool)) nat)
  have dFlags := polyDecodable_list (polyDecodable_prod bool bool)
  have dNode : PolyDecodable Node :=
    polyDecodable_prod (polyDecodable_prod nat nat)
      (polyDecodable_prod (polyDecodable_prod dFlags dFlags) (polyDecodable_prod nat nat))
  have dCert := polyDecodable_list dNode
  -- On the encoding of a pair `(x, w)`, read `x` and `w` back from their frames.
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hx := F.comp raw
  have hw := A.comp raw
  have N := hx.comp F
  have X := (hx.comp A).comp F
  have K := (hx.comp A).comp A
  have r := polyFrameAt (polyConst (encodeNat 0)) hw
  have wf := polyAllF (P := fun n row => frameCountEq n row) (polyFrameCountEq F A) N X
  have posK := polyNatLt (polyConst (encodeNat 0)) K
  have noRows := polyFrameCountEq (polyConst (encodeNat 0)) X
  have root := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (polyConst (encodeNat 0)) hw)
    (polyNatEq (polyLevelR r) (polyConst (encodeNat 0))))
    (polyAllF (P := fun _ p => flagR p) (polyFlagR A) (polyConst []) (polyRowsR r)))
    (polyAllF (P := fun _ p => flagR p) (polyFlagR A) (polyConst []) (polyColsR r)))
    (polyAllF polyNodeR (polyPack hx hw) hw)
  have body := combine Bool.and (combine Bool.and wf posK) (combine Bool.or noRows root)
  refine polyFromRaw (combine Bool.and (combine Bool.and (dInst _ hx) (dCert _ hw)) body) ?_
  rintro ⟨x, w⟩
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### A short certificate -/

/-- The kinds, levels, flag lengths and children of the preorder nodes of a subtree. -/
private theorem flat_bounds {m n : ℕ} (t : Protocol m n) :
    ∀ (ρ : Fin m → Bool) (γ : Fin n → Bool) (ℓ o : ℕ), ∀ v ∈ flat t ρ γ ℓ o,
      v.1.1 ≤ 3 ∧ v.1.2 ≤ ℓ + t.depth ∧ v.2.1.1.length = m ∧ v.2.1.2.length = n ∧
        v.2.2.1 ≤ o + nodes t ∧ v.2.2.2 ≤ o + nodes t := by
  induction t with
  | output b =>
    intro ρ γ ℓ o v hv
    simp only [flat, List.mem_singleton] at hv
    subst hv
    cases b <;> simp [top, Protocol.depth, nodes]
  | alice s p q ihp ihq =>
    intro ρ γ ℓ o v hv
    simp only [flat, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact ⟨by simp [top], by simp [top], by simp [top], by simp [top],
        by simp only [top, nodes]; omega, by simp only [top, nodes]; omega⟩
    · have := ihp _ γ (ℓ + 1) (o + 1) v hv
      simp only [Protocol.depth, nodes]
      omega
    · have := ihq _ γ (ℓ + 1) (o + 1 + nodes p) v hv
      simp only [Protocol.depth, nodes]
      omega
  | bob s p q ihp ihq =>
    intro ρ γ ℓ o v hv
    simp only [flat, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact ⟨by simp [top], by simp [top], by simp [top], by simp [top],
        by simp only [top, nodes]; omega, by simp only [top, nodes]; omega⟩
    · have := ihp ρ _ (ℓ + 1) (o + 1) v hv
      simp only [Protocol.depth, nodes]
      omega
    · have := ihq ρ _ (ℓ + 1) (o + 1 + nodes p) v hv
      simp only [Protocol.depth, nodes]
      omega

/-- On an encoding `x` of a well-formed instance with at least one row, there are at most `|x|`
columns. -/
private theorem cols_le {x : List Bool} {i : CommunicationComplexityInstance}
    (hx : bitDecode x = some i) (hW : WellFormed i) (h0 : i.2.1.length ≠ 0) : i.1 ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, r', rfl, hq, -⟩ := decoded_pair_parts hr
  have hsum := sum_le_of_decode List.length (fun b a hb => decoded_list_length_le hb) hq
  obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil i.2.1 (by simpa using h0)
  have hle : row.length ≤ (i.2.1.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hrow)
  have hsum' : (i.2.1.map List.length).sum ≤ q.length := hsum
  rw [hW.1 row hrow] at hle
  simp only [List.length_append, length_delimit]
  omega

/-- On an encoding `x` of a well-formed instance, the certificate of a protocol of depth at most
`K` that outputs every entry has at most `1600 |x|² + 808 |x|` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : CommunicationComplexityInstance}
    (hx : bitDecode x = some i) (hW : WellFormed i) {P : Protocol i.2.1.length i.1}
    (hd : P.depth ≤ i.2.2) (he : ∀ x y, P.eval x y = entry i x y) :
    (bitEncode (certificateOf i P)).length ≤ 1600 * x.length ^ 2 + 808 * x.length := by
  unfold certificateOf
  split_ifs with h0
  · exact Nat.zero_le _
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn := cols_le hx hW h0
  obtain ⟨-, hsize, -⟩ := small_spec hd he
  -- Fewer than `8 m` nodes: `2 ^ m.size ≤ 2 m`.
  have hpow : 2 ^ i.2.1.length.size ≤ 2 * i.2.1.length := by
    have hpos : 0 < i.2.1.length.size := Nat.size_pos.mpr (by omega)
    have hlow : 2 ^ (i.2.1.length.size - 1) ≤ i.2.1.length := Nat.lt_size.1 (by omega)
    calc 2 ^ i.2.1.length.size = 2 * 2 ^ (i.2.1.length.size - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * i.2.1.length := by omega
  have hnodes : nodes (small i P) ≤ 8 * x.length := by
    have hlt := nodes_lt (small i P)
    have : 2 ^ ((small i P).depth + 1) ≤ 2 ^ (i.2.1.length.size + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (i.2.1.length.size + 2) = 4 * 2 ^ i.2.1.length.size := by ring
    omega
  have hdsize : (small i P).depth ≤ x.length + 1 := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := i.2.1.length))
    omega
  -- Every node has at most `100 |x| + 50` bits.
  have hnode : ∀ v ∈ flat (small i P) (fun _ => true) (fun _ => true) 0 0,
      (bitEncode v).length ≤ 100 * x.length + 50 := by
    intro v hv
    obtain ⟨hk, hl, hr, hc, h₀, h₁⟩ := flat_bounds (small i P) _ _ 0 0 v hv
    have hR := length_encode_list_le v.2.1.1 4 fun ⟨a, b⟩ _ => by
      cases a <;> cases b <;> decide
    have hC := length_encode_list_le v.2.1.2 4 fun ⟨a, b⟩ _ => by
      cases a <;> cases b <;> decide
    have sk : v.1.1.size ≤ 3 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
    have sl : v.1.2.size ≤ x.length + 1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have s₀ : v.2.2.1.size ≤ 8 * x.length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have s₁ : v.2.2.2.size ≤ 8 * x.length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    change (delimit (delimit (bitEncode v.1.1) ++ bitEncode v.1.2) ++
      (delimit (delimit (bitEncode v.2.1.1) ++ bitEncode v.2.1.2) ++
        (delimit (bitEncode v.2.2.1) ++ bitEncode v.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    rw [hr] at hR
    rw [hc] at hC
    nlinarith
  calc (bitEncode (flat (small i P) (fun _ => true) (fun _ => true) 0 0)).length
      ≤ (flat (small i P) (fun _ => true) (fun _ => true) 0 0).length *
          (2 * (100 * x.length + 50) + 1) := length_encode_list_le _ _ hnode
    _ ≤ 8 * x.length * (2 * (100 * x.length + 50) + 1) := by
        rw [length_flat]
        exact Nat.mul_le_mul_right _ hnodes
    _ = 1600 * x.length ^ 2 + 808 * x.length := by ring

/-- **COMMUNICATION COMPLEXITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem communicationComplexity_mem_NP :
    communicationComplexityDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 1600 * X ^ 2 + C 808 * X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CommunicationComplexityInstance) x with
  | none => simp [communicationComplexityDec, hx, verify]
  | some i =>
    simp only [communicationComplexityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hW, P, hd, he⟩
      refine ⟨bitEncode (certificateOf i P),
        by simpa using length_certificateOf_le hx hW hd he, ?_⟩
      rw [verify_eq hx (bitDecode_bitEncode _)]
      exact check_complete hW hd he
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Node) w with
      | none => simp [verify, hw] at hv
      | some L =>
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity
