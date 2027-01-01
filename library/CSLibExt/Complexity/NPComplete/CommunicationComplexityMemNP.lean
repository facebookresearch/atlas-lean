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
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.CommunicationComplexity.Deterministic

/-!
# COMMUNICATION COMPLEXITY belongs to NP

A certificate is a list of protocol nodes `((kind, level), (rows, cols), (c₀, c₁))`.
The kind is `0` or `1` for a leaf with output `false` or `true`, `2` for a node at which the first
player sends a bit, and `3` for a node at which the second player does. The row and column lists
store pairs of bits. The first bit marks membership in the node's rectangle; the second gives the
bit to send, used only on the sending player's side of an inner node. An inner node points to its
children `c₀` (bit `false`) and `c₁` (bit `true`) by their positions in the list.

The check `check i L` requires every row to have the declared number of columns and the depth
bound `K` to be positive. If there are rows, the list must start with a node at level `0` whose
rectangle is the whole matrix, and every node must pass `nodeOk`: its flag lists match the
matrix dimensions, and it passes the test for its kind. A leaf's rectangle contains only entries
equal to its output. An inner node has level below `K` and two children one level deeper, whose
rectangles are the parts of its own with bit `false` and `true` on the side of the player who sends.

* `check_sound`: a passing certificate gives a well-formed instance and a protocol of depth at
  most `K` that outputs every entry of the matrix. With no rows a single leaf suffices; otherwise
  `build` unfolds the nodes from the root.
* `check_complete`: for a well-formed instance `i` and a protocol `P` of depth at most `K` that
  outputs every entry, `certificateOf i P` passes the check. Its encoding has at most
  `1600 n² + 808 n` bits for `n` the length of the canonical encoding of `i`
  (`length_certificateOf_le`).
* `polyCheck`: the check on a decoded instance and node list is raw polynomial-time.
  `mem_NP_of_polyRaw` handles decoding and canonicalization of both inputs.
* `communicationComplexity_mem_NP`: COMMUNICATION COMPLEXITY belongs to NP.

Reused: `MathlibExt.Computability.CommunicationComplexity.Protocol.aliceSends`,
`Cslib.QueryModel.binaryEnc`, `Cslib.QueryModel.binaryEnc_injective`,
`Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le` in place of
`MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.length_encode_list_le`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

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
    split_ifs <;> simp [Protocol.depth, max_le_iff, ih]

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
    all_goals
      simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq] at hin
      omega
  · -- Whichever player sends, follow the pointer selected by the bit. It suffices to
    -- check that the selected child is one level deeper and still contains the input.
    have follow (bit : Bool) {split : Node → Node → Bool → Bool}
        (hin : innerOk i.2.2 L (nodeAt L j) split = true)
        (hstep : ∀ c, split (nodeAt L j) c bit = true → c.1.2 = (nodeAt L j).1.2 + 1 ∧
          (c.2.1.1.getD x (false, false)).1 = true ∧ (c.2.1.2.getD y (false, false)).1 = true) :
        (if bit then (build i.2.1.length i.1 L f (nodeAt L j).2.2.2).eval x y
         else (build i.2.1.length i.1 L f (nodeAt L j).2.2.1).eval x y) = entry i x y := by
      simp only [innerOk, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨⟨⟨⟨_, hc₀⟩, hc₁⟩, hs₀⟩, hs₁⟩ := hin
      have hchild (c : ℕ) (hcL : c < L.length) (hs : split (nodeAt L j) (nodeAt L c) bit = true) :
          (build i.2.1.length i.1 L f c).eval x y = entry i x y := by
        obtain ⟨hl, hx', hy'⟩ := hstep _ hs
        exact ih c hcL (by omega) x y hx' hy'
      cases bit
      · exact hchild _ hc₀ hs₀
      · exact hchild _ hc₁ hs₁
    rcases hk with ((⟨h0, hb⟩ | ⟨h1, hb⟩) | ⟨hkind, hin⟩) | ⟨hkind, hin⟩
    · exact hleaf false hb (by omega) (by omega) (by simp [h0]) _
    · exact hleaf true hb (by omega) (by omega) (by simp [h1]) _
    all_goals
      simp only [build, hkind, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Protocol.eval]
      refine follow _ hin fun c hs => ?_
      simp only [splitRows, splitCols, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨hl, hrl, hrows⟩, hcl, hcols⟩ := hs
      refine ⟨hl, ?_, ?_⟩
      · have := all_zip_getD (k := x) hrows (by omega) (by omega) (false, false) (false, false)
        simpa only [beq_iff_eq, hx, beq_self_eq_true, Bool.and_true] using this
      · have := all_zip_getD (k := y) hcols (by omega) (by omega) (false, false) (false, false)
        simpa only [beq_iff_eq, hy, beq_self_eq_true, Bool.and_true] using this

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

/-- In preorder the left subtree starts just after the parent, and the right subtree just
past the left one. -/
private theorem child_prefixes {L p q : List Node} {v : Node} {o : ℕ}
    (h : v :: (p ++ q) <+: L.drop o) :
    p <+: L.drop (o + 1) ∧ q <+: L.drop (o + 1 + p.length) := by
  have hpq : p ++ q <+: L.drop (o + 1) := by simpa [List.drop_drop] using h.drop 1
  exact ⟨(p.prefix_append q).trans hpq, by simpa [List.drop_drop] using hpq.drop p.length⟩

/-- A subtree's starting position is in bounds and points to its top node. -/
private theorem flat_root {m n ℓ o : ℕ} {t : Protocol m n} {ρ : Fin m → Bool} {γ : Fin n → Bool}
    {L : List Node} (h : flat t ρ γ ℓ o <+: L.drop o) :
    o < L.length ∧ nodeAt L o = top t ρ γ ℓ o := by
  obtain ⟨post, hpost⟩ := h
  have hhead : L[o]? = some (top t ρ γ ℓ o) := by
    rw [← List.head?_drop, ← hpost]
    cases t <;> rfl
  obtain ⟨ho, he⟩ := List.getElem?_eq_some_iff.mp hhead
  exact ⟨ho, by rw [nodeAt, List.getD_eq_getElem _ _ ho, he]⟩

/-- **The preorder nodes pass the local test.** For an instance whose rows all have as many entries
as it has columns, let `L` contain the nodes of the subtree `t` from position `o` on. If the levels
below `ℓ` leave room for the depth of `t` and `t` outputs the entries of the rectangle `ρ × γ`,
each of these nodes passes `nodeOk`. -/
private theorem flat_ok {i : CommunicationComplexityInstance} (hW : ∀ row ∈ i.2.1, row.length = i.1)
    {L : List Node} (t : Protocol i.2.1.length i.1) :
    ∀ (ρ : Fin i.2.1.length → Bool) (γ : Fin i.1 → Bool) (ℓ o : ℕ),
      flat t ρ γ ℓ o <+: L.drop o →
      ℓ + t.depth ≤ i.2.2 →
      (∀ x y, ρ x = true → γ y = true → t.eval x y = entry i x y) →
      ∀ v ∈ flat t ρ γ ℓ o, nodeOk i L v = true := by
  induction t with
  | alice _ p q ihp ihq | bob _ p q ihp ihq =>
    intro ρ γ ℓ o hL hd he v hv
    simp only [flat] at hL
    obtain ⟨hp, hq⟩ := child_prefixes hL
    rw [length_flat] at hq
    simp only [Protocol.depth] at hd
    simp only [Protocol.eval] at he
    simp only [flat, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · -- At the parent both pointers lead to the expected subrectangles.
      obtain ⟨h₀, hc₀⟩ := flat_root hp
      obtain ⟨h₁, hc₁⟩ := flat_root hq
      have hl : ℓ < i.2.2 := by omega
      simp [nodeOk, top, innerOk, hl, h₀, h₁, hc₀, hc₁]
      constructor
      · cases p <;> simp [splitRows, splitCols, List.forall_mem_iff_getElem]
      · cases q <;> simp [splitRows, splitCols, List.forall_mem_iff_getElem]
    · exact ihp _ _ _ _ hp (by omega) (fun x y hx hy => by specialize he x y; grind only) v hv
    · exact ihq _ _ _ _ hq (by omega) (fun x y hx hy => by specialize he x y; grind only) v hv
  | output b =>
    -- A leaf: its rectangle contains only its output.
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

/-- For a well-formed instance, the preorder nodes of a protocol of depth at most `K` that outputs
every entry pass the check. -/
private theorem check_flat {i : CommunicationComplexityInstance} (hW : WellFormed i)
    (t : Protocol i.2.1.length i.1) (hd : t.depth ≤ i.2.2)
    (he : ∀ x y, t.eval x y = entry i x y) :
    check i (flat t (fun _ => true) (fun _ => true) 0 0) = true := by
  obtain ⟨hrows, hK⟩ := hW
  have hroot : flat t (fun _ => true) (fun _ => true) 0 0 <+:
      (flat t (fun _ => true) (fun _ => true) 0 0).drop 0 := by simp
  obtain ⟨hpos, h0⟩ := flat_root hroot
  have hok := flat_ok hrows t _ _ _ _ hroot (by omega) fun x y _ _ => he x y
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hrows, hK⟩, Or.inr ⟨?_, hok⟩⟩
  rw [h0]
  cases t <;> simp [top, hpos]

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
  | alice _ p q ihp ihq | bob _ p q ihp ihq =>
    simp only [ofDet, Protocol.eval,
      MathlibExt.Computability.CommunicationComplexity.Protocol.eval, ihp, ihq]

private theorem depth_ofDet {m n : ℕ}
    (t : MathlibExt.Computability.CommunicationComplexity.Protocol (Fin m) (Fin n)) :
    (ofDet t).depth = t.depth := by
  induction t with
  | output => rfl
  | alice _ p q ihp ihq | bob _ p q ihp ihq =>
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

/-! ### Polynomial time -/

attribute [local fun_prop] PolyRaw.zip

/-- The check on a pair of an instance and a list of protocol nodes is raw polynomial-time. -/
private theorem polyCheck :
    PolyRaw (fun z : CommunicationComplexityInstance × List Node => check z.1 z.2) := by
  unfold check nodeOk innerOk splitRows splitCols leafOk nodeAt
  simp only [Bool.beq_eq_decide_eq]
  fun_prop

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
  | alice _ p q ihp ihq | bob _ p q ihp ihq =>
    intro ρ γ ℓ o v hv
    simp only [flat, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact ⟨by simp [top], by simp [top], by simp [top], by simp [top],
        by simp only [top, nodes]; omega, by simp only [top, nodes]; omega⟩
    · have := ihp _ _ (ℓ + 1) (o + 1) v hv
      simp only [Protocol.depth, nodes]
      omega
    · have := ihq _ _ (ℓ + 1) (o + 1 + nodes p) v hv
      simp only [Protocol.depth, nodes]
      omega

/-- For a well-formed instance `i` and a protocol `P` of depth at most `K` that outputs every
entry, the encoding of `certificateOf i P` has at most `1600 n² + 808 n` bits, where `n` is the
length of the canonical encoding of `i`. -/
private theorem length_certificateOf_le {i : CommunicationComplexityInstance}
    (hW : WellFormed i) {P : Protocol i.2.1.length i.1}
    (hd : P.depth ≤ i.2.2) (he : ∀ x y, P.eval x y = entry i x y) :
    (bitEncode (certificateOf i P)).length ≤
      1600 * (bitEncode i).length ^ 2 + 808 * (bitEncode i).length := by
  unfold certificateOf
  split_ifs with h0
  · exact Nat.zero_le _
  let x := bitEncode i
  have hmatrix : (bitEncode i.2.1).length ≤ x.length := by
    simp only [x, length_bitEncode_prod]
    omega
  have hm := (length_le_length_bitEncode i.2.1).trans hmatrix
  have hn : i.1 ≤ x.length := by
    obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil i.2.1 (by simpa using h0)
    have := length_bitEncode_le_of_mem hrow
    have := length_le_length_bitEncode row
    rw [← hW.1 row hrow]
    omega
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
    have := size_le_self i.2.1.length
    omega
  -- Every node has at most `100 |x| + 50` bits.
  have hnode : ∀ v ∈ flat (small i P) (fun _ => true) (fun _ => true) 0 0,
      (bitEncode v).length ≤ 100 * x.length + 50 := by
    intro v hv
    obtain ⟨hk, hl, hr, hc, h₀, h₁⟩ := flat_bounds (small i P) _ _ 0 0 v hv
    have flags (l : List (Bool × Bool)) : (bitEncode l).length ≤ l.length * (2 * 4 + 1) :=
      length_bitEncode_list_le (m := 4) fun _ _ => by simp [length_bitEncode_prod]
    have hR := flags v.2.1.1
    have hC := flags v.2.1.2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have sk := size_le_self v.1.1
    have sl := size_le_self v.1.2
    have s₀ := size_le_self v.2.2.1
    have s₁ := size_le_self v.2.2.2
    omega
  calc (bitEncode (flat (small i P) (fun _ => true) (fun _ => true) 0 0)).length
      ≤ (flat (small i P) (fun _ => true) (fun _ => true) 0 0).length *
          (2 * (100 * x.length + 50) + 1) := length_bitEncode_list_le hnode
    _ ≤ 8 * x.length * (2 * (100 * x.length + 50) + 1) := by
        rw [length_flat]
        exact Nat.mul_le_mul_right _ hnodes
    _ = 1600 * x.length ^ 2 + 808 * x.length := by ring

/-- **COMMUNICATION COMPLEXITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem communicationComplexity_mem_NP :
    communicationComplexityDec ∈ Cslib.Complexity.NP := by
  have cRows := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have dRows := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have cPair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cFlags := polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_bool)
  have dFlags := polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_bool)
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CommunicationComplexityFeasible i)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cRows polyCanonical_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dRows polyDecodable_nat))
      (polyCanonical_list (polyCanonical_prod cPair
        (polyCanonical_prod (polyCanonical_prod cFlags cFlags) cPair)))
      (polyDecodable_list (polyDecodable_prod dPair
        (polyDecodable_prod (polyDecodable_prod dFlags dFlags) dPair)))
      ?_ polyCheck (fun _ _ => check_sound) (C 1600 * X ^ 2 + C 808 * X) ?_
  · intro x
    cases hx : bitDecode (α := CommunicationComplexityInstance) x <;>
      simp [communicationComplexityDec, hx]
  · rintro i ⟨hW, P, hd, he⟩
    exact ⟨certificateOf i P, check_complete hW hd he,
      by simpa using length_certificateOf_le hW hd he⟩

end MetaMathlibExt.Complexity.NPComplete.CommunicationComplexity
