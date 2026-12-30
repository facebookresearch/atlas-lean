/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SlantDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.Slant.Basic
import CSLibExt.Complexity.NPComplete.Slant.Tables
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# SLANT belongs to NP

`slantDec_mem_NP`: SLANT belongs to NP.

Source: derived here. The module `CSLibExt.Complexity.NPComplete.Slant` names the source of the
NP-completeness of SLANT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Slant

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded values -/

-- A certificate: the rows of the filling, and the parents and the ranks of the vertices row by row.
-- The verifier checks on every square that its diagonal joins a vertex to its parent and that the
-- parent has the smaller rank, so that the filling has no cycle.
private abbrev Cert := List (List Bool) × List (List ((ℕ × ℕ) × ℕ))

-- The diagonal in square `(r, c)`, and the parent and the rank of vertex `(r, c)`.
private def diag (w : Cert) (r c : ℕ) : Bool := (w.1.getD r []).getD c false

private def vert (w : Cert) (r c : ℕ) : (ℕ × ℕ) × ℕ := (w.2.getD r []).getD c ((0, 0), 0)

-- The vertex `q` is the parent of `p` and has the smaller rank.
private def below (w : Cert) (p q : ℕ × ℕ) : Bool :=
  (decide ((vert w p.1 p.2).1.1 = q.1) && decide ((vert w p.1 p.2).1.2 = q.2)) &&
    decide ((vert w q.1 q.2).2 < (vert w p.1 p.2).2)

private def joined (w : Cert) (p q : ℕ × ℕ) : Bool := below w p q || below w q p

-- The number of diagonals at vertex `(r, c)` of a board with `H × W` squares.
private def degree (H W : ℕ) (w : Cert) (r c : ℕ) : ℕ :=
  (decide (r < H) && (decide (c < W) && diag w r c)).toNat +
  (decide (r < H) && ((decide (0 < c) && decide (c - 1 < W)) && !diag w r (c - 1))).toNat +
  ((decide (0 < r) && decide (r - 1 < H)) && (decide (c < W) && !diag w (r - 1) c)).toNat +
  ((decide (0 < r) && decide (r - 1 < H)) &&
    ((decide (0 < c) && decide (c - 1 < W)) && diag w (r - 1) (c - 1))).toNat

private def goodBoard (i : SlantInstance) : Bool :=
  (decide (1 < i.length) && decide (1 < (i.headD []).length)) &&
    i.all fun row => decide (row.length = (i.headD []).length) &&
      row.all fun v => decide (v.2 < 5) && (v.1 || decide (v.2 = 0))

private def goodVertex (i : SlantInstance) (w : Cert) (r c : ℕ) : Bool :=
  !(clue i r c).1 || decide (degree (height i) (width i) w r c = (clue i r c).2)

private def goodSquare (H W : ℕ) (w : Cert) (r c : ℕ) : Bool :=
  !(decide (r < H) && decide (c < W)) ||
    if diag w r c then joined w (r, c) (r + 1, c + 1) else joined w (r, c + 1) (r + 1, c)

private def check (p : SlantInstance × Cert) : Bool :=
  goodBoard p.1 && (List.range p.1.length).all fun r => (List.range (p.1.headD []).length).all
    fun c => goodVertex p.1 p.2 r c && goodSquare (height p.1) (width p.1) p.2 r c

/-! ### Soundness -/

private theorem goodBoard_iff (i : SlantInstance) : goodBoard i = true ↔ WellFormed i := by
  simp only [goodBoard, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun row hr => (h₃ row hr).1, fun row hr v hv => ?_⟩
    obtain ⟨h₄, h₅⟩ := (h₃ row hr).2 v hv
    exact ⟨by omega, fun h => h₅.resolve_left (by simp [h])⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, h₂, fun row hr => ⟨h₃ row hr, fun v hv => ?_⟩⟩
    obtain ⟨h₅, h₆⟩ := h₄ row hr v hv
    refine ⟨by omega, ?_⟩
    cases h : v.1
    · exact Or.inr (h₆ h)
    · exact Or.inl rfl

private theorem degree_eq (H W : ℕ) (w : Cert) (r c : ℕ) :
    ((diagGraph H W (diag w)).neighborSet (r, c)).ncard = degree H W w r c := by
  simp [ncard_neighborSet_diagGraph, degree, Bool.toNat, Bool.cond_eq_ite]

private theorem below_iff {w : Cert} {p q : ℕ × ℕ} : below w p q = true ↔
    (vert w p.1 p.2).1 = q ∧ (vert w q.1 q.2).2 < (vert w p.1 p.2).2 := by
  simp [below, Prod.ext_iff]

private theorem joined_iff {w : Cert} {p q : ℕ × ℕ} : joined w p q = true ↔
    ((vert w p.1 p.2).1 = q ∧ (vert w q.1 q.2).2 < (vert w p.1 p.2).2) ∨
      ((vert w q.1 q.2).1 = p ∧ (vert w p.1 p.2).2 < (vert w q.1 q.2).2) := by
  rw [joined, Bool.or_eq_true, below_iff, below_iff]

private theorem check_iff (i : SlantInstance) (w : Cert) : check (i, w) = true ↔
    WellFormed i ∧ (∀ r ≤ height i, ∀ c ≤ width i, goodVertex i w r c = true) ∧
      ∀ r < height i, ∀ c < width i,
        (if diag w r c then joined w (r, c) (r + 1, c + 1)
          else joined w (r, c + 1) (r + 1, c)) = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, goodBoard_iff]
  refine and_congr_right fun hw => ?_
  obtain ⟨h₁, h₂, -⟩ := hw
  have hH : height i + 1 = i.length := by unfold height; omega
  have hW : width i + 1 = (i.headD []).length := by unfold width; omega
  constructor
  · intro h
    refine ⟨fun r hr c hc => (h r (by omega) c (by omega)).1, fun r hr c hc => ?_⟩
    have := (h r (by omega) c (by omega)).2
    simpa [goodSquare, hr, hc] using this
  · rintro ⟨h₃, h₄⟩ r hr c hc
    refine ⟨h₃ r (by omega) c (by omega), ?_⟩
    by_cases h : r < height i ∧ c < width i
    · simpa [goodSquare, h.1, h.2] using h₄ r h.1 c h.2
    · rw [goodSquare, Bool.or_eq_true]
      left
      simpa [not_and_or] using not_and_or.mp h

private theorem sound {i : SlantInstance} {w : Cert} (h : check (i, w) = true) :
    WellFormed i ∧ SlantFeasible i := by
  obtain ⟨hw, hv, hs⟩ := (check_iff i w).mp h
  refine ⟨hw, diag w, ?_, fun r hr c hc hn => ?_⟩
  · refine isAcyclic_diagGraph (fun p => (vert w p.1 p.2).1) (fun p => (vert w p.1 p.2).2) ?_ ?_
    · intro r hr c hc hd
      have := hs r hr c hc
      rw [ite_eq_left hd, joined_iff] at this
      exact this
    · intro r hr c hc hd
      have := hs r hr c hc
      rw [ite_eq_right (by simp [hd]), joined_iff] at this
      exact this
  · have := hv r hr c hc
    rw [degree_eq]
    simpa [goodVertex, hn] using this

/-! ### Completeness -/

private theorem diagGraph_congr {H W : ℕ} {d d' : ℕ → ℕ → Bool}
    (h : ∀ r < H, ∀ c < W, d r c = d' r c) : diagGraph H W d = diagGraph H W d' := by
  ext u v
  rw [diagGraph_adj_iff, diagGraph_adj_iff]
  constructor
  · rintro ⟨r, hr, c, hc, hd⟩
    exact ⟨r, hr, c, hc, by rwa [← h r hr c hc]⟩
  · rintro ⟨r, hr, c, hc, hd⟩
    exact ⟨r, hr, c, hc, by rwa [h r hr c hc]⟩

-- A filling without cycles has parents on the board and ranks bounded by the number of vertices.
private theorem exists_parents {H W : ℕ} {d : ℕ → ℕ → Bool} (h : (diagGraph H W d).IsAcyclic) :
    ∃ (par : ℕ × ℕ → ℕ × ℕ) (rk : ℕ × ℕ → ℕ),
      (∀ v, (par v).1 ≤ H ∧ (par v).2 ≤ W ∧ rk v ≤ (H + 1) * (W + 1)) ∧
        ∀ u v, (diagGraph H W d).Adj u v →
          (par u = v ∧ rk v < rk u) ∨ (par v = u ∧ rk u < rk v) := by
  classical
  let f : Fin (H + 1) × Fin (W + 1) ↪ ℕ × ℕ :=
    ⟨fun v => (v.1, v.2), fun a b hab => by simpa [Prod.ext_iff, Fin.ext_iff] using hab⟩
  let t (v : ℕ × ℕ) : Fin (H + 1) × Fin (W + 1) := (Fin.ofNat (H + 1) v.1, Fin.ofNat (W + 1) v.2)
  have hft (v : ℕ × ℕ) (h₁ : v.1 ≤ H) (h₂ : v.2 ≤ W) : f (t v) = v :=
    Prod.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₁)) (Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₂))
  obtain ⟨dep, hlt, hne, hun⟩ := FeedbackVertexSetBipartite.forest_depth (h.of_comap f)
  let p (v : Fin (H + 1) × Fin (W + 1)) : Fin (H + 1) × Fin (W + 1) :=
    if h : ∃ w, ((diagGraph H W d).comap f).Adj v w ∧ dep w < dep v then h.choose else v
  have hp {u v : Fin (H + 1) × Fin (W + 1)} (huv : ((diagGraph H W d).comap f).Adj u v)
      (hd : dep v < dep u) : p u = v := by
    have he : ∃ w, ((diagGraph H W d).comap f).Adj u w ∧ dep w < dep u := ⟨v, huv, hd⟩
    rw [show p u = he.choose from dite_eq_left he]
    exact hun u _ v he.choose_spec.1 huv he.choose_spec.2 hd
  refine ⟨fun v => f (p (t v)), fun v => dep (t v), fun v => ⟨?_, ?_, ?_⟩, fun u v huv => ?_⟩
  · exact Nat.le_of_lt_succ (p (t v)).1.isLt
  · exact Nat.le_of_lt_succ (p (t v)).2.isLt
  · simpa using (hlt (t v)).le
  · have hbox : (u.1 ≤ H ∧ u.2 ≤ W) ∧ v.1 ≤ H ∧ v.2 ≤ W := by
      obtain ⟨r, hr, c, hc, ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ :=
        diagGraph_adj_iff.mp huv <;> dsimp only <;> omega
    have hu := hft u hbox.1.1 hbox.1.2
    have hv := hft v hbox.2.1 hbox.2.2
    have hadj : ((diagGraph H W d).comap f).Adj (t u) (t v) := by
      rw [SimpleGraph.comap_adj, hu, hv]
      exact huv
    rcases (hne _ _ hadj).lt_or_gt with hl | hl
    · exact Or.inr ⟨(congrArg f (hp hadj.symm hl)).trans hu, hl⟩
    · exact Or.inl ⟨(congrArg f (hp hadj hl)).trans hv, hl⟩

private def certOf (H W : ℕ) (d : ℕ → ℕ → Bool) (par : ℕ × ℕ → ℕ × ℕ) (rk : ℕ × ℕ → ℕ) : Cert :=
  ((List.range H).map fun r => (List.range W).map fun c => d r c,
    (List.range (H + 1)).map fun r => (List.range (W + 1)).map fun c => (par (r, c), rk (r, c)))

private theorem diag_certOf {H W : ℕ} (d : ℕ → ℕ → Bool) (par : ℕ × ℕ → ℕ × ℕ) (rk : ℕ × ℕ → ℕ)
    {r c : ℕ} (hr : r < H) (hc : c < W) : diag (certOf H W d par rk) r c = d r c := by
  simp [diag, certOf, List.getD_eq_getElem?_getD, hr, hc]

private theorem vert_certOf {H W : ℕ} (d : ℕ → ℕ → Bool) (par : ℕ × ℕ → ℕ × ℕ) (rk : ℕ × ℕ → ℕ)
    {r c : ℕ} (hr : r ≤ H) (hc : c ≤ W) :
    vert (certOf H W d par rk) r c = (par (r, c), rk (r, c)) := by
  simp [vert, certOf, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hr, Nat.lt_succ_of_le hc]

private theorem complete {i : SlantInstance} (hw : WellFormed i) {d : ℕ → ℕ → Bool}
    (hd : Solves i d) {par : ℕ × ℕ → ℕ × ℕ} {rk : ℕ × ℕ → ℕ}
    (hp : ∀ u v, (diagGraph (height i) (width i) d).Adj u v →
      (par u = v ∧ rk v < rk u) ∨ (par v = u ∧ rk u < rk v)) :
    check (i, certOf (height i) (width i) d par rk) = true := by
  have hg : diagGraph (height i) (width i) (diag (certOf (height i) (width i) d par rk)) =
      diagGraph (height i) (width i) d :=
    diagGraph_congr fun r hr c hc => diag_certOf d par rk hr hc
  refine (check_iff _ _).mpr ⟨hw, fun r hr c hc => ?_, fun r hr c hc => ?_⟩
  · rw [goodVertex, ← degree_eq, hg]
    cases h : (clue i r c).1
    · rfl
    · simp [hd.2 r hr c hc h]
  · rw [diag_certOf d par rk hr hc]
    split_ifs with h
    · rw [joined_iff, vert_certOf d par rk hr.le hc.le, vert_certOf d par rk hr hc]
      exact hp _ _ (diagGraph_adj_iff.mpr ⟨r, hr, c, hc, Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩⟩)
    · rw [joined_iff, vert_certOf d par rk hr.le hc, vert_certOf d par rk hr hc.le]
      exact hp _ _ (diagGraph_adj_iff.mpr
        ⟨r, hr, c, hc, Or.inr ⟨by simpa using h, Or.inl ⟨rfl, rfl⟩⟩⟩)

/-! ### The certificate is short -/

private theorem length_certOf_le {H W N : ℕ} (hH : H + 1 ≤ N) (hW : W + 1 ≤ N)
    (d : ℕ → ℕ → Bool) {par : ℕ × ℕ → ℕ × ℕ} {rk : ℕ × ℕ → ℕ}
    (hp : ∀ v, (par v).1 ≤ H ∧ (par v).2 ≤ W ∧ rk v ≤ (H + 1) * (W + 1)) :
    (bitEncode (certOf H W d par rk)).length ≤
      2 * (N * (2 * (N * 3) + 1)) + 1 + N * (2 * (N * (2 * (N * N + 6 * N + 3) + 1)) + 1) := by
  have hs (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have h₁ : (bitEncode (certOf H W d par rk).1).length ≤ N * (2 * (N * 3) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (N * 3) fun row hrow => ?_).trans ?_
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
      refine (MinimumEquivalentDigraph.length_encode_list_le _ 1 fun b _ => le_rfl).trans ?_
      simp only [List.length_map, List.length_range]
      omega
    · simp only [certOf, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : (bitEncode (certOf H W d par rk).2).length ≤
      N * (2 * (N * (2 * (N * N + 6 * N + 3) + 1)) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _
      (N * (2 * (N * N + 6 * N + 3) + 1)) fun row hrow => ?_).trans ?_
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
      refine (MinimumEquivalentDigraph.length_encode_list_le _ (N * N + 6 * N + 3)
        fun v hv => ?_).trans ?_
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
        obtain ⟨h₃, h₄, h₅⟩ := hp (r, c)
        have h₆ := hs (par (r, c)).1
        have h₇ := hs (par (r, c)).2
        have h₈ := hs (rk (r, c))
        have h₉ := Nat.mul_le_mul hH hW
        rw [PolyRaw.encode_pair, PolyRaw.encode_nat, List.length_append, length_delimit,
          BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.length_encodeNat]
        omega
      · simp only [List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ hW
    · simp only [certOf, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ hH
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem length_le_of_decode {x : List Bool} {i : SlantInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    height i + 1 ≤ x.length ∧ width i + 1 ≤ x.length := by
  have h₁ := decoded_list_length_le hx
  have h₂ := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
  obtain ⟨h₃, h₄, -⟩ := hw
  refine ⟨by unfold height; omega, ?_⟩
  unfold width
  cases i with
  | nil => simp at h₃
  | cons row i =>
    simp only [List.headD_cons, List.map_cons, List.sum_cons] at h₂ h₄ ⊢
    omega

/-! ### The check is polynomial-time -/

section poly

open Tables

variable {α : Type} [BitstringEncoding α] {i : α → SlantInstance} {w : α → Cert} {r c H W : α → ℕ}

private theorem polyDiag (hw : PolyRaw w) (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => diag (w a) (r a) (c a) :=
  polyRaw_getD (polyRaw_getD (PolyRaw.comp hw PolyRaw.fst) hr []) hc false

private theorem polyVert (hw : PolyRaw w) (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => vert (w a) (r a) (c a) :=
  polyRaw_getD (polyRaw_getD (PolyRaw.comp hw PolyRaw.snd) hr []) hc ((0, 0), 0)

open PolyRaw (not_comp and_comp or_comp)

private theorem polyBelow {p q : α → ℕ × ℕ} (hw : PolyRaw w) (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => below (w a) (p a) (q a) := by
  have hp₁ := PolyRaw.comp hp PolyRaw.fst
  have hp₂ := PolyRaw.comp hp PolyRaw.snd
  have hq₁ := PolyRaw.comp hq PolyRaw.fst
  have hq₂ := PolyRaw.comp hq PolyRaw.snd
  have hv := polyVert hw hp₁ hp₂
  have hv₁ := PolyRaw.comp hv PolyRaw.fst
  exact and_comp (and_comp (polyRaw_eq (PolyRaw.comp hv₁ PolyRaw.fst) hq₁)
    (polyRaw_eq (PolyRaw.comp hv₁ PolyRaw.snd) hq₂))
    (polyRaw_lt (PolyRaw.comp (polyVert hw hq₁ hq₂) PolyRaw.snd) (PolyRaw.comp hv PolyRaw.snd))

private theorem polyJoined {p q : α → ℕ × ℕ} (hw : PolyRaw w) (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => joined (w a) (p a) (q a) :=
  or_comp (polyBelow hw hp hq) (polyBelow hw hq hp)

private theorem polyOne {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => (p a).toNat := by
  simp only [Bool.toNat, Bool.cond_eq_ite]
  exact PolyRaw.ite hp (PolyRaw.const 1) (PolyRaw.const 0)

private theorem polyDegree (hH : PolyRaw H) (hW : PolyRaw W) (hw : PolyRaw w) (hr : PolyRaw r)
    (hc : PolyRaw c) : PolyRaw fun a => degree (H a) (W a) (w a) (r a) (c a) := by
  have h0 : PolyRaw fun _ : α => 0 := PolyRaw.const 0
  have hr' := PolyRaw.natSub hr (PolyRaw.const 1)
  have hc' := PolyRaw.natSub hc (PolyRaw.const 1)
  have b₁ := polyRaw_lt hr hH
  have b₂ := polyRaw_lt hc hW
  have b₃ := and_comp (polyRaw_lt h0 hc) (polyRaw_lt hc' hW)
  have b₄ := and_comp (polyRaw_lt h0 hr) (polyRaw_lt hr' hH)
  exact PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd
    (polyOne (and_comp b₁ (and_comp b₂ (polyDiag hw hr hc))))
    (polyOne (and_comp b₁ (and_comp b₃ (not_comp (polyDiag hw hr hc'))))))
    (polyOne (and_comp b₄ (and_comp b₂ (not_comp (polyDiag hw hr' hc))))))
    (polyOne (and_comp b₄ (and_comp b₃ (polyDiag hw hr' hc'))))

private theorem polyHead (hi : PolyRaw i) : PolyRaw fun a => ((i a).headD []).length :=
  (PolyRaw.comp (polyRaw_getD hi (PolyRaw.const 0) []) PolyRaw.length).congr fun a => by
    cases i a <;> rfl

private theorem polyHeight (hi : PolyRaw i) : PolyRaw fun a => height (i a) :=
  PolyRaw.natSub (PolyRaw.comp hi PolyRaw.length) (PolyRaw.const 1)

private theorem polyWidth (hi : PolyRaw i) : PolyRaw fun a => width (i a) :=
  PolyRaw.natSub (polyHead hi) (PolyRaw.const 1)

private theorem polyGoodBoard (hi : PolyRaw i) : PolyRaw fun a => goodBoard (i a) := by
  refine and_comp (and_comp (polyRaw_lt (PolyRaw.const 1) (PolyRaw.comp hi PolyRaw.length))
    (polyRaw_lt (PolyRaw.const 1) (polyHead hi))) ?_
  refine polyRaw_all (l := i) hi (and_comp (polyRaw_eq (PolyRaw.comp PolyRaw.snd PolyRaw.length)
    (polyHead (PolyRaw.comp PolyRaw.fst hi))) ?_)
  refine polyRaw_all (l := fun q : α × List (Bool × ℕ) => q.2) PolyRaw.snd ?_
  have hv : PolyRaw fun q : (α × List (Bool × ℕ)) × Bool × ℕ => q.2 := PolyRaw.snd
  exact and_comp (polyRaw_lt (PolyRaw.comp hv PolyRaw.snd) (PolyRaw.const 5))
    (or_comp (PolyRaw.comp hv PolyRaw.fst) (polyRaw_eq (PolyRaw.comp hv PolyRaw.snd)
      (PolyRaw.const 0)))

private theorem polyGoodVertex (hi : PolyRaw i) (hw : PolyRaw w) (hr : PolyRaw r)
    (hc : PolyRaw c) : PolyRaw fun a => goodVertex (i a) (w a) (r a) (c a) := by
  have hk : PolyRaw fun a => clue (i a) (r a) (c a) :=
    polyRaw_getD (polyRaw_getD hi hr []) hc (false, 0)
  exact or_comp (not_comp (PolyRaw.comp hk PolyRaw.fst))
    (polyRaw_eq (polyDegree (polyHeight hi) (polyWidth hi) hw hr hc) (PolyRaw.comp hk PolyRaw.snd))

private theorem polyGoodSquare (hH : PolyRaw H) (hW : PolyRaw W) (hw : PolyRaw w)
    (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => goodSquare (H a) (W a) (w a) (r a) (c a) := by
  have hr' := PolyRaw.comp hr PolyRaw.succ
  have hc' := PolyRaw.comp hc PolyRaw.succ
  exact or_comp (not_comp (and_comp (polyRaw_lt hr hH) (polyRaw_lt hc hW)))
    (PolyRaw.ite (polyDiag hw hr hc) (polyJoined hw (PolyRaw.pair hr hc) (PolyRaw.pair hr' hc'))
      (polyJoined hw (PolyRaw.pair hr hc') (PolyRaw.pair hr' hc)))

attribute [local fun_prop] polyGoodBoard polyGoodVertex polyGoodSquare polyHeight polyWidth

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

end poly

/-! ### The verifier -/

/-- **SLANT belongs to NP.** Membership in NP of the language of the bitstrings that encode a
well-formed and solvable board.

Source: derived here. -/
public theorem slantDec_mem_NP : slantDec ∈ ComplexityTheory.NP := by
  have hi : PolyDecodable SlantInstance :=
    polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have hw : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat) polyDecodable_nat)))
  refine DecodedInputTests.mem_NP_of_checks (good := fun i => WellFormed i ∧ SlantFeasible i)
    (check := fun i w => check (i, w) = true) hi hw
    (2 * (Polynomial.X * (2 * (Polynomial.X * 3) + 1)) + 1 + Polynomial.X *
      (2 * (Polynomial.X * (2 * (Polynomial.X * Polynomial.X + 6 * Polynomial.X + 3) + 1)) + 1))
    ?_ ?_ (fun _ _ => sound) ?_
  · intro x
    cases hx : bitDecode (α := SlantInstance) x <;> simp [slantDec, hx]
  · have hc : PolyCanonical (SlantInstance × Cert) :=
      polyCanonical_prod (polyCanonical_list (polyCanonical_list
        (polyCanonical_prod polyCanonical_bool polyCanonical_nat)))
        (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
          (polyCanonical_list (polyCanonical_list (polyCanonical_prod
            (polyCanonical_prod polyCanonical_nat polyCanonical_nat) polyCanonical_nat))))
    refine ⟨_, PolyRaw.decodeElim hc (polyDecodable_prod hi hw) polyRaw_check false, ?_⟩
    intro s p hp
    simp [hp]
  · rintro x i hx ⟨hi', d, hd⟩
    obtain ⟨par, rk, hb, hp⟩ := exists_parents hd.1
    obtain ⟨hH, hW⟩ := length_le_of_decode hx hi'
    refine ⟨certOf (height i) (width i) d par rk, complete hi' hd hp, ?_⟩
    simpa using length_certOf_le hH hW d hb

end MetaMathlibExt.Complexity.NPComplete.Slant
