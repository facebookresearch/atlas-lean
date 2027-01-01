/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SlantDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.Slant.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SLANT belongs to NP

`slantDec_mem_NP`: SLANT belongs to NP.

Source: derived here. The module `CSLibExt.Complexity.NPComplete.Slant` names the source of the
NP-completeness of SLANT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Slant

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolyTimeKit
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
  -- Root each component. A vertex's parent and rank come from the last step and length of
  -- its unique path from the root.
  let G := (diagGraph H W d).comap f
  have hG : G.IsAcyclic := h.of_comap f
  let root (C : G.ConnectedComponent) := C.nonempty_supp.some
  have reach (v) : G.Reachable (root (G.connectedComponentMk v)) v :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
  choose path hpath using fun v => (reach v).exists_isPath
  refine ⟨fun v => f (path (t v)).penultimate, fun v => (path (t v)).length,
    fun v => ⟨?_, ?_, ?_⟩, fun u v huv => ?_⟩
  · exact Nat.le_of_lt_succ (path (t v)).penultimate.1.isLt
  · exact Nat.le_of_lt_succ (path (t v)).penultimate.2.isLt
  · simpa using (hpath (t v)).length_lt.le
  · have hbox : (u.1 ≤ H ∧ u.2 ≤ W) ∧ v.1 ≤ H ∧ v.2 ≤ W := by
      obtain ⟨r, hr, c, hc, ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ :=
        diagGraph_adj_iff.mp huv <;> dsimp only <;> omega
    have hu := hft u hbox.1.1 hbox.1.2
    have hv := hft v hbox.2.1 hbox.2.2
    have hadj : G.Adj (t u) (t v) := by
      simpa only [G, SimpleGraph.comap_adj, hu, hv] using huv
    -- Along an edge one root path extends the other by that edge.
    have step {a b} {p : G.Walk a (t u)} {q : G.Walk b (t v)} (hp : p.IsPath) (hq : q.IsPath)
        (he : a = b) : (f p.penultimate = v ∧ q.length < p.length) ∨
          (f q.penultimate = u ∧ p.length < q.length) := by
      subst b
      by_cases hm : t v ∈ p.support
      · left
        rw [hG.path_concat hq hp hadj.symm hm]
        simp [hv]
      · right
        have hn := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hadj.symm hm
        rw [hG.path_concat hp hq hadj hn]
        simp [hu]
    exact step (hpath (t u)) (hpath (t v))
      (congrArg root (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj))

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
  rw [length_bitEncode_prod]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) ?_
  · refine (length_bitEncode_list_le (m := N * 3) fun row hrow => ?_).trans ?_
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
      refine (length_bitEncode_list_le fun b _ => (length_bitEncode_bool b).le).trans ?_
      simp only [List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le hW)
    · simp only [certOf, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le hH)
  · refine (length_bitEncode_list_le (m := N * (2 * (N * N + 6 * N + 3) + 1))
      fun row hrow => ?_).trans ?_
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
      refine (length_bitEncode_list_le (m := N * N + 6 * N + 3) fun v hv => ?_).trans ?_
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hr, hc, hrk⟩ := hp (r, c)
        have h₁ := (size_le_self _).trans hr
        have h₂ := (size_le_self _).trans hc
        have h₃ := (size_le_self _).trans (hrk.trans (Nat.mul_le_mul hH hW))
        simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        omega
      · simp only [List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ hW
    · simp only [certOf, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ hH

/-! ### The check is polynomial-time -/

private theorem polyRaw_check : PolyRaw check := by
  unfold check goodBoard goodVertex goodSquare degree joined below vert diag clue height width
  simp only [Bool.toNat, Bool.cond_eq_ite]
  fun_prop

/-! ### The verifier -/

/-- **SLANT belongs to NP.** Membership in NP of the language of the bitstrings that encode a
well-formed and solvable board.

Source: derived here. -/
public theorem slantDec_mem_NP : slantDec ∈ ComplexityTheory.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SlantFeasible i)
    (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_bool polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_bool polyDecodable_nat)))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat) polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat) polyDecodable_nat))))
    ?_ polyRaw_check (fun _ _ => sound)
    (2 * (Polynomial.X * (2 * (Polynomial.X * 3) + 1)) + 1 + Polynomial.X *
      (2 * (Polynomial.X * (2 * (Polynomial.X * Polynomial.X + 6 * Polynomial.X + 3) + 1)) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := SlantInstance) x <;> simp [slantDec, hx]
  · rintro i ⟨hi, d, hd⟩
    obtain ⟨par, rk, hb, hp⟩ := exists_parents hd.1
    refine ⟨certOf (height i) (width i) d par rk, complete hi hd hp, ?_⟩
    obtain ⟨hrows, hcols, -⟩ := hi
    have hH : height i + 1 ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i
      unfold height
      omega
    have hW : width i + 1 ≤ (bitEncode i).length := by
      have hrow : i.headD [] ∈ i := by
        cases i with
        | nil => simp at hrows
        | cons => exact List.mem_cons_self
      have h₁ := PolyRaw.length_le_encode_list (i.headD [])
      have h₂ := length_bitEncode_le_of_mem hrow
      unfold width
      omega
    simpa using length_certOf_le hH hW d hb

end MetaMathlibExt.Complexity.NPComplete.Slant
