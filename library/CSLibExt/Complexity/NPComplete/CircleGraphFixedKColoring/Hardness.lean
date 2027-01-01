/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CircleGraphFixedKColoring
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

/-!
# SAT reduces to circle graph K-coloring for every fixed `K ≥ 4`

We reuse the SAT-to-3-COLOR step of `GraphColoring.Hardness`. Its `reduceCol_range` lemma
shows that `Cslib.Complexity.Karp.reduceCol` maps every SAT input, including malformed strings,
to a loop-free graph in the unary edge-list format. The proofs of the following steps from
3-COLOR to circle graph coloring are derived here.

* `Circuit.program_iff`: put three bits at each vertex. At least one must be set, and adjacent
  vertices cannot set the same bit. A program of adjacent gates checks these conditions and
  preserves its input. Three controlled XOR operations exchange adjacent tracks.
* `Band.board_iff`: compile each instruction to two rows, traversed in opposite directions.
  A track carries two colors from one of two disjoint palettes. Inequality represents a set bit.
  Adjacent tracks can agree at their common boundary for any bit string (`Band.can_send`).
  The kernel checks the truth tables of the small chord configurations in `Tile`.
* `Diagram.draw_iff`: join successive rows in reverse order, so the chords in each band are
  nested. Crossing pairs of guard chords enforce the alternating palettes. Crossings between
  consecutive bands are harmless, and only the ports inside a local chord constrain its color.
* `pad_spec`: for a palette of size `K ≥ 4`, a sequence of overlapping cliques fixes the colors
  of auxiliary chords. They exclude the extra `K - 4` colors from every original chord.
* `Emit` and `Pad.emit` implement the construction in polynomial time, using unary lengths for
  bounded loops and writing the actual binary endpoint encoding.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY;
W. Unger, "On the k-colouring of circle-graphs", STACS 88, Lecture Notes in Computer Science
294 (1988), 61-72, doi:10.1007/BFb0035832;
P. Bachmann, I. Rutter and P. Stumpf, "On 3-coloring circle graphs", Journal of Graph
Algorithms and Applications 28 (2024), 389-402, doi:10.7155/jgaa.v28i1.2991.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring

open DominatingSetCircleGraph (circleGraph)

/-! ### Padding four colors to `K` colors -/

namespace Pad

variable (K M : ℕ)

/-- Scale factor for the input endpoints, leaving `K - 4` free points after each. -/
def S : ℕ := K - 3

/-- Start of the rail, after every scaled input point and tap point. -/
def R : ℕ := S K * M

/-- Rail index of the tap of junk color `4 + j` placed after input position `x`. -/
def railIx (x j : ℕ) : ℕ := K * (M - x) + 3 + j

/-- Number of taps and of rail chords. -/
def P : ℕ := (K - 4) * M
def T : ℕ := K * M + 2 * K

/-- The tap after input position `x` for the junk color `4 + j`. -/
def tap (x j : ℕ) : ℕ × ℕ := (S K * x + 1 + j, R K M + 4 * railIx K M x j + 3)

/-- The rail chord `i`; every `K` consecutive rail chords cross pairwise. -/
def rail (i : ℕ) : ℕ × ℕ := (R K M + 4 * i, R K M + 4 * i + 4 * K - 2)

/-- The chord at index `i` of the padded list. -/
def chordAt (C : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  if i < C.length then (S K * (C.getD i (0, 0)).1, S K * (C.getD i (0, 0)).2)
  else if i < C.length + P K M then
    tap K M ((i - C.length) / (K - 4)) ((i - C.length) % (K - 4))
  else rail K M (i - C.length - P K M)

/-- The padded chord list: scaled input chords, then taps, then the rail. -/
def pad (C : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin (C.length + P K M + T K M) => chordAt K M C i

/-! #### Crossings of the padded chords -/

/-- Interleaving of two chords in the order of `circleGraph`. -/
def Cross (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2

variable {K M}

theorem S_pos (hK : 4 ≤ K) : 0 < S K := by unfold S; omega

theorem cross_scale {a b c d : ℕ} (hK : 4 ≤ K) :
    Cross (S K * a, S K * b) (S K * c, S K * d) ↔ Cross (a, b) (c, d) := by
  have h := S_pos hK
  simp only [Cross, Nat.mul_lt_mul_left h]

-- `S * a < S * x + 1 + j` exactly when `a ≤ x`, for a junk index `j < K - 4`.
theorem scale_lt_tap {a x j : ℕ} (hK : 4 ≤ K) (hj : j < K - 4) :
    S K * a < S K * x + 1 + j ↔ a ≤ x := by
  constructor
  · intro h
    by_contra hax
    have : S K * (x + 1) ≤ S K * a := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    have hS : S K = K - 3 := rfl
    omega
  · intro h
    have : S K * a ≤ S K * x := Nat.mul_le_mul_left _ h
    omega

theorem tap_lt_scale {b x j : ℕ} (hK : 4 ≤ K) (hj : j < K - 4) :
    S K * x + 1 + j < S K * b ↔ x < b := by
  constructor
  · intro h
    by_contra hxb
    have : S K * b ≤ S K * x := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro h
    have : S K * (x + 1) ≤ S K * b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    have hS : S K = K - 3 := rfl
    omega

theorem scale_lt_R {b : ℕ} (hK : 4 ≤ K) (hb : b < M) : S K * b < R K M :=
  Nat.mul_lt_mul_of_pos_left hb (S_pos hK)

theorem tapLeft_lt_R {x j : ℕ} (hK : 4 ≤ K) (hx : x < M) (hj : j < K - 4) :
    S K * x + 1 + j < R K M := by
  have : S K * (x + 1) ≤ S K * M := Nat.mul_le_mul_left _ hx
  rw [Nat.mul_succ] at this
  have hS : S K = K - 3 := rfl
  have hR : R K M = S K * M := rfl
  omega

theorem cross_input_tap {a b x j : ℕ} (hK : 4 ≤ K) (hj : j < K - 4) (hb : b < M) :
    Cross (S K * a, S K * b) (tap K M x j) ↔ a ≤ x ∧ x < b := by
  have := scale_lt_R (K := K) hK hb
  simp only [Cross, tap, scale_lt_tap hK hj, tap_lt_scale hK hj]
  omega

theorem not_cross_tap_input {a b x j : ℕ} (hK : 4 ≤ K) (hb : b < M) :
    ¬ Cross (tap K M x j) (S K * a, S K * b) := by
  have := scale_lt_R (K := K) hK hb
  simp only [Cross, tap]
  omega

theorem not_cross_input_rail {a b i : ℕ} (hK : 4 ≤ K) (hb : b < M) :
    ¬ Cross (S K * a, S K * b) (rail K M i) := by
  have := scale_lt_R (K := K) hK hb
  simp only [Cross, rail]
  omega

theorem not_cross_rail_input {a b i : ℕ} (hK : 4 ≤ K) (hb : b < M) :
    ¬ Cross (rail K M i) (S K * a, S K * b) := by
  have := scale_lt_R (K := K) hK hb
  simp only [Cross, rail]
  omega

theorem railIx_lt {x x' j : ℕ} (hK : 4 ≤ K) (h : x < x') (hx' : x' ≤ M) :
    railIx K M x' j < railIx K M x j := by
  have : K * (M - x') < K * (M - x) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  unfold railIx
  omega

theorem not_cross_tap_tap {x x' j : ℕ} (hK : 4 ≤ K) (hx' : x' < M) :
    ¬ Cross (tap K M x j) (tap K M x' j) := by
  simp only [Cross, tap]
  rintro ⟨h1, -, h3⟩
  have hxx : x < x' := by
    by_contra hc
    have : S K * x' ≤ S K * x := Nat.mul_le_mul_left _ (by omega)
    omega
  have := railIx_lt (j := j) hK hxx hx'.le
  omega

theorem cross_tap_rail {x j i : ℕ} (hK : 4 ≤ K) (hx : x < M) (hj : j < K - 4) :
    Cross (tap K M x j) (rail K M i) ↔ i ≤ railIx K M x j ∧ railIx K M x j + 2 ≤ i + K := by
  have := tapLeft_lt_R (M := M) hK hx hj
  simp only [Cross, tap, rail]
  omega

theorem not_cross_rail_tap {x j i : ℕ} (hK : 4 ≤ K) (hx : x < M) (hj : j < K - 4) :
    ¬ Cross (rail K M i) (tap K M x j) := by
  have := tapLeft_lt_R (M := M) hK hx hj
  simp only [Cross, tap, rail]
  omega

theorem cross_rail_rail {i i' : ℕ} (hK : 4 ≤ K) :
    Cross (rail K M i) (rail K M i') ↔ i < i' ∧ i' < i + K := by
  simp only [Cross, rail]
  omega

/-! #### The three kinds of chords -/

theorem length_pad (C : List (ℕ × ℕ)) : (pad K M C).length = C.length + P K M + T K M := by
  simp [pad]

theorem getElem_pad (C : List (ℕ × ℕ)) (i : ℕ) (hi : i < (pad K M C).length) :
    (pad K M C)[i] = chordAt K M C i := by
  simp [pad]

theorem chordAt_input {C : List (ℕ × ℕ)} {i : ℕ} (hi : i < C.length) :
    chordAt K M C i = (S K * C[i].1, S K * C[i].2) := by
  simp [chordAt, hi]

theorem chordAt_tap {C : List (ℕ × ℕ)} {t : ℕ} (ht : t < P K M) :
    chordAt K M C (C.length + t) = tap K M (t / (K - 4)) (t % (K - 4)) := by
  simp [chordAt, ht]

theorem chordAt_rail {C : List (ℕ × ℕ)} (r : ℕ) :
    chordAt K M C (C.length + P K M + r) = rail K M r := by
  rw [chordAt, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem tap_bounds {t : ℕ} (ht : t < P K M) : t / (K - 4) < M ∧ t % (K - 4) < K - 4 := by
  unfold P at ht
  have h4 : 0 < K - 4 := by
    rcases Nat.eq_zero_or_pos (K - 4) with h | h
    · simp [h] at ht
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul ht, Nat.mod_lt _ h4⟩

theorem adj_pad_iff {C : List (ℕ × ℕ)} {i j : Fin (pad K M C).length} :
    (circleGraph (pad K M C)).Adj i j ↔
      i ≠ j ∧ (Cross (chordAt K M C i) (chordAt K M C j) ∨
        Cross (chordAt K M C j) (chordAt K M C i)) := by
  simp only [circleGraph, SimpleGraph.fromRel_adj, getElem_pad, Cross, Fin.getElem_fin]

/-! #### From a 4-coloring of the input to a `K`-coloring of the padded chords -/

theorem mod_ne_of_lt {r s : ℕ} (h1 : r < s) (h2 : s < r + K) : r % K ≠ s % K := by
  intro h
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  rw [Nat.mod_eq_of_lt (by omega)] at h0
  omega

theorem railIx_succ_mod {x j : ℕ} (hj : j < K - 4) : (railIx K M x j + 1) % K = 4 + j := by
  rw [show railIx K M x j + 1 = K * (M - x) + (4 + j) by unfold railIx; omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

variable (K M) in
/-- The `K`-coloring of the padded chords built from a 4-coloring `h` of the input: input
chords keep their color, the tap for junk index `j` gets `4 + j`, rail chord `r` gets `r % K`. -/
def liftCol (hK : 4 ≤ K) (C : List (ℕ × ℕ)) (h : Fin C.length → Fin 4)
    (i : Fin (pad K M C).length) : Fin K :=
  if hi : i.val < C.length then ⟨h ⟨i, hi⟩, by omega⟩
  else if i.val < C.length + P K M then
    ⟨(4 + (i.val - C.length) % (K - 4)) % K, Nat.mod_lt _ (by omega)⟩
  else ⟨(i.val - C.length - P K M) % K, Nat.mod_lt _ (by omega)⟩

theorem liftCol_input (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (h : Fin C.length → Fin 4)
    {i : Fin (pad K M C).length} (hi : i.val < C.length) :
    (liftCol K M hK C h i).val = h ⟨i, hi⟩ := by
  simp [liftCol, hi]

theorem liftCol_tap (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (h : Fin C.length → Fin 4) {t : ℕ}
    (ht : t < P K M) (hi : C.length + t < (pad K M C).length) :
    (liftCol K M hK C h ⟨C.length + t, hi⟩).val = 4 + t % (K - 4) := by
  have hb := tap_bounds ht
  simp only [liftCol, show ¬ C.length + t < C.length by omega, dite_false,
    show C.length + t < C.length + P K M by omega, ite_true, Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem liftCol_rail (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (h : Fin C.length → Fin 4) (r : ℕ)
    (hi : C.length + P K M + r < (pad K M C).length) :
    (liftCol K M hK C h ⟨C.length + P K M + r, hi⟩).val = r % K := by
  simp only [liftCol, show ¬ C.length + P K M + r < C.length by omega, dite_false,
    show ¬ C.length + P K M + r < C.length + P K M by omega, ite_false]
  congr 1
  omega

theorem liftCol_ne (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (hM : ∀ c ∈ C, c.2 < M)
    (h : (circleGraph C).Coloring (Fin 4)) {i j : Fin (pad K M C).length} (hij : i ≠ j)
    (hc : Cross (chordAt K M C i) (chordAt K M C j)) :
    liftCol K M hK C h i ≠ liftCol K M hK C h j := by
  have hMi : ∀ (k : ℕ) (hk : k < C.length), C[k].2 < M := fun k hk => hM _ (List.getElem_mem hk)
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [ne_eq, Fin.mk.injEq] at hij
  rw [ne_eq, Fin.ext_iff]
  by_cases hi1 : i < C.length
  · rw [chordAt_input hi1] at hc
    rw [liftCol_input hK h hi1]
    by_cases hj1 : j < C.length
    · rw [chordAt_input hj1, cross_scale hK] at hc
      rw [liftCol_input hK h hj1]
      have hadj : (circleGraph C).Adj ⟨i, hi1⟩ ⟨j, hj1⟩ := by
        simp only [circleGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
        exact ⟨hij, Or.inl hc⟩
      exact fun e => h.valid hadj (Fin.ext e)
    · have := (h ⟨i, hi1⟩).isLt
      by_cases hj2 : j < C.length + P K M
      · obtain ⟨t, rfl⟩ : ∃ t, j = C.length + t := ⟨j - C.length, by omega⟩
        rw [liftCol_tap hK h (by omega)]
        omega
      · obtain ⟨r, rfl⟩ : ∃ r, j = C.length + P K M + r := ⟨j - C.length - P K M, by omega⟩
        rw [chordAt_rail] at hc
        exact absurd hc (not_cross_input_rail hK (hMi i hi1))
  · by_cases hi2 : i < C.length + P K M
    · obtain ⟨t, rfl⟩ : ∃ t, i = C.length + t := ⟨i - C.length, by omega⟩
      have ht : t < P K M := by omega
      rw [chordAt_tap ht] at hc
      obtain ⟨hx, hjt⟩ := tap_bounds ht
      rw [liftCol_tap hK h ht]
      by_cases hj1 : j < C.length
      · rw [chordAt_input hj1] at hc
        exact absurd hc (not_cross_tap_input hK (hMi j hj1))
      · by_cases hj2 : j < C.length + P K M
        · obtain ⟨t', rfl⟩ : ∃ t', j = C.length + t' := ⟨j - C.length, by omega⟩
          have ht' : t' < P K M := by omega
          rw [chordAt_tap ht'] at hc
          obtain ⟨hx', hjt'⟩ := tap_bounds ht'
          rw [liftCol_tap hK h ht']
          intro e
          have e' : t % (K - 4) = t' % (K - 4) := by omega
          rw [e'] at hc
          exact not_cross_tap_tap hK hx' hc
        · obtain ⟨r, rfl⟩ : ∃ r, j = C.length + P K M + r := ⟨j - C.length - P K M, by omega⟩
          rw [chordAt_rail, cross_tap_rail hK hx hjt] at hc
          rw [liftCol_rail hK h, ← railIx_succ_mod (M := M) (x := t / (K - 4)) hjt]
          exact fun e => mod_ne_of_lt (K := K) (by omega) (by omega) e.symm
    · obtain ⟨r, rfl⟩ : ∃ r, i = C.length + P K M + r := ⟨i - C.length - P K M, by omega⟩
      rw [chordAt_rail] at hc
      by_cases hj1 : j < C.length
      · rw [chordAt_input hj1] at hc
        exact absurd hc (not_cross_rail_input hK (hMi j hj1))
      · by_cases hj2 : j < C.length + P K M
        · obtain ⟨t', rfl⟩ : ∃ t', j = C.length + t' := ⟨j - C.length, by omega⟩
          have ht' : t' < P K M := by omega
          obtain ⟨hx', hjt'⟩ := tap_bounds ht'
          rw [chordAt_tap ht'] at hc
          exact absurd hc (not_cross_rail_tap hK hx' hjt')
        · obtain ⟨r', rfl⟩ : ∃ r', j = C.length + P K M + r' := ⟨j - C.length - P K M, by omega⟩
          rw [chordAt_rail, cross_rail_rail hK] at hc
          rw [liftCol_rail hK h, liftCol_rail hK h]
          exact mod_ne_of_lt hc.1 hc.2

theorem colorable_pad_of (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (hM : ∀ c ∈ C, c.2 < M)
    (h : (circleGraph C).Colorable 4) : (circleGraph (pad K M C)).Colorable K := by
  obtain ⟨h⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (liftCol K M hK C h) fun {i j} hadj => ?_⟩
  obtain ⟨hij, hc | hc⟩ := adj_pad_iff.mp hadj
  · exact liftCol_ne hK hM h hij hc
  · exact (liftCol_ne hK hM h (Ne.symm hij) hc).symm

/-! #### From a `K`-coloring of the padded chords to a 4-coloring of the input -/

section Back

variable (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (f : (circleGraph (pad K M C)).Coloring (Fin K))

theorem idx_lt {i : ℕ} (hi : i < C.length + P K M + T K M) : i < (pad K M C).length := by
  rw [length_pad]; exact hi

/-- The color of rail chord `r` (zero past the rail). -/
def rc (r : ℕ) : Fin K :=
  if h : r < T K M then f ⟨C.length + P K M + r, idx_lt (by omega)⟩ else ⟨0, by omega⟩

include hK in
theorem rc_ne {r r' : ℕ} (h1 : r < r') (h2 : r' < r + K) (h3 : r' < T K M) :
    rc hK f r ≠ rc hK f r' := by
  simp only [rc, show r < T K M by omega, h3, ↓reduceDIte]
  refine f.valid (adj_pad_iff.mpr ⟨?_, Or.inl ?_⟩)
  · simp only [ne_eq, Fin.mk.injEq]; omega
  · simp only [chordAt_rail]; exact (cross_rail_rail hK).mpr ⟨h1, h2⟩

include hK in
-- `K` consecutive rail chords cross pairwise, so they take every color.
theorem rc_window {r : ℕ} (hr : r + K ≤ T K M) (c : Fin K) : ∃ t < K, rc hK f (r + t) = c := by
  have hinj : Function.Injective fun t : Fin K => rc hK f (r + t) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact rc_ne hK f (by omega) (by omega) (by omega) hab
    · exact rc_ne hK f (by omega) (by omega) (by omega) hab.symm
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hinj) c
  exact ⟨t, t.isLt, ht⟩

include hK in
theorem rc_forced {r : ℕ} (hr : r + K ≤ T K M) {c : Fin K}
    (hc : ∀ t < K - 1, c ≠ rc hK f (r + t)) : c = rc hK f (r + (K - 1)) := by
  obtain ⟨t, ht, e⟩ := rc_window hK f hr c
  by_cases h : t < K - 1
  · exact absurd e.symm (hc t h)
  · rw [← e, show t = K - 1 by omega]

include hK in
theorem rc_period {r : ℕ} (hr : r + K < T K M) : rc hK f (r + K) = rc hK f r := by
  have := rc_forced hK f (r := r + 1) (by omega) (c := rc hK f r)
    (fun t ht => rc_ne hK f (by omega) (by omega) (by omega))
  rw [this, show r + 1 + (K - 1) = r + K by omega]

include hK in
theorem rc_mod {r : ℕ} (hr : r < T K M) : rc hK f r = rc hK f (r % K) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases h : r < K
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨q, rfl⟩ : ∃ q, r = q + K := ⟨r - K, by omega⟩
      rw [rc_period hK f hr, ih q (by omega) (by omega), Nat.add_mod_right]

include hK in
theorem tap_color {t : ℕ} (ht : t < P K M) (hi : C.length + t < (pad K M C).length) :
    f ⟨C.length + t, hi⟩ = rc hK f (4 + t % (K - 4)) := by
  obtain ⟨hx, hj⟩ := tap_bounds ht
  set m := railIx K M (t / (K - 4)) (t % (K - 4)) with hm
  have hm1 : K + 3 ≤ m := by
    have : K * 1 ≤ K * (M - t / (K - 4)) := Nat.mul_le_mul_left _ (by omega)
    rw [hm, railIx]; omega
  have hm2 : m + 2 ≤ K * M + K := by
    have : K * (M - t / (K - 4)) ≤ K * M := Nat.mul_le_mul_left K (Nat.sub_le _ _)
    rw [hm, railIx]; omega
  have hT : T K M = K * M + 2 * K := rfl
  have key := rc_forced hK f (r := m + 2 - K) (by omega) (c := f ⟨C.length + t, hi⟩) (by
    intro t' ht'
    simp only [rc, show m + 2 - K + t' < T K M by omega, ↓reduceDIte]
    refine f.valid (adj_pad_iff.mpr ⟨?_, Or.inl ?_⟩)
    · simp only [ne_eq, Fin.mk.injEq]; omega
    · rw [chordAt_tap ht, chordAt_rail, cross_tap_rail hK hx hj]; omega)
  rw [key, show m + 2 - K + (K - 1) = m + 1 by omega, rc_mod hK f (by omega), hm,
    railIx_succ_mod hj]

end Back

theorem colorable_of_pad (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (hC : ∀ c ∈ C, c.1 < c.2)
    (hM : ∀ c ∈ C, c.2 < M) (h : (circleGraph (pad K M C)).Colorable K) :
    (circleGraph C).Colorable 4 := by
  obtain ⟨f⟩ := h
  have hTK : K ≤ T K M := by unfold T; omega
  have hinj : Function.Injective fun r : Fin K => rc hK f r := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact rc_ne hK f h (by omega) (by omega) hab
    · exact rc_ne hK f h (by omega) (by omega) hab.symm
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hin : ∀ i : Fin C.length, C.length ≤ (pad K M C).length := fun _ => by
    rw [length_pad]; omega
  let inp (i : Fin C.length) : Fin (pad K M C).length :=
    ⟨i, by have := hin i; omega⟩
  have small : ∀ i, (e.symm (f (inp i))).val < 4 := by
    intro i
    by_contra hge
    set q := e.symm (f (inp i)) with hq
    have hfq : f (inp i) = rc hK f q := by
      have := e.apply_symm_apply (f (inp i))
      rw [← hq] at this
      exact this.symm
    rcases hab' : C[i.val] with ⟨a, b⟩
    have hlt : a < b := by have := hC _ (List.getElem_mem i.isLt); rwa [hab'] at this
    have hbM : b < M := by have := hM _ (List.getElem_mem i.isLt); rwa [hab'] at this
    have hK4 : 0 < K - 4 := by have := q.isLt; omega
    set j := q.val - 4 with hj
    have hjK : j < K - 4 := by have := q.isLt; omega
    set t := a * (K - 4) + j with ht
    have htP : t < P K M := by
      have : a * (K - 4) + (K - 4) ≤ M * (K - 4) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      unfold P; rw [Nat.mul_comm (K - 4) M]; omega
    have htd : t / (K - 4) = a := by
      rw [ht, Nat.add_comm, Nat.add_mul_div_right _ _ hK4, Nat.div_eq_of_lt hjK]; omega
    have htm : t % (K - 4) = j := by
      rw [ht, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjK]
    have hi : C.length + t < (pad K M C).length := by rw [length_pad]; omega
    have hcol := tap_color hK f htP hi
    rw [htm, show 4 + j = q.val by omega] at hcol
    refine f.valid (adj_pad_iff.mpr ⟨?_, Or.inl ?_⟩) (hfq.trans hcol.symm)
    · simp only [inp, ne_eq, Fin.mk.injEq]; omega
    · simp only [inp]
      rw [chordAt_input i.isLt, chordAt_tap htP, hab', htd, htm]
      exact (cross_input_tap hK hjK hbM).mpr ⟨le_rfl, hlt⟩
  refine ⟨SimpleGraph.Coloring.mk (fun i => ⟨(e.symm (f (inp i))).val, small i⟩)
    fun {i i'} hadj => ?_⟩
  simp only [ne_eq, Fin.mk.injEq]
  intro hv
  have := e.symm.injective (Fin.ext hv)
  refine f.valid ?_ this
  simp only [circleGraph, SimpleGraph.fromRel_adj] at hadj
  refine adj_pad_iff.mpr ⟨?_, ?_⟩
  · simp only [inp, ne_eq, Fin.mk.injEq]; exact fun h => hadj.1 (Fin.ext h)
  · simp only [inp, chordAt_input i.isLt, chordAt_input i'.isLt, cross_scale hK]
    exact hadj.2

/-! #### Well-formedness of the padded chords -/

/-- Endpoint `s` of a chord (`false`: left, `true`: right). -/
def ep (c : ℕ × ℕ) (s : Bool) : ℕ := if s then c.2 else c.1

theorem nodup_flatMap_iff {L : List (ℕ × ℕ)} (h : ∀ c ∈ L, c.1 < c.2) :
    (L.flatMap fun c => [c.1, c.2]).Nodup ↔
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (s s' : Bool),
        ep L[i] s = ep L[j] s' → i = j ∧ s = s' := by
  rw [List.nodup_flatMap, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨-, hd⟩ i j hi hj s s' e
    rcases lt_trichotomy i j with hij | rfl | hij
    · exfalso
      refine hd i j hi hj hij (a := ep L[i] s) ?_ ?_
      · cases s <;> simp [ep]
      · rw [e]; cases s' <;> simp [ep]
    · refine ⟨rfl, ?_⟩
      have := h _ (List.getElem_mem hi)
      cases s <;> cases s' <;> simp [ep] at e ⊢ <;> omega
    · exfalso
      refine hd j i hj hi hij (a := ep L[j] s') ?_ ?_
      · cases s' <;> simp [ep]
      · rw [← e]; cases s <;> simp [ep]
  · intro hd
    refine ⟨fun c hc => by simpa using (h c hc).ne, fun i j hi hj hij => ?_⟩
    simp only [List.disjoint_cons_left, List.mem_cons, List.not_mem_nil, or_false,
      List.disjoint_nil_left, and_true]
    have k := fun s s' e => (hd i j hi hj s s' e).1
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rcases h' with h' | h'
    · exact absurd (k false false h') (by omega)
    · exact absurd (k false true h') (by omega)
    · exact absurd (k true false h') (by omega)
    · exact absurd (k true true h') (by omega)

theorem lt_of_mem_pad (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (hC : ∀ c ∈ C, c.1 < c.2)
    {i : ℕ} (hi : i < C.length + P K M + T K M) :
    (chordAt K M C i).1 < (chordAt K M C i).2 := by
  by_cases h1 : i < C.length
  · rw [chordAt_input h1]
    exact Nat.mul_lt_mul_of_pos_left (hC _ (List.getElem_mem h1)) (S_pos hK)
  · by_cases h2 : i < C.length + P K M
    · obtain ⟨t, rfl⟩ : ∃ t, i = C.length + t := ⟨i - C.length, by omega⟩
      have ht : t < P K M := by omega
      obtain ⟨hx, hj⟩ := tap_bounds ht
      rw [chordAt_tap ht]
      have := tapLeft_lt_R (M := M) hK hx hj
      simp only [tap]; omega
    · obtain ⟨r, rfl⟩ : ∃ r, i = C.length + P K M + r := ⟨i - C.length - P K M, by omega⟩
      rw [chordAt_rail]; simp only [rail]; omega

-- Decoding a tap's left endpoint.
theorem tapLeft_inj {x x' j j' : ℕ} (hK : 4 ≤ K) (hj : j < K - 4) (hj' : j' < K - 4)
    (e : S K * x + 1 + j = S K * x' + 1 + j') : x = x' ∧ j = j' := by
  have hS : S K = K - 3 := rfl
  have h1 : (S K * x + (1 + j)) / S K = x := by
    rw [Nat.mul_add_div (S_pos hK), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h2 : (S K * x' + (1 + j')) / S K = x' := by
    rw [Nat.mul_add_div (S_pos hK), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hx : x = x' := by
    rw [← h1, ← h2]; congr 1; omega
  subst hx; omega

theorem railIx_inj {x x' j j' : ℕ} (hx : x < M) (hx' : x' < M) (hj : j < K - 4)
    (hj' : j' < K - 4) (e : railIx K M x j = railIx K M x' j') : x = x' ∧ j = j' := by
  unfold railIx at e
  have h1 := congrArg (· % K) e
  have h2 := congrArg (· / K) e
  simp only [show ∀ y, K * y + 3 + j = K * y + (3 + j) from fun _ => by omega,
    show ∀ y, K * y + 3 + j' = K * y + (3 + j') from fun _ => by omega] at h1 h2
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)] at h2
  omega

theorem tap_index {t t' : ℕ}
    (hx : t / (K - 4) = t' / (K - 4)) (hj : t % (K - 4) = t' % (K - 4)) : t = t' := by
  rw [← Nat.div_add_mod t (K - 4), ← Nat.div_add_mod t' (K - 4), hx, hj]

variable (K M) in
/-- The kind of index `i`: input chord (0), tap (1) or rail chord (2). -/
def kind (C : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  if i < C.length then 0 else if i < C.length + P K M then 1 else 2

theorem scale_mod (a : ℕ) : S K * a % S K = 0 := Nat.mul_mod_right _ _

theorem tapLeft_mod {x j : ℕ} (hj : j < K - 4) : (S K * x + 1 + j) % S K = 1 + j := by
  have hS : S K = K - 3 := rfl
  rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem ep_inj_aux (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (hC : WellFormed C)
    (hM : ∀ c ∈ C, c.2 < M) {i j : ℕ} (hi : i < C.length + P K M + T K M)
    (hj : j < C.length + P K M + T K M) (hk : kind K M C i ≤ kind K M C j) {s s' : Bool}
    (e : ep (chordAt K M C i) s = ep (chordAt K M C j) s') : i = j ∧ s = s' := by
  have hCi := (nodup_flatMap_iff hC.1).mp hC.2
  have hMi : ∀ (k : ℕ) (hk : k < C.length), C[k].2 < M := fun k hk => hM _ (List.getElem_mem hk)
  have hlt : ∀ (k : ℕ) (hk : k < C.length), C[k].1 < C[k].2 :=
    fun k hk => hC.1 _ (List.getElem_mem hk)
  have hR : R K M = S K * M := rfl
  unfold kind at hk
  by_cases hi1 : i < C.length
  · rw [chordAt_input hi1] at e
    have hvi : ep (S K * C[i].1, S K * C[i].2) s = S K * ep C[i] s := by cases s <;> rfl
    have hbi : S K * ep C[i] s < R K M := by
      cases s
      · exact scale_lt_R hK (by have := hlt i hi1; have := hMi i hi1; simp [ep]; omega)
      · exact scale_lt_R hK (by simpa [ep] using hMi i hi1)
    rw [hvi] at e
    by_cases hj1 : j < C.length
    · rw [chordAt_input hj1] at e
      have hvj : ep (S K * C[j].1, S K * C[j].2) s' = S K * ep C[j] s' := by cases s' <;> rfl
      rw [hvj, Nat.mul_left_cancel_iff (S_pos hK)] at e
      exact hCi i j hi1 hj1 s s' e
    · by_cases hj2 : j < C.length + P K M
      · obtain ⟨t, rfl⟩ : ∃ t, j = C.length + t := ⟨j - C.length, by omega⟩
        have ht : t < P K M := by omega
        obtain ⟨hx, hjt⟩ := tap_bounds ht
        rw [chordAt_tap ht] at e
        cases s'
        · have := congrArg (· % S K) e
          simp only [tap, ep, Bool.false_eq_true, ↓reduceIte, scale_mod, tapLeft_mod hjt] at this
          omega
        · generalize S K * ep C[i] s = v at e hbi
          simp only [tap, ep, ↓reduceIte] at e; omega
      · obtain ⟨r, rfl⟩ : ∃ r, j = C.length + P K M + r := ⟨j - C.length - P K M, by omega⟩
        rw [chordAt_rail] at e
        generalize S K * ep C[i] s = v at e hbi
        cases s' <;> simp only [rail, ep, Bool.false_eq_true, ↓reduceIte] at e <;> omega
  · rw [ite_eq_right hi1] at hk
    by_cases hi2 : i < C.length + P K M
    · obtain ⟨t, rfl⟩ : ∃ t, i = C.length + t := ⟨i - C.length, by omega⟩
      have ht : t < P K M := by omega
      obtain ⟨hx, hjt⟩ := tap_bounds ht
      have hl := tapLeft_lt_R (M := M) hK hx hjt
      rw [chordAt_tap ht] at e
      by_cases hj1 : j < C.length
      · simp [hj1, show C.length + t < C.length + P K M by omega] at hk
      · by_cases hj2 : j < C.length + P K M
        · obtain ⟨t', rfl⟩ : ∃ t', j = C.length + t' := ⟨j - C.length, by omega⟩
          have ht' : t' < P K M := by omega
          obtain ⟨hx', hjt'⟩ := tap_bounds ht'
          have hl' := tapLeft_lt_R (M := M) hK hx' hjt'
          rw [chordAt_tap ht'] at e
          cases s <;> cases s' <;> simp only [tap, ep, Bool.false_eq_true, ↓reduceIte] at e
          · obtain ⟨h1, h2⟩ := tapLeft_inj hK hjt hjt' e
            exact ⟨by rw [tap_index h1 h2], rfl⟩
          · omega
          · omega
          · obtain ⟨h1, h2⟩ := railIx_inj hx hx' hjt hjt' (by omega)
            exact ⟨by rw [tap_index h1 h2], rfl⟩
        · obtain ⟨r, rfl⟩ : ∃ r, j = C.length + P K M + r := ⟨j - C.length - P K M, by omega⟩
          rw [chordAt_rail] at e
          cases s <;> cases s' <;> simp only [tap, rail, ep, Bool.false_eq_true, ↓reduceIte] at e
            <;> omega
    · obtain ⟨r, rfl⟩ : ∃ r, i = C.length + P K M + r := ⟨i - C.length - P K M, by omega⟩
      rw [chordAt_rail] at e
      rw [ite_eq_right hi2] at hk
      by_cases hj1 : j < C.length
      · simp [hj1] at hk
      · by_cases hj2 : j < C.length + P K M
        · simp [hj1, hj2] at hk
        · obtain ⟨r', rfl⟩ : ∃ r', j = C.length + P K M + r' := ⟨j - C.length - P K M, by omega⟩
          rw [chordAt_rail] at e
          cases s <;> cases s' <;> simp only [rail, ep, Bool.false_eq_true, ↓reduceIte] at e
          · exact ⟨by omega, rfl⟩
          · omega
          · omega
          · exact ⟨by omega, rfl⟩

theorem wellFormed_pad (hK : 4 ≤ K) {C : List (ℕ × ℕ)} (hC : WellFormed C)
    (hM : ∀ c ∈ C, c.2 < M) : WellFormed (pad K M C) := by
  have hlt : ∀ c ∈ pad K M C, c.1 < c.2 := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact lt_of_mem_pad hK hC.1 i.isLt
  refine ⟨hlt, (nodup_flatMap_iff hlt).mpr fun i j hi hj s s' e => ?_⟩
  rw [getElem_pad, getElem_pad] at e
  rw [length_pad] at hi hj
  rcases le_total (kind K M C i) (kind K M C j) with hk | hk
  · exact ep_inj_aux hK hC hM hi hj hk e
  · obtain ⟨h1, h2⟩ := ep_inj_aux hK hC hM hj hi hk e.symm
    exact ⟨h1.symm, h2.symm⟩

end Pad

/-- Padding preserves well-formedness for inputs with endpoints below `M`, and turns
4-colorability into `K`-colorability. -/
theorem pad_spec (K M : ℕ) (hK : 4 ≤ K) (C : List (ℕ × ℕ)) (hC : WellFormed C)
    (hM : ∀ c ∈ C, c.2 < M) :
    WellFormed (Pad.pad K M C) ∧
      ((circleGraph (Pad.pad K M C)).Colorable K ↔ (circleGraph C).Colorable 4) :=
  ⟨Pad.wellFormed_pad hK hC hM, Pad.colorable_of_pad hK hC.1 hM, Pad.colorable_pad_of hK hM⟩

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan BinaryNatArith
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Word := List Bool
private abbrev Model := List (ℕ × ℕ)

namespace Pad

/-! ### Emitting the padded instance -/

-- Loop bounds are in unary (`PolyCount`); coordinates and indices are in binary.
private abbrev Bin (u : Word → ℕ) := IsPolyTime fun s => bitEncode (u s)

variable {u v : Word → ℕ} {C : Word → Model}

private theorem Bin.const (a : ℕ) : Bin (fun _ => a) := polyConst _

private theorem Bin.op (f : ℕ × ℕ → ℕ)
    (hf : ∃ F : Word → Word, IsPolyTime F ∧ ∀ p, F (bitEncode p) = bitEncode (f p))
    (hu : Bin u) (hv : Bin v) : Bin (fun s => f (u s, v s)) := by
  obtain ⟨F, hp, he⟩ := hf
  have hpq : IsPolyTime fun s => bitEncode (u s, v s) := polyPack hu hv
  simpa only [Function.comp_def, he] using hpq.comp hp

private theorem Bin.add (hu : Bin u) (hv : Bin v) : Bin (fun s => u s + v s) :=
  Bin.op (fun p => p.1 + p.2) natAdd_raw hu hv

private theorem Bin.sub (hu : Bin u) (hv : Bin v) : Bin (fun s => u s - v s) :=
  Bin.op (fun p => p.1 - p.2) natSub_raw hu hv

private theorem Bin.mul (hu : Bin u) (hv : Bin v) : Bin (fun s => u s * v s) :=
  Bin.op (fun p => p.1 * p.2) natMul_raw hu hv

private theorem Bin.div (hu : Bin u) (hv : Bin v) : Bin (fun s => u s / v s) :=
  Bin.op (fun p => p.1 / p.2) natDiv_raw hu hv

private theorem Bin.mod (hu : Bin u) (hv : Bin v) : Bin (fun s => u s % v s) :=
  Bin.op (fun p => p.1 % p.2) natMod_raw hu hv

private theorem Bin.lt (hu : Bin u) (hv : Bin v) : IsPolyTime fun s => decide (u s < v s) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatLt hu hv

private theorem Bin.pair (hu : Bin u) (hv : Bin v) :
    IsPolyTime fun s => bitEncode (u s, v s) := polyPack hu hv

private theorem numChords (hC : IsPolyTime fun s => bitEncode (C s)) :
    PolyCount (fun s => (C s).length) := by
  have eq (L : Model) : (frameMarks (bitEncode L)).length = L.length := by
    change (frameMarks ((L.map bitEncode).map delimit).flatten).length = L.length
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  simpa only [Function.comp_def, eq] using PolyCount.length (hC.comp hm)

private theorem endpoints (hC : IsPolyTime fun s => bitEncode (C s)) (hi : Bin u) :
    Bin (fun s => ((C s).getD (u s) (0, 0)).1) ∧ Bin (fun s => ((C s).getD (u s) (0, 0)).2) := by
  have eq (L : Model) (i : ℕ) :
      firstFrame (frameAt (bitEncode i) (bitEncode L)) = bitEncode (L.getD i (0, 0)).1 ∧
      afterFrame (frameAt (bitEncode i) (bitEncode L)) = bitEncode (L.getD i (0, 0)).2 := by
    change firstFrame (frameAt (encodeNat i) ((L.map bitEncode).map delimit).flatten) = _ ∧
      afterFrame (frameAt (encodeNat i) ((L.map bitEncode).map delimit).flatten) = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD,
      List.getElem?_map]
    cases L[i]? with
    | none => exact ⟨rfl, rfl⟩
    | some p => exact ⟨firstFrame_delimit (bitEncode p.1) (bitEncode p.2),
        afterFrame_delimit (bitEncode p.1) (bitEncode p.2)⟩
  have h := polyFrameAt hi hC
  constructor
  · simpa only [Function.comp_def, fun L i => (eq L i).1] using h.comp polyFirstFrame
  · simpa only [Function.comp_def, fun L i => (eq L i).2] using h.comp polyAfterFrame

private theorem emitChord (K : ℕ) (hM : Bin v) (hC : IsPolyTime fun s => bitEncode (C s))
    (hi : Bin u) : IsPolyTime fun s => bitEncode (chordAt K (v s) (C s) (u s)) := by
  have hn : Bin fun s => (C s).length := (numChords hC).binary
  have hp := (Bin.const (K - 4)).mul hM
  have hr := (Bin.const (S K)).mul hM
  obtain ⟨ha, hb⟩ := endpoints hC hi
  have hinput := ((Bin.const (S K)).mul ha).pair ((Bin.const (S K)).mul hb)
  have hx := (hi.sub hn).div (.const (K - 4))
  have hj := (hi.sub hn).mod (.const (K - 4))
  have hm := (((Bin.const K).mul (hM.sub hx)).add (.const 3)).add hj
  have htap := ((((Bin.const (S K)).mul hx).add (.const 1)).add hj).pair
    ((hr.add ((Bin.const 4).mul hm)).add (.const 3))
  have hl := hr.add ((Bin.const 4).mul ((hi.sub hn).sub hp))
  have hrail := hl.pair ((hl.add (.const (4 * K))).sub (.const 2))
  convert polyIte (hi.lt hn) hinput (polyIte (hi.lt (hn.add hp)) htap hrail) using 2 with s
  simp only [chordAt, decide_eq_true_eq]
  split_ifs <;> first | rfl | (unfold P at *; omega)

private theorem emit (K : ℕ) (hM : PolyCount v) (hC : IsPolyTime fun s => bitEncode (C s)) :
    IsPolyTime fun s => bitEncode (pad K (v s) (C s)) := by
  have hn : PolyCount fun s => (C s).length + P K (v s) + T K (v s) :=
    ((numChords hC).add ((PolyCount.const (K - 4)).mul hM)).add
      (((PolyCount.const K).mul hM).add (.const (2 * K)))
  have eq (M : ℕ) (L : Model) : pad K M L =
      (List.range (L.length + P K M + T K M)).map (chordAt K M L) := by
    apply List.ext_getElem <;> simp [pad]
  simp only [eq, bitEncode_eq_flatMap, List.flatMap_map]
  refine polyFlatMapRange (f := fun s i => delimit (bitEncode (chordAt K (v s) (C s) i))) hn ?_
  exact (emitChord K (v := fun s => v (afterFrame s)) (C := fun s => C (afterFrame s))
    (u := fun s => (firstFrame s).length) (polyAfterFrame.comp hM.binary) (polyAfterFrame.comp hC)
    (PolyCount.length polyFirstFrame).binary).comp polyDelimit

end Pad

namespace Tile

-- A port records the one end of a through chord lying in the tile, together with
-- its colour. Each internal chord avoids the port colours strictly between its ends.
private abbrev Port := ℕ × Fin 4
private abbrev Paint := (ℕ × ℕ) × Fin 4

private def fits (p : ℕ × ℕ) (c : Fin 4) (ports : List Port) (painted : List Paint) : Bool :=
  ports.all (fun v => c != v.2 || !(p.1 < v.1 && v.1 < p.2)) &&
    painted.all fun q => c != q.2 ||
      !((p.1 < q.1.1 && q.1.1 < p.2 && p.2 < q.1.2) ||
        (q.1.1 < p.1 && p.1 < q.1.2 && q.1.2 < p.2))

private def extend (ports : List Port) : List Paint → Model → Bool
  | _, [] => true
  | paint, p :: ps => [0, 1, 2, 3].any fun c =>
      fits p c ports paint && extend ports ((p, c) :: paint) ps

private def lo (a : Bool) : Fin 4 := if a then 1 else 0
private def hi (a : Bool) : Fin 4 := if a then 3 else 2

-- The three chords on 7, ..., 14 force the two middle ports to agree. They lie
-- entirely between successive ends of the other chords.
private def tie : Model := [(7, 12), (8, 13), (9, 14)]

private def meet : Model := [(1, 15), (0, 5), (4, 18), (6, 22), (17, 23), (16, 20)] ++ tie
private def dup : Model := [(0, 21), (1, 6), (3, 16), (5, 18), (15, 20)] ++ tie
private def neg : Model := [(0, 13), (1, 6), (2, 8), (5, 11), (7, 12)]

private def meetPorts (a b c d e f : Bool) : List Port :=
  [(3, lo a), (10, lo b), (11, lo c), (21, lo d), (2, hi e), (19, hi f)]

private def dupPorts (a b c d e f : Bool) : List Port :=
  [(2, lo a), (10, lo b), (11, lo c), (19, lo d), (4, hi e), (17, hi f)]

-- The kernel checks all 64 boundary assignments and extensions along the eight chords.
set_option maxHeartbeats 4000000 in -- Exhaust the six port colours and local extensions.
set_option maxRecDepth 8192 in -- The kernel reduces nested searches along the chords.
private theorem dup_spec : ∀ a b c d e f,
    extend (dupPorts a b c d e f) [] dup = true ↔
      b = c ∧ (a ≠ b ↔ e = f) ∧ (c ≠ d ↔ e = f) := by decide +kernel

private def negPorts (a b e f : Bool) : List Port :=
  [(3, lo a), (9, lo b), (4, hi e), (10, hi f)]

set_option maxHeartbeats 4000000 in -- Exhaust the six port colours and local extensions.
set_option maxRecDepth 8192 in -- The kernel reduces nested searches along the chords.
private theorem meet_spec : ∀ a b c d e f,
    extend (meetPorts a b c d e f) [] meet = true ↔
      b = c ∧ ((a ≠ b ∧ c ≠ d) ↔ e ≠ f) := by decide +kernel

set_option maxHeartbeats 1000000 in -- Check every colour choice at the four ports.
private theorem neg_spec : ∀ a b e f,
    extend (negPorts a b e f) [] neg = true ↔ (a ≠ b ↔ e = f) := by decide +kernel

-- Compatibility is symmetric. Ports stand for chords with one endpoint in this tile;
-- test just the endpoint here, as the second one lies outside every local chord.
private def compatible (x y : Paint) : Prop :=
  (Pad.Cross x.1 y.1 ∨ Pad.Cross y.1 x.1) → x.2 ≠ y.2

private def avoids (x : Paint) (v : Port) : Prop :=
  x.1.1 < v.1 → v.1 < x.1.2 → x.2 ≠ v.2

private theorem compatible_symm {x y : Paint} (h : compatible x y) : compatible y x :=
  fun h' => (h h'.symm).symm

private theorem fits_iff (p : ℕ × ℕ) (c : Fin 4) (ports : List Port) (paint : List Paint) :
    fits p c ports paint = true ↔
      (∀ v ∈ ports, avoids (p, c) v) ∧ ∀ q ∈ paint, compatible (p, c) q := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq, avoids, compatible,
    Pad.Cross, and_assoc]
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨fun v hv h₁ h₂ => (hp v hv).resolve_right (not_not.mpr ⟨h₁, h₂⟩),
      fun q hq' h => (hq q hq').resolve_right (not_not.mpr h)⟩
  · rintro ⟨hp, hq⟩
    refine ⟨fun v hv => or_iff_not_imp_right.mpr fun h => ?_,
      fun q hq' => or_iff_not_imp_right.mpr fun h => hq q hq' (not_not.mp h)⟩
    exact hp v hv (not_not.mp h).1 (not_not.mp h).2

private theorem extend_iff (ports : List Port) (paint : List Paint) (ps : Model) :
    extend ports paint ps = true ↔ ∃ rest : List Paint, rest.map Prod.fst = ps ∧
      rest.Pairwise compatible ∧ ∀ x ∈ rest, (∀ v ∈ ports, avoids x v) ∧
        ∀ y ∈ paint, compatible x y := by
  induction ps generalizing paint with
  | nil => simp [extend]
  | cons p ps ih =>
    have mem : ∀ c : Fin 4, c ∈ [0, 1, 2, 3] := by decide
    rw [extend, List.any_eq_true]
    simp only [Bool.and_eq_true, fits_iff, ih]
    constructor
    · rintro ⟨c, -, ⟨hport, hprev⟩, rest, he, hp, h⟩
      refine ⟨(p, c) :: rest, by simp [he], List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
      · exact fun y hy => compatible_symm ((h y hy).2 _ List.mem_cons_self)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hport, hprev⟩
        · exact ⟨(h y hy).1, fun z hz => (h y hy).2 z (List.mem_cons_of_mem _ hz)⟩
    · rintro ⟨_ | ⟨⟨q, c⟩, rest⟩, he, hp, h⟩
      · simp at he
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨hall, hr⟩ := List.pairwise_cons.mp hp
      refine ⟨c, mem c, h _ List.mem_cons_self, rest, he, hr, ?_⟩
      intro y hy
      obtain ⟨hport, hprev⟩ := h y (List.mem_cons_of_mem _ hy)
      refine ⟨hport, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact compatible_symm (hall y hy)
      · exact hprev z hz

private theorem colorable_iff (L : Model) :
    (circleGraph L).Colorable 4 ↔ ∃ P : List Paint, P.map Prod.fst = L ∧ P.Pairwise compatible := by
  constructor
  · rintro ⟨f⟩
    refine ⟨List.ofFn (fun i : Fin L.length => (L[i.val], f i)), ?_, ?_⟩
    · apply List.ext_getElem <;> simp
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn, compatible]
      intro hc
      refine f.valid (show (circleGraph L).Adj ⟨i, hi⟩ ⟨j, hj⟩ from ?_)
      simp only [circleGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hij.ne (congrArg Fin.val h), hc⟩
  · rintro ⟨P, rfl, hp⟩
    let g (i : Fin (P.map Prod.fst).length) : Fin 4 := P[i.val]'(by simpa using i.isLt) |>.2
    refine ⟨SimpleGraph.Coloring.mk g fun {i j} hij => ?_⟩
    have hi : i.val < P.length := by simpa using i.isLt
    have hj : j.val < P.length := by simpa using j.isLt
    simp only [circleGraph, SimpleGraph.fromRel_adj] at hij
    obtain ⟨hne, hc⟩ := hij
    have h : compatible P[i.val] P[j.val] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact List.pairwise_iff_getElem.mp hp _ _ hi hj h
      · exact compatible_symm (List.pairwise_iff_getElem.mp hp _ _ hj hi h)
    apply h
    simpa only [Pad.Cross, Fin.getElem_fin, List.getElem_map] using hc

end Tile

/-! ### Planar programs on a row of bits

A logical step uses two rows, so the order of the tracks is restored. Tracks outside
an instruction pass through two inversions. The active tracks use `neg; dup` for a copy,
`meet; neg` for NAND and `dup; meet` for inversion. A check consumes a true bit:
invert, then require equal colours on the two ends with a clique of three chords.
-/

namespace Circuit

private inductive Kind
  | copy | nand | inv | check
  deriving DecidableEq

private abbrev Code := List (ℕ × Kind)

private def front : Kind → Word → Option Word
  | .copy, a :: xs => some (a :: a :: xs)
  | .nand, a :: b :: xs => some ((!(a && b)) :: xs)
  | .inv, a :: xs => some ((!a) :: xs)
  | .check, true :: xs => some xs
  | _, _ => none

private def step (k : Kind) : ℕ → Word → Option Word
  | 0, xs => front k xs
  | i + 1, x :: xs => (step k i xs).map (x :: ·)
  | _ + 1, [] => none

private def run : Code → Word → Option Word
  | [], xs => some xs
  | (i, k) :: p, xs => (step k i xs).bind (run p)

private theorem run_append (p q : Code) (xs : Word) :
    run (p ++ q) xs = (run p xs).bind (run q) := by
  induction p generalizing xs with
  | nil => rfl
  | cons ik p ih =>
    obtain ⟨i, k⟩ := ik
    simp only [List.cons_append, run, Option.bind_assoc]
    exact congrArg _ (funext ih)

private def atPos (i : ℕ) (p : Code) : Code := p.map fun q => (i + q.1, q.2)

private theorem step_skip (k : Kind) (i : ℕ) (xs ys : Word) :
    step k (xs.length + i) (xs ++ ys) = (step k i ys).map (xs ++ ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_add, List.cons_append, step, ih]
    simp [Function.comp_def]

private theorem run_atPos (p : Code) (xs ys : Word) :
    run (atPos xs.length p) (xs ++ ys) = (run p ys).map (xs ++ ·) := by
  induction p generalizing ys with
  | nil => rfl
  | cons ik p ih =>
    obtain ⟨i, k⟩ := ik
    simp only [atPos, List.map_cons, run, step_skip]
    cases step k i ys with
    | none => rfl
    | some zs => exact ih zs

-- Copy x, y and compute t = NAND(x, y) between them. Duplicate t, NAND each
-- copy with its neighbour and combine the results. The two outer wires never cross.
private def xorCode : Code :=
  [(0, .copy), (2, .copy), (1, .nand), (1, .copy), (0, .nand), (1, .nand), (0, .nand)]

private def addLeft : Code := (0, Kind.copy) :: atPos 1 xorCode
private def addRight : Code := (1, Kind.copy) :: xorCode
private def swap : Code := addLeft ++ addRight ++ addLeft

private theorem run_xor (a b : Bool) (xs : Word) :
    run xorCode (a :: b :: xs) = some ((a ^^ b) :: xs) := by
  cases a <;> cases b <;> rfl

private theorem run_addLeft (a b : Bool) (xs : Word) :
    run addLeft (a :: b :: xs) = some (a :: (a ^^ b) :: xs) := by
  change run (atPos [a].length xorCode) ([a] ++ (a :: b :: xs)) = _
  rw [run_atPos, run_xor]
  rfl

private theorem run_addRight (a b : Bool) (xs : Word) :
    run addRight (a :: b :: xs) = some ((a ^^ b) :: b :: xs) :=
  run_xor a b (b :: xs)

private theorem run_swap (a b : Bool) (xs : Word) :
    run swap (a :: b :: xs) = some (b :: a :: xs) := by
  simp only [swap, run_append, run_addLeft, run_addRight, Option.bind_some]
  cases a <;> cases b <;> rfl

-- Assert that two adjacent bits are not both true, leaving both bits in place.
private def exclude : Code := [(0, .copy), (2, .copy), (1, .nand), (1, .check)]

private theorem run_exclude (a b : Bool) (xs : Word) :
    run exclude (a :: b :: xs) = if a && b then none else some (a :: b :: xs) := by
  cases a <;> cases b <;> rfl

-- Keep all three bits, and require that at least one is true.
private def three (p : Code) : Code :=
  [(0, .copy), (2, .copy), (1, .inv), (2, .inv), (1, .nand)] ++ atPos 2 p ++
    [(2, .copy), (1, .inv), (2, .inv), (1, .nand), (1, .check)] ++ atPos 1 p

private def triple : Code := three swap

-- Keep the permutation subprogram abstract to avoid normalizing its expansion.
private theorem run_three (p : Code) (hp : ∀ (a b : Bool) (s : Word),
    run p (a :: b :: s) = some (b :: a :: s)) (a b c : Bool) (xs : Word) :
    run (three p) (a :: b :: c :: xs) =
      if a || b || c then some (a :: b :: c :: xs) else none := by
  have h₁ (x y z : Bool) : run (atPos 1 p) (x :: y :: z :: xs) = some (x :: z :: y :: xs) := by
    change run (atPos [x].length p) ([x] ++ (y :: z :: xs)) = _
    rw [run_atPos, hp]
    rfl
  have h₂ (v x y z : Bool) : run (atPos 2 p) (v :: x :: y :: z :: xs) =
      some (v :: x :: z :: y :: xs) := by
    change run (atPos [v, x].length p) ([v, x] ++ (y :: z :: xs)) = _
    rw [run_atPos, hp]
    rfl
  simp only [three, run_append, run, step, front, Option.map_some, Option.bind_some, h₂]
  cases a <;> cases b <;> cases c <;> simp [h₁]

private theorem run_triple (a b c : Bool) (xs : Word) :
    run triple (a :: b :: c :: xs) =
      if a || b || c then some (a :: b :: c :: xs) else none :=
  run_three swap run_swap a b c xs

private def bridge (p : Code) : ℕ → Code
  | 0 => exclude
  | d + 1 => p ++ atPos 1 (bridge p d) ++ p

private def gap := bridge swap

private theorem run_bridge (p : Code) (hp : ∀ (a b : Bool) (s : Word),
    run p (a :: b :: s) = some (b :: a :: s)) (a b : Bool) (ys zs : Word) :
    run (bridge p ys.length) (a :: (ys ++ b :: zs)) =
      if a && b then none else some (a :: (ys ++ b :: zs)) := by
  induction ys with
  | nil => exact run_exclude a b zs
  | cons x ys ih =>
    rw [List.length_cons, bridge, run_append, run_append, List.cons_append, hp,
      Option.bind_some]
    change (run (atPos [x].length (bridge p ys.length)) ([x] ++ (a :: (ys ++ b :: zs)))).bind _ = _
    rw [run_atPos, ih]
    split
    · rfl
    · exact hp x a (ys ++ b :: zs)

private theorem run_gap (a b : Bool) (ys zs : Word) :
    run (gap ys.length) (a :: (ys ++ b :: zs)) =
      if a && b then none else some (a :: (ys ++ b :: zs)) :=
  run_bridge swap run_swap a b ys zs

private def bit (s : Word) (i : ℕ) := s.getD i false

private def Checks (p : Code) (s : Word) (P : Prop) :=
  ∀ t, run p s = some t ↔ P ∧ t = s

private theorem Checks.append {p q : Code} {s : Word} {P Q : Prop}
    (hp : Checks p s P) (hq : Checks q s Q) : Checks (p ++ q) s (P ∧ Q) := by
  intro t
  rw [run_append, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨w, hw, ht⟩
    obtain ⟨h, rfl⟩ := (hp w).mp hw
    obtain ⟨k, rfl⟩ := (hq t).mp ht
    exact ⟨⟨h, k⟩, rfl⟩
  · rintro ⟨⟨h, k⟩, he⟩
    subst t
    exact ⟨s, (hp s).mpr ⟨h, rfl⟩, (hq s).mpr ⟨k, rfl⟩⟩

private theorem Checks.blocks {α : Type} {p : α → Code} {P : α → Prop} {s : Word}
    (l : List α) (h : ∀ x ∈ l, Checks (p x) s (P x)) :
    Checks (l.flatMap p) s (∀ x ∈ l, P x) := by
  induction l with
  | nil => simp [Checks, run, eq_comm]
  | cons x l ih =>
    rw [List.flatMap_cons, List.forall_mem_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem checks_triple {s : Word} {i : ℕ} (hi : i + 2 < s.length) :
    Checks (atPos i triple) s (bit s i || bit s (i + 1) || bit s (i + 2)) := by
  obtain ⟨xs, a, b, c, ys, rfl, rfl⟩ : ∃ (xs : Word) (a b c : Bool) (ys : Word),
      i = xs.length ∧ s = xs ++ a :: b :: c :: ys := by
    refine ⟨s.take i, s[i], s[i + 1], s[i + 2], s.drop (i + 3), by simp; omega, ?_⟩
    rw [← List.drop_eq_getElem_cons (show i + 2 < s.length by omega),
      ← List.drop_eq_getElem_cons (show i + 1 < s.length by omega),
      ← List.drop_eq_getElem_cons (show i < s.length by omega), List.take_append_drop]
  intro t
  rw [run_atPos, run_triple]
  simp only [bit, List.getD, List.getElem?_append_right (by omega : xs.length ≤ xs.length),
    List.getElem?_append_right (by omega : xs.length ≤ xs.length + 1),
    List.getElem?_append_right (by omega : xs.length ≤ xs.length + 2), Nat.add_sub_cancel_left,
    Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  split
  · rename_i h
    rw [and_iff_right h, Option.map_some, Option.some.injEq, eq_comm]
  · rename_i h
    exact iff_of_false (by simp) (fun v => h v.1)

private def compare (i j : ℕ) := atPos i (gap (j - i - 1))

private theorem checks_compare {s : Word} {i j : ℕ} (hij : i < j) (hj : j < s.length) :
    Checks (compare i j) s (¬ (bit s i && bit s j) = true) := by
  let xs := s.take i
  let ys := (s.drop (i + 1)).take (j - i - 1)
  let zs := s.drop (j + 1)
  have hx : xs.length = i := by simp [xs]; omega
  have hy : ys.length = j - i - 1 := by simp [ys]; omega
  have hs : s = xs ++ bit s i :: (ys ++ bit s j :: zs) := by
    simp only [bit, List.getD_eq_getElem s false (show i < s.length by omega),
      List.getD_eq_getElem s false hj, xs, ys, zs]
    rw [← List.drop_eq_getElem_cons hj]
    conv_rhs =>
      arg 2; arg 2; arg 2
      rw [show s.drop j = (s.drop (i + 1)).drop (j - i - 1) by
        rw [List.drop_drop, show i + 1 + (j - i - 1) = j by omega]]
    rw [List.take_append_drop, ← List.drop_eq_getElem_cons (show i < s.length by omega),
      List.take_append_drop]
  intro t
  unfold compare
  rw [← hy]
  conv_lhs =>
    arg 1; arg 2; rw [hs]
  rw [← hx, run_atPos]
  rw [hx, run_gap]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [and_iff_right h, Option.map_some, Option.some.injEq, ← hs, eq_comm]

open Cslib.Complexity.Karp

private def edgeTest (e : ℕ × ℕ) (k : ℕ) :=
  compare (3 * min e.1 e.2 + k) (3 * max e.1 e.2 + k)

private def program (n : ℕ) (es : Model) : Code :=
  ((List.range n).flatMap fun i => atPos (3 * i) triple) ++
    es.flatMap fun e => (List.range 3).flatMap (edgeTest e)

private def Valid (s : Word) (n : ℕ) (es : Model) : Prop :=
  (∀ i ∈ List.range n, (bit s (3 * i) || bit s (3 * i + 1) || bit s (3 * i + 2)) = true) ∧
  ∀ e ∈ es, ∀ k ∈ List.range 3, ¬ (bit s (3 * e.1 + k) && bit s (3 * e.2 + k)) = true

private theorem program_checks {n : ℕ} {es : Model}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {s : Word} (hs : s.length = 3 * n) :
    Checks (program n es) s (Valid s n es) := by
  unfold program Valid
  refine Checks.append (Checks.blocks _ fun i hi => ?_)
    (Checks.blocks _ fun e h => Checks.blocks _ fun k hk => ?_)
  · have := List.mem_range.mp hi
    exact checks_triple (by omega)
  · obtain ⟨hu, hv, hne⟩ := he e h
    have := List.mem_range.mp hk
    unfold edgeTest
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact checks_compare (by omega) (by omega)
    · rw [min_eq_right hlt.le, max_eq_left hlt.le, Bool.and_comm]
      exact checks_compare (by omega) (by omega)

private theorem choose_color {s : Word} {n : ℕ} {es : Model} (h : Valid s n es) :
    (edgeGraph n es).Colorable 3 := by
  have pick (i : Fin n) : ∃ k : Fin 3, bit s (3 * i.val + k.val) = true := by
    have hx := h.1 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.or_eq_true] at hx
    rcases hx with (h₀ | h₁) | h₂
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
    · exact ⟨2, h₂⟩
  choose c hc using pick
  have diff (i j : Fin n) (he : (i.val, j.val) ∈ es) : c i ≠ c j := by
    intro hsame
    apply h.2 _ he (c i).val (List.mem_range.mpr (c i).isLt)
    exact Bool.and_eq_true_iff.mpr ⟨hc i, by rw [hsame]; exact hc j⟩
  refine ⟨SimpleGraph.Coloring.mk c fun {i j} hij => ?_⟩
  simp only [edgeGraph, SimpleGraph.fromRel_adj] at hij
  exact hij.2.elim (diff i j) (fun h => (diff j i h).symm)

private theorem encode_color {n : ℕ} {es : Model}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (h : (edgeGraph n es).Colorable 3) :
    ∃ s : Word, s.length = 3 * n ∧ Valid s n es := by
  obtain ⟨f⟩ := h
  let val (i : ℕ) := if h : i < n then (f ⟨i, h⟩).val else 0
  let s : Word := (List.range (3 * n)).map fun j => decide (val (j / 3) = j % 3)
  have hb (i k : ℕ) (hi : i < n) (hk : k < 3) :
      bit s (3 * i + k) = true ↔ (f ⟨i, hi⟩).val = k := by
    have hj : 3 * i + k < s.length := by simp [s]; omega
    rw [bit, List.getD_eq_getElem s false hj]
    simp only [s, List.getElem_map, List.getElem_range, decide_eq_true_eq,
      show (3 * i + k) / 3 = i by omega, show (3 * i + k) % 3 = k by omega, val, hi, ↓reduceDIte]
  refine ⟨s, by simp [s], ?_, ?_⟩
  · intro i hi
    have hi' := List.mem_range.mp hi
    rw [Bool.or_eq_true, Bool.or_eq_true, hb i 1 hi' (by decide), hb i 2 hi' (by decide)]
    have h0 := hb i 0 hi' (by decide)
    rw [Nat.add_zero] at h0
    rw [h0]
    omega
  · intro e hmem k hk
    obtain ⟨hu, hv, hne⟩ := he e hmem
    have adj : (edgeGraph n es).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
      simp only [edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
      exact ⟨hne, Or.inl hmem⟩
    rw [Bool.and_eq_true, hb _ _ hu (List.mem_range.mp hk), hb _ _ hv (List.mem_range.mp hk)]
    exact fun h => f.valid adj (Fin.ext (h.1.trans h.2.symm))

private theorem program_iff {n : ℕ} {es : Model}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ s t : Word, s.length = 3 * n ∧ run (program n es) s = some t) ↔
      (edgeGraph n es).Colorable 3 := by
  constructor
  · rintro ⟨s, t, hs, ht⟩
    exact choose_color (((program_checks he hs) t).mp ht).1
  · intro h
    obtain ⟨s, hs, hv⟩ := encode_color he h
    exact ⟨s, s, hs, ((program_checks he hs) s).mpr ⟨hv, rfl⟩⟩

end Circuit

namespace Band

-- A track consists of two adjacent colours within a fixed palette. It represents a
-- bit by their inequality. At a join, the remote endpoints are in reverse order.
private abbrev Track := Bool × Bool
private abbrev Tracks := List Track
private def readBit (w : Track) : Bool := w.1 ^^ w.2
private def reverse (ws : Tracks) : Tracks := ws.reverse.map Prod.swap
private def readBits (ws : Tracks) : Word := ws.map readBit
private def Chain (ws : Tracks) : Prop := ws.IsChain (fun p q => p.2 = q.1)

private theorem read_reverse (xs : Tracks) :
    readBits (reverse xs) = (readBits xs).reverse := by
  simp only [readBits, reverse, List.map_map, List.map_reverse]
  have he : readBit ∘ Prod.swap = readBit := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [he]

private theorem Chain.reverse {xs : Tracks} (h : Chain xs) : Chain (Band.reverse xs) := by
  rw [Chain, Band.reverse, List.isChain_map, List.isChain_reverse]
  exact List.IsChain.imp (fun _ _ h => h.symm) h

private def send (b : Bool) : Word → Tracks
  | [] => []
  | x :: xs => (b, b ^^ x) :: send (b ^^ x) xs

private theorem can_send (s : Word) : ∃ ws : Tracks, Chain ws ∧ readBits ws = s := by
  have h (b : Bool) (xs : Word) : Chain (send b xs) ∧ readBits (send b xs) = xs := by
    induction xs generalizing b with
    | nil => simp [send, Chain, readBits]
    | cons x xs ih =>
      obtain ⟨hc, hr⟩ := ih (b ^^ x)
      rw [send]
      refine ⟨?_, ?_⟩
      · cases xs with
        | nil => simp [Chain, send]
        | cons y ys => exact List.isChain_cons_cons.mpr ⟨rfl, hc⟩
      · change readBit (b, b ^^ x) :: readBits (send (b ^^ x) xs) = _
        rw [hr]
        cases b <;> cases x <;> rfl
  exact ⟨_, h false s⟩

private inductive Cell
  | neg | meet | dup | zero | start | stop
  deriving DecidableEq

private def Cell.inputs : Cell → ℕ
  | .meet => 2
  | .start => 0
  | _ => 1

private def Cell.outputs : Cell → ℕ
  | .dup => 2
  | .zero | .stop => 0
  | _ => 1

private def rel : Cell → Word → Word → Prop
  | .neg, [a], [b] => b = !a
  | .meet, [a, b], [c] => c = (a && b)
  | .dup, [a], [b, c] => b = !a ∧ c = !a
  | .zero, [a], [] => a = false
  | .start, [], [_] => True
  | .stop, [_], [] => True
  | _, _, _ => False

private def paint : Cell → Tracks → Tracks → Prop
  | .neg, [(a, b)], [(e, f)] => Tile.extend (Tile.negPorts a b e f) [] Tile.neg = true
  | .meet, [(a, b), (c, d)], [(e, f)] =>
      Tile.extend (Tile.meetPorts a b c d e f) [] Tile.meet = true
  | .dup, [(e, f)], [(a, b), (c, d)] => Tile.extend (Tile.dupPorts a b c d e f) [] Tile.dup = true
  | .zero, [(a, b)], [] =>
      Tile.extend [(3, Tile.lo a), (4, Tile.lo b)] [] [(0, 5), (1, 6), (2, 7)] = true
  | .start, [], [_] => True
  | .stop, [_], [] => True
  | _, _, _ => False

private theorem paint_iff (g : Cell) (a b : Tracks)
    (ha : a.length = g.inputs) (hb : b.length = g.outputs) :
    paint g a b ↔ rel g (readBits a) (readBits b) ∧ Chain a ∧ Chain b := by
  have zero : ∀ x y, Tile.extend [(3, Tile.lo x), (4, Tile.lo y)] []
      [(0, 5), (1, 6), (2, 7)] = true ↔ x = y := by decide
  cases g <;> simp only [Cell.inputs, Cell.outputs] at ha hb
  all_goals
    rcases a with _ | ⟨⟨u, v⟩, _ | ⟨⟨x, y⟩, a⟩⟩ <;>
      simp only [List.length_cons, List.length_nil, Nat.succ.injEq, List.length_eq_zero_iff,
        reduceCtorEq] at ha
  all_goals try subst a
  all_goals
    rcases b with _ | ⟨⟨p, q⟩, _ | ⟨⟨r, s⟩, b⟩⟩ <;>
      simp only [List.length_cons, List.length_nil, Nat.succ.injEq, List.length_eq_zero_iff,
        reduceCtorEq] at hb
  all_goals try subst b
  all_goals
    simp only [paint, Tile.meet_spec, Tile.dup_spec, Tile.neg_spec, zero, readBits, List.map_cons,
      List.map_nil, readBit, rel, Chain, List.isChain_cons_cons, List.IsChain.nil,
      List.IsChain.singleton, and_true]
  all_goals grind

-- Horizontal composition uses consecutive blocks of ports from each side of a row.
private abbrev Row := List Cell

private def row {α : Type} (f : Cell → List α → List α → Prop) : Row → List α → List α → Prop
  | [], xs, ys => xs = [] ∧ ys = []
  | g :: gs, xs, ys => g.inputs ≤ xs.length ∧ g.outputs ≤ ys.length ∧
      f g (xs.take g.inputs) (ys.take g.outputs) ∧ row f gs (xs.drop g.inputs) (ys.drop g.outputs)

private theorem row_read (gs : Row) (xs ys : Tracks) :
    row paint gs xs ys → row rel gs (readBits xs) (readBits ys) := by
  induction gs generalizing xs ys with
  | nil => rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    rintro ⟨hx, hy, hp, ht⟩
    rw [row]
    simp only [readBits, List.length_map, ← List.map_take, ← List.map_drop]
    have h := (paint_iff g _ _ (by rw [List.length_take, min_eq_left hx])
      (by rw [List.length_take, min_eq_left hy])).mp hp
    exact ⟨hx, hy, h.1, ih _ _ ht⟩

private theorem row_write (gs : Row) (xs ys : Tracks) (hx : Chain xs) (hy : Chain ys) :
    row rel gs (readBits xs) (readBits ys) → row paint gs xs ys := by
  induction gs generalizing xs ys with
  | nil => simp [row, readBits]
  | cons g gs ih =>
    rw [row]
    simp only [readBits, List.length_map, ← List.map_take, ← List.map_drop]
    rintro ⟨ha, hb, hp, ht⟩
    refine ⟨ha, hb, (paint_iff g _ _ (by rw [List.length_take, min_eq_left ha])
      (by rw [List.length_take, min_eq_left hb])).mpr ⟨hp, hx.take _, hy.take _⟩,
      ih _ _ (hx.drop _) (hy.drop _) ht⟩

-- A board processes each row in circular order. The list of wires changes
-- direction between consecutive rows; the first and last rows have only one side.
private def paths {α : Type} (f : Cell → List α → List α → Prop) (turn : List α → List α) :
    List Row → List α → List α → Prop
  | [], xs, ys => xs = ys
  | r :: rs, xs, ys => ∃ mid, row f r xs mid ∧ paths f turn rs (turn mid) ys

private theorem path_read (rs : List Row) (xs ys : Tracks) :
    paths paint reverse rs xs ys → paths rel List.reverse rs (readBits xs) (readBits ys) := by
  induction rs generalizing xs with
  | nil => exact fun h => congrArg readBits (show xs = ys from h)
  | cons r rs ih =>
    rintro ⟨mid, hr, ht⟩
    refine ⟨readBits mid, row_read r _ _ hr, ?_⟩
    rw [← read_reverse]
    exact ih _ ht

private theorem path_write (rs : List Row) (xs : Tracks) (hx : Chain xs) :
    paths rel List.reverse rs (readBits xs) [] → paths paint reverse rs xs [] := by
  induction rs generalizing xs with
  | nil => simp [paths, readBits]
  | cons r rs ih =>
    rintro ⟨mid, hr, ht⟩
    obtain ⟨ws, hw, rfl⟩ := can_send mid
    refine ⟨ws, row_write r _ _ hx hw hr, ih _ hw.reverse ?_⟩
    rwa [read_reverse]

private theorem paths_iff (rs : List Row) :
    paths paint reverse rs [] [] ↔ paths rel List.reverse rs [] [] :=
  ⟨path_read rs [] [], path_write rs [] (by simp [Chain])⟩

-- Rows in a pair run in opposite directions. Thus parallel composition appends
-- the second rows in reverse order. Each cell has fixed input and output arity.
private def width (f : Cell → ℕ) (r : Row) := (r.map f).sum

private theorem row_length {α : Type} {f : Cell → List α → List α → Prop} {r : Row}
    {x y : List α} (h : row f r x y) :
    x.length = width Cell.inputs r ∧ y.length = width Cell.outputs r := by
  induction r generalizing x y with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons g r ih =>
    obtain ⟨hx, hy, -, ht⟩ := h
    obtain ⟨hi, ho⟩ := ih ht
    simp only [List.length_drop] at hi ho
    simp only [width, List.map_cons, List.sum_cons]
    unfold width at hi ho
    omega

private theorem row_cons {α : Type} {f : Cell → List α → List α → Prop}
    {g : Cell} {r : Row} {x y : List α} : row f (g :: r) x y ↔
      ∃ a b c d, x = a ++ c ∧ y = b ++ d ∧ a.length = g.inputs ∧ b.length = g.outputs ∧
        f g a b ∧ row f r c d := by
  constructor
  · rintro ⟨h, k, h₁, h₂⟩
    exact ⟨_, _, _, _, (List.take_append_drop g.inputs x).symm,
      (List.take_append_drop g.outputs y).symm, by simp [h], by simp [k], h₁, h₂⟩
  · rintro ⟨a, b, c, d, rfl, rfl, ha, hb, hg, ht⟩
    rw [row, ← ha, ← hb]
    simp [hg, ht]

private theorem row_append {α : Type} {f : Cell → List α → List α → Prop}
    {r s : Row} {x y : List α} : row f (r ++ s) x y ↔
      ∃ a b c d, x = a ++ c ∧ y = b ++ d ∧ row f r a b ∧ row f s c d := by
  induction r generalizing x y with
  | nil => simp [row]
  | cons g r ih =>
    rw [List.cons_append, row_cons]
    constructor
    · rintro ⟨a, b, c, d, rfl, rfl, ha, hb, hg, ht⟩
      obtain ⟨u, v, w, z, rfl, rfl, hr, hs⟩ := ih.mp ht
      exact ⟨a ++ u, b ++ v, w, z, (List.append_assoc ..).symm, (List.append_assoc ..).symm,
        row_cons.mpr ⟨a, b, u, v, rfl, rfl, ha, hb, hg, hr⟩, hs⟩
    · rintro ⟨a, b, c, d, rfl, rfl, hr, hs⟩
      obtain ⟨u, v, w, z, rfl, rfl, hu, hv, hg, ht⟩ := row_cons.mp hr
      exact ⟨u, v, w ++ c, z ++ d, List.append_assoc .., List.append_assoc .., hu, hv, hg,
        ih.mpr ⟨w, z, c, d, rfl, rfl, ht, hs⟩⟩

private def pair (r s : Row) (x y : Word) :=
  ∃ z, row rel r x z ∧ row rel s z.reverse y.reverse

private theorem pair_append {r s u v : Row} {x y : Word}
    (hw : width Cell.outputs s = width Cell.inputs v) :
    pair (r ++ s) (v ++ u) x y ↔
      ∃ a b c d, x = a ++ c ∧ y = b ++ d ∧ pair r u a b ∧ pair s v c d := by
  constructor
  · rintro ⟨z, h₁, h₂⟩
    obtain ⟨a, i, c, j, rfl, rfl, hr, hs⟩ := row_append.mp h₁
    obtain ⟨k, d, l, b, he, hy, hv, hu⟩ := row_append.mp h₂
    rw [List.reverse_append] at he
    have hlen : j.reverse.length = k.length := by
      rw [List.length_reverse, (row_length hs).2, (row_length hv).1, hw]
    have hsep := List.append_inj he hlen
    obtain ⟨rfl, rfl⟩ := hsep
    refine ⟨a, b.reverse, c, d.reverse, rfl, ?_, ⟨i, hr, ?_⟩, ⟨j, hs, ?_⟩⟩
    · simpa using congrArg List.reverse hy
    · simpa using hu
    · simpa using hv
  · rintro ⟨a, b, c, d, rfl, rfl, ⟨i, hr, hu⟩, ⟨j, hs, hv⟩⟩
    refine ⟨i ++ j, row_append.mpr ⟨a, i, c, j, rfl, rfl, hr, hs⟩, ?_⟩
    exact row_append.mpr ⟨_, _, _, _, List.reverse_append, List.reverse_append, hv, hu⟩

private def idle (n : ℕ) : Row := List.replicate n .neg

private theorem row_idle (n : ℕ) (x y : Word) :
    row rel (idle n) x y ↔ x.length = n ∧ y = x.map Bool.not := by
  induction n generalizing x y with
  | zero => cases x <;> simp [idle, row]
  | succ n ih =>
    rw [show idle (n + 1) = .neg :: idle n from List.replicate_succ]
    cases x <;> cases y <;> simp [row, Cell.inputs, Cell.outputs, rel, ih,
      and_left_comm, and_comm, eq_comm]

private theorem pair_idle (n : ℕ) (x y : Word) : pair (idle n) (idle n) x y ↔
    x.length = n ∧ y = x := by
  simp [pair, row_idle, List.map_reverse, List.map_map, Function.comp_def, and_assoc]

open Circuit

private def first : Kind → Cell
  | .nand => .meet
  | .inv => .dup
  | _ => .neg

private def second : Kind → Cell
  | .copy => .dup
  | .nand => .neg
  | .inv => .meet
  | .check => .zero

private theorem row_one (g : Cell) (xs ys : Word) :
    row rel [g] xs ys ↔ xs.length = g.inputs ∧ ys.length = g.outputs ∧ rel g xs ys := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := row_length h
    simp only [width, List.map_singleton, List.sum_singleton] at hx hy
    exact ⟨hx, hy, by simpa only [← hx, ← hy, List.take_length] using h.2.2.1⟩
  · rintro ⟨hx, hy, hr⟩
    rw [row, ← hx, ← hy, List.take_length, List.take_length, List.drop_length, List.drop_length]
    exact ⟨le_rfl, le_rfl, hr, rfl, rfl⟩

private def flipBits (xs : Word) := xs.map Bool.not

private def inside : Kind → Word → Word
  | .nand, [a, b] => [a && b]
  | .inv, [a] => [!a, !a]
  | _, xs => flipBits xs

private theorem active (k : Kind) (xs ys : Word) :
    pair [first k] [second k] xs ys ↔
      xs.length = (first k).inputs ∧ front k xs = some ys := by
  have h₁ (x y : Word) : row rel [first k] x y ↔
      x.length = (first k).inputs ∧ y = inside k x := by
    rw [row_one]
    by_cases hx : x.length = (first k).inputs
    · simp only [hx, true_and]
      cases k <;> simp only [first, Cell.inputs] at hx
      all_goals
        rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩ <;>
          simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
            List.length_eq_zero_iff, reduceCtorEq] at hx
      all_goals try subst x
      all_goals
        rcases y with _ | ⟨c, _ | ⟨d, _ | ⟨e, y⟩⟩⟩ <;>
          simp [first, Cell.outputs, rel, inside, flipBits]
    · simp [hx]
  simp only [pair, h₁, and_assoc, exists_and_left, exists_eq_left, row_one]
  by_cases hx : xs.length = (first k).inputs
  · simp only [hx, true_and]
    cases k <;> simp only [first, Cell.inputs] at hx
    all_goals
      rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;>
        simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
          List.length_eq_zero_iff, reduceCtorEq] at hx
    all_goals try subst xs
    all_goals
      rcases ys with _ | ⟨c, _ | ⟨d, _ | ⟨e, ys⟩⟩⟩ <;>
        simp only [second, Cell.inputs, Cell.outputs, rel, inside, flipBits, front,
          List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.append_assoc, List.length_cons, List.length_nil,
          List.map_cons, List.map_nil, Bool.not_not, Bool.and_self, Option.some.injEq,
          List.cons.injEq, Nat.succ.injEq, reduceCtorEq, true_and, false_and, and_true]
        <;> grind
  · simp [hx]

private theorem front_decomp (k : Kind) (x y : Word) :
    front k x = some y ↔ ∃ a b c : Word, x = a ++ c ∧ y = b ++ c ∧
      a.length = (first k).inputs ∧ front k a = some b := by
  constructor
  · intro h
    refine ⟨x.take (first k).inputs, y.take (second k).outputs, x.drop (first k).inputs,
      (List.take_append_drop ..).symm, ?_⟩
    rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩ <;> cases k <;>
      first
      | (simp only [front, reduceCtorEq, Option.some.injEq] at h; done)
      | cases a <;> simp only [front, reduceCtorEq, Option.some.injEq] at h <;>
          subst y <;> exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨a, b, c, rfl, rfl, ha, h⟩
    cases k <;> simp only [first, Cell.inputs] at ha
    all_goals
      rcases a with _ | ⟨u, _ | ⟨v, a⟩⟩ <;> simp at ha
    all_goals try subst a
    all_goals cases u <;> simp [front] at h <;> subst b <;> rfl

private theorem step_decomp (k : Kind) (i : ℕ) (x y : Word) :
    step k i x = some y ↔ ∃ u a b c : Word, x = u ++ (a ++ c) ∧ y = u ++ (b ++ c) ∧
      u.length = i ∧ a.length = (first k).inputs ∧ front k a = some b := by
  induction i generalizing x y with
  | zero => simp [step, front_decomp k x y]
  | succ i ih =>
    constructor
    · intro h
      obtain _ | ⟨v, x⟩ := x
      · simp [step] at h
      rw [step, Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨u, a, b, c, rfl, rfl, hu, ha, ht⟩ := (ih _ _).mp hz
      exact ⟨v :: u, a, b, c, rfl, rfl, by simp [hu], ha, ht⟩
    · rintro ⟨_ | ⟨v, u⟩, a, b, c, rfl, rfl, hu, ha, ht⟩
      · simp at hu
      simp only [List.length_cons, Nat.succ.injEq] at hu
      rw [List.cons_append, List.cons_append, step,
        (ih _ _).mpr ⟨u, a, b, c, rfl, rfl, hu, ha, ht⟩]
      rfl

private def rest (n i : ℕ) (k : Kind) := n - i - (first k).inputs
private def lower (n i : ℕ) (k : Kind) := idle i ++ ([first k] ++ idle (rest n i k))
private def upper (n i : ℕ) (k : Kind) := (idle (rest n i k) ++ [second k]) ++ idle i

private theorem width_idle (n : ℕ) : width Cell.outputs (idle n) = n ∧
    width Cell.inputs (idle n) = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [show idle (n + 1) = .neg :: idle n from List.replicate_succ]
    simp only [width, List.map_cons, List.sum_cons, Cell.inputs, Cell.outputs] at *
    omega

private theorem pair_step (n i : ℕ) (k : Kind) (x y : Word) (hx : x.length = n) :
    pair (lower n i k) (upper n i k) x y ↔ step k i x = some y := by
  have hrest := width_idle (rest n i k)
  have h : width Cell.outputs ([first k] ++ idle (rest n i k)) =
      width Cell.inputs (idle (rest n i k) ++ [second k]) := by
    have h₁ : (first k).outputs = (second k).inputs := by cases k <;> rfl
    simp only [width, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at *
    omega
  rw [lower, upper, pair_append h, step_decomp]
  constructor
  · rintro ⟨u, v, p, q, rfl, rfl, hu, hpq⟩
    obtain ⟨hui, hvu⟩ := (pair_idle _ _ _).mp hu
    subst v
    obtain ⟨a, b, c, d, rfl, rfl, hg, hc⟩ := (pair_append (hrest.1.trans hrest.2.symm)).mp hpq
    obtain ⟨-, hdc⟩ := (pair_idle _ _ _).mp hc
    subst d
    exact ⟨u, a, b, c, rfl, rfl, hui, (active k a b).mp hg⟩
  · rintro ⟨u, a, b, c, rfl, rfl, hui, ha, hb⟩
    refine ⟨u, u, a ++ c, b ++ c, rfl, rfl, (pair_idle _ _ _).mpr ⟨hui, rfl⟩,
      (pair_append (hrest.1.trans hrest.2.symm)).mpr ⟨a, b, c, c, rfl, rfl,
        (active _ _ _).mpr ⟨ha, hb⟩, (pair_idle _ _ _).mpr ⟨?_, rfl⟩⟩⟩
    simp only [List.length_append] at hx
    unfold rest
    omega

private def stages : ℕ → Code → List Row
  | n, [] => [List.replicate n .stop]
  | n, (i, k) :: p => lower n i k :: upper n i k :: stages (width Cell.outputs (upper n i k)) p

private def board (n : ℕ) (p : Code) := List.replicate n Cell.start :: stages n p

private theorem row_stop (n : ℕ) (x : Word) :
    row rel (List.replicate n .stop) x [] ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [row]
  | succ n ih => cases x <;> simp [List.replicate_succ, row, Cell.inputs, Cell.outputs, rel, ih]

private theorem row_start (n : ℕ) (x : Word) :
    row rel (List.replicate n .start) [] x ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [row]
  | succ n ih => cases x <;> simp [List.replicate_succ, row, Cell.inputs, Cell.outputs, rel, ih]

private theorem paths_pair (r s : Row) (rs : List Row) (xs : Word) :
    paths rel List.reverse (r :: s :: rs) xs [] ↔
      ∃ ys, pair r s xs ys ∧ paths rel List.reverse rs ys [] := by
  constructor
  · rintro ⟨v, hr, w, hs, h⟩
    exact ⟨w.reverse, ⟨v, hr, by simpa using hs⟩, h⟩
  · rintro ⟨y, ⟨v, hr, hs⟩, h⟩
    exact ⟨v, hr, y.reverse, hs, by simpa using h⟩

private theorem stages_iff (p : Code) (n : ℕ) (xs : Word) (hx : xs.length = n) :
    paths rel List.reverse (stages n p) xs [] ↔ ∃ ys, run p xs = some ys := by
  induction p generalizing n xs with
  | nil => simp [stages, paths, row_stop, hx, run]
  | cons ik p ih =>
    obtain ⟨i, k⟩ := ik
    rw [stages, paths_pair, run]
    have len (y : Word) (h : pair (lower n i k) (upper n i k) xs y) :
        y.length = width Cell.outputs (upper n i k) := by
      obtain ⟨_, -, hy⟩ := h
      simpa using (row_length hy).2
    constructor
    · rintro ⟨y, hs, ht⟩
      rw [(pair_step n i k xs y hx).mp hs, Option.bind_some]
      exact (ih _ _ (len y hs)).mp ht
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.mp hz
      have hs := (pair_step n i k xs y hx).mpr hy
      exact ⟨y, hs, (ih _ _ (len y hs)).mpr ⟨z, hz⟩⟩

private theorem board_iff (p : Code) (n : ℕ) :
    paths paint reverse (board n p) [] [] ↔
      ∃ s t : Word, s.length = n ∧ run p s = some t := by
  rw [paths_iff, board, paths]
  constructor
  · rintro ⟨u, hu, hp⟩
    have h : u.reverse.length = n := by simpa using (row_start n u).mp hu
    obtain ⟨t, ht⟩ := (stages_iff p n _ h).mp hp
    exact ⟨_, t, h, ht⟩
  · rintro ⟨s, t, hs, ht⟩
    exact ⟨s.reverse, (row_start n _).mpr (by simpa using hs),
      by rw [List.reverse_reverse]; exact (stages_iff p n s hs).mpr ⟨t, ht⟩⟩

end Band

namespace Diagram

open Band Tile

-- Each group of 24 positions represents one cell. In the duplicator the two
-- low-colour ports are the outputs, so interchange the role of the two palettes.
private def left : Cell → List ℕ
  | .neg => [3, 9]
  | .meet => [3, 10, 11, 21]
  | .dup => [4, 17]
  | .zero => [3, 4]
  | .start => []
  | .stop => [0, 1]

private def right : Cell → List ℕ
  | .neg => [4, 10]
  | .meet => [2, 19]
  | .dup => [2, 10, 11, 19]
  | .zero | .stop => []
  | .start => [0, 1]

private def localChords : Cell → Model
  | .neg => Tile.neg
  | .meet => Tile.meet
  | .dup => Tile.dup
  | .zero => [(0, 5), (1, 6), (2, 7)]
  | .start | .stop => []

private def ends (L : Model) := L.flatMap fun q => [q.1, q.2]

private def pos (f : Cell → List ℕ) : ℕ → Row → List ℕ
  | _, [] => []
  | k, g :: gs => (f g).map (k + ·) ++ pos f (k + 24) gs

private def localAt : ℕ → Row → Model
  | _, [] => []
  | k, g :: gs => (localChords g).map (fun p => (k + p.1, k + p.2)) ++ localAt (k + 24) gs

-- The previous row's outgoing endpoints are increasing. Each new row consumes
-- them in reverse order and passes its own outgoing endpoints to the next row.
-- The two guard chords begin before the ports and end after all ports in the
-- next row, with the same order at their two ends.
private def guards (u v : ℕ) : Model := [(u, v), (u + 1, v + 1)]

private def strip : ℕ → ℕ → List ℕ → List Row → Model
  | u, k, _, [] => guards u k
  | u, k, incoming, r :: rs =>
    let j := k + 2 + 24 * r.length
    guards u j ++ incoming.reverse.zip (pos left (k + 2) r) ++ localAt (k + 2) r ++
      strip k (j + 2) (pos right (k + 2) r) rs

private def align : ℕ → List Row → Bool
  | n, [] => n == 0
  | n, r :: rs => (n == Band.width Cell.inputs r) && align (Band.width Cell.outputs r) rs

private def conflict : Model := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
private def draw (rs : List Row) := if align 0 rs then strip 0 2 [] rs else conflict

private theorem cell_spec (g : Cell) :
    (left g).length = 2 * g.inputs ∧ (right g).length = 2 * g.outputs ∧
    (left g).Pairwise (· < ·) ∧ (right g).Pairwise (· < ·) ∧
    (left g ++ right g ++ ends (localChords g)).Nodup ∧
    (∀ a ∈ left g ++ right g ++ ends (localChords g), a < 24) ∧
    ∀ c ∈ localChords g, c.1 < c.2 := by
  cases g <;> decide

private theorem pos_length (f : Cell → List ℕ) (w : Cell → ℕ) (h : ∀ g, (f g).length = 2 * w g)
    (k : ℕ) (r : Row) : (pos f k r).length = 2 * width w r := by
  induction r generalizing k with
  | nil => simp [pos, width]
  | cons g gs ih =>
    rw [pos, List.length_append, List.length_map, h, ih]
    simp [width, Nat.mul_add]

private theorem align_of_paths (rs : List Row) (xs : Tracks)
    (h : paths paint Band.reverse rs xs []) : align xs.length rs = true := by
  induction rs generalizing xs with
  | nil => change xs = [] at h; simp [h, align]
  | cons r rs ih =>
    obtain ⟨ys, hr, ht⟩ := h
    obtain ⟨hx, hy⟩ := row_length hr
    rw [align, hx, ← hy, beq_self_eq_true, Bool.true_and]
    simpa [Band.reverse] using ih _ ht

private def endPos : ℕ → List Row → ℕ
  | k, [] => k + 2
  | k, r :: rs => endPos (k + 2 + 24 * r.length + 2) rs

private theorem endpoints_shift (k : ℕ) (L : Model) :
    ends (L.map fun p => (k + p.1, k + p.2)) = (ends L).map (k + ·) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [ends, List.map_cons, List.flatMap_cons, List.map_append] at *; simp [ih]

private theorem row_points (k x : ℕ) (r : Row) :
    (pos left k r).count x + (pos right k r).count x + (ends (localAt k r)).count x ≤
      if k ≤ x ∧ x < k + 24 * r.length then 1 else 0 := by
  induction r generalizing k with
  | nil => simp [pos, ends, localAt]
  | cons g r ih =>
    have hh := (cell_spec g).2.2.2.2
    have h : ((left g ++ right g ++ ends (localChords g)).map (k + ·)).count x ≤
        if k ≤ x ∧ x < k + 24 then 1 else 0 := by
      split
      · exact List.nodup_iff_count_le_one.mp (hh.1.map (fun a b h => Nat.add_left_cancel h)) _
      · apply le_of_eq
        apply List.count_eq_zero_of_not_mem
        intro hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
        have := hh.2.1 b hb
        omega
    specialize ih (k + 24)
    have app (p q : Model) : ends (p ++ q) = ends p ++ ends q := List.flatMap_append
    simp only [pos, localAt, app, endpoints_shift, List.map_append, List.count_append,
      List.length_cons] at h ⊢
    split_ifs at h ih ⊢ <;> omega

private theorem zip_count (x : ℕ) (a b : List ℕ) :
    (ends (a.zip b)).count x ≤ a.count x + b.count x := by
  induction a generalizing b with
  | nil => simp [ends]
  | cons u a ih =>
    cases b with
    | nil => simp [ends]
    | cons v b =>
      specialize ih b
      rw [List.zip_cons_cons, show ends ((u, v) :: a.zip b) = u :: v :: ends (a.zip b) by rfl]
      simp only [List.count_cons]
      omega

private theorem endPos_ge (k : ℕ) (rs : List Row) : k + 2 ≤ endPos k rs := by
  induction rs generalizing k with
  | nil => exact le_rfl
  | cons r rs ih => rw [endPos]; exact le_trans (by omega) (ih _)

private theorem strip_points (x u k : ℕ) (xs : List ℕ) (rs : List Row) :
    (ends (strip u k xs rs)).count x ≤ [u, u + 1].count x + xs.count x +
      if k ≤ x ∧ x < endPos k rs then 1 else 0 := by
  have guardCount (a b : ℕ) : (ends (guards a b)).count x =
      [a, a + 1].count x + [b, b + 1].count x := by
    change [a, b, a + 1, b + 1].count x = _
    simp only [List.count_cons, List.count_nil]; omega
  have cnt (a : ℕ) : [a, a + 1].count x ≤ if a ≤ x ∧ x < a + 2 then 1 else 0 := by
    simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  induction rs generalizing u k xs with
  | nil => rw [strip, guardCount, endPos]; have := cnt k; omega
  | cons r rs ih =>
    let j := k + 2 + 24 * r.length
    specialize ih k (j + 2) (pos right (k + 2) r)
    have h := row_points (k + 2) x r
    have hz := zip_count x xs.reverse (pos left (k + 2) r)
    rw [List.count_reverse] at hz
    have h₁ := cnt k
    have h₂ := cnt j
    have hb := endPos_ge (j + 2) rs
    have app (p q : Model) : ends (p ++ q) = ends p ++ ends q := List.flatMap_append
    simp only [strip, app, List.count_append, guardCount]
    change _ ≤ [u, u + 1].count x + xs.count x +
      (if k ≤ x ∧ x < endPos (j + 2) rs then 1 else 0)
    have join (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
        (if a ≤ x ∧ x < b then 1 else 0) + (if b ≤ x ∧ x < c then 1 else 0) =
          (if a ≤ x ∧ x < c then 1 else 0) := by split_ifs <;> omega
    have ht := join k (k + 2) j (by omega) (by unfold j; omega)
    have ht' := join k j (j + 2) (by unfold j; omega) (by omega)
    have ht'' := join k (j + 2) (endPos (j + 2) rs) (by unfold j; omega) (by omega)
    unfold j at *
    omega

private theorem row_increases (k : ℕ) (r : Row) : ∀ p ∈ localAt k r, p.1 < p.2 := by
  induction r generalizing k with
  | nil => simp [localAt]
  | cons g r ih =>
    intro p hp
    rw [localAt, List.mem_append] at hp
    rcases hp with hm | ht
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact Nat.add_lt_add_left ((cell_spec g).2.2.2.2.2.2 q hq) k
    · exact ih _ _ ht

private theorem strip_increases (u k : ℕ) (xs : List ℕ) (rs : List Row) (hu : u < k)
    (hx : ∀ x ∈ xs, x < k) : ∀ p ∈ strip u k xs rs, p.1 < p.2 := by
  have guardInc (a b : ℕ) (h : a < b) : ∀ p ∈ guards a b, p.1 < p.2 := by
    simp [guards, h]
  induction rs generalizing u k xs with
  | nil => exact guardInc u k hu
  | cons r rs ih =>
    simp only [strip, List.forall_mem_append]
    refine ⟨⟨⟨guardInc _ _ (by omega), ?_⟩, row_increases _ _⟩, ih _ _ _ (by omega) ?_⟩
    · rintro ⟨a, b⟩ hm
      obtain ⟨ha, hb⟩ := List.of_mem_zip hm
      have h₁ := hx a (List.mem_reverse.mp ha)
      have h₂ := List.count_pos_iff.mpr hb
      have := row_points (k + 2) b r
      change a < b
      split_ifs at this <;> omega
    · intro a ha
      have hm := List.count_pos_iff.mpr ha
      have := row_points (k + 2) a r
      split_ifs at this <;> omega

private theorem draw_wf (rs : List Row) : WellFormed (draw rs) ∧
    ∀ c ∈ draw rs, c.2 < 10 + endPos 2 rs := by
  unfold draw
  split
  · have he (x : ℕ) := strip_points x 0 2 [] rs
    refine ⟨⟨strip_increases 0 2 [] rs (by decide) (by simp), ?_⟩, ?_⟩
    · apply List.nodup_iff_count_le_one.mpr
      intro x
      change (ends (strip 0 2 [] rs)).count x ≤ 1
      specialize he x
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at he
      split_ifs at he <;> omega
    · intro c hc
      have hm : c.2 ∈ ends (strip 0 2 [] rs) := List.mem_flatMap.mpr ⟨c, hc, by simp⟩
      have := List.count_pos_iff.mpr hm
      specialize he c.2
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at he
      split_ifs at he <;> omega
  · have h : WellFormed conflict ∧ ∀ c ∈ conflict, c.2 < 10 := by
      simp [conflict, WellFormed]
    exact ⟨h.1, fun c hc => (h.2 c hc).trans_le (Nat.le_add_right ..)⟩

-- Colouring predicates on an open part of the diagram. Translate every coordinate
-- by the same offset and rename all four colours to reuse a cell at any position.
private def openOK (ps : List Port) (L : Model) :=
  ∃ Q : List Paint, Q.map Prod.fst = L ∧ Q.Pairwise compatible ∧
    ∀ q ∈ Q, ∀ v ∈ ps, avoids q v

private theorem openOK_iff (ps : List Port) (L : Model) :
    openOK ps L ↔ extend ps [] L = true := by
  simp only [openOK, extend_iff, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]

private def move (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (k + p.1, k + p.2)
private def recolor (k : ℕ) (f : Fin 4 ≃ Fin 4) (p : Paint) : Paint := (move k p.1, f p.2)
private def portAt (k : ℕ) (f : Fin 4 ≃ Fin 4) (p : Port) : Port := (k + p.1, f p.2)

private theorem openOK_move (k : ℕ) (f : Fin 4 ≃ Fin 4) (ps : List Port) (L : Model) :
    openOK (ps.map (portAt k f)) (L.map (move k)) ↔ openOK ps L := by
  have h (P : List Paint) : (P.map (recolor k f)).Pairwise compatible ↔ P.Pairwise compatible := by
    rw [List.pairwise_map]
    simp only [compatible, recolor, move, Pad.Cross, Nat.add_lt_add_iff_left,
      ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rfl
  have ha (P : List Paint) :
      (∀ q ∈ P.map (recolor k f), ∀ v ∈ ps.map (portAt k f), avoids q v) ↔
        (∀ q ∈ P, ∀ v ∈ ps, avoids q v) := by
    simp only [List.forall_mem_map, avoids, recolor, move, portAt, Nat.add_lt_add_iff_left,
      ne_eq, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨Q, he, hp, hv⟩
    let P := Q.map fun q => ((q.1.1 - k, q.1.2 - k), f.symm q.2)
    have hP : P.map Prod.fst = L := by
      have h' := congrArg (List.map fun p : ℕ × ℕ => (p.1-k, p.2-k)) he
      simpa [P, List.map_map, Function.comp_def, move] using h'
    have hin : P.map (recolor k f) = Q := by
      unfold P
      rw [List.map_map]
      refine (List.map_congr_left (g := id) (l := Q) ?_).trans (List.map_id Q)
      intro q hq
      have hm : q.1 ∈ L.map (move k) := he ▸ List.mem_map_of_mem hq
      obtain ⟨p, -, e⟩ := List.mem_map.mp hm
      rcases q with ⟨⟨a, b⟩, c⟩
      simp only [move, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [recolor, move]
    rw [← hin] at hp hv
    exact ⟨P, hP, (h P).mp hp, (ha P).mp hv⟩
  · rintro ⟨P, he, hp, hv⟩
    exact ⟨P.map (recolor k f), by rw [← he, List.map_map, List.map_map]; rfl,
      (h P).mpr hp, (ha P).mpr hv⟩

private theorem openOK_cat (k : ℕ) (ps ts : List Port) (L R : Model)
    (hl : ∀ p ∈ L, p.2 < k) (hr : ∀ q ∈ R, k ≤ q.1)
    (hp : ∀ v ∈ ps, v.1 < k) (ht : ∀ v ∈ ts, k ≤ v.1) :
    openOK (ps ++ ts) (L ++ R) ↔ openOK ps L ∧ openOK ts R := by
  constructor
  · rintro ⟨P, he, hw, hv⟩
    refine ⟨⟨P.take L.length, ?_, hw.take, ?_⟩, ⟨P.drop L.length, ?_, hw.drop, ?_⟩⟩
    · rw [List.map_take, he, List.take_left]
    · exact fun p h v h' => hv p (List.mem_of_mem_take h) v (List.mem_append_left _ h')
    · rw [List.map_drop, he, List.drop_left]
    · exact fun p h v h' => hv p (List.mem_of_mem_drop h) v (List.mem_append_right _ h')
  · rintro ⟨⟨P, rfl, hw, hv⟩, ⟨Q, rfl, hw', hv'⟩⟩
    have hL (p) (h : p ∈ P) := hl p.1 (List.mem_map_of_mem h)
    have hR (q) (h : q ∈ Q) := hr q.1 (List.mem_map_of_mem h)
    refine ⟨P ++ Q, List.map_append, List.pairwise_append.mpr ⟨hw, hw', ?_⟩, ?_⟩
    · intro p h q h'
      have := hL p h
      have := hR q h'
      unfold compatible Pad.Cross
      omega
    · intro p h v h'
      rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp h' with h' | h'
      · exact hv p h v h'
      · exact fun _ hlt => absurd hlt (not_lt_of_ge ((hL p h).le.trans (ht _ h')))
      · exact fun hlt => absurd hlt (not_lt_of_ge ((hp _ h').le.trans (hR p h)))
      · exact hv' p h v h'

private def tones (f : Bool → Fin 4) (vs : Tracks) := vs.flatMap fun t => [f t.1, f t.2]

private theorem length_tones (f : Bool → Fin 4) (vs : Tracks) :
    (tones f vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [tones] at *; omega

private theorem reverse_tones (f : Bool → Fin 4) (vs : Tracks) :
    tones f (Band.reverse vs) = (tones f vs).reverse := by
  simp only [tones, Band.reverse, List.flatMap_map, List.reverse_flatMap]
  rfl

private def boundary (k : ℕ) (r : Row) (xs ys : Tracks) :=
  (pos left k r).zip (tones lo xs) ++ (pos right k r).zip (tones hi ys)

private def pins (g : Cell) (xs ys : Tracks) :=
  (left g).zip (tones lo xs) ++ (right g).zip (tones hi ys)

private theorem openOK_ports {ps qs : List Port} (L : Model)
    (h : ∀ p, p ∈ ps ↔ p ∈ qs) : openOK ps L ↔ openOK qs L := by
  simp only [openOK, h]

private theorem dup_ports (a b c d e f : Bool) :
    openOK (pins .dup [(e, f)] [(a, b), (c, d)]) (localChords .dup) ↔
      paint .dup [(e, f)] [(a, b), (c, d)] := by
  let τ := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)
  have hlo : ∀ a, τ (lo a) = hi a := by decide
  have hhi : ∀ a, τ (hi a) = lo a := by decide
  rw [paint, ← openOK_iff, ← openOK_move 0 τ (dupPorts a b c d e f)]
  have eq : (Tile.dup.map (move 0)) = localChords .dup := by decide
  rw [eq]
  apply openOK_ports
  intro p
  simp only [pins, left, right, tones, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.zip_cons_cons, show ([] : List ℕ).zip ([] : List (Fin 4)) = [] by rfl,
    dupPorts, List.map_cons,
    List.map_nil, portAt, Nat.zero_add, hlo, hhi, List.mem_cons, List.not_mem_nil]
  tauto

private theorem cell_paint (g : Cell) (xs ys : Tracks) (hx : xs.length = g.inputs)
    (hy : ys.length = g.outputs) : openOK (pins g xs ys) (localChords g) ↔ paint g xs ys := by
  cases g <;> simp only [Cell.inputs, Cell.outputs] at hx hy
  all_goals rcases xs with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, xs⟩⟩ <;>
    simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
      List.length_eq_zero_iff, reduceCtorEq] at hx
  all_goals try subst xs
  all_goals rcases ys with _ | ⟨⟨e, f⟩, _ | ⟨⟨g, h⟩, ys⟩⟩ <;>
    simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
      List.length_eq_zero_iff, reduceCtorEq] at hy
  all_goals try subst ys
  all_goals first | exact dup_ports _ _ _ _ _ _ | (rw [openOK_iff]; rfl) |
    (rw [openOK_iff]; simp [paint, localChords, extend])

private theorem boundary_cons (k : ℕ) (g : Cell) (r : Row) (a b xs ys : Tracks)
    (ha : a.length = g.inputs) (hb : b.length = g.outputs) :
    ∀ p, p ∈ boundary k (g :: r) (a ++ xs) (b ++ ys) ↔
      p ∈ (pins g a b).map (portAt k (Equiv.refl _)) ++ boundary (k + 24) r xs ys := by
  have hI : ((left g).map (k + ·)).length = (tones lo a).length := by
    rw [List.length_map, length_tones, ha, (cell_spec g).1]
  have hO : ((right g).map (k + ·)).length = (tones hi b).length := by
    rw [List.length_map, length_tones, hb, (cell_spec g).2.1]
  have hadd (f : Bool → Fin 4) (a b : Tracks) : tones f (a ++ b) = tones f a ++ tones f b :=
    List.flatMap_append
  intro p
  simp only [boundary, pos, hadd, List.zip_append hI, List.zip_append hO, pins, List.map_append,
    List.zip_map_left, List.mem_append]
  rw [show Prod.map (k + ·) (id : Fin 4 → Fin 4) = portAt k (Equiv.refl _) by rfl]
  tauto

private theorem row_bounds {k : ℕ} {r : Row} {x : ℕ}
    (h : x ∈ pos left k r ∨ x ∈ pos right k r ∨ x ∈ ends (localAt k r)) :
    k ≤ x ∧ x < k + 24 * r.length := by
  have hh := row_points k x r
  simp only [← List.count_pos_iff] at h
  split_ifs at hh <;> omega

private theorem pins_lt (g : Cell) (xs ys : Tracks) (p : Port) (hp : p ∈ pins g xs ys) :
    p.1 < 24 := by
  apply (cell_spec g).2.2.2.2.2.1
  apply List.mem_append_left
  rcases List.mem_append.mp hp with h | h
  · exact List.mem_append_left _ (List.of_mem_zip h).1
  · exact List.mem_append_right _ (List.of_mem_zip h).1

private theorem row_ok (k : ℕ) (r : Row) (xs ys : Tracks)
    (hx : xs.length = width Cell.inputs r) (hy : ys.length = width Cell.outputs r) :
    openOK (boundary k r xs ys) (localAt k r) ↔ row paint r xs ys := by
  induction r generalizing k xs ys with
  | nil =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hx
    have hys : ys = [] := List.eq_nil_of_length_eq_zero hy
    simp [hxs, hys, row, openOK_iff, localAt, extend]
  | cons g r ih =>
    have hin : xs.length = g.inputs + width Cell.inputs r := hx
    have hout : ys.length = g.outputs + width Cell.outputs r := hy
    let a := xs.take g.inputs
    let b := ys.take g.outputs
    let x := xs.drop g.inputs
    let y := ys.drop g.outputs
    have ha : a.length = g.inputs := by simp [a, hin]
    have hb : b.length = g.outputs := by simp [b, hout]
    have tx : x.length = width Cell.inputs r := by simp [x, hin]
    have ty : y.length = width Cell.outputs r := by simp [y, hout]
    have hc : ∀ p, p ∈ boundary k (g :: r) xs ys ↔
        p ∈ (pins g a b).map (portAt k (Equiv.refl _)) ++ boundary (k + 24) r x y := by
      simpa only [a, b, x, y, List.take_append_drop] using boundary_cons k g r a b x y ha hb
    rw [openOK_ports _ hc, localAt]
    rw [openOK_cat (k + 24) _ _ _ _ ?_ ?_ ?_ ?_]
    · change openOK _ ((localChords g).map (move k)) ∧ _ ↔ _
      rw [openOK_move, cell_paint g a b ha hb, ih _ _ _ tx ty, row,
        and_iff_right (show g.inputs ≤ xs.length by omega),
        and_iff_right (show g.outputs ≤ ys.length by omega)]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hm : q.2 ∈ ends (localChords g) := List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      exact Nat.add_lt_add_left ((cell_spec g).2.2.2.2.2.1 _ (List.mem_append_right _ hm)) _
    · intro p hp
      exact (row_bounds (k := k + 24) (r := r) (x := p.1)
        (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)))).1
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Nat.add_lt_add_left (pins_lt _ _ _ q hq) _
    · intro p hp
      apply (row_bounds (k := k + 24) (r := r) (x := p.1) ?_).1
      rcases List.mem_append.mp hp with hm | hm
      · exact Or.inl (List.of_mem_zip hm).1
      · exact Or.inr (Or.inl (List.of_mem_zip hm).1)

-- Describe a painted strip at its left boundary. The two guards may be ordered
-- arbitrarily within their palette. The remaining exposed ends are the starts of
-- wires and are listed in the order in which they occur at this boundary.
private abbrev Palette := Fin 4 ≃ Fin 4
private def turn (f : Palette) :=
  ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)).trans f

private theorem turn_lo (f : Palette) (a : Bool) : turn f (lo a) = f (hi a) := by
  cases a <;> rfl

private def low (f : Palette) (c : Fin 4) : Prop := ∃ a, f (lo a) = c

private theorem low_turn (f : Palette) (c : Fin 4) : low (turn f) c ↔ ¬ low f c := by
  have h : ∀ d : Fin 4, (∃ a, hi a = d) ↔ ¬ ∃ a, lo a = d := by decide
  obtain ⟨d, rfl⟩ := f.surjective c
  simpa only [low, turn_lo, EmbeddingLike.apply_eq_iff_eq] using h d

private theorem other_color (f : Palette) {a b c : Fin 4} (ha : low f a) (hb : low f b)
    (hne : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : ¬ low f c := by
  rintro ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  cases x <;> cases y <;> cases z <;> contradiction

private def guardsLow (f : Palette) (u : ℕ) (P : List Paint) : Prop :=
  ∀ q ∈ P, q.1.1 = u ∨ q.1.1 = u + 1 → low f q.2

private def face (f : Palette) (u k : ℕ) (ps : List ℕ) (cs : Tracks) (P : List Paint) : Prop :=
  ∀ v : Port, v ∈ ps.zip (tones (f ∘ lo) cs) ↔
    ∃ q ∈ P, u + 1 < q.1.1 ∧ q.1.1 < k ∧ (q.1.1, q.2) = v

private def painted (P : List Paint) (L : Model) := P.map Prod.fst = L ∧ P.Pairwise compatible

private theorem painted_append (L M : Model) (P : List Paint) :
    painted P (L ++ M) ↔ ∃ A B, P = A ++ B ∧ painted A L ∧ painted B M ∧
      ∀ a ∈ A, ∀ b ∈ B, compatible a b := by
  constructor
  · rintro ⟨he, h⟩
    have h' := List.pairwise_append.mp (show (P.take L.length ++ P.drop L.length).Pairwise
      compatible by simpa using h)
    exact ⟨P.take L.length, P.drop L.length, (List.take_append_drop ..).symm,
      ⟨by rw [List.map_take, he, List.take_left], h'.1⟩,
      ⟨by rw [List.map_drop, he, List.drop_left], h'.2.1⟩, h'.2.2⟩
  · rintro ⟨A, B, rfl, ⟨rfl, hA⟩, ⟨rfl, hB⟩, h⟩
    exact ⟨List.map_append, List.pairwise_append.mpr ⟨hA, hB, h⟩⟩

private theorem painted.mem {P : List Paint} {L : Model} (h : painted P L) {p : Paint}
    (hp : p ∈ P) : p.1 ∈ L := by rw [← h.1]; exact List.mem_map_of_mem hp

private theorem painted.ne {P : List Paint} {L : Model} (h : painted P L)
    {p q : Paint} (hp : p ∈ P) (hq : q ∈ P) (hc : Pad.Cross p.1 q.1) : p.2 ≠ q.2 := by
  have hne : p ≠ q := by rintro rfl; exact (lt_irrefl _ hc.1)
  have hsymm : Std.Symm compatible := ⟨fun _ _ => compatible_symm⟩
  exact h.2.forall hp hq hne (Or.inl hc)

private theorem mem_guards (u k : ℕ) (ps : List ℕ) (rs : List Row) :
    ∃ j, k ≤ j ∧ (u, j) ∈ strip u k ps rs ∧ (u + 1, j + 1) ∈ strip u k ps rs := by
  cases rs with
  | nil => exact ⟨k, le_rfl, by simp [strip, guards], by simp [strip, guards]⟩
  | cons r rs => exact ⟨k+2+24*r.length, by omega, by simp [strip, guards], by simp [strip, guards]⟩

-- Any chord spanning the two guard starts but ending before the far side of
-- the strip uses the complementary pair of colours.
private theorem spans_guards {u k : ℕ} {ps : List ℕ} {rs : List Row} {P : List Paint}
    {f : Palette} (hu : u + 1 < k) (hp : painted P (strip u k ps rs)) (hg : guardsLow f u P)
    {p : Paint} (hleft : p.1.1 < u) (hmid : u + 1 < p.1.2) (hright : p.1.2 < k)
    (h : ∀ q ∈ P, compatible p q) : ¬ low f p.2 := by
  obtain ⟨j, hj, h₀, h₁⟩ := mem_guards u k ps rs
  rw [← hp.1] at h₀ h₁
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp h₀
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp h₁
  exact other_color f (hg a ha (by rw [ea]; simp)) (hg b hb (by rw [eb]; simp))
    (hp.ne ha hb (by rw [ea, eb]; unfold Pad.Cross; omega))
    (h a ha (Or.inl (by rw [ea]; unfold Pad.Cross; omega)))
    (h b hb (Or.inl (by rw [eb]; unfold Pad.Cross; omega)))

private theorem sorted_pos (s : Cell → List ℕ) (hs : ∀ g, (s g).Pairwise (· < ·))
    (hm : ∀ g x, x ∈ s g → x ∈ left g ∨ x ∈ right g) (k : ℕ) (r : Row) :
    (pos s k r).Pairwise (· < ·) := by
  induction r generalizing k with
  | nil => exact .nil
  | cons g r ih =>
    rw [pos, List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ih _, ?_⟩
    · simpa only [Nat.add_lt_add_iff_left] using hs g
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      have hb' : k + 24 ≤ b := by
        have lb (l : Row) (i j : ℕ) (h : j ∈ pos s i l) : i ≤ j := by
          induction l generalizing i with
          | nil => simp [pos] at h
          | cons y l hl =>
            rw [pos, List.mem_append] at h
            rcases h with h | h
            · obtain ⟨z, -, rfl⟩ := List.mem_map.mp h; omega
            · have := hl (i + 24) h; omega
        exact lb _ _ _ hb
      have hx' := (cell_spec g).2.2.2.2.2.1 x
        (List.mem_append_left _ (List.mem_append.mpr (hm g x hx)))
      omega

private theorem sorted_left (k : ℕ) (r : Row) : (pos left k r).Pairwise (· < ·) :=
  sorted_pos left (fun g => (cell_spec g).2.2.1) (fun _ _ h => Or.inl h) k r

private theorem sorted_right (k : ℕ) (r : Row) : (pos right k r).Pairwise (· < ·) :=
  sorted_pos right (fun g => (cell_spec g).2.2.2.1) (fun _ _ h => Or.inr h) k r

private theorem zip_nest {ps qs : List ℕ} (hp : ps.Pairwise (· < ·))
    (hq : qs.Pairwise (· < ·)) (he : ps.length = qs.length) (C : List (Fin 4))
    (hc : C.length = ps.length) : painted ((ps.reverse.zip qs).zip C) (ps.reverse.zip qs) := by
  have hl : ps.reverse.length = qs.length := by simpa using he
  have hl' : (ps.reverse.zip qs).length = C.length := by simp [he, hc]
  have ha : ((ps.reverse.zip qs).zip C).map (fun q => q.1.1) = ps.reverse := by
    erw [← List.map_map (f := Prod.fst) (g := Prod.fst), List.map_fst_zip hl'.le,
      List.map_fst_zip hl.le]
  have hb : ((ps.reverse.zip qs).zip C).map (fun q => q.1.2) = qs := by
    erw [← List.map_map (f := Prod.fst) (g := Prod.snd), List.map_fst_zip hl'.le,
      List.map_snd_zip hl.ge]
  have hx : ps.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hp
  rw [← ha, List.pairwise_map, List.pairwise_iff_getElem] at hx
  rw [← hb, List.pairwise_map, List.pairwise_iff_getElem] at hq
  refine ⟨List.map_fst_zip hl'.le, List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_⟩
  specialize hx _ _ hi hj hij
  specialize hq _ _ hi hj hij
  unfold compatible Pad.Cross
  omega

private theorem tracks_of_low {f : Palette} {n : ℕ} (C : List (Fin 4)) (hc : C.length = 2 * n)
    (hl : ∀ c ∈ C, low f c) : ∃ xs : Tracks, xs.length = n ∧ tones (f ∘ lo) xs = C := by
  induction n generalizing C with
  | zero => exact ⟨[], rfl, (List.eq_nil_of_length_eq_zero (by omega)).symm⟩
  | succ n ih =>
    rcases C with _ | ⟨a, _ | ⟨b, cs⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hc
    · omega
    · omega
    obtain ⟨x, rfl⟩ := hl a (by simp)
    obtain ⟨y, rfl⟩ := hl b (by simp)
    obtain ⟨xs, he, hx⟩ := ih cs (by omega) (fun z hz => hl z (by simp [hz]))
    exact ⟨(x, y) :: xs, by simp [he], by rw [← hx]; rfl⟩

private theorem mem_tones_low (f : Palette) {cs : Tracks} {a : Fin 4}
    (h : a ∈ tones (f ∘ lo) cs) : low f a := by
  obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨w.1, rfl⟩
  · exact ⟨w.2, rfl⟩

-- The two projections of a painted link list give the coloured ports at the
-- near and far ends. No crossing information is lost by the projections.
private def near (p : Paint) : Port := (p.1.1, p.2)
private def far (p : Paint) : Port := (p.1.2, p.2)

private theorem links_ports {ps qs : List ℕ} {P : List Paint} (he : ps.length = qs.length)
    (hp : painted P (ps.reverse.zip qs)) :
    P.map near = ps.reverse.zip (P.map Prod.snd) ∧ P.map far = qs.zip (P.map Prod.snd) := by
  have hlen : ps.reverse.length = qs.length := by simpa using he
  have h₁ : P.map (fun p => p.1.1) = ps.reverse := by
    erw [← List.map_map (f := Prod.fst) (g := Prod.fst), hp.1, List.map_fst_zip hlen.le]
  have h₂ : P.map (fun p => p.1.2) = qs := by
    erw [← List.map_map (f := Prod.fst) (g := Prod.snd), hp.1, List.map_snd_zip hlen.ge]
  rw [← h₁, ← h₂]
  clear h₁ h₂ hp he hlen
  induction P with
  | nil => exact ⟨rfl, rfl⟩
  | cons x P ih => simp only [List.map_cons, List.zip_cons_cons, ih.1, ih.2]; exact ⟨rfl, rfl⟩

private theorem zip_rev {α β : Type} {a : List α} {b : List β} (h : a.length = b.length) :
    a.reverse.zip b.reverse = (a.zip b).reverse := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.reverse_cons, List.reverse_cons, List.zip_append (by simpa using h),
        ih h, List.zip_cons_cons, List.zip_cons_cons, List.reverse_cons]; rfl

private theorem strip_range {u k : ℕ} {xs : List ℕ} {rs : List Row} {q : ℕ × ℕ}
    (h : q ∈ strip u k xs rs) :
    k ≤ q.2 ∧ (q.1 = u ∨ q.1 = u + 1 ∨ q.1 ∈ xs ∨ k ≤ q.1) := by
  induction rs generalizing u k xs with
  | nil =>
    simp only [strip, guards, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | cons r rs ih =>
    simp only [strip, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · simp only [guards, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp <;> omega
    · obtain ⟨hx, hq⟩ := List.of_mem_zip h
      have := row_bounds (r := r) (k := k + 2) (x := q.2) (Or.inl hq)
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (List.mem_reverse.mp hx)))⟩
    · have bound (x) (hm : x ∈ ends (localAt (k + 2) r)) := row_bounds (Or.inr (Or.inr hm))
      have := bound q.1 (List.mem_flatMap.mpr ⟨q, h, by simp⟩)
      have := bound q.2 (List.mem_flatMap.mpr ⟨q, h, by simp⟩)
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩
    · obtain ⟨ht, hx⟩ := ih h
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ?_))⟩
      rcases hx with hx | hx | hx | hx
      · omega
      · omega
      · have := row_bounds (r := r) (k := k + 2) (x := q.1) (Or.inr (Or.inl hx)); omega
      · omega

private theorem separated {u k : ℕ} {ps : List ℕ} {rs : List Row}
    (hu : u + 1 < k) (hs : ∀ x ∈ ps, u + 1 < x ∧ x < k) {q : ℕ × ℕ}
    (hq : q ∈ strip u k ps rs) : u ≤ q.1 ∧ k ≤ q.2 := by
  obtain ⟨h, h'⟩ := strip_range hq
  refine ⟨?_, h⟩
  rcases h' with h' | h' | h' | h' <;> first | omega | (have := hs _ h'; omega)

private theorem guards_from_prev {u k j : ℕ} {ps : List ℕ} {rs : List Row}
    {G P : List Paint} {f : Palette} (hu : u + 1 < k) (hj : k + 1 < j)
    (hg : painted G (guards u j)) (hg₀ : guardsLow f u G)
    (hp : painted P (strip k (j + 2) ps rs)) (h : ∀ a ∈ G, ∀ b ∈ P, compatible a b) :
    guardsLow (turn f) k P := by
  have hm : (u, j) ∈ G.map Prod.fst := by rw [hg.1]; simp [guards]
  have hn : (u + 1, j + 1) ∈ G.map Prod.fst := by rw [hg.1]; simp [guards]
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp hm
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp hn
  intro q hq hstart
  have := (strip_range (hp.mem hq)).1
  rw [low_turn]
  exact other_color f (hg₀ _ ha (by rw [ea]; simp)) (hg₀ _ hb (by rw [eb]; simp))
    (hg.ne ha hb (by rw [ea, eb]; unfold Pad.Cross; omega))
    ((h a ha q hq (Or.inl (by rw [ea]; unfold Pad.Cross; omega))).symm)
    ((h b hb q hq (Or.inl (by rw [eb]; unfold Pad.Cross; omega))).symm)

private theorem left_length (k : ℕ) (r : Row) :
    (pos left k r).length = 2 * width Cell.inputs r :=
  pos_length left Cell.inputs (fun g => (cell_spec g).1) k r

private theorem right_length (k : ℕ) (r : Row) :
    (pos right k r).length = 2 * width Cell.outputs r :=
  pos_length right Cell.outputs (fun g => (cell_spec g).2.1) k r

private theorem right_in (k : ℕ) (r : Row) :
    ∀ x ∈ pos right (k + 2) r, k + 1 < x ∧ x < k + 2 + 24 * r.length + 2 := by
  intro x hx
  have := row_bounds (k := k + 2) (r := r) (x := x) (Or.inr (Or.inl hx))
  omega

private theorem local_range {k : ℕ} {r : Row} {Q : List Paint}
    (h : painted Q (localAt (k + 2) r)) {p : Paint} (hp : p ∈ Q) :
    k + 2 ≤ p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 < k + 2 + 24 * r.length := by
  have h' := h.mem hp
  have b (a) (ha : a ∈ ends (localAt (k + 2) r)) := row_bounds (Or.inr (Or.inr ha))
  exact ⟨(b _ (List.mem_flatMap.mpr ⟨_, h', by simp⟩ : p.1.1 ∈ _)).1, row_increases _ _ _ h',
    (b _ (List.mem_flatMap.mpr ⟨_, h', by simp⟩ : p.1.2 ∈ _)).2⟩

private theorem link_range {u k : ℕ} {ps : List ℕ} {r : Row} {L : List Paint}
    (hb : ∀ x ∈ ps, u + 1 < x ∧ x < k) (h : painted L (ps.reverse.zip (pos left (k + 2) r)))
    {p : Paint} (hp : p ∈ L) :
    (u + 1 < p.1.1 ∧ p.1.1 < k) ∧ k + 2 ≤ p.1.2 ∧ p.1.2 < k + 2 + 24 * r.length := by
  obtain ⟨ha, hz⟩ := List.of_mem_zip (h.mem hp)
  exact ⟨hb _ (List.mem_reverse.mp ha), row_bounds (Or.inl hz)⟩

private theorem turn_tones (f : Palette) (ts : Tracks) :
    tones (turn f ∘ lo) ts = (tones hi ts).map f := by
  simp only [tones, List.map_flatMap, List.map_cons, List.map_nil, Function.comp_def, turn_lo]

private theorem map_tones (f : Palette) (ts : Tracks) :
    tones (f ∘ lo) ts = (tones lo ts).map f := by
  simp only [tones, List.map_flatMap, List.map_cons, List.map_nil, Function.comp_def]

private theorem row_ok' (k : ℕ) (r : Row) (xs ys : Tracks) (f : Palette)
    (hx : xs.length = width Cell.inputs r) (hy : ys.length = width Cell.outputs r) :
    openOK ((pos left k r).zip (tones (f ∘ lo) xs) ++
      (pos right k r).zip (tones (turn f ∘ lo) ys)) (localAt k r) ↔ row paint r xs ys := by
  have hm := openOK_move 0 f (boundary k r xs ys) (localAt k r)
  have h0 : (localAt k r).map (move 0) = localAt k r := by
    rw [show move 0 = id by funext p; simp [move], List.map_id]
  have hp : portAt 0 f = Prod.map id f := by funext v; simp [portAt, Prod.map]
  rw [← row_ok k r xs ys hx hy, ← hm, h0, hp, turn_tones, map_tones]
  simp only [boundary, List.map_append, List.zip_map_right]

private theorem face_cons {u k : ℕ} {ps : List ℕ} {r : Row} {rs : List Row}
    {G L Q P : List Paint} {ts : Tracks} {f : Palette}
    (hb : ∀ x ∈ ps, u + 1 < x ∧ x < k) (hlen : ps.length = (pos left (k + 2) r).length)
    (hg : painted G (guards u (k + 2 + 24 * r.length)))
    (hl : painted L (ps.reverse.zip (pos left (k + 2) r)))
    (hq : painted Q (localAt (k + 2) r))
    (hp : painted P (strip k (k + 2 + 24 * r.length + 2) (pos right (k + 2) r) rs))
    (he : L.map Prod.snd = tones (f ∘ lo) (Band.reverse ts)) :
    face f u k ps ts (G ++ L ++ Q ++ P) := by
  have hn := (links_ports hlen hl).1
  have hlen' : ps.length = (tones (f ∘ lo) ts).length := by
    have h₁ := congrArg List.length hl.1
    have h₂ := congrArg List.length he
    simp only [reverse_tones, List.length_map, List.length_reverse, List.length_zip] at h₁ h₂
    omega
  rw [he, reverse_tones, zip_rev hlen'] at hn
  intro v
  rw [← List.mem_reverse, ← hn, List.mem_map]
  constructor
  · rintro ⟨p, h, rfl⟩
    have hd := (link_range hb hl h).1
    exact ⟨p, by simp [h], hd.1, hd.2, rfl⟩
  · rintro ⟨p, h, h₁, h₂, hv⟩
    simp only [List.mem_append] at h
    rcases h with ((h|h)|h)|h
    · have := hg.mem h
      simp only [guards, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e <;> rw [e] at h₁ <;> simp at h₁
    · exact ⟨p, h, hv⟩
    · have := local_range hq h; omega
    · have := separated (by omega) (right_in k r) (hp.mem h); omega

private theorem strip_sound {n u k : ℕ} {ps : List ℕ} {rs : List Row}
    {P : List Paint} {f : Palette} (hu : u + 1 < k)
    (hb : ∀ x ∈ ps, u + 1 < x ∧ x < k) (hn : ps.length = 2 * n)
    (hal : align n rs = true) (hp : painted P (strip u k ps rs)) (hg : guardsLow f u P) :
    ∃ xs : Tracks, xs.length = n ∧ face f u k ps (Band.reverse xs) P ∧
      paths paint Band.reverse rs xs [] := by
  induction rs generalizing n u k ps P f with
  | nil =>
    have h₀ : n = 0 := by simpa [align] using hal
    subst n
    have hp₀ : ps = [] := List.eq_nil_of_length_eq_zero hn
    subst ps
    refine ⟨[], rfl, ?_, rfl⟩
    intro v
    refine iff_of_false (by simp) ?_
    rintro ⟨q, hq, hq', -⟩
    have := hp.mem hq
    simp only [strip, guards, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] at hq' <;> simp at hq'
  | cons r rs ih =>
    simp only [align, Bool.and_eq_true, beq_iff_eq] at hal
    obtain ⟨rfl, hal⟩ := hal
    rw [strip] at hp
    obtain ⟨W, T, rfl, hw, ht, hwt⟩ := (painted_append ..).mp hp
    obtain ⟨V, Q, rfl, hv, hq, hvq⟩ := (painted_append ..).mp hw
    obtain ⟨G, L, rfl, hg₀, hl, hgl⟩ := (painted_append ..).mp hv
    have gt : guardsLow (turn f) k T := guards_from_prev hu (by omega) hg₀
      (fun a ha => hg a (by simp [ha])) ht (fun a ha => hwt a (by simp [ha]))
    obtain ⟨ys, hy, hface, htail⟩ := ih (by omega) (right_in k r) (right_length _ _) hal ht gt
    have hlen : ps.length = (pos left (k + 2) r).length := hn.trans (left_length ..).symm
    have lcol : ∀ c ∈ L.map Prod.snd, low f c := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      have b := link_range hb hl hp
      by_contra h
      exact spans_guards (by omega) ht gt b.1.2 b.2.1 (by omega)
        (hwt p (by simp [hp])) ((low_turn ..).mpr h)
    have ll := congrArg List.length hl.1
    simp only [List.length_map, List.length_zip, List.length_reverse, ← hlen, min_self] at ll
    obtain ⟨xs, hx, ex⟩ := tracks_of_low (n := width Cell.inputs r) _
      (by rw [List.length_map, ll, hn]) lcol
    have htone : L.map Prod.snd = tones (f ∘ lo) (Band.reverse (Band.reverse xs)) := by
      rw [reverse_tones, reverse_tones, List.reverse_reverse, ex]
    have revrev (vs : Tracks) : Band.reverse (Band.reverse vs) = vs := by
      simp [Band.reverse, List.map_reverse, Function.comp_def]
    refine ⟨xs, hx, face_cons hb hlen hg₀ hl hq ht htone, Band.reverse ys, ?_,
      by rw [revrev]; exact htail⟩
    apply (row_ok' (k + 2) r xs (Band.reverse ys) f hx (by simpa [Band.reverse] using hy)).mp
    refine ⟨Q, hq.1, hq.2, ?_⟩
    intro q hq' v hm
    have bq := local_range hq hq'
    rcases List.mem_append.mp hm with hm | hm
    · rw [ex, ← (links_ports hlen hl).2] at hm
      obtain ⟨p, h, rfl⟩ := List.mem_map.mp hm
      have b := link_range hb hl h
      intro h₁ h₂
      exact (hvq _ (List.mem_append_right _ h) _ hq' (Or.inl (by
        unfold Pad.Cross; dsimp only [far] at h₁ h₂; omega))).symm
    · obtain ⟨p, h, _, _, rfl⟩ := (hface v).mp hm
      have b := (strip_range (ht.mem h)).1
      intro h₁ h₂
      exact hwt _ (List.mem_append_right _ hq') _ h (Or.inl (by
        unfold Pad.Cross; dsimp only at h₁ h₂; omega))

private def frame (u j : ℕ) (f : Palette) : List Paint :=
  [((u, j), f (lo false)), ((u + 1, j + 1), f (lo true))]

private theorem frame_ok (u j : ℕ) (f : Palette) : painted (frame u j f) (guards u j) := by
  refine ⟨rfl, ?_⟩
  simp [frame, compatible, lo]

private theorem frame_mem {u j : ℕ} {f : Palette} {p : Paint} (h : p ∈ frame u j f) :
    u ≤ p.1.1 ∧ p.1.1 ≤ u + 1 ∧ j ≤ p.1.2 ∧ p.1.2 ≤ j + 1 ∧ low f p.2 := by
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨by simp, by simp, by simp, by simp, false, rfl⟩
  · exact ⟨by simp, by simp, by simp, by simp, true, rfl⟩

private theorem strip_complete {xs : Tracks} {u k : ℕ} {ps : List ℕ} {rs : List Row}
    (f : Palette) (hu : u + 1 < k) (hb : ∀ x ∈ ps, u + 1 < x ∧ x < k)
    (hn : ps.length = 2 * xs.length) (hs : ps.Pairwise (· < ·))
    (h : paths paint Band.reverse rs xs []) :
    ∃ P, painted P (strip u k ps rs) ∧ guardsLow f u P ∧ face f u k ps (Band.reverse xs) P := by
  induction rs generalizing xs u k ps f with
  | nil =>
    change xs = [] at h
    subst xs
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero hn
    subst ps
    refine ⟨frame u k f, frame_ok _ _ _, fun p hp _ => (frame_mem hp).2.2.2.2, ?_⟩
    intro v
    refine iff_of_false (by simp) ?_
    rintro ⟨q, hq, hq', -⟩
    exact (not_lt_of_ge (frame_mem hq).2.1) hq'
  | cons r rs ih =>
    obtain ⟨ys, hr, ht⟩ := h
    obtain ⟨hx, hy⟩ := row_length hr
    let j := k + 2 + 24 * r.length
    have hj : k + 1 < j := by unfold j; omega
    have hlen : ps.length = (pos left (k + 2) r).length := by rw [hn, hx, left_length]
    obtain ⟨T, hT, gT, fT⟩ := ih (turn f) (u := k) (k := j + 2) (by omega) (right_in k r)
      (by simp [right_length, Band.reverse, hy]) (sorted_right _ _) ht
    have revrev : Band.reverse (Band.reverse ys) = ys := by
      simp [Band.reverse, List.map_reverse, Function.comp_def]
    rw [revrev] at fT
    let L := (ps.reverse.zip (pos left (k + 2) r)).zip (tones (f ∘ lo) xs)
    have hL : painted L (ps.reverse.zip (pos left (k + 2) r)) :=
      zip_nest hs (sorted_left ..) hlen _ (by rw [length_tones, hn])
    have hcol : L.map Prod.snd = tones (f ∘ lo) xs := by
      exact List.map_snd_zip (by simp [length_tones, ← hlen, hn])
    have lc (p) (h : p ∈ L) : low f p.2 := by
      apply mem_tones_low (cs := xs)
      rw [← hcol]
      exact List.mem_map_of_mem h
    obtain ⟨Q, hq₁, hq₂, avoid⟩ := (row_ok' (k + 2) r xs ys f hx hy).mpr hr
    have hQ : painted Q (localAt (k + 2) r) := ⟨hq₁, hq₂⟩
    let G := frame u j f
    have gL : painted (G ++ L) (guards u j ++ ps.reverse.zip (pos left (k + 2) r)) := by
      refine (painted_append ..).mpr ⟨G, L, rfl, frame_ok .., hL, ?_⟩
      intro p hp q hq
      have := frame_mem hp
      have := link_range hb hL hq
      unfold compatible Pad.Cross
      unfold j at *
      omega
    have gQ : painted (G ++ L ++ Q) (guards u j ++ ps.reverse.zip (pos left (k + 2) r) ++
        localAt (k + 2) r) := by
      refine (painted_append ..).mpr ⟨_, _, rfl, gL, hQ, ?_⟩
      intro p hp q hq
      have bq := local_range hQ hq
      rcases List.mem_append.mp hp with h | h
      · have := frame_mem h
        unfold compatible Pad.Cross
        unfold j at *
        omega
      · have bp := link_range hb hL h
        have hm : far p ∈ (pos left (k + 2) r).zip (tones (f ∘ lo) xs) := by
          rw [← hcol, ← (links_ports hlen hL).2]
          exact List.mem_map_of_mem h
        have ha := avoid q hq (far p) (List.mem_append_left _ hm)
        simp only [avoids, far] at ha
        intro hc
        unfold Pad.Cross at hc
        exact (ha (by omega) (by omega)).symm
    have bt (q) (hq : q ∈ T) := separated (show k + 1 < j + 2 by omega) (right_in k r) (hT.mem hq)
    have high (q) (hq : q ∈ T) (h₀ : q.1.1 < j + 2) : ¬ low f q.2 := by
      apply (low_turn f _).mp
      by_cases h₁ : q.1.1 ≤ k + 1
      · have := bt q hq
        exact gT q hq (by omega)
      · have hh := (fT (near q)).mpr ⟨q, hq, by omega, h₀, rfl⟩
        exact mem_tones_low (turn f) (List.of_mem_zip hh).2
    refine ⟨G ++ L ++ Q ++ T, ?_, ?_,
      face_cons hb hlen (frame_ok u j f) hL hQ hT (by rw [reverse_tones, reverse_tones,
        List.reverse_reverse, hcol])⟩
    · rw [strip]
      refine (painted_append ..).mpr ⟨_, _, rfl, gQ, hT, ?_⟩
      intro p hp q hq
      have bq := bt q hq
      intro hc
      unfold Pad.Cross at hc
      rcases List.mem_append.mp hp with h | h
      · have bp : low f p.2 ∧ p.1.2 < j + 2 := by
          rcases List.mem_append.mp h with h | h
          · have hh := frame_mem h; exact ⟨hh.2.2.2.2, by omega⟩
          · have hh := link_range hb hL h
            exact ⟨lc p h, by unfold j; omega⟩
        exact fun e => high q hq (by omega) (e ▸ bp.1)
      · have bp := local_range hQ h
        have hh := (fT (near q)).mpr ⟨q, hq, by unfold j at *; omega, by unfold j at *; omega, rfl⟩
        apply avoid p h (near q) (List.mem_append_right _ hh)
        · change p.1.1 < q.1.1; unfold j at *; omega
        · change q.1.1 < p.1.2; unfold j at *; omega
    · intro q hq hwhere
      simp only [List.mem_append] at hq
      rcases hq with ((h|h)|h)|h
      · exact (frame_mem h).2.2.2.2
      · exact lc q h
      · have := local_range hQ h; omega
      · have := bt q h; omega

private theorem guard_palette {P : List Paint} {rs : List Row}
    (h : painted P (strip 0 2 [] rs)) (hw : WellFormed (strip 0 2 [] rs)) :
    ∃ f, guardsLow f 0 P := by
  have hi (p q : Paint) (hp : p ∈ P) (hq : q ∈ P) (he : p.1.1 = q.1.1) : p = q := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    rw [← h.1] at hw
    have e := (Pad.nodup_flatMap_iff hw.1).mp hw.2 i j (by simpa) (by simpa) false false
    simp only [Pad.ep, Bool.false_eq_true, ↓reduceIte, List.getElem_map] at e
    obtain ⟨rfl, -⟩ := e he
    rfl
  obtain ⟨j, hj, h₀, h₁⟩ := mem_guards 0 2 [] rs
  rw [← h.1] at h₀ h₁
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp h₀
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp h₁
  have hne := h.ne ha hb (by rw [ea, eb]; unfold Pad.Cross; omega)
  let flip := Equiv.swap (0 : Fin 4) a.2
  let f := (Equiv.swap 1 (flip b.2)).trans flip
  have hm : ∀ x y : Fin 4, x ≠ y → let τ := Equiv.swap (0 : Fin 4) x
    let e := (Equiv.swap 1 (τ y)).trans τ
    e 0 = x ∧ e 1 = y := by decide
  have hf : f 0 = a.2 ∧ f 1 = b.2 := hm a.2 b.2 hne
  refine ⟨f, fun p hp hs => ?_⟩
  rcases hs with hs | hs
  · rw [hi p a hp ha (by rw [ea]; exact hs)]
    exact ⟨false, hf.1⟩
  · rw [hi p b hp hb (by rw [eb]; exact hs)]
    exact ⟨true, hf.2⟩

private theorem not_conflict : ¬ (circleGraph conflict).Colorable 4 := by
  rintro ⟨f⟩
  have h : ∀ i j : Fin conflict.length, i ≠ j → (circleGraph conflict).Adj i j := by
    simp only [circleGraph, SimpleGraph.fromRel_adj]
    decide
  have hf : Function.Injective f := fun i j e => by
    by_contra hne
    exact f.valid (h i j hne) e
  have hle := Fintype.card_le_of_injective _ hf
  simp [conflict] at hle

private theorem draw_iff (rs : List Row) :
    (circleGraph (draw rs)).Colorable 4 ↔ paths paint Band.reverse rs [] [] := by
  constructor
  · intro h
    have hw := (draw_wf rs).1
    unfold draw at h hw
    by_cases ha : align 0 rs = true
    · rw [ite_eq_left ha] at h hw
      obtain ⟨P, hP⟩ := (Tile.colorable_iff _).mp h
      have hp : painted P (strip 0 2 [] rs) := hP
      obtain ⟨f, hf⟩ := guard_palette hp hw
      obtain ⟨xs, hxs, -, ht⟩ := strip_sound (by decide) (by simp) rfl ha hp hf
      rwa [List.eq_nil_of_length_eq_zero hxs] at ht
    · rw [ite_eq_right ha] at h
      exact absurd h not_conflict
  · intro h
    obtain ⟨P, hP, -⟩ := strip_complete (u := 0) (k := 2) (ps := []) (Equiv.refl _)
      (by decide) (by simp) rfl (by simp) h
    have ha : align 0 rs = true := align_of_paths rs [] h
    rw [draw, ite_eq_left ha, Tile.colorable_iff]
    exact ⟨P, hP⟩

end Diagram

open Cslib.Complexity.Karp

private def grid (n : ℕ) (es : Model) := Band.board (3 * n) (Circuit.program n es)

/-! ### Polynomial-time emission

Intermediate numbers are unary, products use a framed first component and lists use one
frame per element. The format is internal to the transduction: only at the end do we
write the binary endpoints in the instance encoding. The input formats used for the
closure lemmas need not specify how to decode arbitrary bit strings.
-/

namespace Emit

private class Pack (α : Type) where
  out : α → Word

open Pack

private def zeros (n : ℕ) : Word := List.replicate n false
private instance packNat : Pack ℕ := ⟨zeros⟩
private instance packPair {α β : Type} [Pack α] [Pack β] : Pack (α × β) :=
  ⟨fun p => delimit (out p.1) ++ out p.2⟩
private instance packList {α : Type} [Pack α] : Pack (List α) :=
  ⟨fun l => ((l.map out).map delimit).flatten⟩

variable {α β γ δ : Type} [Pack α] [Pack β] [Pack γ] [Pack δ]

private def Raw (g : α → Word) : Prop :=
  ∃ F : Word → Word, IsPolyTime F ∧ ∀ a, F (out a) = g a

private def P (f : α → β) := Raw (fun a => out (f a))

private theorem rawId : IsPolyTime (fun x : Word => x) := ⟨Turing.idComputableInPolyTime _⟩

private theorem P.id : P (fun a : α => a) := ⟨_, rawId, fun _ => rfl⟩
private theorem P.const (b : β) : P (fun _ : α => b) := ⟨_, polyConst (out b), fun _ => rfl⟩

private theorem Raw.comp {f : α → β} {g : β → Word} (hg : Raw g) (hf : P f) :
    Raw fun a => g (f a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨_, hF.comp hG, fun a => by rw [Function.comp_apply, eF, eG]⟩

private theorem P.thenDo {f : α → β} {g : β → γ} (hf : P f) (hg : P g) :
    P fun a => g (f a) := Raw.comp (g := fun b => out (g b)) hg hf

private theorem Raw.after {f : α → Word} {g : Word → Word} (hf : Raw f) (hg : IsPolyTime g) :
    Raw fun a => g (f a) := by
  obtain ⟨F, hF, eF⟩ := hf
  exact ⟨_, hF.comp hg, fun a => by rw [Function.comp_apply, eF]⟩

private theorem Raw.append {f g : α → Word} (hf : Raw f) (hg : Raw g) :
    Raw fun a => f a ++ g a := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨_, polyAppend hF hG, fun a => by rw [eF, eG]⟩

private theorem P.raw {f : α → β} (hf : P f) : Raw fun a => out (f a) := hf

private theorem P.pair {f : α → β} {g : α → γ} (hf : P f) (hg : P g) :
    P fun a => (f a, g a) := (hf.raw.after polyDelimit).append hg.raw

private theorem P.fst {f : α → β × γ} (hf : P f) : P fun a => (f a).1 :=
  hf.thenDo (g := Prod.fst) ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩
private theorem P.snd {f : α → β × γ} (hf : P f) : P fun a => (f a).2 :=
  hf.thenDo (g := Prod.snd) ⟨_, polyAfterFrame, fun _ => afterFrame_delimit _ _⟩

private theorem P.lift {f : α → β} (hf : P f) : P fun a : γ × α => f a.2 :=
  P.id.snd.thenDo hf

private theorem P.x : P fun a : β × α => a.1 := P.id.fst
private theorem P.y : P fun a : β × α => a.2 := P.id.snd

private theorem out_nat (n : ℕ) : out n = List.replicate n false := rfl
private theorem out_list (l : List α) : out l = l.flatMap (fun x => delimit (out x)) := by
  change ((l.map out).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem P.add {u v : α → ℕ} (hu : P u) (hv : P v) : P fun a => u a + v a := by
  unfold P
  simp only [out_nat, List.replicate_add]
  exact hu.raw.append hv.raw

private theorem P.binary {u : α → ℕ} (hu : P u) : Raw fun a => encodeNat (u a) := by
  have h := (PolyCount.length rawId).binary
  obtain ⟨F, hF, eF⟩ := hu
  refine ⟨_, hF.comp h, fun a => ?_⟩
  simp only [Function.comp_apply, eF, out_nat, List.length_replicate]
  rfl

private theorem P.count {g : α → Word} (hg : Raw g) : P fun a => (g a).length := by
  have h : IsPolyTime fun x : Word => List.replicate x.length false := PolyCount.length rawId
  exact hg.after h

private theorem P.length {g : α → List β} (hg : P g) : P fun a => (g a).length := by
  have eq (l : List β) : (frameMarks (out l)).length = l.length := by
    change (frameMarks ((l.map out).map delimit).flatten).length = l.length
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have h : IsPolyTime frameMarks := polyScan _ _ _
  simpa only [eq] using P.count (hg.raw.after h)

private theorem P.sub {u v : α → ℕ} (hu : P u) (hv : P v) : P fun a => u a - v a := by
  obtain ⟨F, hF, eF⟩ := hu
  obtain ⟨G, hG, eG⟩ := hv
  have h := polyCountIterate polyTail (by intro x; simp) (PolyCount.length hG) hF
  have he (i n : ℕ) : List.tail^[i] (out n) = out (n-i) := by
    induction i generalizing n with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply, show (out n).tail = out (n-1) by
        cases n <;> simp [out_nat, List.replicate_succ], ih]
      congr 1; omega
  refine ⟨_, h, fun a => ?_⟩
  simp only [eF, eG, he, out_nat (v a), List.length_replicate]

private theorem Raw.tab {n : α → ℕ} {g : α → ℕ → Word} (hn : P n)
    (hg : Raw fun p : ℕ × α => g p.2 p.1) :
    Raw fun a => (List.range (n a)).flatMap (g a) := by
  obtain ⟨N, hN, eN⟩ := hn
  obtain ⟨F, hF, eF⟩ := hg
  have h := polyFlatMapRange (n := fun s => (N s).length)
    (f := fun s i => F (delimit (zeros i) ++ s)) (PolyCount.length hN)
    ((polyPack (PolyCount.length polyFirstFrame) polyAfterFrame).comp hF)
  refine ⟨_, h, fun a => ?_⟩
  simp only [eN, out_nat, List.length_replicate]
  exact congrArg (fun t => (List.range (n a)).flatMap t) (funext fun i => eF (i, a))

private theorem P.tab {n : α → ℕ} {g : α → ℕ → List β} (hn : P n)
    (hg : P fun p : ℕ × α => g p.2 p.1) :
    P fun a => (List.range (n a)).flatMap (g a) := by
  have h := Raw.tab (g := fun a i => out (g a i)) hn hg.raw
  simp only [P, out_list, List.flatMap_assoc] at h ⊢
  exact h

private theorem P.append {f g : α → List β} (hf : P f) (hg : P g) :
    P fun a => f a ++ g a := by
  unfold P
  have h := hf.raw.append hg.raw
  simp only [out_list, List.flatMap_append] at h ⊢
  exact h

private theorem P.singleton {f : α → β} (hf : P f) : P fun a => [f a] := by
  unfold P
  simp only [out_list, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hf.raw.after polyDelimit

private theorem P.mul {u v : α → ℕ} (hu : P u) (hv : P v) : P fun a => u a * v a := by
  have h := Raw.tab (g := fun a _ => out (v a)) hu (hv.lift (γ := ℕ)).raw
  have eq (m n : ℕ) : (List.range m).flatMap (fun _ => out n) = out (m * n) := by
    induction m with
    | zero => simp [out_nat]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simp only [out_nat, List.replicate_add, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
  simpa only [P, eq] using h

private theorem P.ifEq {u v : α → ℕ} {f g : α → β} (hu : P u) (hv : P v)
    (hf : P f) (hg : P g) : P fun a => if u a = v a then f a else g a := by
  obtain ⟨U, hU, eU⟩ := hu.binary
  obtain ⟨V, hV, eV⟩ := hv.binary
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, polyIte (polyNatEq hU hV) hF hG, fun a => ?_⟩
  simp only [eU, eV, eF, eG, decode_encodeNat, decide_eq_true_eq, apply_ite out]

private theorem P.get {l : α → List β} {i : α → ℕ} (hl : P l) (hi : P i) (d : β) :
    P fun a => (l a).getD (i a) d := by
  obtain ⟨F, hF, eF⟩ := hl
  obtain ⟨I, hI, eI⟩ := hi.binary
  refine ⟨_, polyIte (polyFrameLt hI hF) (polyFrameAt hI hF) (polyConst (out d)), fun a => ?_⟩
  have hh (xs : List β) : undelimitBlocks (out xs) = some (xs.map out) :=
    undelimitBlocks_flatten_delimit _
  simp only [frameLt, frameAt, eF, eI, hh, List.length_map, decode_encodeNat, decide_eq_true_eq]
  split
  · rename_i h; rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ h]
  · rename_i h; simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

omit [Pack β] in
private theorem table_get {ε : Type} (l : List β) (d : β) (g : β → List ε) :
    (List.range l.length).flatMap (fun i => g (l.getD i d)) = l.flatMap g := by
  have he : (List.range l.length).map (fun i => l.getD i d) = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi']
  exact (List.flatMap_map _ g _).symm.trans (congrArg (List.flatMap g) he)

private theorem P.flat [Inhabited β] {l : α → List β} {g : α → β → List γ}
    (hl : P l) (hg : P fun q : β × α => g q.2 q.1) :
    P fun a => (l a).flatMap (g a) := by
  have h := P.tab (g := fun a i => g a ((l a).getD i default)) hl.length
    (((hl.lift.get P.x default).pair P.y).thenDo hg)
  simpa only [table_get] using h

private theorem P.map [Inhabited β] {l : α → List β} {g : α → β → γ}
    (hl : P l) (hg : P fun q : β × α => g q.2 q.1) : P fun a => (l a).map (g a) := by
  have h := P.flat (g := fun a b => [g a b]) hl hg.singleton
  have eq (xs : List β) (f : β → γ) : xs.flatMap (fun b => [f b]) = xs.map f := by
    induction xs <;> simp_all
  simpa only [eq] using h

private theorem P.range {u : α → ℕ} (hu : P u) : P fun a => List.range (u a) := by
  simpa using P.tab (g := fun _ i => [i]) hu P.x.singleton

private theorem P.rep {u : α → ℕ} (hu : P u) (c : β) :
    P fun a => List.replicate (u a) c := by
  simpa using P.map (g := fun _ _ => c) hu.range (P.const _)

private theorem P.sum {l : α → List ℕ} (hl : P l) : P fun a => (l a).sum := by
  have h := Raw.tab (g := fun a i => out ((l a).getD i 0)) hl.length (hl.lift.get P.x 0).raw
  have eq (xs : List ℕ) : xs.flatMap out = out xs.sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, ih, List.sum_cons, out_nat, out_nat, out_nat,
        List.replicate_add]
  simpa only [table_get, eq, P] using h

private theorem P.rev [Inhabited β] {l : α → List β} (hl : P l) : P fun a => (l a).reverse := by
  have h := P.map (g := fun a i => (l a).getD ((l a).length - 1 - i) default) hl.length.range
    (hl.lift.get ((hl.length.lift.sub (.const 1)).sub P.x) default)
  have eq (xs : List β) : (List.range xs.length).map
      (fun i => xs.getD (xs.length - 1 - i) default) = xs.reverse := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : xs.reverse.length = xs.length := List.length_reverse
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by omega),
        List.getElem_reverse]
  simpa only [eq] using h

private theorem P.take [Inhabited β] {l : α → List β} {u : α → ℕ} (hl : P l) (hu : P u) :
    P fun a => (l a).take (u a) := by
  have he (n m : ℕ) : n - (n - m) = min n m := by omega
  have hn := hu.sub (hu.sub hl.length)
  simp only [he] at hn
  have h := P.map (g := fun a i => (l a).getD i default) hn.range (hl.lift.get P.x default)
  have eq (xs : List β) (n : ℕ) : (List.range (min n xs.length)).map
      (fun i => xs.getD i default) = xs.take n := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range, List.getElem_take,
        List.getD_eq_getElem _ _ (by simp at h₂; omega)]
  simpa only [eq] using h

private theorem P.zip [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    (hf : P f) (hg : P g) : P fun a => (f a).zip (g a) := by
  have he (n m : ℕ) : n - (n - m) = min n m := by omega
  have hn := hf.length.sub (hf.length.sub hg.length)
  simp only [he] at hn
  have h := P.map (g := fun a i => ((f a).getD i default, (g a).getD i default)) hn.range
    ((hf.lift.get P.x default).pair (hg.lift.get P.x default))
  have eq (xs : List β) (ys : List γ) : (List.range (min xs.length ys.length)).map
      (fun i => (xs.getD i default, ys.getD i default)) = xs.zip ys := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range, List.getElem_zip,
        List.getD_eq_getElem _ _ (by simp at h₂; omega),
        List.getD_eq_getElem _ _ (by simp at h₂; omega)]
  simpa only [eq] using h

open Circuit Band

private instance kindDef : Inhabited Kind := ⟨.copy⟩
private instance cellDef : Inhabited Cell := ⟨.neg⟩
private def kindIdx : Kind → ℕ
  | .copy => 0 | .nand => 1 | .inv => 2 | .check => 3
private def cellIdx : Cell → ℕ
  | .neg => 0 | .meet => 1 | .dup => 2 | .zero => 3 | .start => 4 | .stop => 5
private instance packKind : Pack Kind := ⟨fun k => out (kindIdx k)⟩
private instance packCell : Pack Cell := ⟨fun c => out (cellIdx c)⟩

private theorem P.kind {f : α → Kind} (hf : P f) (g : Kind → β) : P fun a => g (f a) := by
  have hi : P fun a => kindIdx (f a) := hf
  have h := hi.ifEq (.const 0) (.const (g .copy)) (hi.ifEq (.const 1) (.const (g .nand))
    (hi.ifEq (.const 2) (.const (g .inv)) (.const (g .check))))
  convert h using 2 with a
  cases f a <;> rfl

private theorem P.cell {f : α → Cell} (hf : P f) (g : Cell → β) : P fun a => g (f a) := by
  have hi : P fun a => cellIdx (f a) := hf
  have h := hi.ifEq (.const 0) (.const (g .neg)) (hi.ifEq (.const 1) (.const (g .meet))
    (hi.ifEq (.const 2) (.const (g .dup)) (hi.ifEq (.const 3) (.const (g .zero))
      (hi.ifEq (.const 4) (.const (g .start)) (.const (g .stop))))))
  convert h using 2 with a
  cases f a <;> rfl

private theorem P.shift {n : α → ℕ} {p : α → Code} (hn : P n) (hp : P p) :
    P fun a => atPos (n a) (p a) := by
  exact hp.map (g := fun a j => (n a + j.1, j.2)) ((hn.lift.add P.x.fst).pair P.x.snd)

private theorem shift_blocks (p : Code) (l : List ℕ) :
    atPos 1 (l.flatMap (fun i => atPos i p)) = (l.map Nat.succ).flatMap (fun i => atPos i p) := by
  simp only [atPos, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

private theorem bridge_eq (p : Code) (d : ℕ) :
    bridge p d = (List.range d).flatMap (fun i => atPos i p) ++ atPos d exclude ++
      (List.range d).reverse.flatMap (fun i => atPos i p) := by
  have zero (q : Code) : atPos 0 q = q := by simp [atPos]
  induction d with
  | zero => simp [bridge, zero]
  | succ d ih =>
    have app (a b : Code) : atPos 1 (a ++ b) = atPos 1 a ++ atPos 1 b := List.map_append
    have shift : atPos 1 (atPos d exclude) = atPos (d + 1) exclude := by
      simp [atPos, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    rw [bridge, ih, app, app, shift, shift_blocks, shift_blocks, List.range_succ_eq_map]
    simp [List.map_reverse, zero, List.flatMap_append]

private theorem P.bridgeAt {n : α → ℕ} (hn : P n) : P fun a => gap (n a) := by
  have h : ∀ {l : α → List ℕ}, P l → P fun a => (l a).flatMap fun i => atPos i swap := by
    intro l hl
    exact hl.flat (g := fun _ i => atPos i swap) (P.x.shift (.const swap))
  simp only [gap, bridge_eq]
  exact ((h hn.range).append (hn.shift (.const exclude))).append (h hn.range.rev)

private theorem P.edge {e : α → ℕ × ℕ} {k : α → ℕ} (he : P e) (hk : P k) :
    P fun a => edgeTest (e a) (k a) := by
  have hu : P fun a => min (e a).1 (e a).2 := by
    simpa only [show ∀ m n : ℕ, m - (m-n) = min m n from fun _ _ => by omega] using
      he.fst.sub (he.fst.sub he.snd)
  have hv : P fun a => max (e a).1 (e a).2 := by
    simpa only [show ∀ m n : ℕ, m + (n-m) = max m n from fun _ _ => by omega] using
      he.fst.add (he.snd.sub he.fst)
  have a := ((P.const 3).mul hu).add hk
  have b := ((P.const 3).mul hv).add hk
  exact a.shift (((b.sub a).sub (.const 1)).bridgeAt)

private theorem P.programAt {n : α → ℕ} {es : α → Model} (hn : P n) (he : P es) :
    P fun a => program (n a) (es a) := by
  unfold program
  refine P.append (P.tab (g := fun _ i => atPos (3 * i) triple) hn ?_)
    (he.flat (g := fun _ e => (List.range 3).flatMap (edgeTest e)) ?_)
  · exact ((P.const 3).mul P.x).shift (.const triple)
  · have h : P (fun p : ℕ × (ℕ × ℕ) × α => edgeTest p.2.1 p.1) :=
      P.edge (e := fun p : ℕ × (ℕ × ℕ) × α => p.2.1) (k := Prod.fst) P.y.fst P.x
    exact P.tab (α := (ℕ × ℕ) × α) (g := fun p i => edgeTest p.1 i) (.const 3) h

private theorem P.width {l : α → Row} (hl : P l) (g : Cell → ℕ) :
    P fun a => Band.width g (l a) :=
  P.sum (hl.map (g := fun _ c => g c) (P.x.cell g))

private theorem P.lower {n : α → ℕ} {q : α → ℕ × Kind} (hn : P n) (hq : P q) :
    P fun a => Band.lower (n a) (q a).1 (q a).2 := by
  have hc := hq.snd.kind Band.first
  have hr := (hn.sub hq.fst).sub (hc.cell Cell.inputs)
  exact (hq.fst.rep .neg).append (hc.singleton.append (hr.rep .neg))

private theorem P.upper {n : α → ℕ} {q : α → ℕ × Kind} (hn : P n) (hq : P q) :
    P fun a => Band.upper (n a) (q a).1 (q a).2 := by
  have hc := hq.snd.kind Band.second
  have hr := (hn.sub hq.fst).sub ((hq.snd.kind Band.first).cell Cell.inputs)
  exact ((hr.rep .neg).append hc.singleton).append (hq.fst.rep .neg)

private theorem P.tail {l : α → List β} (hl : P l) : P fun a => (l a).tail := by
  have eq (xs : List β) : afterFrame (out xs) = out xs.tail := by
    cases xs with
    | nil => rfl
    | cons x xs => exact afterFrame_delimit (out x) (out xs)
  simpa only [P, eq] using hl.raw.after polyAfterFrame

-- The iteration theorem demands the growth condition even off the image of the
-- encoding. In the raw map make an attempted increase a no-op.
private theorem P.iter {f : β → β} (hf : P f) (hs : ∀ b, (out (f b)).length ≤ (out b).length)
    {g : α → β} {n : α → ℕ} (hg : P g) (hn : P n) : P fun a => f^[n a] (g a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  obtain ⟨N, hN, eN⟩ := hn
  let step (s : Word) := if decide ((F s).length ≤ s.length) then F s else s
  have hp : IsPolyTime step := polyIte ((polyPair rawId hF).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyLengthLe) hF rawId
  have hlen (s) : (step s).length ≤ s.length := by
    simp only [step, decide_eq_true_eq]; split <;> omega
  have he (i : ℕ) (b : β) : step^[i] (out b) = out (f^[i] b) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f, ih]
      simp only [step, eF, hs, decide_true, ite_true]
  refine ⟨_, polyCountIterate hp hlen (PolyCount.length hN) hG, fun a => ?_⟩
  simp only [eG, eN, out_nat, List.length_replicate, he]

private def next (n : ℕ) (q : ℕ × Kind) := Band.width Cell.outputs (Band.upper n q.1 q.2)
private def pop (p : Code × ℕ) : Code × ℕ :=
  if p.1.length = 0 then p else (p.1.tail, next p.2 (p.1.getD 0 (0, .copy)))

private theorem pop_poly : P pop := by
  let h : P (fun p : Code × ℕ => p.1) := P.x
  exact h.length.ifEq (.const 0) .id
    (h.tail.pair ((P.y.upper (h.get (.const 0) (0, .copy))).width Cell.outputs))

private theorem pop_small (p : Code × ℕ) : (out (pop p)).length ≤ (out p).length := by
  obtain ⟨_ | ⟨⟨i, k⟩, xs⟩, n⟩ := p
  · exact le_rfl
  change (delimit (out xs) ++ out (next n (i, k))).length ≤
    (delimit (delimit (delimit (out i) ++ out k) ++ out xs) ++ out n).length
  have eq : next n (i, k) = rest n i k + (second k).outputs + i := by
    have ha := (width_idle (rest n i k)).1
    have hb := (width_idle i).1
    simp only [next, Band.upper, Band.width, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at ha hb ⊢
    rw [ha, hb]
  have bound : (second k).outputs ≤ 2 := by cases k <;> decide
  simp only [List.length_append, length_delimit, out_nat, List.length_replicate, eq, rest]
  omega

private theorem run_pop (p : Code) (n : ℕ) : (pop^[p.length] (p, n)).2 = p.foldl next n := by
  induction p generalizing n with
  | nil => rfl
  | cons q p ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.foldl_cons]
    exact ih (next n q)

private theorem P.finalWidth {n : α → ℕ} {p : α → Code} (hn : P n) (hp : P p) :
    P fun a => (p a).foldl next (n a) := by
  simpa only [run_pop] using (pop_poly.iter pop_small (hp.pair hn) hp.length).snd

private def stageAt (n : ℕ) (p : Code) (j : ℕ) :=
  let q := p.getD j (0, .copy)
  let w := (p.take j).foldl next n
  [Band.lower w q.1 q.2, Band.upper w q.1 q.2]

private theorem stages_eq (n : ℕ) (p : Code) :
    stages n p = (List.range p.length).flatMap (stageAt n p) ++
      [List.replicate (p.foldl next n) Cell.stop] := by
  induction p generalizing n with
  | nil => rfl
  | cons q p ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.foldl_cons, stages, ih]
    rfl

private theorem P.boardAt {n : α → ℕ} {p : α → Code} (hn : P n) (hp : P p) :
    P fun a => board (n a) (p a) := by
  have hs : P fun a => (List.range (p a).length).flatMap (stageAt (n a) (p a)) := by
    refine P.tab (g := fun a j => stageAt (n a) (p a) j) hp.length ?_
    have hq := (hp.lift (γ := ℕ)).get P.x (0, .copy)
    have hw := (hn.lift (γ := ℕ)).finalWidth (hp.lift.take P.x)
    exact (hw.lower hq).singleton.append (hw.upper hq).singleton
  simp only [board, stages_eq]
  exact (hn.rep Cell.start).singleton.append
    (hs.append ((hn.finalWidth hp).rep Cell.stop).singleton)

open Diagram

private theorem pos_eq (k : ℕ) (r : Row) (s : Cell → List ℕ) :
    pos s k r = (List.range r.length).flatMap fun i =>
      (s (r.getD i .neg)).map (fun a => k + 24 * i + a) := by
  induction r generalizing k with
  | nil => rfl
  | cons c r ih =>
    rw [pos, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.mul_zero, Nat.add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ, Nat.mul_succ, show ∀ i, k + (24 * i + 24) = k + 24 + 24 * i by
        intro i; omega]

private theorem local_eq (k : ℕ) (r : Row) :
    localAt k r = (List.range r.length).flatMap fun i =>
      (localChords (r.getD i .neg)).map (move (k + 24 * i)) := by
  induction r generalizing k with
  | nil => rfl
  | cons c r ih =>
    rw [localAt, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.mul_zero, Nat.add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ, Nat.mul_succ, show ∀ i, k + (24 * i + 24) = k + 24 + 24 * i by
        intro i; omega]
    rfl

private theorem P.posAt {k : α → ℕ} {r : α → Row} (hk : P k) (hr : P r) (s : Cell → List ℕ) :
    P fun a => pos s (k a) (r a) := by
  simp only [pos_eq]
  refine P.tab (g := fun a i => (s ((r a).getD i .neg)).map (fun j => k a + 24 * i + j))
    hr.length ?_
  have hc := ((hr.lift (γ := ℕ)).get P.x .neg).cell s
  have h := (hk.lift (γ := ℕ)).add ((P.const 24).mul P.x)
  exact hc.map (g := fun p j => k p.2 + 24 * p.1 + j) (h.lift.add P.x)

private theorem P.localAt {k : α → ℕ} {r : α → Row} (hk : P k) (hr : P r) :
    P fun a => Diagram.localAt (k a) (r a) := by
  simp only [local_eq]
  refine P.tab (g := fun a i => (localChords ((r a).getD i .neg)).map (move (k a + 24 * i)))
    hr.length ?_
  have hc := ((hr.lift (γ := ℕ)).get P.x .neg).cell localChords
  have h := (hk.lift (γ := ℕ)).add ((P.const 24).mul P.x)
  exact hc.map (g := fun (p : ℕ × α) (q : ℕ × ℕ) =>
    (k p.2 + 24 * p.1 + q.1, k p.2 + 24 * p.1 + q.2))
    ((h.lift.add P.x.fst).pair (h.lift.add P.x.snd))

private theorem P.guards {u v : α → ℕ} (hu : P u) (hv : P v) :
    P fun a => Diagram.guards (u a) (v a) :=
  (hu.pair hv).singleton.append (((hu.add (.const 1)).pair (hv.add (.const 1))).singleton)

-- The state before a row is the start of its incoming guards, the start of the
-- next guards, and the outgoing ports of its predecessor. No state has to be
-- iterated: the two coordinates are sums over prefixes of the board.
private abbrev State := ℕ × ℕ × List ℕ
private def cost (r : Row) := 4 + 24 * r.length
private def baseAt (k : ℕ) (rs : List Row) := k + (rs.map cost).sum
private def advance (s : State) (r : Row) : State :=
  (s.2.1, s.2.1 + 2 + 24 * r.length + 2, pos right (s.2.1 + 2) r)
private def output (s : State) (r : Row) : Model :=
  let j := s.2.1 + 2 + 24 * r.length
  guards s.1 j ++ s.2.2.reverse.zip (pos left (s.2.1 + 2) r) ++ localAt (s.2.1 + 2) r

private theorem base_succ (s : State) (rs : List Row) :
    (rs.foldl advance s).2.1 = baseAt s.2.1 rs := by
  induction rs generalizing s with
  | nil => simp [baseAt]
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    simp only [baseAt, advance, List.map_cons, List.sum_cons, cost]; omega

private theorem advance_eq (s : State) (rs : List Row) :
    rs.foldl advance s = if rs.length = 0 then s else
      advance (0, baseAt s.2.1 (rs.take (rs.length-1)), []) (rs.getD (rs.length-1) []) := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, Nat.add_sub_cancel, List.take_left,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, ite_eq_right (by omega)]
    simp only [advance, base_succ]
    rfl

private theorem P.baseAt {k : α → ℕ} {rs : α → List Row} (hk : P k) (hr : P rs) :
    P fun a => Emit.baseAt (k a) (rs a) := by
  exact hk.add (hr.map (g := fun _ => cost) ((P.const 4).add ((P.const 24).mul P.x.length))).sum

private theorem P.advance {s : α → State} {r : α → Row} (hs : P s) (hr : P r) :
    P fun a => Emit.advance (s a) (r a) := by
  have hk := hs.snd.fst.add (.const 2)
  have hj := hk.add ((P.const 24).mul hr.length)
  exact hs.snd.fst.pair ((hj.add (.const 2)).pair (hk.posAt hr right))

private theorem P.state {s : α → State} {rs : α → List Row} (hs : P s) (hr : P rs) :
    P fun a => (rs a).foldl Emit.advance (s a) := by
  simp only [advance_eq]
  have hj := hr.length.sub (.const 1)
  have hk := hs.snd.fst.baseAt (hr.take hj)
  exact hr.length.ifEq (.const 0) hs
    (((P.const 0).pair (hk.pair (.const []))).advance (hr.get hj []))

private theorem P.output {s : α → State} {r : α → Row} (hs : P s) (hr : P r) :
    P fun a => Emit.output (s a) (r a) := by
  have hk := hs.snd.fst.add (.const 2)
  have hj := hk.add ((P.const 24).mul hr.length)
  exact ((hs.fst.guards hj).append (hs.snd.snd.rev.zip (hk.posAt hr left))).append (hk.localAt hr)

private theorem strip_eq (s : State) (rs : List Row) :
    strip s.1 s.2.1 s.2.2 rs = ((List.range rs.length).flatMap fun i =>
      output ((rs.take i).foldl advance s) (rs.getD i [])) ++
      guards (rs.foldl advance s).1 (rs.foldl advance s).2.1 := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.append_assoc, List.foldl_cons]
    change output s r ++ strip (advance s r).1 (advance s r).2.1 (advance s r).2.2 rs = _
    rw [ih]
    rfl

private theorem P.strip {s : α → State} {rs : α → List Row} (hs : P s) (hr : P rs) :
    P fun a => Diagram.strip (s a).1 (s a).2.1 (s a).2.2 (rs a) := by
  simp only [strip_eq]
  have ht := hs.state hr
  refine P.append (P.tab (g := fun a i => Emit.output (((rs a).take i).foldl Emit.advance (s a))
    ((rs a).getD i [])) hr.length ?_) (ht.fst.guards ht.snd.fst)
  exact (hs.lift.state (hr.lift.take P.x)).output (hr.lift.get P.x [])

private theorem end_eq (k : ℕ) (rs : List Row) : endPos k rs = baseAt k rs + 2 := by
  induction rs generalizing k with
  | nil => simp [endPos, baseAt]
  | cons r rs ih => rw [endPos, ih]; simp only [baseAt, List.map_cons, List.sum_cons, cost]; omega

private def mismatch (n : ℕ) (rs : List Row) :=
  (((n :: rs.map (Band.width Cell.outputs)).zip (rs.map (Band.width Cell.inputs) ++ [0])).map
    fun p => (p.1-p.2) + (p.2-p.1)).sum

private theorem aligned (n : ℕ) (rs : List Row) : align n rs = true ↔ mismatch n rs = 0 := by
  induction rs generalizing n with
  | nil => simp [align, mismatch]
  | cons r rs ih =>
    rw [align, Bool.and_eq_true, beq_iff_eq, ih]
    change _ ↔ n - width Cell.inputs r + (width Cell.inputs r - n) +
      mismatch (width Cell.outputs r) rs = 0
    omega

private theorem P.drawAt {rs : α → List Row} (hr : P rs) : P fun a => draw (rs a) := by
  have hi := hr.map (g := fun _ => Band.width Cell.inputs) (P.x.width _)
  have ho := hr.map (g := fun _ => Band.width Cell.outputs) (P.x.width _)
  have hz := ((P.const [0]).append ho).zip (hi.append (.const [0]))
  have hm : P fun a => mismatch 0 (rs a) :=
    (hz.map (g := fun _ (p : ℕ × ℕ) => (p.1-p.2) + (p.2-p.1))
      ((P.x.fst.sub P.x.snd).add (P.x.snd.sub P.x.fst))).sum
  simp only [draw, aligned]
  exact hm.ifEq (.const 0) ((P.const ((0, 2, []) : State)).strip hr) (.const conflict)

private theorem P.boundAt {rs : α → List Row} (hr : P rs) :
    P fun a => 10 + endPos 2 (rs a) := by
  simp only [end_eq]
  exact (P.const 10).add (((P.const 2).baseAt hr).add (.const 2))

private theorem P.canonical {l : α → Model} (hl : P l) : Raw fun a => bitEncode (l a) := by
  have h : Raw fun p : ℕ × α => delimit (bitEncode ((l p.2).getD p.1 (0, 0))) := by
    have hp := (hl.lift (γ := ℕ)).get P.x (0, 0)
    exact ((hp.fst.binary.after polyDelimit).append hp.snd.binary).after polyDelimit
  have t := Raw.tab (g := fun a i => delimit (bitEncode ((l a).getD i (0, 0)))) hl.length h
  have eq (xs : Model) : (List.range xs.length).flatMap
      (fun i => delimit (bitEncode (xs.getD i (0, 0)))) = bitEncode xs :=
    (table_get xs (0, 0) (fun p => delimit (bitEncode p))).trans (bitEncode_eq_flatMap xs).symm
  simpa only [eq] using t

-- Reframe every unary field by writing the pair (true, false) for each unit
-- and one false for the delimiter. Each edge contributes exactly two fields.
private structure Source where
  word : Word

private instance packSource : Pack Source := ⟨Source.word⟩

private def fieldStep (_ : Unit) (b : Bool) : Unit × Word :=
  ((), if b then [true, false] else [false])
private def fields (x : Source) := scan fieldStep (fun _ => []) () x.word
private def restFields (x : Source) := afterFrame (fields x)
private def halfStep (q : Bool) (_ : Bool) : Bool × Word := (!q, if q then [false] else [])
private def half (s : Word) := scan halfStep (fun _ => []) false s
private def numEdges (x : Source) := (half (frameMarks (restFields x))).length
private def numVertices (x : Source) := (firstFrame (fields x)).length
private def value (x : Source) (i : ℕ) := (frameAt (encodeNat i) (restFields x)).length
private def edgeList (x : Source) : Model :=
  (List.range (numEdges x)).map fun i => (value x (2 * i), value x (2 * i + 1))

private theorem fields_raw : Raw fields := ⟨_, polyScan fieldStep (fun _ => []) (), fun _ => rfl⟩
private theorem rest_raw : Raw restFields := fields_raw.after polyAfterFrame
private theorem nv_poly : P numVertices := P.count (fields_raw.after polyFirstFrame)
private theorem ne_poly : P numEdges := by
  have h : IsPolyTime frameMarks := polyScan _ _ _
  have h' : IsPolyTime half := polyScan _ _ _
  exact P.count ((rest_raw.after h).after h')

private theorem at_poly {i : ℕ × Source → ℕ} (hi : P i) :
    P fun a => value a.2 (i a) := by
  have h : Raw fun a : ℕ × Source => restFields a.2 := rest_raw.comp P.y
  obtain ⟨F, hF, eF⟩ := h
  obtain ⟨I, hI, eI⟩ := hi.binary
  exact P.count (g := fun a => frameAt (encodeNat (i a)) (restFields a.2))
    ⟨_, polyFrameAt hI hF, fun a => by simp only [eI, eF]⟩

private theorem es_poly : P edgeList := by
  have hi : P fun a : ℕ × Source => 2 * a.1 := (P.const 2).mul P.x
  exact ne_poly.range.map (g := fun x i => (value x (2 * i), value x (2 * i + 1)))
    ((at_poly hi).pair (at_poly (hi.add (.const 1))))

private def endpointsOf (es : Model) := es.flatMap fun e => [e.1, e.2]

private theorem split_fields (n : ℕ) (es : Model) :
    fields ⟨encodeE n es⟩ = delimit (out n) ++ out (endpointsOf es) := by
  let f := scan fieldStep (fun _ => []) ()
  have step (m : ℕ) (s : Word) : f (List.replicate m true ++ false :: s) =
      delimit (List.replicate m false) ++ f s := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [f, List.replicate_succ, scan, fieldStep, delimit] using ih
  let bytes (l : Model) := l.flatMap fun e => List.replicate e.1 true ++
    false :: (List.replicate e.2 true ++ [false])
  change f (List.replicate n true ++ false :: bytes es) = _
  rw [step]
  apply congrArg (delimit (out n) ++ ·)
  induction es with
  | nil => rfl
  | cons p es ih =>
    have eq : bytes (p :: es) = List.replicate p.1 true ++ false ::
        (List.replicate p.2 true ++ false :: bytes es) := by simp [bytes]
    rw [eq, step, step, ih]
    rfl

private theorem values (n : ℕ) (es : Model) (i : ℕ) :
    value ⟨encodeE n es⟩ i = (endpointsOf es).getD i 0 := by
  have eq : undelimitBlocks (out (endpointsOf es)) = some ((endpointsOf es).map out) :=
    undelimitBlocks_flatten_delimit _
  simp only [value, restFields, split_fields, afterFrame_delimit, frameAt, eq, decode_encodeNat,
    List.getD, List.getElem?_map]
  cases (endpointsOf es)[i]? <;> simp [out_nat]

private theorem decoded (n : ℕ) (es : Model) :
    numVertices ⟨encodeE n es⟩ = n ∧ edgeList ⟨encodeE n es⟩ = es := by
  have hh (l : Model) : (half (List.replicate (endpointsOf l).length true)).length = l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      change (false :: half (List.replicate (endpointsOf l).length true)).length = l.length + 1
      rw [List.length_cons, ih]
  have he (l : Model) (i : ℕ) : ((endpointsOf l).getD (2 * i) 0,
      (endpointsOf l).getD (2 * i + 1) 0) = l.getD i (0, 0) := by
    induction l generalizing i with
    | nil => simp [endpointsOf]
    | cons e l ih =>
      cases i with
      | zero => rfl
      | succ i => rw [Nat.mul_succ]; exact ih i
  have h : numEdges ⟨encodeE n es⟩ = es.length := by
    rw [numEdges, restFields, split_fields, afterFrame_delimit]
    change (half (frameMarks (((endpointsOf es).map out).map delimit).flatten)).length = _
    rw [frameMarks_frames, List.length_map, hh]
  refine ⟨by rw [numVertices, split_fields, firstFrame_delimit, out_nat, List.length_replicate], ?_⟩
  simp only [edgeList, h, values, he]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi']

private def data (x : Source) := grid (numVertices x) (edgeList x)
private theorem data_poly : P data := by
  exact ((P.const 3).mul nv_poly).boardAt (nv_poly.programAt es_poly)

end Emit

open Emit

private theorem emit_grid :
    ∃ (G : Word → Model) (M : Word → ℕ), (IsPolyTime fun s => bitEncode (G s)) ∧
      PolyCount M ∧ ∀ n es,
        G (encodeE n es) = Diagram.draw (grid n es) ∧
        M (encodeE n es) = 10 + Diagram.endPos 2 (grid n es) := by
  obtain ⟨F, hF, eF⟩ := data_poly.drawAt.canonical
  obtain ⟨B, hB, eB⟩ := data_poly.boundAt
  refine ⟨fun x => Diagram.draw (data ⟨x⟩), fun x => 10 + Diagram.endPos 2 (data ⟨x⟩),
    ?_, ?_, fun n es => ?_⟩
  · convert hF using 2 with s
    exact (eF ⟨s⟩).symm
  · unfold PolyCount
    convert hB using 2 with s
    exact (eB ⟨s⟩).symm
  · simp only [data, (decoded n es).1, (decoded n es).2, and_self]

-- On the unary graph encodings emitted by `reduceCol`, the transducer always emits a
-- well-formed model. The unary bound includes all endpoints, not only the chord count.
private theorem graph_spec :
    ∃ (G : Word → Model) (M : Word → ℕ), (IsPolyTime fun s => bitEncode (G s)) ∧
      PolyCount M ∧ ∀ n es, (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        WellFormed (G (encodeE n es)) ∧
        (∀ c ∈ G (encodeE n es), c.2 < M (encodeE n es)) ∧
        ((circleGraph (G (encodeE n es))).Colorable 4 ↔ (edgeGraph n es).Colorable 3) := by
  obtain ⟨G, M, hg, hm, h⟩ := emit_grid
  refine ⟨G, M, hg, hm, fun n es he => ?_⟩
  rw [(h n es).1, (h n es).2]
  obtain ⟨hw, hb⟩ := Diagram.draw_wf (grid n es)
  exact ⟨hw, hb, (Diagram.draw_iff _).trans
    ((Band.board_iff _ _).trans (Circuit.program_iff he))⟩

private theorem core_spec (K : ℕ) :
    ∃ (core : Word → Model) (bound : Word → ℕ),
      (∀ x, WellFormed (core x)) ∧ (∀ x, ∀ c ∈ core x, c.2 < bound x) ∧
      (∀ x, (circleGraph (core x)).Colorable 4 ↔ Cslib.CookLevin.satDec x = true) ∧
      IsPolyTime fun x => bitEncode (Pad.pad K (bound x) (core x)) := by
  obtain ⟨G, M, hg, hm, hs⟩ := graph_spec
  have h (x : Word) : WellFormed (G (reduceCol x)) ∧
      (∀ c ∈ G (reduceCol x), c.2 < M (reduceCol x)) ∧
      ((circleGraph (G (reduceCol x))).Colorable 4 ↔ Cslib.CookLevin.satDec x = true) := by
    obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
    rw [satDec_eq_col3Dec_reduceCol, he, col3Dec_encodeE_eq_true,
      and_iff_right (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from
        fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)]
    exact hs n es hb
  exact ⟨G ∘ reduceCol, M ∘ reduceCol, fun x => (h x).1, fun x => (h x).2.1,
    fun x => (h x).2.2, isPolyTime_reduceCol.comp (Pad.emit K hm hg)⟩

/-- **SAT reduces to GRAPH K-COLORABILITY of circle graphs for every fixed `K ≥ 4`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Unger (1988). -/
public theorem satDec_polyManyOneRed_circleGraphFixedKColoring (K : ℕ) (hK : 4 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (circleGraphFixedKColoringDec K) := by
  obtain ⟨core, bound, hw, hb, hiff, hp⟩ := core_spec K
  refine ⟨_, hp, fun x => ?_⟩
  obtain ⟨hwf, hcol⟩ := pad_spec K (bound x) hK (core x) (hw x) (hb x)
  simp only [circleGraphFixedKColoringDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  have e : (WellFormed (Pad.pad K (bound x) (core x)) ∧
      CircleGraphFixedKColoringFeasible K (Pad.pad K (bound x) (core x))) ↔
      Cslib.CookLevin.satDec x = true := by
    rw [CircleGraphFixedKColoringFeasible, hcol, hiff x]
    exact ⟨fun h => h.2, fun h => ⟨hwf, h⟩⟩
  classical
  cases hs : Cslib.CookLevin.satDec x
  · symm
    rw [decide_eq_false_iff_not]
    exact fun h => absurd (e.mp h) (by simp [hs])
  · symm
    rw [decide_eq_true_iff]
    exact e.mpr hs

end MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring
