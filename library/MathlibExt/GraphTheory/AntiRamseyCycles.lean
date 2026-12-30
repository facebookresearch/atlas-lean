/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Anti-Ramsey numbers of cycles (Erdős Problem 1105)

Erdős Problem 1105 (Erdős, Simonovits and Sós): is `AR(n, C_k) = ((k - 2) / 2 + 1 / (k - 1)) n +
O(1)`? And for paths, if `n ≥ k ≥ 5`, is `AR(n, P_k)` equal to `max((k-2 choose 2) + 1, (ℓ-1 choose
2) + (ℓ - 1)(n - ℓ + 1) + ε)`, `ℓ = ⌊(k - 1) / 2⌋`, `ε = 1` for odd `k` and `2` otherwise?
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathlibExt.GraphTheory.AntiRamseyCyclesErdosProblem1105Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1105, https://www.erdosproblems.com/1105 (status
PROVED). UnsolvedMath record UM-00002492 (`EP-1105`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`AR(n, C_k)` is `MathlibExt`'s `SimpleGraph.antiRamseyNum (cycleGraph k) n`: the largest `m` such
that some labeling of the edges of `K_n` onto `Fin m` has no rainbow copy of `C_k` (Mathlib's
`SimpleGraph.cycleGraph k`). Only the cycle question is formalized: the path
formula for all `n ≥ k ≥ 5` rests on Yuan's preprint (arXiv:2102.00807), and the published result of
Simonovits and Sós covers only `n ≥ c k²`.
-/

/-- Erdős Problem 1105, first question (Erdős, Simonovits and Sós): for each fixed `k ≥ 3`,
`AR(n, C_k) = ((k - 2) / 2 + 1 / (k - 1)) n + O(1)`. -/
@[expose] public def antiRamseyCycleLinear : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ n : ℕ,
    |(SimpleGraph.antiRamseyNum (SimpleGraph.cycleGraph k) n : ℝ) -
      (((k : ℝ) - 2) / 2 + 1 / ((k : ℝ) - 1)) * n| ≤ C

/-! ### Star colours and paths of star-coloured edges -/

section

variable {V K : Type*}

/-- Every edge of colour `κ` contains `x`. -/
private def Centred (φ : V → V → K) (x : V) (κ : K) : Prop :=
  ∀ a b, a ≠ b → φ a b = κ → a = x ∨ b = x

/-- The colour of `uv` is centred at `u` or at `v`. -/
private def StarEdge (φ : V → V → K) (u v : V) : Prop := Centred φ u (φ u v) ∨ Centred φ v (φ u v)

/-- `w 0, …, w L` is a path of star-coloured edges, consecutive ones of different colours. -/
private structure StarPath (φ : V → V → K) (w : ℕ → V) (L : ℕ) : Prop where
  inj : ∀ i ≤ L, ∀ j ≤ L, w i = w j → i = j
  star : ∀ i < L, StarEdge φ (w i) (w (i + 1))
  loc : ∀ i, i + 1 < L → φ (w i) (w (i + 1)) ≠ φ (w (i + 1)) (w (i + 2))

/-- No rainbow cycle on `k` vertices. -/
private def NoRainbow (φ : V → V → K) (k : ℕ) : Prop :=
  ∀ w : ℕ → V, (∀ i < k, ∀ j < k, w i = w j → i = j) →
    ∃ i j, i < j ∧ j < k ∧ φ (w i) (w ((i + 1) % k)) = φ (w j) (w ((j + 1) % k))

variable {φ : V → V → K} {w x : ℕ → V} {L p q k : ℕ}

private theorem Centred.elim {c u v : V} {κ : K} (h : Centred φ c κ) (hφ : φ u v = κ) (huv : u ≠ v)
    (hu : u ≠ c) (hv : v ≠ c) : False := by
  rcases h u v huv hφ with h | h <;> contradiction

private theorem StarEdge.symm (hs : ∀ a b, φ a b = φ b a) {u v : V} (h : StarEdge φ u v) :
    StarEdge φ v u := by
  unfold StarEdge at *; rw [hs v u]; exact h.symm

private theorem StarPath.ne (h : StarPath φ w L) {i j : ℕ} (hi : i ≤ L := by omega)
    (hj : j ≤ L := by omega) (hij : i ≠ j := by omega) : w i ≠ w j :=
  fun e => hij (h.inj i hi j hj e)

/-- Two edges of a star path never have the same colour: a common centre would be a common vertex.
-/
private theorem StarPath.edge_injective (h : StarPath φ w L) {i j : ℕ} (hij : i < j) (hj : j < L) :
    φ (w i) (w (i + 1)) ≠ φ (w j) (w (j + 1)) := by
  intro e
  rcases Nat.lt_or_ge (i + 1) j with h1 | h1
  · rcases h.star i (by omega) with hc | hc
    · exact hc.elim e.symm h.ne h.ne h.ne
    · exact hc.elim e.symm h.ne h.ne h.ne
  · obtain rfl : j = i + 1 := by omega
    exact h.loc i hj e

/-- Consecutive vertices of a star path, in either order, form a star edge. -/
private theorem StarPath.edge (hs : ∀ a b, φ a b = φ b a) (h : StarPath φ w L) {a b : ℕ}
    (hab : a + 1 = b ∨ b + 1 = a := by omega) (ha : a ≤ L := by omega) (hb : b ≤ L := by omega) :
    StarEdge φ (w a) (w b) := by
  rcases hab with rfl | rfl
  · exact h.star a (by omega)
  · exact (h.star b (by omega)).symm hs

/-- Distinct edges of a star path, each read in either direction, have different colours. -/
private theorem StarPath.edge_ne (hs : ∀ a b, φ a b = φ b a) (h : StarPath φ w L) {a b c d : ℕ}
    (hab : a + 1 = b ∨ b + 1 = a := by omega) (hcd : c + 1 = d ∨ d + 1 = c := by omega)
    (ha : a ≤ L := by omega) (hb : b ≤ L := by omega) (hc : c ≤ L := by omega)
    (hd : d ≤ L := by omega) (hne : a + b ≠ c + d := by omega) : φ (w a) (w b) ≠ φ (w c) (w d) := by
  have key : ∀ {a c : ℕ}, a + 1 ≤ L → c + 1 ≤ L → a ≠ c →
      φ (w a) (w (a + 1)) ≠ φ (w c) (w (c + 1)) := by
    intro a c ha hc hac
    rcases Nat.lt_or_gt_of_ne hac with h1 | h1
    · exact h.edge_injective h1 (by omega)
    · exact (h.edge_injective h1 (by omega)).symm
  rcases hab with rfl | rfl <;> rcases hcd with rfl | rfl
  · exact key hb hd (by omega)
  · rw [hs (w (d + 1))]; exact key hb hc (by omega)
  · rw [hs (w (b + 1))]; exact key ha hd (by omega)
  · rw [hs (w (b + 1)), hs (w (d + 1))]; exact key ha hc (by omega)

/-- A star path read backwards. -/
private theorem StarPath.rev (hs : ∀ a b, φ a b = φ b a) (h : StarPath φ w L) :
    StarPath φ (fun i => w (L - i)) L where
  inj i hi j hj e := by have := h.inj _ (by omega) _ (by omega) e; omega
  star i hi := h.edge hs
  loc i hi := h.edge_ne hs

/-- An initial stretch of a star path. -/
private theorem StarPath.mono (h : StarPath φ w L) {M : ℕ} (hM : M ≤ L) : StarPath φ w M where
  inj i hi j hj e := h.inj i (by omega) j (by omega) e
  star i hi := h.star i (by omega)
  loc i hi := h.loc i (by omega)

/-- If no cycle on `q + 2` vertices is rainbow, the pair of ends of a star path with `q + 1` edges
has the colour of the first edge, centred at the first vertex, or the colour of the last edge,
centred at the last vertex. -/
private theorem close_path (hs : ∀ a b, φ a b = φ b a) (hN : NoRainbow φ (q + 2))
    (h : StarPath φ w (q + 1)) :
    (φ (w 0) (w (q + 1)) = φ (w 0) (w 1) ∧ Centred φ (w 0) (φ (w 0) (w 1))) ∨
    (φ (w 0) (w (q + 1)) = φ (w q) (w (q + 1)) ∧ Centred φ (w (q + 1)) (φ (w q) (w (q + 1)))) := by
  obtain ⟨i, j, hij, hj, e⟩ := hN w fun i hi j hj => h.inj i (by omega) j (by omega)
  rw [Nat.mod_eq_of_lt (show i + 1 < q + 2 by omega)] at e
  rcases Nat.lt_or_ge j (q + 1) with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega)] at e
    exact absurd e (h.edge_injective hij h1)
  · obtain rfl : j = q + 1 := by omega
    rw [Nat.mod_self, hs (w (q + 1))] at e
    have hne := h.ne (i := 0) (j := q + 1) (by omega) (by omega) (by omega)
    rcases h.star i (by omega) with hc | hc
    · rcases hc _ _ hne e.symm with h2 | h2
      · obtain rfl : i = 0 := (h.inj _ (by omega) _ (by omega) h2).symm
        exact Or.inl ⟨e.symm, hc⟩
      · exact absurd (h.inj _ (by omega) _ (by omega) h2) (by omega)
    · rcases hc _ _ hne e.symm with h2 | h2
      · exact absurd (h.inj _ (by omega) _ (by omega) h2) (by omega)
      · obtain rfl : i = q := by have := h.inj _ (by omega) _ (by omega) h2; omega
        exact Or.inr ⟨e.symm, hc⟩

/-- `close_path` for star paths whose number of edges is `1` modulo `q`: a chord over `q + 1` edges
shortens such a path by `q` edges. -/
private theorem close_path_mod (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2))
    (t : ℕ) :
    ∀ w : ℕ → V, ∀ L, L = q * (t + 1) + 1 → StarPath φ w L →
    (φ (w 0) (w L) = φ (w 0) (w 1) ∧ Centred φ (w 0) (φ (w 0) (w 1))) ∨
    (φ (w 0) (w L) = φ (w (L - 1)) (w L) ∧ Centred φ (w L) (φ (w (L - 1)) (w L))) := by
  induction t with
  | zero =>
    rintro w L rfl h
    simpa using close_path hs hN (by simpa using h)
  | succ t ih =>
    rintro w L hL h
    have hL' : L = q * (t + 1) + 1 + q := by rw [hL]; ring
    have hbig : q ≤ q * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hA := close_path hs hN (h.mono (M := q + 1) (by omega))
    let w' : ℕ → V := fun i => w (if i = 0 then 0 else i + q)
    have h' : StarPath φ w' (L - q) := by
      constructor
      · intro i hi j hj e
        have := h.inj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) e
        split_ifs at this <;> omega
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · simp only [w', ite_true, zero_add, one_ne_zero, ite_false]
          rw [show 1 + q = q + 1 by omega]
          rcases hA with ⟨e, hc⟩ | ⟨e, hc⟩
          · left; rw [e]; exact hc
          · right; rw [e]; exact hc
        · simp only [w', ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i + 1 ≠ 0 by omega)]
          exact h.edge hs
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · simp only [w', ite_true, zero_add, one_ne_zero, ite_false, OfNat.ofNat_ne_zero]
          rw [show 1 + q = q + 1 by omega]
          rcases hA with ⟨e, hc⟩ | ⟨e, hc⟩ <;> rw [e]
          · exact h.edge_ne hs
          · exact h.edge_ne hs
        · simp only [w', ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i + 1 ≠ 0 by omega),
            ite_eq_right (show i + 2 ≠ 0 by omega)]
          exact h.edge_ne hs
    have := ih w' (L - q) (by omega) h'
    simp only [w', ite_true, one_ne_zero, ite_false, ite_eq_right (show L - q ≠ 0 by omega),
      ite_eq_right (show L - q - 1 ≠ 0 by omega), show L - q + q = L by omega,
      show L - q - 1 + q = L - 1 by omega, show 1 + q = q + 1 by omega] at this
    rcases this with ⟨e, hc⟩ | h2
    · left
      rcases hA with ⟨e', hc'⟩ | ⟨e', hc'⟩
      · exact ⟨e.trans e', hc'⟩
      · exfalso
        rw [e'] at hc
        exact hc.elim rfl h.ne h.ne h.ne
    · exact Or.inr h2

/-- A star path `w 0, …, w L` closed up by a star edge of a new colour. -/
private structure StarCycle (φ : V → V → K) (w : ℕ → V) (L : ℕ) : Prop where
  pth : StarPath φ w L
  two : 2 ≤ L
  st : StarEdge φ (w 0) (w L)
  ne0 : φ (w 0) (w L) ≠ φ (w 0) (w 1)
  neL : φ (w 0) (w L) ≠ φ (w (L - 1)) (w L)

/-- The number of vertices of a star cycle, if at least `q + 2`, is not `2` modulo `q`. -/
private theorem StarCycle.mod (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2))
    (h : StarCycle φ w L) (hL : q + 1 ≤ L) : ¬ L ≡ 1 [MOD q] := by
  intro hm
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hm.symm
  obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · simp at hc; omega
    · omega⟩
  rcases close_path_mod hs hq hN t w L (by omega) h.pth with ⟨e, -⟩ | ⟨e, -⟩
  · exact h.ne0 e
  · exact h.neL e

end

/-! ### Long cycles of star-coloured edges: where the colours are centred -/

section

variable {V K : Type*} {φ : V → V → K} {q m : ℕ}

/-- A cyclic sequence of `m` distinct vertices whose edges are star-coloured, consecutive ones of
different colours. -/
private structure CyclicPath (φ : V → V → K) (y : ℤ → V) (m : ℕ) : Prop where
  inj : ∀ i j, y i = y j → (m : ℤ) ∣ i - j
  per : ∀ i, y (i + m) = y i
  star : ∀ i, StarEdge φ (y i) (y (i + 1))
  loc : ∀ i, φ (y i) (y (i + 1)) ≠ φ (y (i + 1)) (y (i + 2))

/-- The colour of `y i, y (i + 1)` is centred at `y i`. -/
private def FstCentred (φ : V → V → K) (y : ℤ → V) (i : ℤ) : Prop :=
  Centred φ (y i) (φ (y i) (y (i + 1)))

/-- The colour of `y i, y (i + 1)` is centred at `y (i + 1)`. -/
private def SndCentred (φ : V → V → K) (y : ℤ → V) (i : ℤ) : Prop :=
  Centred φ (y (i + 1)) (φ (y i) (y (i + 1)))

variable {y : ℤ → V}

private theorem CyclicPath.ne (h : CyclicPath φ y m) {i j : ℤ} (h0 : i ≠ j := by omega)
    (h1 : i - j < m := by omega) (h2 : j - i < m := by omega) : y i ≠ y j := by
  intro e
  obtain ⟨c, hc⟩ := h.inj i j e
  rcases lt_trichotomy c 0 with h3 | rfl | h3
  · nlinarith
  · simp at hc; omega
  · nlinarith

private theorem CyclicPath.edge (hs : ∀ a b, φ a b = φ b a) (h : CyclicPath φ y m) {a b : ℤ}
    (hab : a + 1 = b ∨ b + 1 = a := by omega) : StarEdge φ (y a) (y b) := by
  rcases hab with rfl | rfl
  · exact h.star a
  · exact (h.star b).symm hs

private theorem CyclicPath.edge_ne (hs : ∀ a b, φ a b = φ b a) (h : CyclicPath φ y m) {a b c : ℤ}
    (hab : (a + 1 = b ∧ b + 1 = c) ∨ (c + 1 = b ∧ b + 1 = a) := by omega) :
    φ (y a) (y b) ≠ φ (y b) (y c) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := h.loc a; rwa [show a + 2 = a + 1 + 1 by ring] at this
  · have := (h.loc c).symm
    rw [show c + 2 = c + 1 + 1 by ring] at this
    rwa [hs (y (c + 1 + 1)), hs (y (c + 1)) (y c)]

/-- The cyclic sequence read backwards. -/
private theorem CyclicPath.mirror (hs : ∀ a b, φ a b = φ b a) (h : CyclicPath φ y m) :
    CyclicPath φ (fun i => y (-i)) m where
  inj i j e := by have := h.inj _ _ e; rw [show i - j = -(-i - -j) by ring]; exact (dvd_neg).2 this
  per i := by
    have := h.per (-(i + m)); rw [show -(i + (m : ℤ)) + m = -i by ring] at this; exact this.symm
  star i := h.edge hs
  loc i := h.edge_ne hs

/-- The cyclic sequence with shifted indices. -/
private theorem CyclicPath.shift (h : CyclicPath φ y m) (j : ℤ) :
    CyclicPath φ (fun i => y (i + j)) m where
  inj i i' e := by have := h.inj _ _ e; rwa [show i + j - (i' + j) = i - i' by ring] at this
  per i := by have := h.per (i + j); rw [← this]; congr 1; ring
  star i := by have := h.star (i + j); rwa [show i + j + 1 = i + 1 + j by ring] at this
  loc i := by
    have := h.loc (i + j)
    rwa [show i + j + 1 = i + 1 + j by ring, show i + j + 2 = i + 2 + j by ring] at this

/-- A stretch of a cyclic sequence is a star path. -/
private theorem CyclicPath.sub (h : CyclicPath φ y m) (a : ℤ) {L : ℕ} (hL : L + 1 ≤ m) :
    StarPath φ (fun t => y (a + t)) L where
  inj i hi j hj e := by
    by_contra hne
    exact h.ne (i := a + i) (j := a + j) (by omega) (by omega) (by omega) e
  star i hi := by have := h.star (a + i); push_cast; rwa [← add_assoc]
  loc i hi := by
    have := h.loc (a + i); push_cast
    rwa [← add_assoc, ← add_assoc]

private theorem CyclicPath.add_mul_m (h : CyclicPath φ y m) (i n : ℤ) : y (i + n * m) = y i := by
  induction n using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih => rw [show i + (n + 1 : ℤ) * m = (i + n * m) + m by ring, h.per, ih]
  | pred n ih =>
    have := h.per (i + (-(n : ℤ) - 1) * m)
    rw [← this, ← ih i]; congr 1; ring

private theorem CyclicPath.fst_add_mul_m (h : CyclicPath φ y m) (i n : ℤ) :
    FstCentred φ y (i + n * m) ↔ FstCentred φ y i := by
  unfold FstCentred
  rw [show i + n * m + 1 = (i + 1) + n * m by ring, h.add_mul_m, h.add_mul_m]

private theorem fstCentred_mirror (hs : ∀ a b, φ a b = φ b a) (i : ℤ) :
    FstCentred φ (fun i => y (-i)) i ↔ SndCentred φ y (-i - 1) := by
  unfold FstCentred SndCentred
  beta_reduce
  rw [show -i - 1 + 1 = -i by ring, show -(i + 1) = -i - 1 by ring, hs]

private theorem sndCentred_mirror (hs : ∀ a b, φ a b = φ b a) (i : ℤ) :
    SndCentred φ (fun i => y (-i)) i ↔ FstCentred φ y (-i - 1) := by
  unfold FstCentred SndCentred
  beta_reduce
  rw [show -i - 1 + 1 = -i by ring, show -(i + 1) = -i - 1 by ring, hs]

section
variable (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2)) (h : CyclicPath φ y m)
  (hm : q + 3 ≤ m)
include hs hq hN h hm

omit hq in
/-- A chord over `q + 1` edges has the colour of the first or of the last of them. -/
private theorem CyclicPath.chord (i : ℤ) :
    (φ (y i) (y (i + q + 1)) = φ (y i) (y (i + 1)) ∧ FstCentred φ y i) ∨
    (φ (y i) (y (i + q + 1)) = φ (y (i + q)) (y (i + q + 1)) ∧ SndCentred φ y (i + q)) := by
  have := close_path hs hN (h.sub i (L := q + 1) (by omega))
  simpa [FstCentred, SndCentred, ← add_assoc] using this

/-- If edge `i` is centred at its first vertex, then so is edge `i - q`, and the chord over the
edges `i - q, …, i` has the colour of the latter. -/
private theorem CyclicPath.fst_sub {i : ℤ} (hi : FstCentred φ y i) :
    φ (y (i - q)) (y (i + 1)) = φ (y (i - q)) (y (i - q + 1)) ∧ FstCentred φ y (i - q) := by
  have := h.chord hs hN hm (i - q)
  rw [show i - q + q + 1 = i + 1 by ring, show i - q + q = i by ring] at this
  rcases this with h1 | ⟨h1, -⟩
  · exact h1
  · exact (hi.elim h1 h.ne h.ne h.ne).elim

private theorem CyclicPath.fst_sub_mul {i : ℤ} (hi : FstCentred φ y i) (n : ℕ) :
    FstCentred φ y (i - n * q) := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    have := (h.fst_sub hs hq hN hm ih).2
    rwa [show i - n * q - q = i - (n + 1 : ℕ) * q by push_cast; ring] at this

/-- The end at which an edge is centred depends only on the index modulo `q`. -/
private theorem CyclicPath.fst_add_q (i : ℤ) : FstCentred φ y (i + q) ↔ FstCentred φ y i := by
  constructor
  · intro hi
    have := (h.fst_sub hs hq hN hm hi).2
    rwa [add_sub_cancel_right] at this
  · intro hi
    have := h.fst_sub_mul hs hq hN hm hi (m - 1)
    rw [← h.fst_add_mul_m _ (q : ℤ)] at this
    rwa [show i - ((m - 1 : ℕ) : ℤ) * q + q * m = i + q by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at this

private theorem CyclicPath.fst_chord {i : ℤ} (hi : FstCentred φ y i) :
    φ (y i) (y (i + q + 1)) = φ (y i) (y (i + 1)) := by
  have := (h.fst_sub hs hq hN hm ((h.fst_add_q hs hq hN hm i).2 hi)).1
  rwa [add_sub_cancel_right] at this

/-- The colour of an edge of a long star cycle is centred at exactly one of its ends. -/
private theorem CyclicPath.snd_iff (i : ℤ) : SndCentred φ y i ↔ ¬ FstCentred φ y i := by
  constructor
  · intro hL hR
    exact hL.elim (h.fst_chord hs hq hN hm hR) h.ne h.ne h.ne
  · intro hR
    exact (h.star i).resolve_left hR

private theorem CyclicPath.fst_add_mul_q (i n : ℤ) :
    FstCentred φ y (i + n * q) ↔ FstCentred φ y i := by
  induction n using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [show i + (n + 1 : ℤ) * q = (i + n * q) + q by ring, h.fst_add_q hs hq hN hm, ih]
  | pred n ih =>
    rw [← ih i, ← h.fst_add_q hs hq hN hm (i + (-(n : ℤ) - 1) * q)]
    rw [show i + (-(n : ℤ) - 1) * q + q = i + -(n : ℤ) * q by ring]

/-- The window `y (j - s), …, y j, y (j + q + 1), …, y (j + s + 1)`. -/
private theorem CyclicPath.window {j : ℤ} (hj : FstCentred φ y j) {s : ℕ} (h1 : 1 ≤ s)
    (h2 : s + 1 ≤ q) (h3 : s + q + 2 ≤ m) :
    FstCentred φ y (j - s) ∨ FstCentred φ y (j + s + 1) := by
  have hc := h.fst_chord hs hq hN hm hj
  have hP : StarPath φ (fun t : ℕ => y (if t ≤ s then j - s + t else j + q + s + 2 - t))
    (q + 1) := by
    constructor
    · intro a ha b hb e
      by_contra hne
      refine h.ne ?_ ?_ ?_ e <;> split_ifs <;> omega
    · intro a ha
      rcases lt_trichotomy a s with h4 | rfl | h4
      · rw [ite_eq_left h4.le, ite_eq_left (by omega)]; exact h.edge hs
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
        rw [show j - a + a = j by ring, show j + q + a + 2 - ((a + 1 : ℕ) : ℤ) = j + q + 1 by
          push_cast; ring]
        left; rw [hc]; exact hj
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.edge hs
    · intro a ha
      rcases lt_trichotomy (a + 1) s with h4 | h4 | h4
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        exact h.edge_ne hs
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        rw [show j - s + ((a + 1 : ℕ) : ℤ) = j by omega,
          show j + q + s + 2 - ((a + 2 : ℕ) : ℤ) = j + q + 1 by omega, hc]
        exact h.edge_ne hs
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h4) with h5 | h5
        · subst h5
          rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [show j - s + (s : ℤ) = j by ring,
            show j + q + s + 2 - ((s + 1 : ℕ) : ℤ) = j + q + 1 by push_cast; ring, hc]
          intro e
          exact hj.elim e.symm h.ne h.ne h.ne
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact h.edge_ne hs
  have := close_path hs hN hP
  rw [ite_eq_left (Nat.zero_le _), ite_eq_left h1, ite_eq_right (show ¬ q + 1 ≤ s by omega),
    ite_eq_right (show ¬ q ≤ s by omega)] at this
  rcases this with ⟨-, h4⟩ | ⟨-, h4⟩
  · left; unfold FstCentred; convert h4 using 3 <;> simp
  · right; unfold FstCentred
    rw [hs]; convert h4 using 3 <;> push_cast <;> ring_nf

/-- If edge `j` is centred at its first vertex and edge `u` is not, then edge `2 * j + 1 - u` is. -/
private theorem CyclicPath.fst_reflect {j u : ℤ} (hj : FstCentred φ y j) (hu : ¬ FstCentred φ y u) :
    FstCentred φ y (2 * j + 1 - u) := by
  -- a common period of the types
  obtain ⟨p, hp0, hpq, hpm, hper⟩ : ∃ p : ℕ, 0 < p ∧ p ≤ q ∧ (p + q = m ∨ p + q + 1 ≤ m) ∧
      ((p + q = m) ∨ p = q) ∧ ∀ i n : ℤ, FstCentred φ y (i + n * p) ↔ FstCentred φ y i := by
    rcases Nat.lt_or_ge q (m - q) with h1 | h1
    · exact ⟨q, by omega, le_rfl, by omega, by omega, h.fst_add_mul_q hs hq hN hm⟩
    · refine ⟨m - q, by omega, by omega, by omega, by omega, fun i n => ?_⟩
      rw [← h.fst_add_mul_q hs hq hN hm _ n, ← h.fst_add_mul_m i n]
      rw [Nat.cast_sub (by omega)]; ring_nf
  obtain ⟨hper0, hper⟩ := hper
  set s := (j - u) % (p : ℤ) with hs'
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < p := Int.emod_lt_of_pos _ (by omega)
  have hdiv : j - u = s + p * ((j - u) / p) := (Int.emod_add_mul_ediv _ _).symm
  set c := (j - u) / (p : ℤ)
  have e1 : FstCentred φ y u ↔ FstCentred φ y (j - s) := by
    rw [← hper (j - s) (-c)]; rw [show j - s + -c * p = u by linarith]
  have e2 : FstCentred φ y (2 * j + 1 - u) ↔ FstCentred φ y (j + s + 1) := by
    rw [← hper (j + s + 1) c]; rw [show j + s + 1 + c * p = 2 * j + 1 - u by linarith]
  rw [e2]; rw [e1] at hu
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, sub_zero] at hu; exact absurd hj hu
  · by_cases h5 : s + q + 2 ≤ m
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hs0
      rw [hn] at hu h0 hs1 h5 ⊢
      exact (h.window hs hq hN hm hj (s := n) (by omega) (by omega) (by omega)).resolve_left hu
    · have h6 : p + q = m ∧ s + 1 = p := by omega
      rw [add_assoc, h6.2]
      have := hper j 1; rw [one_mul] at this
      exact this.2 hj

/-- If edge `j` is not centred at its first vertex and edge `u` is, then edge `2 * j - 1 - u` is
not. -/
private theorem CyclicPath.snd_reflect {j u : ℤ} (hj : ¬ FstCentred φ y j) (hu : FstCentred φ y u) :
    ¬ FstCentred φ y (2 * j - 1 - u) := by
  have h' := h.mirror hs
  have hj' : FstCentred φ (fun i => y (-i)) (-j - 1) := by
    rw [fstCentred_mirror hs, h.snd_iff hs hq hN hm]; convert hj using 2; ring
  have hu' : ¬ FstCentred φ (fun i => y (-i)) (-u - 1) := by
    rw [fstCentred_mirror hs, h.snd_iff hs hq hN hm]; rw [not_not]; convert hu using 1; ring
  have := h'.fst_reflect hs hq hN hm hj' hu'
  rw [fstCentred_mirror hs, h.snd_iff hs hq hN hm] at this
  convert this using 2; ring

/-- If the colours at `y 0` are both centred at `y 0`, the types alternate. -/
private theorem CyclicPath.alternate (h0 : FstCentred φ y 0) (h1 : ¬ FstCentred φ y (-1)) (i : ℤ) :
    FstCentred φ y (2 * i) ∧ ¬ FstCentred φ y (2 * i - 1) := by
  have key : ∀ n : ℕ, FstCentred φ y (2 * n) ∧ ¬ FstCentred φ y (-1 - 2 * n) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      constructor
      · have := h.fst_reflect hs hq hN hm h0 ih.2
        convert this using 1; push_cast; ring
      · have := h.snd_reflect hs hq hN hm h1 ih.1
        convert this using 2; push_cast; ring
  have hm0 : (1 : ℤ) ≤ m := by omega
  constructor
  · have := (key (i + |i| * m).toNat).1
    rw [Int.toNat_of_nonneg (by nlinarith [abs_nonneg i, neg_abs_le i])] at this
    rw [← h.fst_add_mul_m _ (2 * |i|)]; convert this using 1; ring
  · have := (key (-i + |i| * m).toNat).2
    rw [Int.toNat_of_nonneg (by nlinarith [abs_nonneg i, le_abs_self i])] at this
    rw [← h.fst_add_mul_m _ (-(2 * |i|))]; convert this using 2; ring

end

end

/-! ### Star colours of the vertices of a long star cycle -/

section

variable {V K : Type*} {φ : V → V → K} {q m : ℕ}

/-- The cyclic sequence through `w 0, …, w L`. -/
private def cyclicSeq (w : ℕ → V) (L : ℕ) (i : ℤ) : V := w (i % (L + 1 : ℕ)).toNat

private theorem cyclicSeq_natCast (w : ℕ → V) {L n : ℕ} (h : n ≤ L) : cyclicSeq w L n = w n := by
  unfold cyclicSeq; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp

private theorem cyclicSeq_add (w : ℕ → V) (L : ℕ) (i : ℤ) :
    cyclicSeq w L (i + (L + 1 : ℕ)) = cyclicSeq w L i := by
  unfold cyclicSeq; rw [Int.add_emod_right]

private theorem cyclicSeq_neg_one (w : ℕ → V) (L : ℕ) : cyclicSeq w L (-1) = w L := by
  rw [← cyclicSeq_add, show (-1 : ℤ) + (L + 1 : ℕ) = (L : ℕ) by push_cast; ring]
  exact cyclicSeq_natCast w le_rfl

/-- The values of the cyclic sequence from an arbitrary index on. -/
private theorem cyclicSeq_exists (w : ℕ → V) (L : ℕ) (i : ℤ) :
    ∃ n : ℕ, n ≤ L ∧ ((L + 1 : ℕ) : ℤ) ∣ i - n ∧ ∀ j : ℕ,
    (n + j ≤ L → cyclicSeq w L (i + j) = w (n + j)) ∧
    (L < n + j → n + j ≤ 2 * L + 1 → cyclicSeq w L (i + j) = w (n + j - (L + 1))) := by
  have h0 : 0 ≤ i % (L + 1 : ℕ) := Int.emod_nonneg _ (by omega)
  have h1 : i % (L + 1 : ℕ) < (L + 1 : ℕ) := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have h2 := Int.emod_add_mul_ediv i (L + 1 : ℕ)
  have h3 : i % (L + 1 : ℕ) = i - (L + 1 : ℕ) * (i / (L + 1 : ℕ)) := by omega
  refine ⟨n, by omega, ⟨i / (L + 1 : ℕ), by omega⟩, fun j => ⟨fun h => ?_, fun h h' => ?_⟩⟩
  · unfold cyclicSeq
    rw [Int.add_emod, hn, Int.emod_eq_of_lt (a := (j : ℤ)) (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1
  · unfold cyclicSeq
    have : (i + j) % (L + 1 : ℕ) = ((n + j - (L + 1) : ℕ) : ℤ) := by
      rw [Int.emod_eq_iff (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      refine ⟨-(i / (L + 1 : ℕ)) - 1, ?_⟩
      rw [Nat.cast_sub (by omega)]
      push_cast at *; linarith
    rw [this]; simp

/-- A star cycle as a cyclic sequence. -/
private theorem StarCycle.cyclicPath (hs : ∀ a b, φ a b = φ b a) {w : ℕ → V} {L : ℕ}
    (h : StarCycle φ w L) : CyclicPath φ (cyclicSeq w L) (L + 1) where
  inj i j e := by
    obtain ⟨n, hn, hd, hi⟩ := cyclicSeq_exists w L i
    obtain ⟨n', hn', hd', hj⟩ := cyclicSeq_exists w L j
    have e1 : cyclicSeq w L i = w n := by simpa using (hi 0).1 (by omega)
    have e2 : cyclicSeq w L j = w n' := by simpa using (hj 0).1 (by omega)
    rw [e1, e2] at e
    obtain rfl := h.pth.inj _ hn _ hn' e
    have := dvd_sub hd hd'
    rwa [show i - n - (j - n) = i - j by ring] at this
  per := cyclicSeq_add w L
  star i := by
    obtain ⟨n, hn, -, hj⟩ := cyclicSeq_exists w L i
    have h0 := (hj 0).1 (by omega)
    rw [Nat.cast_zero, add_zero, add_zero] at h0
    rw [h0]
    rcases hn.lt_or_eq with h1 | rfl
    · rw [show i + 1 = i + (1 : ℕ) by simp, (hj 1).1 (by omega)]; exact h.pth.star n h1
    · rw [show i + 1 = i + (1 : ℕ) by simp, (hj 1).2 (by omega) (by omega)]
      rw [show n + 1 - (n + 1) = 0 by omega]; exact h.st.symm hs
  loc i := by
    have h2 := h.two
    obtain ⟨n, hn, -, hj⟩ := cyclicSeq_exists w L i
    have h0 := (hj 0).1 (by omega)
    rw [Nat.cast_zero, add_zero, add_zero] at h0
    rw [h0, show i + 1 = i + (1 : ℕ) by simp, show i + 2 = i + (2 : ℕ) by simp]
    rcases Nat.lt_or_ge (n + 1) L with h1 | h1
    · rw [(hj 1).1 (by omega), (hj 2).1 (by omega)]; exact h.pth.loc n h1
    · rcases Nat.lt_or_ge n L with h3 | h3
      · obtain rfl : L = n + 1 := by omega
        rw [(hj 1).1 (by omega), (hj 2).2 (by omega) (by omega)]
        rw [show n + 2 - (n + 1 + 1) = 0 by omega, hs (w (n + 1)) (w 0)]
        have := h.neL; rw [Nat.add_sub_cancel] at this; exact this.symm
      · obtain rfl : L = n := by omega
        rw [(hj 1).2 (by omega) (by omega), (hj 2).2 (by omega) (by omega)]
        rw [show L + 1 - (L + 1) = 0 by omega, show L + 2 - (L + 1) = 1 by omega, hs (w L)]
        exact h.ne0

section
variable {y : ℤ → V} (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2))
include hs hq hN

/-- On a long star cycle all of whose edges are centred at their first vertex, a vertex has no
second star colour towards the cycle. -/
private theorem CyclicPath.single (h : CyclicPath φ y m) (hm : q + 3 ≤ m)
    (hR : ∀ i, FstCentred φ y i) {b : ℕ} (hb : 2 ≤ b) (hbm : b < m)
    (hc : Centred φ (y 0) (φ (y 0) (y b))) (hne : φ (y 0) (y b) ≠ φ (y 0) (y 1)) : False := by
  have hL := fun i => (h.snd_iff hs hq hN hm i).not.2 (not_not.2 (hR i))
  rcases Nat.lt_or_ge q b with h1 | h1
  · -- close the cycle `y 0, …, y b`
    have hC : StarCycle φ (fun t : ℕ => y (0 + t)) b := by
      refine ⟨h.sub 0 (by omega), hb, ?_, ?_, ?_⟩
      · left; simpa using hc
      · simpa using hne
      · intro e
        refine hc.elim (u := y ((b - 1 : ℕ) : ℤ)) (v := y b) ?_ (h.ne ?_ ?_ ?_) (h.ne ?_ ?_ ?_)
          (h.ne ?_ ?_ ?_) <;> first | (simpa using e.symm) | omega
    have hb1 : q + 2 ≤ b := by
      rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · exact absurd (by rw [← h2]; simp [Nat.ModEq]) (hC.mod hs hq hN (by omega))
      · omega
    have hZ := hC.cyclicPath hs
    have hlt : ¬ FstCentred φ (cyclicSeq (fun t : ℕ => y (0 + t)) b) (-1) := by
      rw [← hZ.snd_iff hs hq hN (by omega)]
      unfold SndCentred
      rw [cyclicSeq_neg_one, show (-1 : ℤ) + 1 = (0 : ℕ) by simp, cyclicSeq_natCast _ (by omega)]
      simpa [hs (y b)] using hc
    have h0 : FstCentred φ (cyclicSeq (fun t : ℕ => y (0 + t)) b) 0 := by
      unfold FstCentred
      rw [show (0 : ℤ) = (0 : ℕ) by simp, cyclicSeq_natCast _ (by omega),
        show ((0 : ℕ) : ℤ) + 1 = (1 : ℕ) by simp, cyclicSeq_natCast _ (by omega)]
      simpa [FstCentred] using hR 0
    have h2 := (hZ.alternate hs hq hN (by omega) h0 hlt 1).2
    apply h2
    unfold FstCentred
    rw [show (2 * 1 - 1 : ℤ) = (1 : ℕ) by simp, cyclicSeq_natCast _ (by omega),
      show ((1 : ℕ) : ℤ) + 1 = (2 : ℕ) by simp, cyclicSeq_natCast _ (by omega)]
    simpa [FstCentred] using hR 1
  · -- the path `y (b - 1), …, y 0, y b, …, y (q + 1)`
    have hP : StarPath φ (fun t : ℕ => y (if t < b then b - 1 - t else t)) (q + 1) := by
      constructor
      · intro i hi j hj e
        by_contra hne
        refine h.ne ?_ ?_ ?_ e <;> split_ifs <;> omega
      · intro i hi
        rcases lt_trichotomy (i + 1) b with h4 | h4 | h4
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.edge hs
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          rw [show (b : ℤ) - 1 - i = 0 by omega, show ((i + 1 : ℕ) : ℤ) = b by omega]
          exact Or.inl hc
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.edge hs
      · intro i hi
        rcases lt_trichotomy (i + 2) b with h4 | h4 | h4
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
          exact h.edge_ne hs
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
          rw [show (b : ℤ) - 1 - ((i + 1 : ℕ) : ℤ) = 0 by omega,
            show ((i + 2 : ℕ) : ℤ) = b by omega,
            show (b : ℤ) - 1 - i = 1 by omega, hs (y 1)]
          exact hne.symm
        · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h4) with h5 | h5
          · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [show (b : ℤ) - 1 - i = 0 by omega, show ((i + 1 : ℕ) : ℤ) = b by omega]
            intro e
            exact hc.elim e.symm h.ne h.ne h.ne
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            exact h.edge_ne hs
    have h5 := close_path hs hN hP
    rw [show (if 0 < b then (b : ℤ) - 1 - (0 : ℕ) else (0 : ℕ)) = b - 1 by split_ifs <;> omega,
      show (if q + 1 < b then (b : ℤ) - 1 - (q + 1 : ℕ) else (q + 1 : ℕ)) = q + 1 by
        split_ifs <;> omega,
      show (if q < b then (b : ℤ) - 1 - (q : ℕ) else (q : ℕ)) = q by split_ifs <;> omega,
      show (if 1 < b then (b : ℤ) - 1 - (1 : ℕ) else (1 : ℕ)) = b - 2 by split_ifs <;> omega] at h5
    rcases h5 with ⟨-, h3⟩ | ⟨-, h3⟩
    · apply hL (b - 2); unfold SndCentred
      rw [show (b : ℤ) - 2 + 1 = b - 1 by ring, hs]; exact h3
    · exact hL q h3

/-- On an alternating star cycle, whose vertices of even index are the centres of both their cycle
edges, no star colour of `y 1` has a leaf of odd index. -/
private theorem CyclicPath.odd_leaf (h : CyclicPath φ y m) (hm : q + 3 ≤ m)
    (hA : ∀ i, FstCentred φ y (2 * i) ∧ ¬ FstCentred φ y (2 * i - 1)) (hqe : 2 ∣ q) {b : ℕ}
    (hb : 3 ≤ b) (hbm : b < m) (hbo : ¬ 2 ∣ b) (hc : Centred φ (y 1) (φ (y 1) (y b))) : False := by
  have hLe : ∀ i : ℤ, 2 ∣ i → ¬ SndCentred φ y i := by
    rintro _ ⟨i, rfl⟩; rw [h.snd_iff hs hq hN hm]; exact not_not.2 (hA i).1
  have hRo : ∀ i : ℤ, 2 ∣ i + 1 → ¬ FstCentred φ y i := by
    rintro i ⟨c, hi⟩; have := (hA c).2; rwa [show 2 * c - 1 = i by omega] at this
  have hne1 : φ (y 1) (y b) ≠ φ (y 1) (y 2) := by
    intro e; apply hRo 1 ⟨1, by norm_num⟩; unfold FstCentred
    rw [show (1 : ℤ) + 1 = 2 by norm_num, ← e]; exact hc
  have hne0 : φ (y 1) (y b) ≠ φ (y 0) (y 1) := by
    intro e; apply hLe 0 ⟨0, by norm_num⟩; unfold SndCentred
    rw [show (0 : ℤ) + 1 = 1 by norm_num, ← e]; exact hc
  rcases Nat.lt_or_ge (q + 1) b with h1 | h1
  · -- the path `y (q + 1), …, y 1, y b`
    have hP : StarPath φ (fun t : ℕ => y (if t ≤ q then q + 1 - t else b)) (q + 1) := by
      constructor
      · intro i hi j hj e
        by_contra hne
        refine h.ne ?_ ?_ ?_ e <;> split_ifs <;> omega
      · intro i hi
        rcases Nat.lt_or_ge i q with h4 | h4
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.edge hs
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          rw [show (q : ℤ) + 1 - i = 1 by omega]; exact Or.inl hc
      · intro i hi
        rcases Nat.lt_or_ge (i + 1) q with h4 | h4
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
          exact h.edge_ne hs
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
          rw [show (q : ℤ) + 1 - ((i + 1 : ℕ) : ℤ) = 1 by omega, show (q : ℤ) + 1 - i = 2 by omega,
            hs (y 2)]
          exact hne1.symm
    have := close_path hs hN hP
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show (q : ℤ) + 1 - (0 : ℕ) = q + 1 by simp,
      show (q : ℤ) + 1 - (1 : ℕ) = q by simp, show (q : ℤ) + 1 - q = 1 by ring] at this
    rcases this with ⟨-, h3⟩ | ⟨h3, -⟩
    · apply hLe q (by omega); unfold SndCentred
      rw [hs]; exact h3
    · exact hc.elim h3 h.ne h.ne h.ne
  · rcases Nat.lt_or_ge b 4 with h2 | h2
    · -- `b = 3`: the path `y (1 - q), …, y 1, y b`
      have hP : StarPath φ (fun t : ℕ => y (if t ≤ q then 1 - q + t else b)) (q + 1) := by
        constructor
        · intro i hi j hj e
          by_contra hne
          refine h.ne ?_ ?_ ?_ e <;> split_ifs <;> omega
        · intro i hi
          rcases Nat.lt_or_ge i q with h4 | h4
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.edge hs
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
            rw [show 1 - (q : ℤ) + i = 1 by omega]; exact Or.inl hc
        · intro i hi
          rcases Nat.lt_or_ge (i + 1) q with h4 | h4
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
            exact h.edge_ne hs
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
            rw [show 1 - (q : ℤ) + ((i + 1 : ℕ) : ℤ) = 1 by omega,
              show 1 - (q : ℤ) + i = 0 by omega]
            exact hne0.symm
      have := close_path hs hN hP
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), show 1 - (q : ℤ) + (0 : ℕ) = 1 - q by simp,
        show 1 - (q : ℤ) + (1 : ℕ) = 1 - q + 1 by simp, show 1 - (q : ℤ) + q = 1 by ring] at this
      rcases this with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact hRo (1 - q) (by omega) h3
      · exact hc.elim h3 h.ne h.ne h.ne
    · -- the path `y (b - 2), …, y 1, y b, …, y (q + 3)`
      have hP : StarPath φ (fun t : ℕ => y (if t + 3 ≤ b then b - 2 - t else t + 2)) (q + 1) := by
        constructor
        · intro i hi j hj e
          by_contra hne
          refine h.ne ?_ ?_ ?_ e <;> split_ifs <;> omega
        · intro i hi
          rcases lt_trichotomy (i + 3) b with h4 | h4 | h4
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.edge hs
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
            rw [show (b : ℤ) - 2 - i = 1 by omega, show ((i + 1 : ℕ) : ℤ) + 2 = b by omega]
            exact Or.inl hc
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.edge hs
        · intro i hi
          rcases lt_trichotomy (i + 4) b with h4 | h4 | h4
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
            exact h.edge_ne hs
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
            rw [show (b : ℤ) - 2 - ((i + 1 : ℕ) : ℤ) = 1 by omega,
              show ((i + 2 : ℕ) : ℤ) + 2 = b by omega, show (b : ℤ) - 2 - i = 2 by omega, hs (y 2)]
            exact hne1.symm
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h4) with h5 | h5
            · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [show (b : ℤ) - 2 - i = 1 by omega, show ((i + 1 : ℕ) : ℤ) + 2 = b by omega]
              intro e
              exact hc.elim e.symm h.ne h.ne h.ne
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              exact h.edge_ne hs
      have := close_path hs hN hP
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), show (b : ℤ) - 2 - (0 : ℕ) = b - 2 by simp,
        show (b : ℤ) - 2 - (1 : ℕ) = b - 3 by push_cast; ring,
        show ((q + 1 : ℕ) : ℤ) + 2 = q + 2 + 1 by push_cast; ring] at this
      rcases this with ⟨-, h3⟩ | ⟨-, h3⟩
      · apply hLe (b - 3) (by omega); unfold SndCentred
        rw [show (b : ℤ) - 3 + 1 = b - 2 by ring, hs]; exact h3
      · exact hLe (q + 2) (by omega) h3

end

end

/-! ### Longest star paths and the leaves of their ends -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ} {x : ℕ → V}

/-- A longest path of star-coloured edges. -/
private def Longest (φ : V → V → K) (x : ℕ → V) (p : ℕ) : Prop :=
  StarPath φ x p ∧ ∀ w L, StarPath φ w L → L ≤ p

/-- `v` is the centre of at least `d` colours; `S` contains a leaf of each. -/
private def HasStarColors (φ : V → V → K) (d : ℕ) (v : V) : Prop :=
  ∃ S : Finset V, d ≤ S.card ∧ (∀ u ∈ S, u ≠ v ∧ Centred φ v (φ v u)) ∧ Set.InjOn (φ v) S

/-- `B` consists of indices of leaves of `x 0`, for distinct colours centred at `x 0`; the colour of
the first edge is represented by the index `1`. -/
private structure LeafIndices (φ : V → V → K) (x : ℕ → V) (p : ℕ) (B : Finset ℕ) : Prop where
  pos : ∀ b ∈ B, 1 ≤ b
  le : ∀ b ∈ B, b ≤ p
  ctr : ∀ b ∈ B, Centred φ (x 0) (φ (x 0) (x b))
  inj : ∀ b ∈ B, ∀ b' ∈ B, φ (x 0) (x b) = φ (x 0) (x b') → b = b'
  ne : ∀ b ∈ B, b ≠ 1 → φ (x 0) (x b) ≠ φ (x 0) (x 1)

private theorem Longest.rev (hs : ∀ a b, φ a b = φ b a) (h : Longest φ x p) :
    Longest φ (fun i => x (p - i)) p :=
  ⟨h.1.rev hs, h.2⟩

/-- Star edges of a new colour at the end of a longest path stay in the path. -/
private theorem Longest.mem (hs : ∀ a b, φ a b = φ b a) (h : Longest φ x p) {u : V} (hu : u ≠ x 0)
    (hst : StarEdge φ (x 0) u) (hne : φ (x 0) u ≠ φ (x 0) (x 1)) :
    ∃ b, 2 ≤ b ∧ b ≤ p ∧ x b = u := by
  by_contra hcon
  push Not at hcon
  have hnot : ∀ b ≤ p, x b ≠ u := by
    intro b hb e
    rcases Nat.lt_or_ge b 2 with h2 | h2
    · interval_cases b
      · exact hu e.symm
      · exact hne (by rw [e])
    · exact hcon b h2 hb e
  have hP : StarPath φ (fun i => if i = 0 then u else x (i - 1)) (p + 1) := by
    constructor
    · intro i hi j hj e
      split_ifs at e with h1 h2 h2
      · omega
      · exact absurd e.symm (hnot _ (by omega))
      · exact absurd e (hnot _ (by omega))
      · have := h.1.inj _ (by omega) _ (by omega) e; omega
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simpa using hst.symm hs
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h.1.edge hs
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simpa [hs u] using hne
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h.1.edge_ne hs
  have := h.2 _ _ hP
  omega

/-- A longest star path has an edge. -/
private theorem Longest.one_le (h : Longest φ x p) (hd : 1 ≤ d) (hD : HasStarColors φ d (x 0)) :
    1 ≤ p := by
  obtain ⟨S, hS, hS1, -⟩ := hD
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le hd hS)
  have hP : StarPath φ (fun i => if i = 0 then x 0 else u) 1 := by
    refine ⟨?_, ?_, fun i hi => by omega⟩
    · intro i hi j hj e
      have h1 := (hS1 u hu).1
      split_ifs at e with h2 h3 h3
      · omega
      · exact absurd e.symm h1
      · exact absurd e h1
      · omega
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [ite_eq_left rfl, ite_eq_right (by omega)]
      exact Or.inl (hS1 u hu).2
  exact h.2 _ _ hP

/-- The star colours of the first vertex of a longest star path have leaves on the path. -/
private theorem Longest.leaves (hs : ∀ a b, φ a b = φ b a) (h : Longest φ x p) (hd : 1 ≤ d)
    (hD : HasStarColors φ d (x 0)) : ∃ B : Finset ℕ, d ≤ B.card ∧ LeafIndices φ x p B := by
  classical
  have hp := h.one_le hd hD
  obtain ⟨S, hS, hS1, hS2⟩ := hD
  have key : ∀ u ∈ S, ∃ b, 1 ≤ b ∧ b ≤ p ∧ φ (x 0) (x b) = φ (x 0) u ∧
      (b ≠ 1 → φ (x 0) (x b) ≠ φ (x 0) (x 1)) := by
    intro u hu
    by_cases h1 : φ (x 0) u = φ (x 0) (x 1)
    · exact ⟨1, le_rfl, hp, h1.symm, by simp⟩
    · obtain ⟨b, hb, hb', rfl⟩ := h.mem hs (hS1 u hu).1 (Or.inl (hS1 u hu).2) h1
      exact ⟨b, by omega, hb', rfl, fun _ => h1⟩
  choose! f hf1 hf2 hf3 hf4 using key
  have hinj : Set.InjOn f S := by
    intro u hu v hv e
    apply hS2 hu hv
    rw [← hf3 u hu, ← hf3 v hv, e]
  refine ⟨S.image f, by rwa [Finset.card_image_of_injOn hinj], ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · exact hf1
  · exact hf2
  · intro u hu; rw [hf3 u hu]; exact (hS1 u hu).2
  · intro u hu v hv e
    rw [hf3 u hu, hf3 v hv] at e
    rw [hS2 hu hv e]
  · exact hf4

/-- Two leaves of `x 0` have different indices modulo `q`. -/
private theorem StarPath.leaf_not_modEq (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q)
    (hN : NoRainbow φ (q + 2)) (h : StarPath φ x p) {b b' : ℕ} (hb : 1 ≤ b) (hbb : b < b')
    (hb' : b' ≤ p) (hc : Centred φ (x 0) (φ (x 0) (x b))) (hc' : Centred φ (x 0) (φ (x 0) (x b')))
    (hne : φ (x 0) (x b) ≠ φ (x 0) (x b')) : ¬ b ≡ b' [MOD q] := by
  intro hm
  have hC : StarCycle φ (fun i => if i = 0 then x 0 else x (b + i - 1)) (b' - b + 1) := by
    refine ⟨⟨?_, ?_, ?_⟩, by omega, ?_, ?_, ?_⟩
    · intro i hi j hj e
      split_ifs at e with h1 h2 h2
      · omega
      · exact absurd e h.ne
      · exact absurd e h.ne
      · have := h.inj _ (by omega) _ (by omega) e; omega
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [ite_eq_left rfl, ite_eq_right (by omega), show b + (0 + 1) - 1 = b by omega]
        exact Or.inl hc
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h.edge hs
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · intro e
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)] at e
        rw [show b + (0 + 1) - 1 = b by omega, show b + (0 + 2) - 1 = b + 1 by omega] at e
        exact hc.elim e.symm h.ne h.ne h.ne
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h.edge_ne hs
    · rw [ite_eq_left rfl, ite_eq_right (by omega), show b + (b' - b + 1) - 1 = b' by omega]
      exact Or.inl hc'
    · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        show b + (b' - b + 1) - 1 = b' by omega, show b + 1 - 1 = b by omega]
      exact hne.symm
    · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        show b + (b' - b + 1) - 1 = b' by omega, show b + (b' - b + 1 - 1) - 1 = b' - 1 by omega]
      intro e
      exact hc'.elim e.symm h.ne h.ne h.ne
  obtain ⟨c, hc1⟩ := (Nat.modEq_iff_dvd' hbb.le).1 hm
  have hc0 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · simp at hc1; omega
    · exact h0
  have : q ≤ q * c := Nat.le_mul_of_pos_right _ hc0
  refine hC.mod hs hq hN (by omega) ?_
  rw [hc1]
  exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right q c)).add_right 1

/-- Rotation of a path at a leaf of its first vertex. -/
private theorem StarPath.rotate (hs : ∀ a b, φ a b = φ b a) (h : StarPath φ x p) {b : ℕ}
    (hb : 2 ≤ b) (hbp : b ≤ p) (hc : Centred φ (x 0) (φ (x 0) (x b)))
    (hne : φ (x 0) (x b) ≠ φ (x 0) (x 1)) :
    StarPath φ (fun i => x (if i < b then b - 1 - i else i)) p := by
  constructor
  · intro i hi j hj e
    have := h.inj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) e
    split_ifs at this <;> omega
  · intro i hi
    rcases lt_trichotomy (i + 1) b with h4 | h4 | h4
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact h.edge hs
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [show b - 1 - i = 0 by omega, h4]
      exact Or.inl hc
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.edge hs
  · intro i hi
    rcases lt_trichotomy (i + 2) b with h4 | h4 | h4
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      exact h.edge_ne hs
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [show b - 1 - (i + 1) = 0 by omega, h4, show b - 1 - i = 1 by omega, hs (x 1)]
      exact hne.symm
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h4) with h5 | h5
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [show b - 1 - i = 0 by omega, show i + 1 = b by omega]
        intro e
        exact hc.elim e.symm h.ne h.ne h.ne
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h.edge_ne hs

/-- Closing the initial segment of a path at a leaf of its first vertex. -/
private theorem StarPath.cycle (h : StarPath φ x p) {b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p)
    (hc : Centred φ (x 0) (φ (x 0) (x b))) (hne : φ (x 0) (x b) ≠ φ (x 0) (x 1)) :
    StarCycle φ x b := by
  refine ⟨h.mono hbp, hb, Or.inl hc, hne, fun e => ?_⟩
  exact hc.elim e.symm h.ne h.ne h.ne

end

/-! ### Leaves of an end of a longest star path are close to it -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ} {x : ℕ → V}

/-- A far leaf of the first vertex of a longest path. -/
private structure FarLeaf (φ : V → V → K) (x : ℕ → V) (p b : ℕ) : Prop where
  mx : Longest φ x p
  two : 2 ≤ b
  le : b ≤ p
  ctr : Centred φ (x 0) (φ (x 0) (x b))
  ne : φ (x 0) (x b) ≠ φ (x 0) (x 1)

section
variable (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2)) (hd : 2 ≤ d)
  (hD : ∀ v, HasStarColors φ d v)
include hs hq hN hd hD

/-- The case in which the edges of the cycle are centred alternately. -/
private theorem farLeaf_alternating (hdq : q + 1 ≤ 2 * d) {z : ℕ} (hz : FarLeaf φ x p z)
    (hzq : q + 2 ≤ z) (hmax : ∀ x' b, FarLeaf φ x' p b → b ≤ z)
    (h0 : FstCentred φ (cyclicSeq x z) 0) : False := by
  classical
  have hP := hz.mx.1
  have hZ := (hP.cycle hz.two hz.le hz.ctr hz.ne).cyclicPath hs
  have hm : q + 3 ≤ z + 1 := by omega
  have h1 : ¬ FstCentred φ (cyclicSeq x z) (-1) := by
    rw [← hZ.snd_iff hs hq hN hm]; unfold SndCentred
    rw [cyclicSeq_neg_one, show (-1 : ℤ) + 1 = (0 : ℕ) by simp, cyclicSeq_natCast _ (by omega), hs]
    exact hz.ctr
  have hA := hZ.alternate hs hq hN hm h0 h1
  have hqe : 2 ∣ q := by
    by_contra hodd
    have h2 := (hA ((q + 1) / 2 : ℕ)).2
    rw [show 2 * (((q + 1) / 2 : ℕ) : ℤ) - 1 = 0 + q by omega, hZ.fst_add_q hs hq hN hm] at h2
    exact h2 h0
  have hze : 2 ∣ z + 1 := by
    by_contra hodd
    have h2 := (hA ((z + 2) / 2 : ℕ)).2
    rw [show 2 * (((z + 2) / 2 : ℕ) : ℤ) - 1 = 0 + 1 * (z + 1 : ℕ) by omega, hZ.fst_add_mul_m] at h2
    exact h2 h0
  have hdq' : q + 2 ≤ 2 * d := by omega
  -- an even leaf of `x 0`
  obtain ⟨B, hBc, hB⟩ := hz.mx.leaves hs (by omega) (hD _)
  obtain ⟨b, hbB, hbe⟩ : ∃ b ∈ B, 2 ∣ b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb, b', hb', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := B) (t := Finset.range (q / 2)) (f := fun b => (b % q) / 2) (by simp; omega)
      (fun b hb => by
        have h3 := Nat.mod_lt b (show 0 < q by omega)
        simp only [Finset.coe_range, Set.mem_Iio]; omega)
    have ho := hcon b hb
    have ho' := hcon b' hb'
    have e1 : b % q = b' % q := by
      have h3 : b % q % 2 = b % 2 := Nat.mod_mod_of_dvd _ hqe
      have h4 : b' % q % 2 = b' % 2 := Nat.mod_mod_of_dvd _ hqe
      omega
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3
    · exact hP.leaf_not_modEq hs hq hN (hB.pos _ hb) h3 (hB.le _ hb') (hB.ctr _ hb) (hB.ctr _ hb')
        (fun e => hne (hB.inj _ hb _ hb' e)) e1
    · exact hP.leaf_not_modEq hs hq hN (hB.pos _ hb') h3 (hB.le _ hb) (hB.ctr _ hb') (hB.ctr _ hb)
        (fun e => hne (hB.inj _ hb' _ hb e).symm) e1.symm
  have hb1 := hB.pos b hbB
  have hb2 : 2 ≤ b := by omega
  have hbz : b ≤ z := hmax x b ⟨hz.mx, hb2, hB.le b hbB, hB.ctr b hbB, hB.ne b hbB (by omega)⟩
  -- rotate to `x (b - 1)`
  have hbp := hz.le
  set w : ℕ → V := fun i => x (if i < b then b - 1 - i else i) with hw
  have hW : Longest φ w p := ⟨hP.rotate hs hb2 (by omega) (hB.ctr b hbB) (hB.ne b hbB (by omega)),
    hz.mx.2⟩
  obtain ⟨B', hBc', hB'⟩ := hW.leaves hs (by omega) (hD _)
  have hw0 : w 0 = x (b - 1) := by simp only [hw]; rw [ite_eq_left (by omega)]; simp
  have hw1 : w 1 = x (b - 2) := by
    simp only [hw]; rw [ite_eq_left (by omega)]; congr 1
  have hfirst : ¬ Centred φ (w 0) (φ (w 0) (w 1)) := by
    intro h3
    have h4 : ¬ SndCentred φ (cyclicSeq x z) ((b - 2 : ℕ) : ℤ) := by
      rw [hZ.snd_iff hs hq hN hm, not_not]
      have := (hA (((b - 2) / 2 : ℕ) : ℤ)).1
      convert this using 1; omega
    apply h4; unfold SndCentred
    rw [show ((b - 2 : ℕ) : ℤ) + 1 = (b - 1 : ℕ) by omega, cyclicSeq_natCast _ (by omega),
      cyclicSeq_natCast _ (by omega), hs, ← hw0, ← hw1]
    exact h3
  have hB1 : ∀ c ∈ B', 2 ≤ c ∧ c ≤ z := by
    intro c hc
    have h3 := hB'.pos c hc
    have h4 : c ≠ 1 := by rintro rfl; exact hfirst (hB'.ctr 1 hc)
    exact ⟨by omega, hmax w c ⟨hW, by omega, hB'.le c hc, hB'.ctr c hc, hB'.ne c hc h4⟩⟩
  -- the path along the cycle starting at `x (b - 1)`
  let y : ℤ → V := fun i => cyclicSeq x z (i + (b - 2 : ℕ))
  have hY : CyclicPath φ y (z + 1) := hZ.shift _
  have hAy : ∀ i, FstCentred φ y (2 * i) ∧ ¬ FstCentred φ y (2 * i - 1) := by
    intro i
    have h3 := hA (i + ((b - 2) / 2 : ℕ))
    have e1 : ∀ j : ℤ, FstCentred φ y j ↔ FstCentred φ (cyclicSeq x z) (j + (b - 2 : ℕ)) := by
      intro j; simp only [y, FstCentred]
      rw [show j + 1 + ((b - 2 : ℕ) : ℤ) = j + (b - 2 : ℕ) + 1 by ring]
    rw [e1, e1]
    rw [show 2 * i + ((b - 2 : ℕ) : ℤ) = 2 * (i + ((b - 2) / 2 : ℕ)) by omega,
      show 2 * i - 1 + ((b - 2 : ℕ) : ℤ) = 2 * (i + ((b - 2) / 2 : ℕ)) - 1 by omega]
    exact h3
  have hy1 : y 1 = w 0 := by
    simp only [y]
    rw [show (1 : ℤ) + (b - 2 : ℕ) = (b - 1 : ℕ) by omega, cyclicSeq_natCast _ (by omega), hw0]
  -- the position on the cycle of the leaf `w c`
  let o : ℕ → ℕ := fun c => if c < b then z + 2 - c else c - b + 2
  have ho : ∀ c, 2 ≤ c → c ≤ z → y (o c) = w c := by
    intro c hc hcz
    simp only [y, o, hw]
    split_ifs with h3
    · rw [show ((z + 2 - c : ℕ) : ℤ) + (b - 2 : ℕ) = (b - 1 - c : ℕ) + (z + 1 : ℕ) by omega,
        cyclicSeq_add, cyclicSeq_natCast _ (by omega)]
    · rw [show ((c - b + 2 : ℕ) : ℤ) + (b - 2 : ℕ) = (c : ℕ) by omega,
        cyclicSeq_natCast _ (by omega)]
  have hodd : ∀ c ∈ B', 3 ≤ o c ∧ o c ≤ z + 1 ∧ 2 ∣ o c := by
    intro c hc
    obtain ⟨h3, h4⟩ := hB1 c hc
    have h5 : 2 ≤ o c ∧ o c ≤ z + 1 := by simp only [o]; split_ifs <;> omega
    have hctr : Centred φ (y 1) (φ (y 1) (y (o c))) := by rw [hy1, ho c h3 h4]; exact hB'.ctr c hc
    have h6 : o c ≠ 2 := by
      intro e
      rw [e] at hctr
      apply (hAy 1).2
      simpa [FstCentred] using hctr
    refine ⟨by omega, h5.2, ?_⟩
    by_contra h7
    exact hY.odd_leaf hs hq hN hm hAy hqe (by omega) (by omega) h7 hctr
  obtain ⟨c, hc, c', hc', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := B') (t := Finset.range (q / 2)) (f := fun c => (o c % q) / 2) (by simp; omega)
    (fun c hc => by
      have h3 := Nat.mod_lt (o c) (show 0 < q by omega)
      simp only [Finset.coe_range, Set.mem_Iio]; omega)
  have e1 : o c % q = o c' % q := by
    have h3 : o c % q % 2 = o c % 2 := Nat.mod_mod_of_dvd _ hqe
    have h4 : o c' % q % 2 = o c' % 2 := Nat.mod_mod_of_dvd _ hqe
    have := (hodd c hc).2.2
    have := (hodd c' hc').2.2
    omega
  have hYP : StarPath φ (fun t : ℕ => y (1 + t)) z := hY.sub 1 (by omega)
  have key : ∀ c ∈ B', ∀ c' ∈ B', o c < o c' → o c % q = o c' % q → False := by
    intro c hc c' hc' hlt e
    obtain ⟨h3, h4, -⟩ := hodd c hc
    obtain ⟨h3', h4', -⟩ := hodd c' hc'
    have e2 : ∀ c ∈ B', y (1 + ((o c - 1 : ℕ) : ℤ)) = w c := by
      intro c hc
      rw [show 1 + ((o c - 1 : ℕ) : ℤ) = o c by have := (hodd c hc).1; omega]
      exact ho c (hB1 c hc).1 (hB1 c hc).2
    refine hYP.leaf_not_modEq hs hq hN (b := o c - 1) (b' := o c' - 1)
      (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    · rw [e2 c hc]; simpa [hy1] using hB'.ctr c hc
    · rw [e2 c' hc']; simpa [hy1] using hB'.ctr c' hc'
    · rw [e2 c hc, e2 c' hc']
      intro e3
      have := hB'.inj c hc c' hc' (by simpa [hy1] using e3)
      rw [this] at hlt; exact lt_irrefl _ hlt
    · have h5 : (o c - 1) + 1 ≡ (o c' - 1) + 1 [MOD q] := by
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]; exact e
      exact Nat.ModEq.add_right_cancel' 1 h5
  rcases lt_trichotomy (o c) (o c') with h3 | h3 | h3
  · exact key c hc c' hc' h3 e1
  · have e3 := ho c (hB1 c hc).1 (hB1 c hc).2
    rw [h3, ho c' (hB1 c' hc').1 (hB1 c' hc').2] at e3
    exact hne (hB'.inj c hc c' hc' (by rw [e3]))
  · exact key c' hc' c hc h3 e1.symm

/-- Every leaf of the first vertex of a longest path, for a colour other than that of the first
edge, has index at most `q`. -/
private theorem FarLeaf.le_of_noRainbow (hdq : q + 1 ≤ 2 * d) {b : ℕ}
    (hb : FarLeaf φ x p b) : b ≤ q := by
  classical
  by_contra hbq
  obtain ⟨z, ⟨x, hz⟩, hzb, hmax⟩ : ∃ z, (∃ x, FarLeaf φ x p z) ∧ b ≤ z ∧
      ∀ x' b', FarLeaf φ x' p b' → b' ≤ z := by
    have hbdd : BddAbove {b | ∃ x, FarLeaf φ x p b} := by
      refine ⟨p, ?_⟩
      rintro b ⟨x, h⟩
      exact h.le
    have hmem : b ∈ {b | ∃ x, FarLeaf φ x p b} := ⟨x, hb⟩
    refine ⟨sSup {b | ∃ x, FarLeaf φ x p b}, Nat.sSup_mem ⟨b, hmem⟩ hbdd, le_csSup hbdd hmem, ?_⟩
    intro x' b' h
    exact le_csSup hbdd ⟨x', h⟩
  have hP := hz.mx.1
  have hC := hP.cycle hz.two hz.le hz.ctr hz.ne
  have hzq : q + 2 ≤ z := by
    have h1 := hC.mod hs hq hN (by omega)
    have h2 : z ≠ q + 1 := by rintro rfl; exact h1 (by simp [Nat.ModEq])
    omega
  have hm : q + 3 ≤ z + 1 := by omega
  have hZ := hC.cyclicPath hs
  by_cases h0 : FstCentred φ (cyclicSeq x z) 0
  · exact farLeaf_alternating hs hq hN hd hD hdq hz hzq hmax h0
  have h1 : ¬ FstCentred φ (cyclicSeq x z) (-1) := by
    rw [← hZ.snd_iff hs hq hN hm]; unfold SndCentred
    rw [cyclicSeq_neg_one, show (-1 : ℤ) + 1 = (0 : ℕ) by simp, cyclicSeq_natCast _ (by omega), hs]
    exact hz.ctr
  have hall : ∀ i, ¬ FstCentred φ (cyclicSeq x z) i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    obtain ⟨j, hj, hj'⟩ : ∃ j, FstCentred φ (cyclicSeq x z) j ∧
      ¬ FstCentred φ (cyclicSeq x z) (j - 1) := by
      by_contra hcon
      push Not at hcon
      have h2 : ∀ n : ℕ, ¬ FstCentred φ (cyclicSeq x z) n := by
        intro n
        induction n with
        | zero => simpa using h0
        | succ n ih => intro h3; apply ih; have := hcon _ h3; simpa using this
      apply h2 (i + |i| * (z + 1 : ℕ)).toNat
      rw [Int.toNat_of_nonneg (by push_cast; nlinarith [abs_nonneg i, neg_abs_le i])]
      exact (hZ.fst_add_mul_m _ _).2 hi
    have hS := hZ.shift j
    have e1 : ∀ i : ℤ, FstCentred φ (fun i => cyclicSeq x z (i + j)) i ↔
      FstCentred φ (cyclicSeq x z) (i + j) := by
      intro i; simp only [FstCentred]; rw [show i + 1 + j = i + j + 1 by ring]
    have hA := hS.alternate hs hq hN hm (by rw [e1]; simpa using hj)
      (by rw [e1]; rwa [show -1 + j = j - 1 by ring])
    rcases Int.even_or_odd' j with ⟨c, rfl | rfl⟩
    · have := (hA (-c)).1; rw [e1] at this; apply h0; convert this using 1; ring
    · have := (hA (-c - 1)).1; rw [e1] at this; apply h1; convert this using 1; ring
  -- all edges are centred at their second vertex
  have hM := hZ.mirror hs
  have hR : ∀ i, FstCentred φ (fun i => cyclicSeq x z (-i)) i := by
    intro i; rw [fstCentred_mirror hs, hZ.snd_iff hs hq hN hm]; exact hall _
  obtain ⟨B, hBc, hB⟩ := hz.mx.leaves hs (by omega) (hD _)
  obtain ⟨b, hbB, hbne⟩ : ∃ b ∈ B, φ (x 0) (x b) ≠ φ (x 0) (x z) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb, b', hb', hne⟩ := Finset.one_lt_card.1 (show 1 < B.card by omega)
    exact hne (hB.inj b hb b' hb' ((hcon b hb).trans (hcon b' hb').symm))
  have hb1 : b ≠ 1 := by
    rintro rfl
    apply h0; unfold FstCentred
    rw [show (0 : ℤ) + 1 = (1 : ℕ) by simp, show (0 : ℤ) = (0 : ℕ) by simp,
      cyclicSeq_natCast _ (by omega), cyclicSeq_natCast _ (by omega)]
    exact hB.ctr 1 hbB
  have hb0 := hB.pos b hbB
  have hbz : b ≤ z := hmax x b ⟨hz.mx, by omega, hB.le b hbB, hB.ctr b hbB, hB.ne b hbB hb1⟩
  have hbz' : b ≠ z := by rintro rfl; exact hbne rfl
  have e0 : cyclicSeq x z (-0) = x 0 := by
    rw [show (-0 : ℤ) = (0 : ℕ) by simp, cyclicSeq_natCast _ (by omega)]
  have e2 : cyclicSeq x z (-((z + 1 - b : ℕ) : ℤ)) = x b := by
    rw [← cyclicSeq_add, show -((z + 1 - b : ℕ) : ℤ) + (z + 1 : ℕ) = b by omega,
      cyclicSeq_natCast _ (by omega)]
  have e3 : cyclicSeq x z (-1) = x z := cyclicSeq_neg_one x z
  refine hM.single hs hq hN hm hR (b := z + 1 - b) (by omega) (by omega) ?_ ?_
  · rw [e0, e2]; exact hB.ctr b hbB
  · rw [e0, e2, e3]; exact hbne

end

end

/-! ### Leaves of the two ends -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ} {x : ℕ → V}

/-- A stretch of a star path. -/
private theorem StarPath.up (h : StarPath φ x p) (a ℓ : ℕ) (hl : a + ℓ ≤ p) :
    StarPath φ (fun t => x (a + t)) ℓ where
  inj i hi j hj e := by have := h.inj _ (by omega) _ (by omega) e; omega
  star i hi := h.star (a + i) (by omega)
  loc i hi := h.loc (a + i) (by omega)

/-- A stretch of a star path, read backwards. -/
private theorem StarPath.down (hs : ∀ a b, φ a b = φ b a) (h : StarPath φ x p) (a ℓ : ℕ)
    (hl : ℓ ≤ a) (ha : a ≤ p) : StarPath φ (fun t => x (a - t)) ℓ where
  inj i hi j hj e := by have := h.inj _ (by omega) _ (by omega) e; omega
  star i hi := h.edge hs
  loc i hi := h.edge_ne hs

/-- Concatenation of two paths of indices. -/
private theorem glue_paths {π π' : ℕ → ℕ} {L L' : ℕ} (h : StarPath φ (fun t => x (π t)) L)
    (h' : StarPath φ (fun t => x (π' t)) L') (hd : ∀ i ≤ L, ∀ j ≤ L', x (π i) ≠ x (π' j))
    (hst : StarEdge φ (x (π L)) (x (π' 0)))
    (h1 : 1 ≤ L → φ (x (π (L - 1))) (x (π L)) ≠ φ (x (π L)) (x (π' 0)))
    (h2 : 1 ≤ L' → φ (x (π L)) (x (π' 0)) ≠ φ (x (π' 0)) (x (π' 1))) :
    StarPath φ (fun t => x (if t ≤ L then π t else π' (t - (L + 1)))) (L + 1 + L') := by
  constructor
  · intro i hi j hj e
    split_ifs at e with h3 h4 h4
    · exact h.inj _ h3 _ h4 e
    · exact absurd e (hd _ h3 _ (by omega))
    · exact absurd e.symm (hd _ h4 _ (by omega))
    · have := h'.inj _ (by omega) _ (by omega) e; omega
  · intro i hi
    rcases lt_trichotomy i L with h3 | rfl | h3
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.star i h3
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.sub_self]; exact hst
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := h'.star (i - (L + 1)) (by omega)
      rwa [show i - (L + 1) + 1 = i + 1 - (L + 1) by omega] at this
  · intro i hi
    rcases lt_trichotomy (i + 1) L with h3 | h3 | h3
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.loc i h3
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [show i + 2 - (L + 1) = 0 by omega, h3]
      have := h1 (by omega)
      rwa [show L - 1 = i by omega] at this
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h3) with h5 | h5
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [show i + 1 - (L + 1) = 0 by omega, show i + 2 - (L + 1) = 1 by omega, ← h5]
        exact h2 (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have := h'.loc (i - (L + 1)) (by omega)
        rwa [show i - (L + 1) + 1 = i + 1 - (L + 1) by omega,
          show i - (L + 1) + 2 = i + 2 - (L + 1) by omega] at this

/-- `close_path` for a path given by indices. -/
private theorem close_index_path (hs : ∀ a b, φ a b = φ b a) (hN : NoRainbow φ (q + 2)) {π : ℕ → ℕ}
    {L : ℕ} (h : StarPath φ (fun t => x (π t)) L) (hL : L = q + 1) {s s' t' t : ℕ} (h0 : π 0 = s)
    (h1 : π 1 = s') (h2 : π q = t') (h3 : π (q + 1) = t) :
    (φ (x s) (x t) = φ (x s) (x s') ∧ Centred φ (x s) (φ (x s) (x s'))) ∨
    (φ (x s) (x t) = φ (x t') (x t) ∧ Centred φ (x t) (φ (x t') (x t))) := by
  subst hL; have := close_path hs hN h; simpa only [h0, h1, h2, h3] using this

/-- The colour of `x 0, x p` is that of the first edge, and is centred at `x 0`. -/
private def Exceptional (φ : V → V → K) (x : ℕ → V) (p : ℕ) : Prop :=
  φ (x 0) (x p) = φ (x 0) (x 1) ∧ Centred φ (x 0) (φ (x 0) (x 1))

section
variable (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2)) (hd : 2 ≤ d)
  (hD : ∀ v, HasStarColors φ d v) (hdq : q + 1 ≤ 2 * d)
include hs hq hN hd hD hdq

/-- No star cycle passes through all vertices of a longest star path. -/
private theorem Longest.no_cyc (hp : q + 1 ≤ p) {w : ℕ → V} (hw : Longest φ w p)
    (h : StarCycle φ w p) : False := by
  have h2 := h.two
  rcases h.st with hc | hc
  · have := FarLeaf.le_of_noRainbow hs hq hN hd hD hdq (b := p) ⟨hw, h2, le_rfl, hc, h.ne0⟩
    omega
  · have := FarLeaf.le_of_noRainbow hs hq hN hd hD hdq (b := p) (x := fun i => w (p - i))
      ⟨hw.rev hs, h2, le_rfl, by simpa [hs (w p)] using hc, by simpa [hs (w p)] using h.neL⟩
    omega

/-- All leaves of the first vertex have index at most `q`. -/
private theorem LeafIndices.le_of_noRainbow (h : Longest φ x p) {B : Finset ℕ}
    (hB : LeafIndices φ x p B) {b : ℕ} (hb : b ∈ B) : b ≤ q := by
  rcases Nat.lt_or_ge b 2 with h1 | h1
  · omega
  · exact FarLeaf.le_of_noRainbow hs hq hN hd hD hdq
      ⟨h, h1, hB.le b hb, hB.ctr b hb, hB.ne b hb (by omega)⟩

/-- Leaves of the two ends whose indices are complementary modulo `q`. -/
private theorem Longest.pair (hp : q + 1 ≤ p) (h : Longest φ x p) {A B : Finset ℕ}
    (hB : LeafIndices φ x p B) (hA : LeafIndices φ (fun i => x (p - i)) p A) {a b : ℕ} (ha : a ∈ A)
    (hb : b ∈ B) (hab : a + b ≡ p + 1 [MOD q]) :
    (b = 1 ∧ Exceptional φ x p) ∨ (a = 1 ∧ Exceptional φ (fun i => x (p - i)) p) := by
  have ha1 := hA.pos a ha
  have hb1 := hB.pos b hb
  have haq := LeafIndices.le_of_noRainbow hs hq hN hd hD hdq (h.rev hs) hA ha
  have hbq := LeafIndices.le_of_noRainbow hs hq hN hd hD hdq h hB hb
  have hac := hA.ctr a ha
  have hbc := hB.ctr b hb
  have hane := hA.ne a ha
  have hbne := hB.ne b hb
  simp only [Nat.sub_zero] at hac hane
  -- the path `x 0, x b, …, x (p - a), x p`, or the cycle through all vertices
  rcases Nat.lt_or_ge (p - a) b with h1 | h1
  · exfalso
    -- here `b = p - a + 1`
    have h2 : a + b = p + 1 := by
      have h3 : p + 1 ≤ a + b := by omega
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h3).1 hab.symm
      rcases Nat.eq_zero_or_pos c with rfl | h0
      · simp at hc; omega
      · have : q ≤ q * c := Nat.le_mul_of_pos_right _ h0
        omega
    rcases Nat.lt_or_ge b 2 with h3 | h3
    · omega
    -- rotate at `b`, then the last vertex sees the first one
    have hR := h.1.rotate hs h3 (hB.le b hb) hbc (hbne (by omega))
    refine Longest.no_cyc hs hq hN hd hD hdq hp ⟨hR, h.2⟩ ⟨hR, by omega, ?_, ?_, ?_⟩
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      right; rw [show b - 1 - 0 = p - a by omega, hs]; exact hac
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      intro e
      split_ifs at e with h4
      · rw [show b - 1 - 0 = p - a by omega, show b - 1 - 1 = p - a - 1 by omega, hs] at e
        exact hac.elim e.symm h.1.ne h.1.ne h.1.ne
      · omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      intro e
      split_ifs at e with h4
      · have h5 : b = p := by omega
        omega
      · have := hane (by omega)
        rw [show b - 1 - 0 = p - a by omega, hs, hs (x (p - 1))] at e
        exact this e
  · have hP : StarPath φ (fun t => x (if t = 0 then 0
        else if t ≤ p - a - b + 1 then b + t - 1 else p)) (p - a - b + 2) := by
      constructor
      · intro i hi j hj e
        have := h.1.inj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) e
        split_ifs at this <;> omega
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega),
            show b + (0 + 1) - 1 = b by omega]
          exact Or.inl hbc
        · rcases Nat.lt_or_ge i (p - a - b + 1) with h2 | h2
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
            exact h.1.edge hs
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), show b + i - 1 = p - a by omega]
            right; rw [hs]; exact hac
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · intro e
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega),
            show b + (0 + 1) - 1 = b by omega, ite_eq_right (by omega)] at e
          obtain ⟨k, hk, hk', e'⟩ : ∃ k, b < k ∧ k ≤ p ∧
              (if 0 + 2 ≤ p - a - b + 1 then b + (0 + 2) - 1 else p) = k := by
            split_ifs with h9
            · exact ⟨b + 1, by omega, by omega, by omega⟩
            · exact ⟨p, by omega, le_rfl, rfl⟩
          rw [e'] at e
          exact hbc.elim e.symm h.1.ne h.1.ne h.1.ne
        · rcases Nat.lt_or_ge (i + 1) (p - a - b + 1) with h2 | h2
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            exact h.1.edge_ne hs
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            intro e
            rw [show b + (i + 1) - 1 = p - a by omega, hs (x (p - a))] at e
            exact hac.elim e h.1.ne h.1.ne h.1.ne
    obtain ⟨t, ht⟩ : ∃ t, p - a - b + 2 = q * (t + 1) + 1 := by
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (show a + b ≤ p + 1 by omega)).1 hab
      rcases Nat.eq_zero_or_pos c with rfl | h0
      · simp at hc; omega
      · refine ⟨c - 1, ?_⟩
        rw [show c - 1 + 1 = c by omega]; omega
    have := close_path_mod hs hq hN t _ _ ht hP
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right one_ne_zero,
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show b + 1 - 1 = b by omega, show b + (p - a - b + 2 - 1) - 1 = p - a by omega] at this
    rcases this with ⟨e, -⟩ | ⟨e, -⟩
    · left
      by_cases hb0 : b = 1
      · subst hb0; exact ⟨rfl, e, hbc⟩
      · exfalso
        have := FarLeaf.le_of_noRainbow hs hq hN hd hD hdq (b := p)
          ⟨h, by omega, le_rfl, by rw [e]; exact hbc, by rw [e]; exact hbne hb0⟩
        omega
    · right
      rw [hs, hs (x (p - a))] at e
      by_cases ha0 : a = 1
      · subst ha0; exact ⟨rfl, by simpa using e, by simpa using hac⟩
      · exfalso
        have := FarLeaf.le_of_noRainbow hs hq hN hd hD hdq (b := p) (x := fun i => x (p - i))
          ⟨h.rev hs, by omega, le_rfl, by simpa [e] using hac, by simpa [e] using hane ha0⟩
        omega

end

end

/-! ### The exceptional case, long paths -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ} {x : ℕ → V}

/-- A colour centred at a vertex of a path is not the colour of a pair of other vertices. -/
private theorem StarPath.center_ne (h : StarPath φ x p) {c a b : ℕ} {κ : K} (hc : Centred φ (x c) κ)
    (hcp : c ≤ p := by omega) (ha : a ≤ p := by omega) (hb : b ≤ p := by omega)
    (hab : a ≠ b := by omega) (hac : a ≠ c := by omega) (hbc : b ≠ c := by omega) :
    κ ≠ φ (x a) (x b) :=
  fun e => hc.elim e.symm (h.ne ha hb hab) (h.ne ha hcp hac) (h.ne hb hcp hbc)

section
variable (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2)) (hd : 2 ≤ d)
  (hD : ∀ v, HasStarColors φ d v) (hdq : q + 1 ≤ 2 * d)
include hs hq hN hd hD hdq

omit hq hN hd hD hdq in
/-- The path `x 0, x p, x (p - 1), …, x 1` when `x 0, x p` has the colour of the first edge. -/
private theorem Exceptional.flip (h : Longest φ x p) (hp : 2 ≤ p) (he : Exceptional φ x p) :
    Longest φ (fun i => x (if i = 0 then 0 else p + 1 - i)) p ∧
    Exceptional φ (fun i => x (if i = 0 then 0 else p + 1 - i)) p := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, h.2⟩, ?_⟩
  · intro i hi j hj e
    have := h.1.inj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) e
    split_ifs at this <;> omega
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [ite_eq_left rfl, ite_eq_right (by omega), show p + 1 - (0 + 1) = p by omega]
      left; rw [he.1]; exact he.2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.1.edge hs
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        show p + 1 - (0 + 1) = p by omega, he.1]
      exact h.1.edge_ne hs
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.1.edge_ne hs
  · unfold Exceptional
    simp only [ite_true, one_ne_zero, ite_false, show p ≠ 0 by omega, Nat.add_sub_cancel,
      show p + 1 - p = 1 by omega]
    exact ⟨he.1.symm, by rw [he.1]; exact he.2⟩

omit hd hD hdq in
/-- Leaves of the first vertex are determined by their index modulo `q`. -/
private theorem LeafIndices.eq_of_modEq (h : StarPath φ x p) {B : Finset ℕ}
    (hB : LeafIndices φ x p B) {b b' : ℕ} (hb : b ∈ B) (hb' : b' ∈ B) (e : b ≡ b' [MOD q]) :
    b = b' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h3 | h3
  · exact h.leaf_not_modEq hs hq hN (hB.pos _ hb) h3 (hB.le _ hb') (hB.ctr _ hb) (hB.ctr _ hb')
      (fun e => hne (hB.inj _ hb _ hb' e)) e
  · exact h.leaf_not_modEq hs hq hN (hB.pos _ hb') h3 (hB.le _ hb) (hB.ctr _ hb') (hB.ctr _ hb)
      (fun e => hne (hB.inj _ hb' _ hb e).symm) e.symm

omit hd hD hdq in
/-- Pigeonhole modulo `q`: indices of distinct residues, none of them complementary to a leaf of the
last vertex, are few. -/
private theorem LeafIndices.card_add_le (h : StarPath φ x p) {A C : Finset ℕ}
    (hA : LeafIndices φ (fun i => x (p - i)) p A) (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≡ c' [MOD q] → c = c')
    (hAC : ∀ c ∈ C, ∀ a ∈ A, ¬ a + c ≡ p + 1 [MOD q]) : C.card + A.card ≤ q := by
  classical
  have hcomp : ∀ a ∈ A, a + (p + 1 - a) = p + 1 := fun a ha => by have := hA.le a ha; omega
  have hS : (C.image (· % q)).card = C.card :=
    Finset.card_image_of_injOn fun c hc c' hc' e => hC c hc c' hc' e
  have hT : (A.image fun a => (p + 1 - a) % q).card = A.card := by
    refine Finset.card_image_of_injOn fun a ha a' ha' e => ?_
    have h1 := hcomp a ha
    have h2 := hcomp a' ha'
    refine LeafIndices.eq_of_modEq hs hq hN (h.rev hs) hA ha ha' ?_
    have h3 : (p + 1 - a) + (a + a') ≡ (p + 1 - a') + (a + a') [MOD q] := Nat.ModEq.add_right _ e
    rw [show p + 1 - a + (a + a') = a' + (p + 1) by omega,
      show p + 1 - a' + (a + a') = a + (p + 1) by omega] at h3
    exact (Nat.ModEq.add_right_cancel' _ h3).symm
  have hST : Disjoint (C.image (· % q)) (A.image fun a => (p + 1 - a) % q) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hr'
    have h3 : a + (p + 1 - a) ≡ a + c [MOD q] := Nat.ModEq.add_left _ e
    rw [hcomp a ha] at h3
    exact hAC c hc a ha h3.symm
  have hsub : C.image (· % q) ∪ (A.image fun a => (p + 1 - a) % q) ⊆ Finset.range q := by
    intro r hr
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
    rw [Finset.mem_range]
    rcases hr with ⟨b, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact Nat.mod_lt _ hq
  have h1 := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hST, Finset.card_range, hS, hT] at h1

/-- In the exceptional case the leaves of the two ends have complementary residues. -/
private theorem Exceptional.cover (hp : q + 1 ≤ p) (h : Longest φ x p) (he : Exceptional φ x p)
    {A B : Finset ℕ} (hB : LeafIndices φ x p B)
    (hA : LeafIndices φ (fun i => x (p - i)) p A) (hAc : d ≤ A.card) (hBc : d ≤ B.card) :
    2 * d ≤ q + 1 ∧ ∀ c, (∀ b ∈ B, b ≠ 1 → ¬ b ≡ c [MOD q]) → ∃ a ∈ A, a + c ≡ p + 1 [MOD q] := by
  classical
  have hdis : ∀ b ∈ B.erase 1, ∀ a ∈ A, ¬ a + b ≡ p + 1 [MOD q] := by
    intro b hb a ha hab
    obtain ⟨hb1, hb⟩ := Finset.mem_erase.1 hb
    rcases Longest.pair hs hq hN hd hD hdq hp h hB hA ha hb hab with ⟨h1, -⟩ | ⟨-, h2, h3⟩
    · exact hb1 h1
    · simp only [Nat.sub_zero, Nat.sub_self] at h2
      rw [hs, he.1, hs (x p)] at h2
      exact absurd h2 (h.1.edge_ne hs (a := 0) (b := 1) (c := p - 1) (d := p))
  have hinj : ∀ c ∈ B.erase 1, ∀ c' ∈ B.erase 1, c ≡ c' [MOD q] → c = c' := fun c hc c' hc' e =>
    LeafIndices.eq_of_modEq hs hq hN h.1 hB (Finset.mem_of_mem_erase hc)
      (Finset.mem_of_mem_erase hc') e
  have h2 := Finset.pred_card_le_card_erase (s := B) (a := 1)
  constructor
  · have := LeafIndices.card_add_le hs hq hN h.1 hA hinj hdis
    omega
  intro c hc
  by_contra hcon
  push Not at hcon
  have hc' : ∀ b ∈ B.erase 1, ¬ b ≡ c [MOD q] := fun b hb =>
    hc b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have hcB : c ∉ B.erase 1 := fun h => hc' c h rfl
  have := LeafIndices.card_add_le hs hq hN h.1 hA (C := insert c (B.erase 1))
    (by
      intro b hb b' hb' e
      rcases Finset.mem_insert.1 hb with h1 | h1 <;> rcases Finset.mem_insert.1 hb' with h2 | h2
      · rw [h1, h2]
      · rw [h1] at e; exact absurd e.symm (hc' b' h2)
      · rw [h2] at e; exact absurd e (hc' b h1)
      · exact hinj b h1 b' h2 e)
    (by
      intro b hb a ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hcon a ha
      · exact hdis b hb a ha)
  rw [Finset.card_insert_of_notMem hcB] at this
  omega

/-- In the exceptional case, the leaves of `x 0` other than `x 1` have index at least `p + 1 - q`,
and `x p` has leaves `x (p - 1), …, x q`. -/
private theorem Exceptional.block (hp : q + 1 ≤ p) (h : Longest φ x p) (he : Exceptional φ x p) :
    p + 1 ≤ 2 * q ∧ ∀ a, 1 ≤ a → a + q ≤ p → Centred φ (x p) (φ (x p) (x (p - a))) ∧
    (a ≠ 1 → φ (x p) (x (p - a)) ≠ φ (x p) (x (p - 1))) := by
  obtain ⟨B, hBc, hB⟩ := h.leaves hs (by omega) (hD _)
  obtain ⟨A, hAc, hA⟩ := (h.rev hs).leaves hs (by omega) (hD _)
  obtain ⟨-, hcov⟩ := Exceptional.cover hs hq hN hd hD hdq hp h he hB hA hAc hBc
  obtain ⟨hF, hFe⟩ := Exceptional.flip hs h (by omega) he
  have hBj : ∀ b ∈ B, b ≠ 1 → p + 1 ≤ b + q ∧ b ≤ q := by
    intro b hb hb1
    have h1 := hB.pos b hb
    have h2 := LeafIndices.le_of_noRainbow hs hq hN hd hD hdq h hB hb
    refine ⟨?_, h2⟩
    have h3 : (if p + 1 - b = 0 then 0 else p + 1 - (p + 1 - b)) = b := by
      split_ifs <;> omega
    have := FarLeaf.le_of_noRainbow hs hq hN hd hD hdq (b := p + 1 - b) ⟨hF, by omega, by omega, by
      rw [h3, ite_eq_left rfl]; exact hB.ctr b hb, by
      rw [h3, ite_eq_left rfl, ite_eq_right one_ne_zero, Nat.add_sub_cancel, he.1]
      exact hB.ne b hb hb1⟩
    omega
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ B, b ≠ 1 := by
    obtain ⟨b, hb, b', hb', hne⟩ := Finset.one_lt_card.1 (show 1 < B.card by omega)
    by_cases h1 : b = 1
    · exact ⟨b', hb', by omega⟩
    · exact ⟨b, hb, h1⟩
  have h5 := hBj b hb hb1
  refine ⟨by omega, fun a ha haq => ?_⟩
  -- the residue of `p + 1 - q - a`
  obtain ⟨a', ha', e⟩ := hcov (p + 1 - q - a) (by
    intro b hb hb1 e
    obtain ⟨h6, h7⟩ := hBj b hb hb1
    have h8 := (Nat.modEq_iff_dvd' (show p + 1 - q - a ≤ b by omega)).1 e.symm
    have := Nat.le_of_dvd (by omega) h8
    omega)
  have h1 := hA.pos a' ha'
  have h2 := LeafIndices.le_of_noRainbow hs hq hN hd hD hdq (h.rev hs) hA ha'
  have h3 : a' ≡ a [MOD q] := by
    have h4 : a' + (p + 1 - q - a) ≡ a + (p + 1 - q - a) [MOD q] := by
      refine e.trans ?_
      rw [show a + (p + 1 - q - a) = p + 1 - q by omega]
      rw [Nat.ModEq, Nat.mod_eq_sub_mod (by omega : q ≤ p + 1)]
    exact Nat.ModEq.add_right_cancel' _ h4
  have h4 : a' = a := by
    rcases Nat.lt_trichotomy a a' with h6 | h6 | h6
    · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h6.le).1 h3.symm); omega
    · exact h6.symm
    · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h6.le).1 h3); omega
  subst h4
  have h7 := hA.ctr a' ha'
  have h8 := hA.ne a' ha'
  simp only [Nat.sub_zero] at h7 h8
  exact ⟨h7, h8⟩

/-- The exceptional case is impossible for paths with more than `q + 2` vertices. -/
private theorem Exceptional.long (hp : q + 2 ≤ p) (h : Longest φ x p) (he : Exceptional φ x p) :
    False := by
  obtain ⟨h2q, hR⟩ := Exceptional.block hs hq hN hd hD hdq (by omega) h he
  obtain ⟨hF, hFe⟩ := Exceptional.flip hs h (by omega) he
  obtain ⟨-, hL⟩ := Exceptional.block hs hq hN hd hD hdq (by omega) hF hFe
  have hP := h.1
  have hq3 : 3 ≤ q := by omega
  -- `x 1` has the leaves `x 2` and `x 3`
  have hL2 := (hL 1 le_rfl (by omega)).1
  have hL3 := hL 2 (by omega) (by omega)
  rw [show (if p = 0 then 0 else p + 1 - p) = 1 by split_ifs <;> omega,
    show (if p - 1 = 0 then 0 else p + 1 - (p - 1)) = 2 by split_ifs <;> omega] at hL2 hL3
  rw [show (if p - 2 = 0 then 0 else p + 1 - (p - 2)) = 3 by split_ifs <;> omega] at hL3
  have hL3' := hL3.2 (by omega)
  have hL3 := hL3.1
  -- `x p` has the leaves `x (p - 1)` and `x q`
  have hR1 := (hR 1 le_rfl (by omega)).1
  have hRq := hR (p - q) (by omega) (by omega)
  rw [show p - (p - q) = q by omega] at hRq
  have hRq' := hRq.2 (by omega)
  have hRq := hRq.1
  -- the path `x 2, x 1, x 3, …, x q, x p, x (p - 1)`
  have g1 : StarPath φ (fun t => x (if t ≤ 1 then 2 - t else 3 + (t - (1 + 1))))
    (1 + 1 + (q - 3)) := by
    refine glue_paths (π := fun t => 2 - t) (π' := fun t => 3 + t)
      (hP.down hs 2 1 (by omega) (by omega))
      (hP.up 3 (q - 3) (by omega)) (fun i hi j hj => hP.ne)
      (Or.inl (by simpa using hL3)) (fun _ => ?_) (fun _ => ?_)
    · simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero, show 2 - 1 = 1 by omega]
      rw [hs (x 2)]; exact hL3'.symm
    · simp only [Nat.add_zero, show 2 - 1 = 1 by omega]
      exact hP.center_ne hL3
  have g2 := glue_paths (π' := fun t => p - t) g1 (hP.down hs p 1 (by omega) le_rfl)
    (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
    (by
      rw [ite_eq_right (by omega), show 3 + (1 + 1 + (q - 3) - (1 + 1)) = q by omega, Nat.sub_zero]
      right; rw [hs]; exact hRq)
    (fun _ => by
      rw [ite_eq_right (show ¬ 1 + 1 + (q - 3) ≤ 1 by omega),
        show 3 + (1 + 1 + (q - 3) - (1 + 1)) = q by omega, Nat.sub_zero, hs (x q) (x p)]
      refine (hP.center_ne hRq le_rfl ?_ (by omega) ?_ ?_ (by omega)).symm <;> split_ifs <;> omega)
    (fun _ => by
      rw [ite_eq_right (show ¬ 1 + 1 + (q - 3) ≤ 1 by omega),
        show 3 + (1 + 1 + (q - 3) - (1 + 1)) = q by omega, Nat.sub_zero, hs (x q) (x p)]
      exact hRq')
  rcases close_index_path hs hN g2 (by omega) (s := 2) (s' := 1) (t' := p) (t := p - 1)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) with ⟨e, -⟩ | ⟨e, -⟩
  · rw [hs (x 2) (x 1)] at e
    exact absurd e.symm (hP.center_ne hL2 (a := 2) (b := p - 1))
  · exact absurd e.symm (hP.center_ne hR1 (a := 2) (b := p - 1))

end

end

/-! ### The exceptional case, short paths -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ} {x : ℕ → V}

/-- A path with one vertex. -/
private theorem StarPath.single (v : V) : StarPath φ (fun _ => v) 0 :=
  ⟨fun i hi j hj _ => by omega, fun i hi => by omega, fun i hi => by omega⟩

section
variable (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2)) (hd : 2 ≤ d)
  (hD : ∀ v, HasStarColors φ d v) (hdq : q + 1 ≤ 2 * d)
include hs hq hN hd hD hdq

/-- The exceptional case is impossible for paths with `q + 2` vertices. -/
private theorem Exceptional.short (h : Longest φ x (q + 1)) (he : Exceptional φ x (q + 1)) :
    False := by
  classical
  obtain ⟨B, hBc, hB⟩ := h.leaves hs (by omega) (hD _)
  obtain ⟨A, hAc, hA⟩ := (h.rev hs).leaves hs (by omega) (hD _)
  obtain ⟨hdq2, hcov⟩ := Exceptional.cover hs hq hN hd hD hdq le_rfl h he hB hA hAc hBc
  obtain ⟨h2q, hR⟩ := Exceptional.block hs hq hN hd hD hdq le_rfl h he
  have hodd : ¬ 2 ∣ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hP := h.1
  have he0 := he.2
  have he1 := he.1
  have hBq : ∀ b ∈ B, b ≤ q := fun b hb => LeafIndices.le_of_noRainbow hs hq hN hd hD hdq h hB hb
  have hAq : ∀ a ∈ A, a ≤ q := fun a ha =>
    LeafIndices.le_of_noRainbow hs hq hN hd hD hdq (h.rev hs) hA ha
  -- the colour of the last edge is centred at `x (q + 1)`
  have hlast : Centred φ (x (q + 1)) (φ (x (q + 1)) (x q)) := by
    simpa using (hR 1 le_rfl (by omega)).1
  -- leaves of the last vertex, by index
  have hAA : ∀ c, 2 ≤ c → c ≤ q → c ∉ B → Centred φ (x (q + 1)) (φ (x (q + 1)) (x (c - 1))) ∧
      φ (x (q + 1)) (x (c - 1)) ≠ φ (x (q + 1)) (x q) := by
    intro c hc hcq hcB
    obtain ⟨a, ha, e⟩ := hcov c (by
      intro b hb hb1 e
      have h1 := hB.pos b hb
      have h2 := hBq b hb
      rcases Nat.lt_trichotomy b c with h6 | h6 | h6
      · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h6.le).1 e); omega
      · exact hcB (h6 ▸ hb)
      · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h6.le).1 e.symm); omega)
    have h1 := hA.pos a ha
    have h2 := hAq a ha
    have h3 : a = q + 2 - c := by
      have h4 : a ≡ q + 2 - c [MOD q] := by
        apply Nat.ModEq.add_right_cancel' c
        rwa [show q + 2 - c + c = q + 1 + 1 by omega]
      rcases Nat.lt_trichotomy a (q + 2 - c) with h6 | h6 | h6
      · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h6.le).1 h4); omega
      · exact h6
      · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h6.le).1 h4.symm); omega
    have h5 := hA.ctr a ha
    have h6 := hA.ne a ha (by omega)
    simp only [Nat.sub_zero, Nat.add_sub_cancel] at h5 h6
    rw [show q + 1 - a = c - 1 by omega] at h5 h6
    exact ⟨h5, h6⟩
  -- the path `x 0, …, x a, x (q + 1), …, x (a + 1)`
  have hrotR : ∀ a, 1 ≤ a → a + 1 ≤ q → Centred φ (x (q + 1)) (φ (x (q + 1)) (x a)) →
      φ (x (q + 1)) (x a) ≠ φ (x (q + 1)) (x q) →
      φ (x 0) (x (a + 1)) = φ (x 0) (x 1) ∨
      (φ (x 0) (x (a + 1)) = φ (x (a + 2)) (x (a + 1)) ∧
        Centred φ (x (a + 1)) (φ (x (a + 2)) (x (a + 1)))) := by
    intro a ha haq hc hcne
    have g := glue_paths (π := fun t => 0 + t) (π' := fun t => q + 1 - t) (hP.up 0 a (by omega))
      (hP.down hs (q + 1) (q - a) (by omega) le_rfl) (fun i hi j hj => hP.ne)
      (by right; simpa [hs (x a)] using hc)
      (fun _ => by
        rw [Nat.sub_zero, hs (x (0 + a)), Nat.zero_add, Nat.zero_add]
        exact (hP.center_ne hc).symm)
      (fun _ => by
        rw [Nat.sub_zero, hs (x (0 + a)), Nat.zero_add, Nat.add_sub_cancel]; exact hcne)
    rcases close_index_path hs hN g (by omega) (s := 0) (s' := 1) (t' := a + 2) (t := a + 1)
      (by split_ifs <;> omega) (by split_ifs; omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) with ⟨e, -⟩ | h2
    · exact Or.inl e
    · exact Or.inr h2
  -- `x 2` is a leaf of `x 0`
  have h2B : 2 ∈ B := by
    by_contra h2B
    obtain ⟨c1, c1ne⟩ := hAA 2 le_rfl (by omega) h2B
    rw [show 2 - 1 = 1 by omega] at c1 c1ne
    have hnon : (B.erase 1).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := B) (a := 1); omega
    set b := (B.erase 1).min' hnon with hb
    have hbB := Finset.mem_erase.1 ((B.erase 1).min'_mem hnon)
    rw [← hb] at hbB
    have hb1 := hB.pos b hbB.2
    have hb2 := hBq b hbB.2
    have hb3 : 3 ≤ b := by
      have : b ≠ 2 := fun e => h2B (e ▸ hbB.2)
      omega
    have hbn : b - 1 ∉ B := by
      intro h3
      have := (B.erase 1).min'_le (b - 1) (Finset.mem_erase.2 ⟨by omega, h3⟩)
      omega
    obtain ⟨c2, c2ne⟩ := hAA (b - 1) (by omega) (by omega) hbn
    rw [show b - 1 - 1 = b - 2 by omega] at c2 c2ne
    have hbc := hB.ctr b hbB.2
    have hbne := hB.ne b hbB.2 hbB.1
    -- the path `x 0, x b, …, x (q + 1), x 1, …, x (b - 1)`
    have g1 := glue_paths (φ := φ) (x := x) (π := fun _ => 0) (π' := fun t => b + t)
      (StarPath.single _)
      (hP.up b (q + 1 - b) (by omega)) (fun i hi j hj => hP.ne)
      (Or.inl hbc) (fun h => by omega)
      (fun _ => hP.center_ne hbc)
    have g2 := glue_paths (π' := fun t => 1 + t) g1 (hP.up 1 (b - 2) (by omega))
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by
        rw [ite_eq_right (by omega), show b + (0 + 1 + (q + 1 - b) - (0 + 1)) = q + 1 by omega]
        exact Or.inl c1)
      (fun _ => by
        rw [ite_eq_right (show ¬ 0 + 1 + (q + 1 - b) ≤ 0 by omega), ite_eq_right (by omega),
          show b + (0 + 1 + (q + 1 - b) - (0 + 1)) = q + 1 by omega,
          show b + (0 + 1 + (q + 1 - b) - 1 - (0 + 1)) = q by omega, hs (x q)]
        exact c1ne.symm)
      (fun _ => by
        rw [ite_eq_right (show ¬ 0 + 1 + (q + 1 - b) ≤ 0 by omega),
          show b + (0 + 1 + (q + 1 - b) - (0 + 1)) = q + 1 by omega]
        exact hP.center_ne c1)
    have r1 := hrotR (b - 2) (by omega) (by omega) c2 c2ne
    have r2 := close_index_path hs hN g2 (by omega) (s := 0) (s' := b) (t' := b - 2) (t := b - 1)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
    rw [show b - 2 + 1 = b - 1 by omega, show b - 2 + 2 = b by omega] at r1
    rcases r1 with e | ⟨e, -⟩ <;> rcases r2 with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e] at e'
    · exact hbne e'.symm
    · exact absurd e' (hP.edge_ne hs)
    · exact absurd e'.symm (hP.center_ne hbc)
    · exact absurd e' (hP.edge_ne hs)
  -- `x 1, x (q + 1)` has the colour of the last edge
  have h1p : φ (x 1) (x (q + 1)) = φ (x (q + 1)) (x q) := by
    have hr := close_path hs hN (hP.rotate hs le_rfl (by omega) (hB.ctr 2 h2B)
      (hB.ne 2 h2B (by omega)))
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), show 2 - 1 - 0 = 1 by omega, show 2 - 1 - 1 = 0 by omega] at hr
    rcases hr with ⟨-, h3⟩ | ⟨e, -⟩
    · exfalso
      exact hP.center_ne h3 (a := 0) (b := q + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by rw [he1, hs])
    · rw [e, hs]
  have hlast1 : ¬ Centred φ (x q) (φ (x (q + 1)) (x q)) := by
    intro h3
    exact absurd h1p.symm (hP.center_ne h3 (a := 1) (b := q + 1))
  -- `x q` is not a leaf of `x 0`
  have hqB : q ∉ B := by
    intro hqB
    have g1 := glue_paths (φ := φ) (x := x) (π := fun _ => 0) (π' := fun _ => q + 1)
      (StarPath.single _) (StarPath.single _)
      (fun i hi j hj => hP.ne) (by left; rw [he1]; exact he0)
      (fun h => by omega) (fun h => by omega)
    have g2 := glue_paths (π' := fun t => 1 + t) g1 (hP.up 1 (q - 1) (by omega))
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by
        rw [ite_eq_right (by omega)]; left; rw [hs, h1p]; exact hlast)
      (fun _ => by
        rw [ite_eq_left (by omega), ite_eq_right (by omega), he1, hs (x (q + 1)), h1p]
        exact hP.edge_ne hs)
      (fun _ => by
        rw [ite_eq_right (by omega), hs (x (q + 1)), h1p]
        exact hP.edge_ne hs)
    have hc := hB.ctr q hqB
    rcases close_index_path hs hN g2 (by omega) (s := 0) (s' := q + 1) (t' := q - 1) (t := q)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) with ⟨e, -⟩ | ⟨e, -⟩
    · exact hB.ne q hqB (by omega) (e.trans he1)
    · exact absurd e (hP.center_ne hc)
  -- `x 0, x q` has the colour of the first edge
  have h0q : φ (x 0) (x q) = φ (x 0) (x 1) := by
    obtain ⟨c1, c1ne⟩ := hAA q (by omega) le_rfl hqB
    have := hrotR (q - 1) (by omega) (by omega) c1 c1ne
    rw [show q - 1 + 1 = q by omega, show q - 1 + 2 = q + 1 by omega] at this
    exact this.resolve_right fun h3 => hlast1 h3.2
  -- the leaves of `x 0` propagate in steps of two
  have hstep : ∀ b ∈ B, 2 ≤ b → b + 2 ≤ q → b + 2 ∈ B := by
    intro b hb hb2 hbq
    by_contra hcon
    obtain ⟨c1, c1ne⟩ := hAA (b + 2) (by omega) hbq hcon
    rw [show b + 2 - 1 = b + 1 by omega] at c1 c1ne
    have g1 := glue_paths (φ := φ) (x := x) (π := fun _ => 0) (π' := fun t => q - t)
      (StarPath.single _)
      (hP.down hs q (q - b - 1) (by omega) (by omega))
      (fun i hi j hj => hP.ne) (by left; rw [Nat.sub_zero, h0q]; exact he0)
      (fun h => by omega)
      (fun _ => by
        rw [Nat.sub_zero, h0q]
        exact hP.edge_ne hs)
    have g2 := glue_paths (π' := fun _ => q + 1) g1 (StarPath.single _)
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by
        rw [ite_eq_right (by omega), show q - (0 + 1 + (q - b - 1) - (0 + 1)) = b + 1 by omega]
        right; rw [hs]; exact c1)
      (fun _ => by
        rw [ite_eq_right (show ¬ 0 + 1 + (q - b - 1) ≤ 0 by omega), ite_eq_right (by omega),
          show q - (0 + 1 + (q - b - 1) - (0 + 1)) = b + 1 by omega,
          show q - (0 + 1 + (q - b - 1) - 1 - (0 + 1)) = b + 2 by omega, hs (x (b + 1)) (x (q + 1))]
        exact (hP.center_ne c1).symm)
      (fun h => by omega)
    have g3 := glue_paths (π' := fun t => 1 + t) g2 (hP.up 1 (b - 1) (by omega))
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by
        rw [ite_eq_right (by omega)]; left; rw [hs, h1p]; exact hlast)
      (fun _ => by
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show q - (0 + 1 + (q - b - 1) + 1 + 0 - 1 - (0 + 1)) = b + 1 by omega, hs (x (b + 1)),
          hs (x (q + 1)) (x (1 + 0)), h1p]
        exact c1ne)
      (fun _ => by
        rw [ite_eq_right (by omega), hs (x (q + 1)), h1p]
        exact hP.edge_ne hs)
    have hc := hB.ctr b hb
    rcases close_index_path hs hN g3 (by omega) (s := 0) (s' := q) (t' := b - 1) (t := b)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) with ⟨e, -⟩ | ⟨e, -⟩
    · exact hB.ne b hb (by omega) (e.trans h0q)
    · exact absurd e (hP.center_ne hc)
  have heven : ∀ i, 2 * (i + 1) ≤ q → 2 * (i + 1) ∈ B := by
    intro i
    induction i with
    | zero => intro _; exact h2B
    | succ i ih =>
      intro hi
      have := hstep _ (ih (by omega)) (by omega) (by omega)
      convert this using 1
  have hq1B : q - 1 ∈ B := by
    have := heven ((q - 1) / 2 - 1) (by omega)
    convert this using 1; omega
  -- two paths from `x 1` to `x q`
  have r1 : φ (x 1) (x q) = φ (x 1) (x 2) := by
    have hc := hB.ctr _ hq1B
    have g1 := glue_paths (π := fun t => 1 + t) (π' := fun _ => 0) (hP.up 1 (q - 2) (by omega))
      (StarPath.single _)
      (fun i hi j hj => hP.ne)
      (by right; rw [show 1 + (q - 2) = q - 1 by omega, hs]; exact hc)
      (fun _ => by
        rw [show 1 + (q - 2) = q - 1 by omega, hs (x (q - 1)) (x 0)]
        exact (hP.center_ne hc).symm)
      (fun h => by omega)
    have g2 := glue_paths (π' := fun t => q + 1 - t) g1 (hP.down hs (q + 1) 1 (by omega) le_rfl)
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by rw [ite_eq_right (by omega), Nat.sub_zero]; left; rw [he1]; exact he0)
      (fun _ => by
        rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.sub_zero, he1,
          show 1 + (q - 2 + 1 + 0 - 1) = q - 1 by omega, hs (x (q - 1))]
        exact hB.ne _ hq1B (by omega))
      (fun _ => by
        rw [ite_eq_right (by omega), Nat.sub_zero, he1]
        exact hP.edge_ne hs)
    rcases close_index_path hs hN g2 (by omega) (s := 1) (s' := 2) (t' := q + 1) (t := q)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) with ⟨e, -⟩ | ⟨-, h3⟩
    · exact e
    · exact absurd h3 hlast1
  have r2 : φ (x 1) (x q) = φ (x (q + 1)) (x q) ∨ φ (x 1) (x q) = φ (x (q - 1)) (x q) := by
    have hc := hB.ctr _ h2B
    have g1 := glue_paths (φ := φ) (x := x) (π := fun _ => 1) (π' := fun _ => q + 1)
      (StarPath.single _) (StarPath.single _)
      (fun i hi j hj => hP.ne) (by right; rw [h1p]; exact hlast)
      (fun h => by omega) (fun h => by omega)
    have g2 := glue_paths (π' := fun _ => 0) g1 (StarPath.single _)
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by rw [ite_eq_right (by omega)]; right; rw [hs, he1]; exact he0)
      (fun _ => by
        rw [ite_eq_left (by omega), ite_eq_right (by omega), h1p, hs (x (q + 1)) (x 0), he1]
        exact hP.edge_ne hs)
      (fun h => by omega)
    have g3 := glue_paths (π' := fun t => 2 + t) g2 (hP.up 2 (q - 2) (by omega))
      (fun i hi j hj => hP.ne (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega))
      (by rw [ite_eq_right (by omega)]; exact Or.inl hc)
      (fun _ => by
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          hs (x (q + 1)) (x 0), he1]
        exact (hB.ne _ h2B (by omega)).symm)
      (fun _ => by
        rw [ite_eq_right (by omega)]
        exact hP.center_ne hc)
    rcases close_index_path hs hN g3 (by omega) (s := 1) (s' := q + 1) (t' := q - 1) (t := q)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) with ⟨e, -⟩ | ⟨e, -⟩
    · left; rw [e, h1p]
    · exact Or.inr e
  rw [r1] at r2
  rcases r2 with e | e
  · exact absurd e (hP.edge_ne hs)
  · exact absurd e (hP.edge_ne hs)

/-- A longest path of star-coloured edges has at most `q + 1` vertices. -/
private theorem Longest.le_of_noRainbow (h : Longest φ x p) : p ≤ q := by
  classical
  by_contra hcon
  have hp : q + 1 ≤ p := by omega
  have hexc : ∀ x : ℕ → V, Longest φ x p → Exceptional φ x p → False := by
    intro x h he
    rcases Nat.eq_or_lt_of_le hp with rfl | h1
    · exact Exceptional.short hs hq hN hd hD hdq h he
    · exact Exceptional.long hs hq hN hd hD hdq h1 h he
  obtain ⟨B, hBc, hB⟩ := h.leaves hs (by omega) (hD _)
  obtain ⟨A, hAc, hA⟩ := (h.rev hs).leaves hs (by omega) (hD _)
  -- pigeonhole: some pair of leaves has complementary residues
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ A, ∃ b ∈ B, a + b ≡ p + 1 [MOD q] := by
    by_contra hno
    push Not at hno
    have := LeafIndices.card_add_le hs hq hN h.1 hA (C := B)
      (fun b hb b' hb' e => LeafIndices.eq_of_modEq hs hq hN h.1 hB hb hb' e)
      fun b hb a ha => hno a ha b hb
    omega
  rcases Longest.pair hs hq hN hd hD hdq hp h hB hA ha hb hab with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact hexc x h h1
  · exact hexc _ (h.rev hs) h1

end

end

/-! ### The island spanned by a longest star path -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ} {x : ℕ → V}

/-- A set of vertices containing every star edge that meets it. -/
private def StarClosed (φ : V → V → K) (I : Finset V) : Prop :=
  ∀ v ∈ I, ∀ u, u ≠ v → StarEdge φ v u → u ∈ I

/-- All edges of colour `κ` leave `I`. -/
private def CutColor (φ : V → V → K) (I : Finset V) (κ : K) : Prop :=
  ∀ a b, a ≠ b → φ a b = κ → (a ∈ I ↔ b ∉ I)

/-- The vertices of a longest star path with at most `q + 1` vertices form an island: no star edge
leaves this set. -/
private theorem Longest.island (hs : ∀ a b, φ a b = φ b a) (h : Longest φ x p) (hp : p ≤ q)
    (hd : 2 ≤ d) (hdq : q + 1 ≤ 2 * d) (hD : ∀ v, HasStarColors φ d v) :
    ∃ I : Finset V, I.Nonempty ∧ I.card ≤ q + 1 ∧ StarClosed φ I := by
  classical
  obtain ⟨B, hBc, hB⟩ := h.leaves hs (by omega) (hD _)
  obtain ⟨A, hAc, hA⟩ := (h.rev hs).leaves hs (by omega) (hD _)
  have hp2 : 2 ≤ p := by
    have : B ⊆ Finset.Icc 1 p := fun b hb => Finset.mem_Icc.2 ⟨hB.pos b hb, hB.le b hb⟩
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this; omega
  -- a crossing pair of leaves
  obtain ⟨b, hb, a, ha, hab⟩ : ∃ b ∈ B, ∃ a ∈ A, a + b = p + 1 := by
    by_contra hno
    push Not at hno
    have hinj : Set.InjOn (fun a => p + 1 - a) A := by
      intro a ha a' ha' e
      have h1 := hA.le a ha
      have h2 := hA.le a' ha'
      dsimp only at e; omega
    have hdis : Disjoint B (A.image fun a => p + 1 - a) := by
      rw [Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr'
      have h1 := hA.le a ha
      exact hno _ hr a ha (by omega)
    have hsub : B ∪ (A.image fun a => p + 1 - a) ⊆ Finset.Icc 1 p := by
      intro r hr
      rw [Finset.mem_union, Finset.mem_image] at hr
      rw [Finset.mem_Icc]
      rcases hr with hr | ⟨a, ha, rfl⟩
      · exact ⟨hB.pos r hr, hB.le r hr⟩
      · have h1 := hA.le a ha
        have h2 := hA.pos a ha
        omega
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
    omega
  have hac := hA.ctr a ha
  have hane := hA.ne a ha
  have ha1 := hA.pos a ha
  have hb1 := hB.pos b hb
  have hbp := hB.le b hb
  simp only [Nat.sub_zero] at hac hane
  -- a star cycle through all vertices of the path
  let w : ℕ → V := fun i => x (if i < b then b - 1 - i else i)
  have hw : Longest φ w p := by
    refine ⟨?_, h.2⟩
    rcases Nat.lt_or_ge b 2 with h3 | h3
    · have : w = x := by funext i; simp only [w]; congr 1; split_ifs <;> omega
      rw [this]; exact h.1
    · exact h.1.rotate hs h3 hbp (hB.ctr b hb) (hB.ne b hb (by omega))
  have hw0 : w 0 = x (p - a) := by simp only [w]; congr 1; split_ifs <;> omega
  have hwp : w p = x p := by simp only [w]; congr 1; split_ifs <;> omega
  have hC : StarCycle φ w p := by
    refine ⟨hw.1, hp2, ?_, ?_, ?_⟩
    · rw [hw0, hwp]; right; rw [hs]; exact hac
    · intro e
      have h4 : w 1 ≠ w p := hw.1.ne (by omega) le_rfl (by omega)
      have h5 : w 0 ≠ w p := hw.1.ne (by omega) le_rfl (by omega)
      have h6 : w 0 ≠ w 1 := hw.1.ne (by omega) (by omega) (by omega)
      rw [← hwp, ← hw0, hs] at hac
      exact hac.elim e.symm h6 h5 h4
    · intro e
      rcases Nat.lt_or_ge a 2 with h4 | h4
      · -- then `b = p`, and the leaf `x 0` of the last edge
        have h5 : b = p := by omega
        have h6 : w (p - 1) = x 0 := by simp only [w]; congr 1; split_ifs <;> omega
        rw [h6, hw0, hwp] at e
        have h7 := hB.ctr b hb
        rw [h5, ← e] at h7
        exact h7.elim rfl h.1.ne h.1.ne h.1.ne
      · have h6 : w (p - 1) = x (p - 1) := by simp only [w]; congr 1; split_ifs <;> omega
        rw [h6, hw0, hwp, hs, hs (x (p - 1))] at e
        exact hane (by omega) e
  refine ⟨(Finset.range (p + 1)).image x, ⟨x 0, Finset.mem_image_of_mem x (by simp)⟩,
    Finset.card_image_le.trans (by simp; omega), ?_⟩
  intro v hv u hu hst
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
  rw [Finset.mem_range] at hj
  have hZ := hC.cyclicPath hs
  have hmem : ∀ i : ℤ, cyclicSeq w p i ∈ (Finset.range (p + 1)).image x := by
    intro i
    obtain ⟨n, hn, -, hn'⟩ := cyclicSeq_exists w p i
    have := (hn' 0).1 (by omega)
    rw [Nat.cast_zero, add_zero, add_zero] at this
    rw [this]
    exact Finset.mem_image_of_mem x (by rw [Finset.mem_range]; split_ifs <;> omega)
  let n : ℕ := if j < b then b - 1 - j else j
  have hn : n ≤ p := by simp only [n]; split_ifs <;> omega
  have hvn : cyclicSeq w p n = x j := by
    rw [cyclicSeq_natCast _ hn]; simp only [w, n]; congr 1; split_ifs <;> omega
  -- leave `x j` along the cycle in the direction of a colour different from that of `x j, u`
  by_cases hcol : φ (x j) u = φ (cyclicSeq w p n) (cyclicSeq w p (n + 1))
  · have hM : Longest φ (fun t : ℕ => cyclicSeq w p (-(-(n : ℤ) + t))) p :=
      ⟨(hZ.mirror hs).sub (-n) le_rfl, h.2⟩
    have h0 : cyclicSeq w p (-(-(n : ℤ) + (0 : ℕ))) = x j := by
      rw [← hvn, Nat.cast_zero, add_zero, neg_neg]
    have h1 : cyclicSeq w p (-(-(n : ℤ) + (1 : ℕ))) = cyclicSeq w p (n - 1) := by
      rw [show -(-(n : ℤ) + (1 : ℕ)) = n - 1 by omega]
    obtain ⟨c, -, -, hc⟩ := hM.mem hs (u := u) (by rw [h0]; exact hu) (by rw [h0]; exact hst) (by
      rw [h0, h1, hcol, ← hvn]
      have := hZ.loc (n - 1)
      rw [show (n : ℤ) - 1 + 1 = n by ring, show (n : ℤ) - 1 + 2 = n + 1 by ring] at this
      rw [hs (cyclicSeq w p n) (cyclicSeq w p (n - 1))]; exact this.symm)
    rw [← hc]; exact hmem _
  · have hM : Longest φ (fun t : ℕ => cyclicSeq w p ((n : ℤ) + t)) p := ⟨hZ.sub n le_rfl, h.2⟩
    have h0 : cyclicSeq w p ((n : ℤ) + (0 : ℕ)) = x j := by rw [← hvn, Nat.cast_zero, add_zero]
    have h1 : cyclicSeq w p ((n : ℤ) + (1 : ℕ)) = cyclicSeq w p (n + 1) := by congr 1
    obtain ⟨c, -, -, hc⟩ := hM.mem hs (u := u) (by rw [h0]; exact hu) (by rw [h0]; exact hst) (by
      rw [h0, h1, ← hvn]; rw [← hvn] at hcol; exact hcol)
    rw [← hc]; exact hmem _

end

/-! ### Paths inside and outside an island -/

section

variable {V K : Type*} {φ : V → V → K} {q p d L : ℕ} {w : ℕ → V}

/-- A star path each of whose edges is centred at its first vertex. -/
private structure ForwardPath (φ : V → V → K) (w : ℕ → V) (L : ℕ) : Prop where
  inj : ∀ i ≤ L, ∀ j ≤ L, w i = w j → i = j
  ctr : ∀ i < L, Centred φ (w i) (φ (w i) (w (i + 1)))

/-- Such a path is a star path. -/
private theorem ForwardPath.pth (h : ForwardPath φ w L) : StarPath φ w L := by
  have hne : ∀ {i j : ℕ}, (_ : i ≤ L := by omega) → (_ : j ≤ L := by omega) →
      (_ : i ≠ j := by omega) → w i ≠ w j := fun hi hj hij e => hij (h.inj _ hi _ hj e)
  refine ⟨h.inj, fun i hi => Or.inl (h.ctr i hi), fun i hi e => ?_⟩
  exact (h.ctr i (by omega)).elim e.symm hne hne hne

/-- Extending a star path by one vertex. -/
private theorem StarPath.snoc (h : StarPath φ w L) {v : V} (hv : ∀ i ≤ L, w i ≠ v)
    (hst : StarEdge φ (w L) v) (hc : 1 ≤ L → φ (w (L - 1)) (w L) ≠ φ (w L) v) :
    StarPath φ (fun i => if i ≤ L then w i else v) (L + 1) := by
  constructor
  · intro i hi j hj e
    split_ifs at e with h1 h2 h2
    · exact h.inj i h1 j h2 e
    · exact absurd e (hv i h1)
    · exact absurd e.symm (hv j h2)
    · omega
  · intro i hi
    rcases Nat.lt_or_ge i L with h1 | h1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.star i h1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), show i = L by omega]; exact hst
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) L with h1 | h1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.loc i h1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      have := hc (by omega)
      rwa [show L - 1 = i by omega, show L = i + 1 by omega] at this

/-- Extending such a path by a leaf of its last vertex. -/
private theorem ForwardPath.snoc (h : ForwardPath φ w L) {v : V} (hv : ∀ i ≤ L, w i ≠ v)
    (hc : Centred φ (w L) (φ (w L) v)) :
    ForwardPath φ (fun i => if i ≤ L then w i else v) (L + 1) := by
  constructor
  · intro i hi j hj e
    split_ifs at e with h1 h2 h2
    · exact h.inj i h1 j h2 e
    · exact absurd e (hv i h1)
    · exact absurd e.symm (hv j h2)
    · omega
  · intro i hi
    rcases Nat.lt_or_ge i L with h1 | h1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h.ctr i h1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), show i = L by omega]; exact hc

/-- Greedy choice: inside a region closed under leaves, a path as above with `r` edges starts at any
vertex outside `T` and avoids `T`, as long as `r + T.card ≤ d`. -/
private theorem exists_forwardPath (hD : ∀ v, HasStarColors φ d v) {S : V → Prop}
    (hS : ∀ v, S v → ∀ u, u ≠ v → Centred φ v (φ v u) → S u) (T : Finset V) {v : V} (hv : S v)
    (hvT : v ∉ T) :
    ∀ r, r + T.card ≤ d → ∃ w, ForwardPath φ w r ∧ w 0 = v ∧ ∀ i ≤ r, S (w i) ∧ w i ∉ T := by
  classical
  intro r
  induction r with
  | zero =>
    exact fun _ => ⟨fun _ => v, ⟨fun i hi j hj _ => by omega, fun i hi => by omega⟩, rfl,
      fun _ _ => ⟨hv, hvT⟩⟩
  | succ r ih =>
    intro hr
    obtain ⟨w, hw, hw0, hw1⟩ := ih (by omega)
    obtain ⟨F, hF, hF1, -⟩ := hD (w r)
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ F, s ∉ (Finset.range r).image w ∪ T := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (show F ⊆ _ from hcon)
      have h2 := Finset.card_union_le ((Finset.range r).image w) T
      have h3 := Finset.card_image_le (s := Finset.range r) (f := w)
      rw [Finset.card_range] at h3
      omega
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
      not_and] at hs'
    have hne : ∀ i ≤ r, w i ≠ s := by
      intro i hi
      rcases Nat.lt_or_ge i r with h1 | h1
      · exact hs'.1 i h1
      · rw [show i = r by omega]; exact ((hF1 s hs).1).symm
    refine ⟨_, hw.snoc hne (hF1 s hs).2, by simpa using hw0, fun i hi => ?_⟩
    split_ifs with h1
    · exact hw1 i h1
    · exact ⟨hS _ (hw1 r le_rfl).1 s (hF1 s hs).1 (hF1 s hs).2, hs'.2⟩

/-- Two vertices of an island are joined inside it by a star path with at least `d` and at most `q`
vertices. -/
private theorem exists_islandPath (hs : ∀ a b, φ a b = φ b a) (hD : ∀ v, HasStarColors φ d v)
    {I : Finset V} (hI : StarClosed φ I) (hIc : I.card ≤ q + 1) (hq2 : 2 ≤ q) (hd : 2 ≤ d)
    (hdq : q + 1 ≤ 2 * d) {u u' : V} (hu : u ∈ I) (hu' : u' ∈ I) (hne : u ≠ u') :
    ∃ w L, StarPath φ w L ∧ w 0 = u ∧ w L = u' ∧ d ≤ L + 1 ∧ 1 ≤ L ∧ L + 1 ≤ q ∧
      ∀ i ≤ L, w i ∈ I := by
  classical
  let P : ℕ → Prop := fun t => ∃ w, ForwardPath φ w t ∧ w 0 = u ∧ ∀ i ≤ t, w i ∈ I ∧ w i ≠ u'
  have hP0 : P 0 := ⟨fun _ => u, ⟨fun i hi j hj _ => by omega, fun i hi => by omega⟩, rfl,
    fun _ _ => ⟨hu, hne⟩⟩
  have hleaf : ∀ v ∈ I, ∀ s, s ≠ v → Centred φ v (φ v s) → s ∈ I := fun v hv s hs1 hs2 =>
    hI v hv s hs1 (Or.inl hs2)
  set t := Nat.findGreatest P (q - 2) with ht
  obtain ⟨w, hw, hw0, hw1⟩ : P t := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have htq : t ≤ q - 2 := Nat.findGreatest_le _
  have htmax : ∀ k, t < k → k ≤ q - 2 → ¬ P k := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  obtain ⟨F', hF', hF1', -⟩ := hD u'
  -- extend an initial segment of `w` by `u'`
  have hext : ∀ j ≤ t, w j ∈ F' → d ≤ j + 2 → ∃ w L, StarPath φ w L ∧ w 0 = u ∧ w L = u' ∧
      d ≤ L + 1 ∧ 1 ≤ L ∧ L + 1 ≤ q ∧ ∀ i ≤ L, w i ∈ I := by
    intro j hj hjF hdj
    have hc := (hF1' _ hjF).2
    refine ⟨_, j + 1, (hw.pth.mono hj).snoc (fun i hi => (hw1 i (by omega)).2)
      (Or.inr (by rw [hs]; exact hc)) (fun h1 e => ?_), by simpa using hw0, by simp, by omega,
      by omega, by omega, fun i hi => ?_⟩
    · rw [hs (w j) u'] at e
      exact hc.elim e hw.pth.ne (hw1 _ (by omega)).2 (hw1 _ (by omega)).2
    · split_ifs with h1
      · exact (hw1 i (by omega)).1
      · exact hu'
  rcases Nat.lt_or_ge t (q - 2) with h1 | h1
  · -- `w` cannot be extended
    obtain ⟨F, hF, hF1, -⟩ := hD (w t)
    have hsub : ∀ s ∈ F, s = u' ∨ ∃ j < t, w j = s := by
      intro s hsF
      by_contra hcon
      push Not at hcon
      refine htmax (t + 1) (by omega) (by omega) ⟨_, hw.snoc (v := s) ?_ (hF1 s hsF).2,
        by simpa using hw0, fun i hi => ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i t with h2 | h2
        · exact hcon.2 i h2
        · rw [show i = t by omega]; exact (hF1 s hsF).1.symm
      · split_ifs with h2
        · exact hw1 i h2
        · exact ⟨hleaf _ (hw1 t le_rfl).1 s (hF1 s hsF).1 (hF1 s hsF).2, hcon.1⟩
    by_cases huF : u' ∈ F
    · have hdt : d ≤ t + 1 := by
        have h2 : F ⊆ insert u' ((Finset.range t).image w) := by
          intro s hsF
          rw [Finset.mem_insert, Finset.mem_image]
          rcases hsub s hsF with h3 | ⟨j, hj, h3⟩
          · exact Or.inl h3
          · exact Or.inr ⟨j, by simpa using hj, h3⟩
        have h3 := Finset.card_le_card h2
        have h4 := Finset.card_insert_le u' ((Finset.range t).image w)
        have h5 := Finset.card_image_le (s := Finset.range t) (f := w)
        rw [Finset.card_range] at h5
        omega
      have hc := (hF1 _ huF).2
      refine ⟨_, t + 1, hw.pth.snoc (fun i hi => (hw1 i hi).2) (Or.inl hc) (fun h2 e => ?_),
        by simpa using hw0, by simp, by omega, by omega, by omega, fun i hi => ?_⟩
      · have h3 := hw.ctr (t - 1) (by omega)
        rw [show t - 1 + 1 = t by omega] at h3
        exact h3.elim e.symm (hw1 t le_rfl).2 hw.pth.ne (hw1 _ (by omega)).2.symm
      · split_ifs with h2
        · exact (hw1 i h2).1
        · exact hu'
    · -- rotate the end of `w`
      have hsub' : ∀ s ∈ F, ∃ j < t, w j = s := fun s hsF =>
        (hsub s hsF).resolve_left (fun e => huF (e ▸ hsF))
      let J := (Finset.range t).filter fun j => w j ∈ F
      have hJ : F.card ≤ J.card := by
        have h2 : F ⊆ J.image w := by
          intro s hsF
          obtain ⟨j, hj, rfl⟩ := hsub' s hsF
          exact Finset.mem_image_of_mem w (Finset.mem_filter.2 ⟨by simpa using hj, hsF⟩)
        exact (Finset.card_le_card h2).trans Finset.card_image_le
      have hdt : d ≤ t := by
        have : J.card ≤ t := (Finset.card_filter_le _ _).trans (by simp)
        omega
      obtain ⟨j, hj, hjF, hjF'⟩ : ∃ j < t, w j ∈ F ∧ w (j + 1) ∈ F' := by
        by_contra hcon
        push Not at hcon
        have hU : (J.image fun j => w (j + 1)).card = J.card := by
          apply Finset.card_image_of_injOn
          intro a ha b hb e
          have ha := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
          have hb := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
          rw [Finset.mem_range] at ha hb
          have := hw.inj _ (by omega) _ (by omega) e
          omega
        have hdis : Disjoint (J.image fun j => w (j + 1)) F' := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs1
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
          exact hcon j (by simpa using h2) h3 hs2
        have hsub2 : (J.image fun j => w (j + 1)) ∪ F' ⊆ I.erase u' := by
          intro s hs1
          rw [Finset.mem_erase]
          rcases Finset.mem_union.1 hs1 with hs1 | hs1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs1
            have h2 := (Finset.mem_filter.1 hj).1
            rw [Finset.mem_range] at h2
            exact ⟨(hw1 _ (by omega)).2, (hw1 _ (by omega)).1⟩
          · exact ⟨(hF1' s hs1).1, hleaf u' hu' s (hF1' s hs1).1 (hF1' s hs1).2⟩
        have h2 := Finset.card_le_card hsub2
        rw [Finset.card_union_of_disjoint hdis, hU, Finset.card_erase_of_mem hu'] at h2
        omega
      have hc := (hF1 _ hjF).2
      have hc' := (hF1' _ hjF').2
      have hwP := hw.pth
      have hR : StarPath φ (fun i => w (if i ≤ j then i else t + j + 1 - i)) t := by
        constructor
        · intro a ha b hb e
          have := hw.inj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) e
          split_ifs at this <;> omega
        · intro i hi
          rcases lt_trichotomy i j with h2 | rfl | h2
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hwP.star i (by omega)
          · rw [ite_eq_left (by omega), ite_eq_right (by omega),
              show t + i + 1 - (i + 1) = t by omega]
            right; rw [hs]; exact hc
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            exact hwP.edge hs
        · intro i hi
          rcases lt_trichotomy (i + 1) j with h2 | h2 | h2
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
            exact hwP.loc i (by omega)
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              show t + j + 1 - (i + 2) = t by omega, h2, hs (w j) (w t)]
            exact (hwP.center_ne hc).symm
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2) with h3 | h3
            · subst h3
              rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                show t + j + 1 - (j + 1) = t by omega, show t + j + 1 - (j + 2) = t - 1 by omega]
              have h4 := hw.ctr (t - 1) (by omega)
              rw [show t - 1 + 1 = t by omega] at h4
              intro e
              rw [hs (w t)] at e
              exact h4.elim e hw.pth.ne hw.pth.ne hw.pth.ne
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              exact hwP.edge_ne hs
      have hend : w (if t ≤ j then t else t + j + 1 - t) = w (j + 1) := by
        rw [ite_eq_right (by omega)]; congr 1; omega
      refine ⟨_, t + 1, hR.snoc (v := u') (fun i hi => (hw1 _ (by split_ifs <;> omega)).2) ?_
        (fun h2 e => ?_), ?_, by simp, by omega, by omega, by omega, fun i hi => ?_⟩
      · rw [hend]; right; rw [hs]; exact hc'
      · rw [hend, hs (w (j + 1)) u'] at e
        refine hc'.elim e (hw.pth.ne ?_ ?_ ?_) (hw1 _ ?_).2 (hw1 _ ?_).2 <;>
          first | omega | (split_ifs <;> omega)
      · simpa using hw0
      · split_ifs with h2 h3
        · exact (hw1 i (by omega)).1
        · exact (hw1 _ (by omega)).1
        · exact hu'
  · -- `w` covers almost all of the island
    have hex : ∃ j ≤ t, d ≤ j + 2 ∧ w j ∈ F' := by
      by_contra hcon
      push Not at hcon
      let W := (Finset.range (t + 1)).image w
      have hW : W.card = t + 1 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb e
        have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
        have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
        exact hw.inj a (by omega) b (by omega) e
      have hWI : W ⊆ I.erase u' := by
        intro s hs1
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs1
        rw [Finset.mem_range] at hj
        exact Finset.mem_erase.2 ⟨(hw1 j (by omega)).2, (hw1 j (by omega)).1⟩
      have h2 : F' ⊆ (Finset.range (d - 2)).image w ∪ (I.erase u' \ W) := by
        intro s hs1
        have hsI : s ∈ I.erase u' :=
          Finset.mem_erase.2 ⟨(hF1' s hs1).1, hleaf u' hu' s (hF1' s hs1).1 (hF1' s hs1).2⟩
        rw [Finset.mem_union]
        by_cases hsW : s ∈ W
        · left
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hsW
          rw [Finset.mem_range] at hj
          refine Finset.mem_image_of_mem w ?_
          rw [Finset.mem_range]
          by_contra h3
          exact hcon j (by omega) (by omega) hs1
        · right; exact Finset.mem_sdiff.2 ⟨hsI, hsW⟩
      have h3 := Finset.card_le_card h2
      have h4 := Finset.card_union_le ((Finset.range (d - 2)).image w) (I.erase u' \ W)
      have h5 := Finset.card_image_le (s := Finset.range (d - 2)) (f := w)
      rw [Finset.card_range] at h5
      rw [Finset.card_sdiff_of_subset hWI, Finset.card_erase_of_mem hu', hW] at h4
      omega
    obtain ⟨j, hj, hdj, hjF⟩ := hex
    exact hext j hj hjF hdj

end

/-! ### A rainbow cycle through an island -/

section

variable {V K : Type*} {φ : V → V → K} {q p d : ℕ}

/-- A star path inside an island and a rainbow path outside it cannot be closed to a cycle on
`q + 2` vertices by two edges whose colours differ from each other and from those of the outer
path. -/
private theorem not_joined (hs : ∀ a b, φ a b = φ b a) (hN : NoRainbow φ (q + 2)) {I : Finset V}
    (hI : StarClosed φ I) {ω τ : ℕ → V} {ℓ r : ℕ} (hω : StarPath φ ω ℓ) (hωI : ∀ i ≤ ℓ, ω i ∈ I)
    (hτ : ∀ i ≤ r, ∀ j ≤ r, τ i = τ j → i = j) (hτI : ∀ i ≤ r, τ i ∉ I) (hlr : ℓ + r = q)
    (hττ : ∀ i j, i < j → j < r → φ (τ i) (τ (i + 1)) ≠ φ (τ j) (τ (j + 1)))
    (h1 : ∀ i < r, φ (τ i) (τ (i + 1)) ≠ φ (ω ℓ) (τ 0))
    (h2 : ∀ i < r, φ (τ i) (τ (i + 1)) ≠ φ (τ r) (ω 0)) (h12 : φ (ω ℓ) (τ 0) ≠ φ (τ r) (ω 0)) :
    False := by
  have hne : ∀ a ∈ I, ∀ b, b ∉ I → a ≠ b := fun a ha b hb e => hb (e ▸ ha)
  -- star colours inside the island differ from those of the other edges
  have hstar : ∀ i < ℓ, ∃ c ∈ I, Centred φ c (φ (ω i) (ω (i + 1))) := by
    intro i hi
    rcases hω.star i hi with h | h
    · exact ⟨_, hωI i (by omega), h⟩
    · exact ⟨_, hωI (i + 1) (by omega), h⟩
  have hcross : ∀ i < ℓ, ∀ a ∈ I, ∀ b, b ∉ I → φ (ω i) (ω (i + 1)) ≠ φ a b := by
    intro i hi a ha b hb e
    obtain ⟨c, hc, hctr⟩ := hstar i hi
    rcases hctr a b (hne a ha b hb) e.symm with rfl | rfl
    · exact hb (hI a ha b (hne a ha b hb).symm (Or.inl (e ▸ hctr)))
    · exact hb hc
  have hout : ∀ i < ℓ, ∀ a b, a ∉ I → b ∉ I → a ≠ b → φ (ω i) (ω (i + 1)) ≠ φ a b := by
    intro i hi a b ha hb hab e
    obtain ⟨c, hc, hctr⟩ := hstar i hi
    rcases hctr a b hab e.symm with rfl | rfl
    · exact ha hc
    · exact hb hc
  let W : ℕ → V := fun i => if i ≤ ℓ then ω i else τ (i - (ℓ + 1))
  have hWω : ∀ i ≤ ℓ, W i = ω i := fun i hi => ite_eq_left hi
  have hWτ : ∀ i, W (ℓ + 1 + i) = τ i := fun i => by
    simp only [W]; rw [ite_eq_right (by omega)]; congr 1; omega
  obtain ⟨i, j, hij, hj, e⟩ := hN W (by
    intro i hi j hj e
    simp only [W] at e
    split_ifs at e with h3 h4 h4
    · exact hω.inj i h3 j h4 e
    · exact absurd e (hne _ (hωI i h3) _ (hτI _ (by omega)))
    · exact absurd e.symm (hne _ (hωI j h4) _ (hτI _ (by omega)))
    · have := hτ _ (by omega) _ (by omega) e; omega)
  -- the colours of the edges of the cycle
  have e1 : ∀ i < ℓ, φ (W i) (W ((i + 1) % (q + 2))) = φ (ω i) (ω (i + 1)) := by
    intro i hi
    rw [Nat.mod_eq_of_lt (by omega), hWω i (by omega), hWω (i + 1) (by omega)]
  have e2 : φ (W ℓ) (W ((ℓ + 1) % (q + 2))) = φ (ω ℓ) (τ 0) := by
    rw [Nat.mod_eq_of_lt (by omega), hWω ℓ le_rfl]
    have := hWτ 0; rw [add_zero] at this; rw [this]
  have e3 : ∀ i < r, φ (W (ℓ + 1 + i)) (W ((ℓ + 1 + i + 1) % (q + 2))) = φ (τ i) (τ (i + 1)) := by
    intro i hi
    rw [Nat.mod_eq_of_lt (by omega), hWτ i, add_assoc, hWτ (i + 1)]
  have e4 : φ (W (ℓ + 1 + r)) (W ((ℓ + 1 + r + 1) % (q + 2))) = φ (τ r) (ω 0) := by
    rw [show ℓ + 1 + r + 1 = q + 2 by omega, Nat.mod_self, hWτ r, hWω 0 (by omega)]
  have h0 := hωI 0 (by omega)
  have hl := hωI ℓ le_rfl
  have ht0 := hτI 0 (by omega)
  have htr := hτI r le_rfl
  have hτne : ∀ i < r, τ i ≠ τ (i + 1) := fun i hi e => by
    have := hτ i (by omega) (i + 1) (by omega) e; omega
  -- the position of the first edge
  rcases lt_trichotomy i ℓ with hi | rfl | hi
  · rw [e1 i hi] at e
    rcases lt_trichotomy j ℓ with hj' | rfl | hj'
    · rw [e1 j hj'] at e; exact hω.edge_injective hij hj' e
    · rw [e2] at e; exact hcross i hi _ hl _ ht0 e
    · obtain ⟨j, rfl⟩ : ∃ j', j = ℓ + 1 + j' := ⟨j - (ℓ + 1), by omega⟩
      rcases Nat.lt_or_ge j r with h3 | h3
      · rw [e3 j h3] at e
        exact hout i hi _ _ (hτI j (by omega)) (hτI (j + 1) (by omega)) (hτne j h3) e
      · obtain rfl : j = r := by omega
        rw [e4, hs (τ j)] at e; exact hcross i hi _ h0 _ htr e
  · rw [e2] at e
    obtain ⟨j, rfl⟩ : ∃ j', j = i + 1 + j' := ⟨j - (i + 1), by omega⟩
    rcases Nat.lt_or_ge j r with h3 | h3
    · rw [e3 j h3] at e; exact h1 j h3 e.symm
    · obtain rfl : j = r := by omega
      rw [e4] at e; exact h12 e
  · obtain ⟨i, rfl⟩ : ∃ i', i = ℓ + 1 + i' := ⟨i - (ℓ + 1), by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = ℓ + 1 + j' := ⟨j - (ℓ + 1), by omega⟩
    rw [e3 i (by omega)] at e
    rcases Nat.lt_or_ge j r with h3 | h3
    · rw [e3 j h3] at e; exact hττ i j (by omega) h3 e
    · obtain rfl : j = r := by omega
      rw [e4] at e; exact h2 i (by omega) e

section
variable (hs : ∀ a b, φ a b = φ b a) (hN : NoRainbow φ (q + 2)) (hD : ∀ v, HasStarColors φ d v)
  {I : Finset V} (hI : StarClosed φ I) (hIc : I.card ≤ q + 1) (hq2 : 2 ≤ q) (hd : 2 ≤ d)
  (hdq : q + 1 ≤ 2 * d)
include hs hN hD hI hIc hq2 hd hdq

/-- If the colour of `a b` occurs only across the cut around an island, then every other vertex `a'`
of the island has an edge `a' b'` of that colour with `b' ≠ b`. -/
private theorem cutColor_spread {a a' b : V} (ha : a ∈ I) (ha' : a' ∈ I) (haa : a ≠ a') (hb : b ∉ I)
    (hO : CutColor φ I (φ a b)) : ∃ b', b' ∉ I ∧ b' ≠ b ∧ φ a' b' = φ a b := by
  obtain ⟨ω, ℓ, hω, hω0, hωl, h1, h2, h3, hωI⟩ :=
    exists_islandPath hs hD hI hIc hq2 hd hdq ha' ha haa.symm
  have hS : ∀ v, v ∉ I → ∀ u, u ≠ v → Centred φ v (φ v u) → u ∉ I := by
    intro v hv u hu hc huI
    exact hv (hI u huI v hu.symm (Or.inr (by rw [hs]; exact hc)))
  obtain ⟨σ, hσ, hσ0, hσI⟩ := exists_forwardPath hD (S := fun v => v ∉ I) hS ∅ hb (by simp) (q - ℓ)
    (by simp; omega)
  have hσI : ∀ i ≤ q - ℓ, σ i ∉ I := fun i hi => (hσI i hi).1
  by_contra hcon
  push Not at hcon
  refine not_joined hs hN hI hω hωI hσ.inj hσI (by omega)
    (fun i j hij hj => hσ.pth.edge_injective hij hj)
    (fun i hi e => ?_) (fun i hi e => ?_) (fun e => ?_)
  · rw [hωl, hσ0] at e
    have := hO _ _ hσ.pth.ne e
    exact hσI i (by omega) (this.2 (hσI (i + 1) (by omega)))
  · have hr : σ (q - ℓ) ≠ ω 0 := fun e => hσI _ le_rfl (e ▸ hωI 0 (by omega))
    rcases hσ.ctr i hi _ _ hr e.symm with h | h
    · exact absurd h.symm hσ.pth.ne
    · exact hσI i (by omega) (h ▸ hωI 0 (by omega))
  · rw [hωl, hσ0, hω0, hs (σ _)] at e
    exact hcon (σ (q - ℓ)) (hσI _ le_rfl) (hσ0 ▸ hσ.pth.ne le_rfl (by omega) (by omega)) e.symm

/-- Two different colours that occur only across the cut around an island have no two disjoint
edges. -/
private theorem cutColor_not_disjoint {a a' b b' : V} (ha : a ∈ I) (ha' : a' ∈ I) (haa : a ≠ a')
    (hb : b ∉ I) (hb' : b' ∉ I) (hbb : b ≠ b') (hO : CutColor φ I (φ a b))
    (hO' : CutColor φ I (φ a' b')) (hne : φ a b ≠ φ a' b') : False := by
  obtain ⟨ω, ℓ, hω, hω0, hωl, h1, h2, h3, hωI⟩ :=
    exists_islandPath hs hD hI hIc hq2 hd hdq ha ha' haa
  have hS : ∀ v, v ∉ I → ∀ u, u ≠ v → Centred φ v (φ v u) → u ∉ I := by
    intro v hv u hu hc huI
    exact hv (hI u huI v hu.symm (Or.inr (by rw [hs]; exact hc)))
  obtain ⟨σ, hσ, hσ0, hσI'⟩ := exists_forwardPath hD (S := fun v => v ∉ I) hS {b'} hb
    (by simpa using hbb)
    (q - 1 - ℓ) (by simp; omega)
  have hσI : ∀ i ≤ q - 1 - ℓ, σ i ∉ I := fun i hi => (hσI' i hi).1
  have hσb : ∀ i ≤ q - 1 - ℓ, σ i ≠ b' := fun i hi => by simpa using (hσI' i hi).2
  let τ : ℕ → V := fun i => if i = 0 then b' else σ (q - ℓ - i)
  have hτ0 : τ 0 = b' := by simp [τ]
  have hτs : ∀ i, 1 ≤ i → τ i = σ (q - ℓ - i) := fun i hi => ite_eq_right (by omega)
  have hτI : ∀ i ≤ q - ℓ, τ i ∉ I := by
    intro i hi
    simp only [τ]; split_ifs with h4
    · exact hb'
    · exact hσI _ (by omega)
  have hτinj : ∀ i ≤ q - ℓ, ∀ j ≤ q - ℓ, τ i = τ j → i = j := by
    intro i hi j hj e
    simp only [τ] at e
    split_ifs at e with h4 h5 h5
    · omega
    · exact absurd e.symm (hσb _ (by omega))
    · exact absurd e (hσb _ (by omega))
    · have := hσ.inj _ (by omega) _ (by omega) e; omega
  have hτout : ∀ κ, CutColor φ I κ → ∀ i < q - ℓ, φ (τ i) (τ (i + 1)) ≠ κ := by
    intro κ hκ i hi e
    have := hκ _ _ (fun e => by have := hτinj i (by omega) (i + 1) (by omega) e; omega) e
    exact hτI i (by omega) (this.2 (hτI (i + 1) (by omega)))
  refine not_joined hs hN hI hω hωI hτinj hτI (by omega) (fun i j hij hj => ?_) (fun i hi => ?_)
    (fun i hi => ?_) (fun e => ?_)
  · rw [hτs j (by omega), hτs (j + 1) (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hτ0, hτs 1 le_rfl]
      intro e
      have hc := hσ.ctr (q - ℓ - (j + 1)) (by omega)
      rw [show q - ℓ - (j + 1) + 1 = q - ℓ - j by omega, hs (σ (q - ℓ - (j + 1)))] at hc
      rcases hc _ _ (hσb _ (by omega)).symm e with h4 | h4
      · exact hσb _ (by omega) h4.symm
      · exact absurd h4 hσ.pth.ne
    · rw [hτs i h0, hτs (i + 1) (by omega)]
      exact hσ.pth.edge_ne hs
  · rw [hωl, hτ0]; exact hτout _ hO' i hi
  · rw [hτs (q - ℓ) (by omega), Nat.sub_self, hσ0, hω0, hs b a]; exact hτout _ hO i hi
  · rw [hωl, hτ0, hτs (q - ℓ) (by omega), Nat.sub_self, hσ0, hω0, hs b a] at e
    exact hne e.symm

end

/-- Let `d ≥ 2` be larger than `q / 2`. No edge colouring of a complete graph on at least `q + 2`
vertices without a rainbow cycle on `q + 2` vertices has at least `d` star colours at each vertex
and, for every cut, two colours that occur only across it. -/
private theorem false_of_starColors [Fintype V] (hs : ∀ a b, φ a b = φ b a) (hq : 1 ≤ q)
    (hN : NoRainbow φ (q + 2)) (hD : ∀ v, HasStarColors φ d v) (hd : 2 ≤ d) (hdq : q + 1 ≤ 2 * d)
    (hV : q + 2 ≤ Fintype.card V)
    (hcut : ∀ I : Finset V, I.Nonempty → I ≠ Finset.univ →
      ∃ a ∈ I, ∃ a' ∈ I, ∃ b, b ∉ I ∧ ∃ b', b' ∉ I ∧ φ a b ≠ φ a' b' ∧
        CutColor φ I (φ a b) ∧ CutColor φ I (φ a' b')) :
    False := by
  classical
  -- a longest star path
  have hbd : ∀ x L, StarPath φ x L → L ≤ Fintype.card V := by
    intro x L h
    have : ((Finset.range (L + 1)).image x).card = L + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      exact h.inj i (by omega) j (by omega) e
    have h2 := Finset.card_le_univ ((Finset.range (L + 1)).image x)
    omega
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let P : ℕ → Prop := fun L => ∃ x, StarPath φ x L
  have hP0 : P 0 := ⟨_, StarPath.single v0⟩
  set p := Nat.findGreatest P (Fintype.card V) with hp
  obtain ⟨x, hx⟩ : P p := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hM : Longest φ x p := ⟨hx, fun w L hw => Nat.le_findGreatest (hbd w L hw) ⟨w, hw⟩⟩
  have hpq := hM.le_of_noRainbow hs hq hN hd hD hdq
  obtain ⟨I, hIn, hIc, hI⟩ := hM.island hs hpq hd hdq hD
  -- the island has at least three vertices
  have hI3 : d + 1 ≤ I.card := by
    obtain ⟨v, hv⟩ := hIn
    obtain ⟨F, hF, hF1, -⟩ := hD v
    have h1 : insert v F ⊆ I := by
      intro s hs1
      rcases Finset.mem_insert.1 hs1 with rfl | hs1
      · exact hv
      · exact hI v hv s (hF1 s hs1).1 (Or.inl (hF1 s hs1).2)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_insert_of_notMem (fun h => (hF1 v h).1 rfl)] at h2
    omega
  have hq2 : 2 ≤ q := by omega
  have hIu : I ≠ Finset.univ := by
    rintro rfl
    rw [Finset.card_univ] at hIc; omega
  have hthird : ∀ a y : V, ∃ c ∈ I, c ≠ a ∧ c ≠ y := by
    intro a y
    by_contra hcon
    push Not at hcon
    have h1 : I ⊆ {a, y} := by
      intro c hc
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h2 : c = a
      · exact Or.inl h2
      · exact Or.inr (hcon c hc h2)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_le_two (a := a) (b := y)
    omega
  obtain ⟨a, ha, y, hy, b, hb, w, hw, hne, hO, hO'⟩ := hcut I hIn hIu
  -- move the first edge away from the second one
  obtain ⟨a1, ha1, b1, hb1, hay, e1⟩ : ∃ a1 ∈ I, ∃ b1, b1 ∉ I ∧ a1 ≠ y ∧ φ a1 b1 = φ a b := by
    by_cases h1 : a = y
    · obtain ⟨c, hc, h2, h3⟩ := hthird a y
      obtain ⟨b', hb', -, h4⟩ := cutColor_spread hs hN hD hI hIc hq2 hd hdq ha hc h2.symm hb hO
      exact ⟨c, hc, b', hb', h3, h4⟩
    · exact ⟨a, ha, b, hb, h1, rfl⟩
  rw [← e1] at hO hne
  by_cases h1 : b1 = w
  · obtain ⟨c, hc, h2, h3⟩ := hthird a1 y
    obtain ⟨b2, hb2, h4, e2⟩ := cutColor_spread hs hN hD hI hIc hq2 hd hdq ha1 hc h2.symm hb1 hO
    rw [← e2] at hO hne
    exact cutColor_not_disjoint hs hN hD hI hIc hq2 hd hdq hc hy h3 hb2 hw (h1 ▸ h4) hO hO' hne
  · exact cutColor_not_disjoint hs hN hD hI hIc hq2 hd hdq ha1 hy hay hb1 hw h1 hO hO' hne

end

/-! ### Counting colours -/

section

variable {V K : Type*} {φ : V → V → K} {q : ℕ}

/-- The colours of the edges inside `S`. -/
private def colorsOn [DecidableEq K] (φ : V → V → K) (S : Finset V) : Finset K :=
  S.offDiag.image fun e => φ e.1 e.2

private theorem mem_colorsOn [DecidableEq K] {S : Finset V} {κ : K} :
    κ ∈ colorsOn φ S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ φ a b = κ := by
  simp only [colorsOn, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, e⟩; exact ⟨a, ha, b, hb, hab, e⟩
  · rintro ⟨a, ha, b, hb, hab, e⟩; exact ⟨a, b, ⟨ha, hb, hab⟩, e⟩

private theorem colorsOn_mono [DecidableEq K] {S T : Finset V} (h : S ⊆ T) :
    colorsOn φ S ⊆ colorsOn φ T := by
  intro κ hκ
  obtain ⟨a, ha, b, hb, hab, e⟩ := mem_colorsOn.1 hκ
  exact mem_colorsOn.2 ⟨a, h ha, b, h hb, hab, e⟩

/-- There are at most as many colours as edges. -/
private theorem two_mul_card_colorsOn [DecidableEq K] (hs : ∀ a b, φ a b = φ b a)
    (S : Finset V) : 2 * (colorsOn φ S).card ≤ S.card * (S.card - 1) := by
  classical
  -- every colour has two ordered representatives
  have h1 : ∀ κ ∈ colorsOn φ S, 2 ≤ (S.offDiag.filter fun e => φ e.1 e.2 = κ).card := by
    intro κ hκ
    obtain ⟨a, ha, b, hb, hab, e⟩ := mem_colorsOn.1 hκ
    rw [← Finset.card_pair (show (a, b) ≠ (b, a) from fun h => hab (Prod.ext_iff.1 h).1)]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [ha, hb, hab, e]
    · rw [Finset.mem_singleton] at hx; subst hx
      simp [ha, hb, hab.symm, hs b a, e]
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  have h3 : ∑ κ ∈ colorsOn φ S, (S.offDiag.filter fun e => φ e.1 e.2 = κ).card = S.offDiag.card :=
    (Finset.card_eq_sum_card_image (fun e : V × V => φ e.1 e.2) S.offDiag).symm
  rw [h3, Finset.offDiag_card, smul_eq_mul] at h2
  calc 2 * (colorsOn φ S).card = (colorsOn φ S).card * 2 := mul_comm _ _
    _ ≤ _ := h2
    _ = S.card * (S.card - 1) := by rw [Nat.mul_sub, mul_one]

/-- **Upper bound on the number of colours**: if no cycle on `q + 2` vertices is rainbow, then the
edges inside a nonempty set of `n` vertices have at most `(q / 2 + 1 / (q + 1)) * n - 1` colours. -/
private theorem card_colorsOn_le [DecidableEq K] (hs : ∀ a b, φ a b = φ b a)
    (hq : 1 ≤ q) (hN : NoRainbow φ (q + 2)) :
    ∀ n, ∀ S : Finset V, S.card = n → S.Nonempty →
    2 * (q + 1) * ((colorsOn φ S).card + 1) ≤ (q * (q + 1) + 2) * S.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hS
  have hpos : 1 ≤ S.card := Finset.card_pos.2 hS
  rcases Nat.lt_or_ge S.card (q + 2) with hsm | hbig
  · -- few vertices: count all edges
    have h1 := two_mul_card_colorsOn hs S
    obtain ⟨s, hs1⟩ : ∃ s, S.card = s + 1 := ⟨S.card - 1, by omega⟩
    rw [hs1, Nat.add_sub_cancel] at h1
    rw [hs1]
    obtain ⟨t, ht⟩ : ∃ t, q = s + t := ⟨q - s, by omega⟩
    have h2 : 2 * (q + 1) * ((colorsOn φ S).card + 1) ≤ (q + 1) * ((s + 1) * s + 2) := by nlinarith
    refine h2.trans ?_
    subst ht
    nlinarith [Nat.zero_le (t * s), Nat.zero_le (t * t), Nat.zero_le (t * (s * s)),
      Nat.zero_le (t * t * s), Nat.zero_le (s * s)]
  · by_contra hcon
    push Not at hcon
    -- colours lost by deleting a proper subset
    have hlose : ∀ T ⊆ S, T.Nonempty → T ≠ S →
        2 * (q + 1) * ((colorsOn φ T).card + 1) ≤ (q * (q + 1) + 2) * T.card := fun T hT hTn hTS =>
      ih T.card (hSn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hT, hTS⟩)) T rfl hTn
    let φ' : S → S → K := fun a b => φ a b
    let d := max 2 (q / 2 + 1)
    refine false_of_starColors (φ := φ') (q := q) (d := d) (fun a b => hs _ _) hq ?_ ?_
      (by simp [d]) ?_ ?_ ?_
    · intro w hw
      obtain ⟨i, j, hij, hj, e⟩ := hN (fun i => (w i : V)) fun i hi j hj e =>
        hw i hi j hj (Subtype.ext e)
      exact ⟨i, j, hij, hj, e⟩
    · -- star colours at each vertex
      rintro ⟨v, hv⟩
      have hne : (S.erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
      have h1 := hlose (S.erase v) (Finset.erase_subset _ _) hne (fun e => by
        have := Finset.notMem_erase v S; rw [e] at this; exact this hv)
      rw [Finset.card_erase_of_mem hv] at h1
      have h2 : d ≤ (colorsOn φ S \ colorsOn φ (S.erase v)).card := by
        rw [Finset.card_sdiff_of_subset (colorsOn_mono (Finset.erase_subset _ _))]
        have h3 : (colorsOn φ (S.erase v)).card ≤ (colorsOn φ S).card :=
          Finset.card_le_card (colorsOn_mono (Finset.erase_subset _ _))
        obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le h3
        obtain ⟨s, hs1⟩ : ∃ s, S.card = s + 1 := ⟨S.card - 1, by omega⟩
        rw [hs1, Nat.add_sub_cancel] at h1
        rw [hs1, hD] at hcon
        rw [hD, Nat.add_sub_cancel_left]
        have h4 : q * (q + 1) + 2 < 2 * (q + 1) * D := by nlinarith
        have h5 : q < 2 * D := by
          by_contra h6
          have : 2 * D * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have h6 : 2 ≤ D := by
          by_contra h7
          have : D = 1 := by omega
          subst this
          have : q = 1 := by omega
          subst this
          omega
        simp only [d]; omega
      have h3 : ∀ κ ∈ colorsOn φ S \ colorsOn φ (S.erase v), ∃ u : S, u.1 ≠ v ∧ φ v u = κ ∧
          Centred φ' ⟨v, hv⟩ κ := by
        intro κ hκ
        obtain ⟨hκ1, hκ2⟩ := Finset.mem_sdiff.1 hκ
        have hctr : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → φ a b = κ → a = v ∨ b = v := by
          intro a ha b hb hab e
          by_contra h4
          push Not at h4
          exact hκ2 (mem_colorsOn.2 ⟨a, Finset.mem_erase.2 ⟨h4.1, ha⟩, b,
            Finset.mem_erase.2 ⟨h4.2, hb⟩, hab, e⟩)
        have hC : Centred φ' ⟨v, hv⟩ κ := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hab e
          rcases hctr a ha b hb (fun h => hab (Subtype.ext h)) e with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        obtain ⟨a, ha, b, hb, hab, e⟩ := mem_colorsOn.1 hκ1
        rcases hctr a ha b hb hab e with rfl | rfl
        · exact ⟨⟨b, hb⟩, hab.symm, e, hC⟩
        · exact ⟨⟨a, ha⟩, hab, by rw [← e]; exact hs _ _, hC⟩
      have : Nonempty S := ⟨⟨v, hv⟩⟩
      choose! g hg1 hg2 hg3 using h3
      refine ⟨(colorsOn φ S \ colorsOn φ (S.erase v)).image g, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn]
        · exact h2
        · intro κ hκ κ' hκ' e
          rw [← hg2 κ hκ, ← hg2 κ' hκ', e]
      · intro u hu
        obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hu
        refine ⟨fun e => hg1 κ hκ (congrArg Subtype.val e), ?_⟩
        have : φ' ⟨v, hv⟩ (g κ) = κ := hg2 κ hκ
        rw [this]; exact hg3 κ hκ
      · intro u hu u' hu' e
        obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
        obtain ⟨κ', hκ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu')
        have h4 : κ = κ' := by rw [← hg2 κ hκ, ← hg2 κ' hκ']; exact e
        rw [h4]
    · simp only [d]; omega
    · simpa using hbig
    · -- two colours of every cut
      intro I hIn hIu
      let I' : Finset V := I.map (Function.Embedding.subtype _)
      have hI' : ∀ a : S, a.1 ∈ I' ↔ a ∈ I := by
        intro a; simp [I']
      have hI'S : I' ⊆ S := by
        intro a ha
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
        exact b.2
      have hI'n : I'.Nonempty := hIn.map
      obtain ⟨z, hz⟩ : ∃ z, z ∉ I := by
        by_contra h; push Not at h; exact hIu (Finset.eq_univ_iff_forall.2 h)
      have hzJ : z.1 ∈ S \ I' := Finset.mem_sdiff.2 ⟨z.2, fun h => hz ((hI' z).1 h)⟩
      obtain ⟨z', hz'⟩ := hIn
      have h1 := hlose I' hI'S hI'n (fun e => hz ((hI' z).1 (e.ge z.2)))
      have h2 := hlose (S \ I') Finset.sdiff_subset ⟨_, hzJ⟩ (fun e =>
        (Finset.mem_sdiff.1 (e.ge z'.2)).2 ((hI' z').2 hz'))
      have hcard : I'.card + (S \ I').card = S.card := by
        rw [Finset.card_sdiff_of_subset hI'S]
        have := Finset.card_le_card hI'S; omega
      have h3 : 2 ≤ (colorsOn φ S \ (colorsOn φ I' ∪ colorsOn φ (S \ I'))).card := by
        have h4 := Finset.le_card_sdiff (colorsOn φ I' ∪ colorsOn φ (S \ I')) (colorsOn φ S)
        have h5 := Finset.card_union_le (colorsOn φ I') (colorsOn φ (S \ I'))
        have h6 : (colorsOn φ I').card + (colorsOn φ (S \ I')).card + 1 < (colorsOn φ S).card := by
          by_contra h7
          have h8 : 2 * (q + 1) * ((colorsOn φ S).card + 1) ≤
              2 * (q + 1) * ((colorsOn φ I').card + (colorsOn φ (S \ I')).card + 1 + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [← hcard] at hcon
          nlinarith
        omega
      obtain ⟨κ, hκ, κ', hκ', hne⟩ := Finset.one_lt_card.1 (show 1 < _ from h3)
      have key : ∀ κ ∈ colorsOn φ S \ (colorsOn φ I' ∪ colorsOn φ (S \ I')), CutColor φ' I κ ∧
          ∃ a ∈ I, ∃ b, b ∉ I ∧ φ' a b = κ := by
        intro κ hκ
        obtain ⟨hκ1, hκ2⟩ := Finset.mem_sdiff.1 hκ
        rw [Finset.mem_union, not_or] at hκ2
        have hO : CutColor φ' I κ := by
          intro a b hab e
          have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          constructor
          · intro ha hb
            exact hκ2.1 (mem_colorsOn.2 ⟨a, (hI' a).2 ha, b, (hI' b).2 hb, hab', e⟩)
          · intro hb
            by_contra ha
            exact hκ2.2 (mem_colorsOn.2 ⟨a, Finset.mem_sdiff.2 ⟨a.2, fun h => ha ((hI' a).1 h)⟩, b,
              Finset.mem_sdiff.2 ⟨b.2, fun h => hb ((hI' b).1 h)⟩, hab', e⟩)
        refine ⟨hO, ?_⟩
        obtain ⟨a, ha, b, hb, hab, e⟩ := mem_colorsOn.1 hκ1
        have h4 := hO ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h)) e
        by_cases h5 : (⟨a, ha⟩ : S) ∈ I
        · exact ⟨_, h5, _, h4.1 h5, e⟩
        · refine ⟨⟨b, hb⟩, ?_, _, h5, by rw [← e]; exact hs _ _⟩
          by_contra h6; exact h5 (h4.2 h6)
      obtain ⟨hO, a, ha, b, hb, e⟩ := key κ hκ
      obtain ⟨hO', a', ha', b', hb', e'⟩ := key κ' hκ'
      exact ⟨a, ha, a', ha', b, hb, b', hb', by rw [e, e']; exact hne, by rw [e]; exact hO,
        by rw [e']; exact hO'⟩

end

/-! ### Anti-Ramsey numbers of cycles -/

section

open SimpleGraph

variable {q n m : ℕ}

private theorem one_add_one_ne_zero (hq : 1 ≤ q) : (1 + 1 : Fin (q + 2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  simp at this

/-- The edge `i, i + 1` of a cycle. -/
private def cycleEdge (q : ℕ) (i : Fin (q + 2)) : (cycleGraph (q + 2)).edgeSet :=
  ⟨s(i, i + 1), by rw [mem_edgeSet, cycleGraph_adj]; right; simp⟩

/-- Every edge of the cycle graph joins some `i` and `i + 1`. -/
private theorem cycleEdge_surjective (e : (cycleGraph (q + 2)).edgeSet) :
    ∃ i, e = cycleEdge q i := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mem_edgeSet, cycleGraph_adj] at he
    rcases he with h | h
    · refine ⟨b, Subtype.ext ?_⟩
      rw [sub_eq_iff_eq_add] at h
      simp only [cycleEdge]; rw [h, add_comm 1 b, Sym2.eq_swap]
    · refine ⟨a, Subtype.ext ?_⟩
      rw [sub_eq_iff_eq_add] at h
      simp only [cycleEdge]; rw [h, add_comm 1 a]

/-- Distinct `i` give distinct edges, as the cycle has at least three vertices. -/
private theorem cycleEdge_injective (hq : 1 ≤ q) {i j : Fin (q + 2)}
    (h : cycleEdge q i = cycleEdge q j) : i = j := by
  have h := congrArg Subtype.val h
  simp only [cycleEdge, Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    rw [h1] at h2
    apply one_add_one_ne_zero hq
    have : j + (1 + 1) = j + 0 := by rw [← add_assoc, h2, add_zero]
    exact add_left_cancel this

/-- `card_colorsOn_le` for the labelings in the definition of `antiRamseyNum`. -/
private theorem card_colors_le (hq : 1 ≤ q) (hn : 1 ≤ n) (c : TopEdgeLabeling (Fin n) (Fin m))
    (hc : Function.Surjective c)
    (hno : ∀ f : (cycleGraph (q + 2)).Copy (⊤ : SimpleGraph (Fin n)), ¬ IsRainbow f.toHom c) :
    2 * (q + 1) * (m + 1) ≤ (q * (q + 1) + 2) * n := by
  classical
  let φ : Fin n → Fin n → Option (Fin m) := fun a b =>
    if h : a ≠ b then some (c.get a b h) else none
  have hφ : ∀ a b, (h : a ≠ b) → φ a b = some (c ⟨s(a, b), h⟩) := fun a b h => by
    simp only [φ]; rw [dite_eq_left h]; rfl
  have hs : ∀ a b, φ a b = φ b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · rw [hφ a b h, hφ b a (Ne.symm h)]; congr 2; exact Subtype.ext Sym2.eq_swap
  have hN : NoRainbow φ (q + 2) := by
    intro w hw
    have hinj : Function.Injective fun i : Fin (q + 2) => w i := fun i j e =>
      Fin.ext (hw i i.2 j j.2 e)
    let f : (cycleGraph (q + 2)).Copy (⊤ : SimpleGraph (Fin n)) :=
      ⟨⟨fun i => w i, fun {a b} hab => by
        rw [top_adj]; exact fun e => hab.ne (hinj e)⟩, hinj⟩
    have h1 : ¬ Function.Injective (EdgeLabeling.pullback c f.toHom) := hno f
    obtain ⟨e, e', h2, h3⟩ := Function.not_injective_iff.1 h1
    obtain ⟨i, rfl⟩ := cycleEdge_surjective e
    obtain ⟨j, rfl⟩ := cycleEdge_surjective e'
    have hij : i ≠ j := fun h => h3 (by rw [h])
    have key : ∀ i : Fin (q + 2), φ (w i) (w ((i.val + 1) % (q + 2))) =
        some (EdgeLabeling.pullback c f.toHom (cycleEdge q i)) := by
      intro i
      have h4 : ((i + 1 : Fin (q + 2)) : ℕ) = (i.val + 1) % (q + 2) := by
        rw [Fin.val_add, Fin.val_one]
      have h5 : w i ≠ w ((i.val + 1) % (q + 2)) := by
        rw [← h4]; intro e
        have := hinj e
        have h6 : i + 1 = i + 0 := by rw [← this, add_zero]
        have h7 := add_left_cancel h6
        have h8 := congrArg Fin.val h7
        rw [Fin.val_one] at h8; simp at h8
      rw [hφ _ _ h5]
      congr 1
    rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h4 | h4
    · exact ⟨i, j, h4, j.2, by rw [key i, key j, h2]⟩
    · exact ⟨j, i, h4, i.2, by rw [key i, key j, h2]⟩
  have h1 := card_colorsOn_le hs hq hN n Finset.univ (by simp) (Finset.card_pos.1 (by
    rw [Finset.card_univ, Fintype.card_fin]; omega))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine le_trans (Nat.mul_le_mul_left _ ?_) h1
  have h2 : (Finset.univ.image (some : Fin m → Option (Fin m))) ⊆ colorsOn φ Finset.univ := by
    intro κ hκ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hκ
    obtain ⟨⟨e, he⟩, rfl⟩ := hc i
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [mem_edgeSet, top_adj] at he
      exact mem_colorsOn.2 ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, he, hφ a b he⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin] at h3
  omega

open Fin.NatCast in
/-- A property of the vertices of a cycle that holds somewhere but not everywhere is lost along
some edge. -/
private theorem exists_leave {P : Fin (q + 2) → Prop} {i j : Fin (q + 2)} (hi : P i) (hj : ¬ P j) :
    ∃ t, P t ∧ ¬ P (t + 1) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ r : ℕ, P (i + (r : Fin (q + 2))) := by
    intro r
    induction r with
    | zero => simpa using hi
    | succ r ih => have := hcon _ ih; rwa [add_assoc, ← Nat.cast_succ] at this
  apply hj
  have := h1 (j - i).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

/-- Blocks of `q + 1` consecutive vertices: an edge inside a block has its own colour, any other
edge has the colour of its first block. -/
private def blockColor (q : ℕ) : Sym2 ℕ → Sym2 ℕ ⊕ ℕ :=
  Sym2.lift ⟨fun a b => if a / (q + 1) = b / (q + 1) then Sum.inl s(a, b)
    else Sum.inr (min (a / (q + 1)) (b / (q + 1))), fun a b => by
      beta_reduce
      by_cases h : a / (q + 1) = b / (q + 1)
      · rw [ite_eq_left h, ite_eq_left h.symm, Sym2.eq_swap]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), min_comm]⟩

private theorem blockColor_mk (a b : ℕ) :
    blockColor q s(a, b) = if a / (q + 1) = b / (q + 1) then Sum.inl s(a, b)
      else Sum.inr (min (a / (q + 1)) (b / (q + 1))) := rfl

/-- The block colouring has no rainbow cycle on `q + 2` vertices. -/
private theorem blockColor_not_rainbow (f : (cycleGraph (q + 2)).Copy (⊤ : SimpleGraph (Fin n))) :
    ∃ i j : Fin (q + 2), i ≠ j ∧
    blockColor q s((f i : ℕ), (f (i + 1) : ℕ)) = blockColor q s((f j : ℕ), (f (j + 1) : ℕ)) := by
  classical
  have hf : ∀ i j, f i = f j → i = j := fun i j e => f.injective e
  let g : Fin (q + 2) → ℕ := fun i => (f i : ℕ) / (q + 1)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  -- not all vertices lie in one block
  obtain ⟨i1, hi1⟩ : ∃ i, g i ≠ g i0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin (q + 2)))) (t := Finset.range (q + 1))
      (f := fun i => (f i : ℕ) % (q + 1)) (by simp) (fun i _ => by
        simpa using Nat.mod_lt _ (Nat.succ_pos q))
    apply hij; apply hf; apply Fin.ext
    have h1 : (f i : ℕ) / (q + 1) = (f j : ℕ) / (q + 1) := (hcon i).trans (hcon j).symm
    rw [← Nat.div_add_mod (f i : ℕ) (q + 1), ← Nat.div_add_mod (f j : ℕ) (q + 1), h1]
    exact congrArg _ e
  obtain ⟨t, ht, ht'⟩ := exists_leave (P := fun i => g i = g i0) (i := i0) (j := i1) rfl hi1
  obtain ⟨s, hs, hs'⟩ := exists_leave (P := fun i => ¬ g i = g i0) (i := i1) (j := i0) hi1
    (not_not.2 rfl)
  rw [not_not] at hs'
  refine ⟨t, s, fun e => hs (e ▸ ht), ?_⟩
  have m1 := hi0 (t + 1) (Finset.mem_univ _)
  have m2 := hi0 s (Finset.mem_univ _)
  simp only [g] at ht ht' hs hs' m1 m2
  rw [blockColor_mk, blockColor_mk, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

/-- The lower bound: the number of colours of the block colouring. -/
private theorem le_antiRamseyNum (hq : 1 ≤ q) (n : ℕ) :
    n / (q + 1) * (∑ i ∈ Finset.range (q + 1), i) + (n / (q + 1) - 1) ≤
      antiRamseyNum (cycleGraph (q + 2)) n := by
  classical
  let χ : (⊤ : SimpleGraph (Fin n)).edgeSet → Sym2 ℕ ⊕ ℕ := fun e => blockColor q (e.1.map Fin.val)
  let S : Finset (Sym2 ℕ ⊕ ℕ) := Finset.univ.image χ
  have hmem : ∀ e, χ e ∈ S := fun e => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- the block colouring, with its colours renumbered
  have h1 : S.card ≤ antiRamseyNum (cycleGraph (q + 2)) n := by
    refine le_csSup ?_ ?_
    · refine ⟨Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet, ?_⟩
      rintro m ⟨c, hc, -⟩
      simpa using Fintype.card_le_of_surjective c hc
    · let c : TopEdgeLabeling (Fin n) (Fin S.card) := fun e => S.equivFin ⟨χ e, hmem e⟩
      have hc : ∀ e, c e = S.equivFin ⟨χ e, hmem e⟩ := fun _ => rfl
      refine ⟨c, fun i => ?_, fun f hf => ?_⟩
      · obtain ⟨e, -, he⟩ := Finset.mem_image.1 (S.equivFin.symm i).2
        have h2 : (⟨χ e, hmem e⟩ : S) = S.equivFin.symm i := Subtype.ext he
        exact ⟨e, by rw [hc, h2, Equiv.apply_symm_apply]⟩
      · obtain ⟨i, j, hij, e⟩ := blockColor_not_rainbow f
        apply hij
        apply cycleEdge_injective hq
        apply hf
        rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply, hc, hc]
        congr 1
        exact Subtype.ext e
  refine le_trans ?_ h1
  -- count the colours
  let T : Finset (ℕ × (Σ _ : ℕ, ℕ)) :=
    Finset.range (n / (q + 1)) ×ˢ ((Finset.range (q + 1)).sigma fun y => Finset.range y)
  let T' := Finset.disjSum T (Finset.range (n / (q + 1) - 1))
  let F : (ℕ × (Σ _ : ℕ, ℕ)) ⊕ ℕ → Sym2 ℕ ⊕ ℕ := Sum.elim
    (fun z => Sum.inl s(z.1 * (q + 1) + z.2.2, z.1 * (q + 1) + z.2.1)) Sum.inr
  have hT : T'.card = n / (q + 1) * (∑ i ∈ Finset.range (q + 1), i) + (n / (q + 1) - 1) := by
    simp only [T', T, Finset.card_disjSum, Finset.card_product, Finset.card_sigma,
      Finset.card_range]
  rw [← hT]
  have hdiv : ∀ i x, x < q + 1 → (i * (q + 1) + x) / (q + 1) = i := by
    intro i x hx
    rw [mul_comm, Nat.mul_add_div (Nat.succ_pos q), Nat.div_eq_of_lt hx, add_zero]
  have hbd : ∀ i x, i < n / (q + 1) → x < q + 1 → i * (q + 1) + x < n := by
    intro i x hi hx
    have h2 : (i + 1) * (q + 1) ≤ n / (q + 1) * (q + 1) := Nat.mul_le_mul_right _ hi
    have h3 := Nat.div_mul_le_self n (q + 1)
    rw [add_mul, one_mul] at h2
    omega
  have hin : ∀ a b, a < n → b < n → a ≠ b → blockColor q s(a, b) ∈ S := by
    intro a b ha hb hab
    exact hmem ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by
      rw [mem_edgeSet, top_adj]; exact fun e => hab (congrArg Fin.val e)⟩
  refine Finset.card_le_card_of_injOn F ?_ ?_
  · intro z hz
    rw [Finset.mem_coe] at hz ⊢
    rcases z with ⟨i, ⟨y, x⟩⟩ | i
    · rw [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_range, Finset.mem_range] at hz
      obtain ⟨h2, h3, h4⟩ := hz
      dsimp only at h2 h3 h4
      have := hin _ _ (hbd i x h2 (by omega)) (hbd i y h2 h3) (by omega)
      rw [blockColor_mk, hdiv i x (by omega), hdiv i y h3, ite_eq_left rfl] at this
      exact this
    · rw [Finset.inr_mem_disjSum, Finset.mem_range] at hz
      have := hin _ _ (hbd i 0 (by omega) (by omega)) (hbd (i + 1) 0 (by omega) (by omega)) (by
        rw [add_mul]; omega)
      rw [blockColor_mk, hdiv i 0 (by omega), hdiv (i + 1) 0 (by omega), ite_eq_right (by omega),
        min_eq_left (by omega)] at this
      exact this
  · intro z hz z' hz' e
    rw [Finset.mem_coe] at hz hz'
    rcases z with ⟨i, ⟨y, x⟩⟩ | i <;> rcases z' with ⟨i', ⟨y', x'⟩⟩ | i'
    · rw [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_range, Finset.mem_range] at hz hz'
      obtain ⟨h2, h3, h4⟩ := hz
      obtain ⟨h2', h3', h4'⟩ := hz'
      dsimp only at h2 h3 h4 h2' h3' h4'
      simp only [F, Sum.elim_inl, Sum.inl.injEq, Sym2.eq_iff] at e
      have e1 : i * (q + 1) + x = i' * (q + 1) + x' ∧ i * (q + 1) + y = i' * (q + 1) + y' := by
        rcases e with e | ⟨e1, e2⟩
        · exact e
        · omega
      have hi : i = i' := by rw [← hdiv i x (by omega), e1.1, hdiv i' x' (by omega)]
      subst hi
      obtain rfl : x = x' := by omega
      obtain rfl : y = y' := by omega
      rfl
    · simp [F] at e
    · simp [F] at e
    · simp only [F, Sum.elim_inr, Sum.inr.injEq] at e
      rw [e]

/-- The upper bound, in integral form. -/
private theorem antiRamseyNum_le (hq : 1 ≤ q) (n : ℕ) :
    2 * (q + 1) * antiRamseyNum (cycleGraph (q + 2)) n ≤ (q * (q + 1) + 2) * n := by
  classical
  unfold antiRamseyNum
  rcases Set.eq_empty_or_nonempty {k | ∃ c : TopEdgeLabeling (Fin n) (Fin k),
      Function.Surjective c ∧
      ∀ f : (cycleGraph (q + 2)).Copy ⊤, ¬IsRainbow f.toHom c} with h | h
  · rw [h]; simp
  · have hbdd : BddAbove {k | ∃ c : TopEdgeLabeling (Fin n) (Fin k), Function.Surjective c ∧
        ∀ f : (cycleGraph (q + 2)).Copy ⊤, ¬IsRainbow f.toHom c} := by
      refine ⟨Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet, ?_⟩
      rintro m ⟨c, hc, -⟩
      simpa using Fintype.card_le_of_surjective c hc
    obtain ⟨c, hc, hno⟩ := Nat.sSup_mem h hbdd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : sSup {k | ∃ c : TopEdgeLabeling (Fin 0) (Fin k), Function.Surjective c ∧
          ∀ f : (cycleGraph (q + 2)).Copy ⊤, ¬IsRainbow f.toHom c} = 0 := by
        by_contra h1
        obtain ⟨⟨e, -⟩, -⟩ := hc ⟨0, Nat.pos_of_ne_zero h1⟩
        induction e using Sym2.inductionOn with
        | _ a b => exact a.elim0
      rw [h0]; simp
    · have := card_colors_le hq hn c hc hno
      rw [mul_add] at this
      omega

/--
Resolved true: Montellano-Ballesteros and Neumann-Lara determined `AR(n, C_k)` exactly, and their
formula gives `AR(n, C_k) = ((k - 2) / 2 + 1 / (k - 1)) n + O(1)` for each fixed `k ≥ 3`;
erdosproblems.com/1105 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#1105, https://www.erdosproblems.com/1105 (status PROVED); resolution: J. J. Montellano-Ballesteros
and V. Neumann-Lara, An anti-Ramsey theorem on cycles, Graphs Combin. (2005), 343-354, exact formula
for AR(n, C_k), giving ((k - 2)/2 + 1/(k - 1)) n + O(1) (erdosproblems.com/1105),
https://www.erdosproblems.com/1105.
-/
public theorem antiRamseyCycleLinear_holds : antiRamseyCycleLinear := by
  intro k hk
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  have hq : 1 ≤ q := by omega
  set G := ∑ i ∈ Finset.range (q + 1), i with hG
  have hG2 : (G : ℝ) * 2 = (q + 1) * q := by
    have := Finset.sum_range_id_mul_two (q + 1)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q + 1 := by positivity
  have hc : (((q + 2 : ℕ) : ℝ) - 2) / 2 + 1 / (((q + 2 : ℕ) : ℝ) - 1) = (G + 1) / (q + 1) := by
    have : (((q + 2 : ℕ) : ℝ) - 1) = q + 1 := by push_cast; ring
    rw [this]; push_cast
    field_simp
    linarith
  refine ⟨G + 2, fun n => ?_⟩
  rw [hc]
  set A := antiRamseyNum (cycleGraph (q + 2)) n with hA
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · -- the block colouring
    have h1 := le_antiRamseyNum hq n
    rw [← hG, ← hA] at h1
    set Q := n / (q + 1) with hQ
    have h2 : n < (Q + 1) * (q + 1) := by
      rw [hQ, mul_comm]; exact Nat.lt_mul_div_succ n (Nat.succ_pos q)
    have h3 : (n : ℝ) ≤ (Q + 1) * (q + 1) := by exact_mod_cast h2.le
    have h4 : (Q : ℝ) * G + Q ≤ A + 1 := by
      have : Q * G + Q ≤ A + 1 := by omega
      exact_mod_cast this
    have h5 : (G + 1 : ℝ) / (q + 1) * n ≤ (G + 1) * (Q + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq0]
      nlinarith
    nlinarith
  · -- the upper bound
    have h1 : (A : ℝ) ≤ (G + 1) / (q + 1) * n := by
      have h2 := antiRamseyNum_le hq n
      rw [← hA] at h2
      have h3 : 2 * ((q : ℝ) + 1) * A ≤ (q * (q + 1) + 2) * n := by exact_mod_cast h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
      nlinarith
    linarith

end

end MathlibExt.GraphTheory.AntiRamseyCyclesErdosProblem1105Wanted
