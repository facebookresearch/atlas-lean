/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to MAXIMUM LENGTH-BOUNDED DISJOINT PATHS with fixed `K ≥ 5`

The reduction goes through the library's reduction from SAT to 3-coloring, a CNF formula that is
satisfiable exactly when that graph is 3-colorable, and a graph with one path for each clause and
for each copy of a variable. The last two steps are proved here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK

open Cslib.Logic.LegacyPL (CNF CNFClause CNFSat)
open Cslib.Complexity.PolynomialEncoding
open MaximumLengthBoundedDisjointPaths

/-! ### The graph of a formula -/

-- The graph of `φ` for the bound `q + 5` has the ends `s` and `t`, the vertices of each clause `j`,
-- and, for each variable `x` of `φ`, one copy of the vertices of `x` for each clause index `j`.
private inductive Vertex
  | s | t
  | c (j k : ℕ) -- the chain of clause `j`, for `k ≤ q + 1`
  | d (j : ℕ) -- the exit of clause `j`
  | a (x j : ℕ) -- the entry of copy `j` of `x`
  | p (x j : ℕ) (b : Bool) -- the literal `(x, b)` in copy `j` of `x`
  | e (x j k : ℕ) -- the chain of copy `j` of `x`, for `k ≤ q + 1`
  deriving DecidableEq

open Vertex

-- The chain to which the literal vertex `p x j b` is joined when there are `m` clauses.
private def next (m : ℕ) (b : Bool) (j : ℕ) : ℕ := if b then j else (j + 1) % m

-- The edges of the graph, each directed away from `s`.
private inductive Arc (φ : CNF) (q : ℕ) : Vertex → Vertex → Prop
  | start {j} : j < φ.length → Arc φ q s (c j 0)
  | climb {j k} : j < φ.length → k ≤ q → Arc φ q (c j k) (c j (k + 1))
  | test {j x b} (hj : j < φ.length) : (x, b) ∈ φ[j] → Arc φ q (c j (q + 1)) (p x j b)
  | pass {j x b} (hj : j < φ.length) : (x, b) ∈ φ[j] → Arc φ q (p x j b) (d j)
  | leave {j} : j < φ.length → Arc φ q (d j) t
  | enter {j x b} : j < φ.length → (x, b) ∈ φ.flatten → Arc φ q s (a x j)
  | pick {j x b} (b') : j < φ.length → (x, b) ∈ φ.flatten → Arc φ q (a x j) (p x j b')
  | drop {j x b} (b') : j < φ.length → (x, b) ∈ φ.flatten →
      Arc φ q (p x j b') (e x (next φ.length b' j) 0)
  | slide {j k x b} : j < φ.length → (x, b) ∈ φ.flatten → k ≤ q →
      Arc φ q (e x j k) (e x j (k + 1))
  | stop {j x b} : j < φ.length → (x, b) ∈ φ.flatten → Arc φ q (e x j (q + 1)) t

private def Adj (φ : CNF) (q : ℕ) (u w : Vertex) : Prop := Arc φ q u w ∨ Arc φ q w u

variable {φ : CNF} {q : ℕ}

private theorem not_arc_s {u : Vertex} : ¬ Arc φ q u s := by rintro ⟨⟩

private theorem adj_c {j k : ℕ} {u : Vertex} (h : Adj φ q (c j k) u) :
    (k = 0 ∧ u = s) ∨ (∃ i, k = i + 1 ∧ u = c j i) ∨ (k ≤ q ∧ u = c j (k + 1)) ∨
      (k = q + 1 ∧ ∃ (hj : j < φ.length) (x : ℕ) (b : Bool), (x, b) ∈ φ[j] ∧ u = p x j b) := by
  rcases h with h | h <;> cases h <;> grind

private theorem adj_p {x j : ℕ} {b : Bool} {u : Vertex} (h : Adj φ q (p x j b) u) :
    u = c j (q + 1) ∨ u = d j ∨ u = a x j ∨ u = e x (next φ.length b j) 0 := by
  rcases h with h | h <;> cases h <;> grind

private theorem adj_a {x j : ℕ} {u : Vertex} (h : Adj φ q (a x j) u) :
    u = s ∨ ∃ b, u = p x j b := by
  rcases h with h | h <;> cases h <;> grind

private theorem adj_t {u : Vertex} (h : Adj φ q u t) :
    (∃ j, u = d j) ∨ ∃ x j, u = e x j (q + 1) := by
  rcases h with h | h <;> cases h <;> grind

/-! ### Short disjoint paths give a satisfying assignment -/

-- The vertices `w 0, ..., w l` are those of a path from `s` to `t` with at most `q + 5` edges.
private structure Route (φ : CNF) (q : ℕ) (w : ℕ → Vertex) (l : ℕ) : Prop where
  source : w 0 = s
  target : w l = t
  short : l ≤ q + 5
  adj : ∀ i < l, Adj φ q (w i) (w (i + 1))
  inj : ∀ i ≤ l, ∀ i' ≤ l, w i = w i' → i = i'

namespace Route

variable {w : ℕ → Vertex} {l : ℕ}

private theorem lt {i : ℕ} (h : Route φ q w l) (hi : i ≤ l) (ht : w i ≠ t) : i < l :=
  lt_of_le_of_ne hi fun e => ht (e ▸ h.target)

-- A path goes on until it reaches `t`, and it does not go back.
private theorem step {i : ℕ} (h : Route φ q w l) (hi : i + 1 ≤ l) (ht : w (i + 1) ≠ t) :
    i + 2 ≤ l ∧ Adj φ q (w (i + 1)) (w (i + 2)) ∧ w (i + 2) ≠ w i := by
  have hl := h.lt hi ht
  refine ⟨hl, h.adj _ hl, fun e => ?_⟩
  have := h.inj _ hl i (by omega) e
  omega

private theorem climb {j : ℕ} (h : Route φ q w l) (h1 : w 1 = c j 0) (k : ℕ) (hk : k ≤ q + 1) :
    k + 1 ≤ l ∧ ∀ i ≤ k, w (i + 1) = c j i := by
  induction k with
  | zero => exact ⟨h.lt (Nat.zero_le _) (by simp [h.source]), by simpa using h1⟩
  | succ k ih =>
    obtain ⟨hl, hw⟩ := ih (by omega)
    obtain ⟨hl, ha, hn⟩ := h.step hl (by simp [hw k le_rfl])
    rw [hw k le_rfl] at ha
    exact ⟨hl, by grind [adj_c ha, h.source]⟩

-- At the end of the chain of clause `j`, only two more edges fit after a literal.
private theorem clause {j : ℕ} (h : Route φ q w l) (h1 : w 1 = c j 0) :
    l = q + 5 ∧ w (q + 2) = c j (q + 1) ∧ w (q + 4) = d j ∧
      ∃ (hj : j < φ.length) (x : ℕ) (b : Bool), (x, b) ∈ φ[j] ∧ w (q + 3) = p x j b := by
  obtain ⟨hl, hw⟩ := h.climb h1 (q + 1) le_rfl
  have h2 := hw (q + 1) le_rfl
  obtain ⟨hl, ha, hn⟩ := h.step hl (by simp [h2])
  rw [h2] at ha
  rw [hw q (by omega)] at hn
  obtain ⟨hj, x, b, hx, h3⟩ : ∃ (hj : j < φ.length) (x : ℕ) (b : Bool),
      (x, b) ∈ φ[j] ∧ w (q + 3) = p x j b := by grind [adj_c ha]
  obtain ⟨hl, hb, -⟩ := h.step hl (by simp [h3])
  rw [h3] at hb
  obtain ⟨hl, hc, -⟩ := h.step hl (by grind [adj_p hb])
  obtain rfl : l = q + 5 := by have := h.short; omega
  rw [h.target] at hc
  exact ⟨rfl, h2, by grind [adj_p hb, adj_t hc], hj, x, b, hx, h3⟩

private theorem copy {x j : ℕ} (h : Route φ q w l) (h1 : w 1 = a x j) :
    ∃ b, 3 ≤ l ∧ w 2 = p x j b ∧
      (w 3 = c j (q + 1) ∨ w 3 = d j ∨ w 3 = e x (next φ.length b j) 0) := by
  obtain ⟨hl, ha, hn⟩ := h.step (h.lt (Nat.zero_le _) (by simp [h.source])) (by simp [h1])
  rw [h1] at ha
  rw [h.source] at hn
  obtain ⟨b, h2⟩ : ∃ b, w 2 = p x j b := by grind [adj_a ha]
  obtain ⟨hl, hb, hn⟩ := h.step hl (by simp [h2])
  rw [h2] at hb
  exact ⟨b, hl, h2, by grind [adj_p hb]⟩

end Route

-- A property that passes from each copy to the next one holds for all copies or for none.
private theorem around {m : ℕ} {P : ℕ → Prop} (h : ∀ j < m, P j → P ((j + 1) % m)) {j k : ℕ}
    (hj : j < m) (hk : k < m) (hP : P j) : P k := by
  have go (n : ℕ) : P ((j + n) % m) := by
    induction n with
    | zero => rwa [Nat.add_zero, Nat.mod_eq_of_lt hj]
    | succ n ih =>
      have := h _ (Nat.mod_lt _ (by omega)) ih
      rwa [Nat.mod_add_mod] at this
  have := go (m - j + k)
  rwa [show j + (m - j + k) = m + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk] at this

private theorem sat_of_routes {I : Type} {w : I → ℕ → Vertex} {l : I → ℕ}
    (hr : ∀ i, Route φ q (w i) (l i))
    (hd : ∀ i i', i ≠ i' → ∀ n ≤ l i, ∀ n' ≤ l i', w i n = w i' n' → w i n = s ∨ w i n = t)
    (hs : ∀ u, Arc φ q s u → ∃ i, w i 1 = u) : CNFSat φ := by
  classical
  have same {i i' n n' u} (hn : n ≤ l i) (hn' : n' ≤ l i') (h : w i n = u) (h' : w i' n' = u)
      (hu : u ≠ s ∧ u ≠ t) : i = i' := by
    by_contra hi
    have := hd i i' hi n hn n' hn' (h.trans h'.symm)
    grind
  -- The path that starts at `a x j` uses the literal `(x, b)`.
  let T (x j : ℕ) (b : Bool) : Prop :=
    ∃ i, 3 ≤ l i ∧ w i 1 = a x j ∧ w i 2 = p x j b ∧ w i 3 = e x (next φ.length b j) 0
  have total {x b₀} (hy : (x, b₀) ∈ φ.flatten) {j} (hj : j < φ.length) : ∃ b, T x j b := by
    obtain ⟨i, hi⟩ := hs _ (.enter hj hy)
    obtain ⟨i', hi'⟩ := hs _ (.start hj)
    obtain ⟨b, hl, h2, h3⟩ := (hr i).copy hi
    obtain ⟨hl', hc, hd, -⟩ := (hr i').clause hi'
    have hne : i ≠ i' := by rintro rfl; simp [hi] at hi'
    refine ⟨b, i, hl, hi, h2, (h3.resolve_left fun h => hne ?_).resolve_left fun h => hne ?_⟩
    · exact same hl (by omega) h hc (by simp)
    · exact same hl (by omega) h hd (by simp)
  have unique {x j b b'} (h : T x j b) (h' : T x j b') : b = b' := by
    obtain ⟨i, hl, h1, h2, -⟩ := h
    obtain ⟨i', hl', h1', h2', -⟩ := h'
    obtain rfl := same (by omega) (by omega) h1 h1' (by simp)
    simpa using h2.symm.trans h2'
  -- The chain that copy `j` enters is not available to the next copy.
  have pass {x b₀} (hy : (x, b₀) ∈ φ.flatten) (j) (hj : j < φ.length) (h : T x j false) :
      T x ((j + 1) % φ.length) false := by
    obtain ⟨b, hb⟩ := total hy (Nat.mod_lt (j + 1) (Nat.zero_lt_of_lt hj))
    cases b with
    | false => exact hb
    | true =>
      obtain ⟨i, hl, h1, -, h3⟩ := id h
      obtain ⟨i', hl', h1', -, h3'⟩ := hb
      obtain rfl := same hl hl' h3 h3' (by simp)
      have : j = (j + 1) % φ.length := by simpa using h1.symm.trans h1'
      rwa [← this]
  refine ⟨fun x => decide (T x 0 false), fun C hC => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
  obtain ⟨i, hi⟩ := hs _ (.start hj)
  obtain ⟨hl, -, -, _, x, b, hx, hp⟩ := (hr i).clause hi
  have hf : (x, b) ∈ φ.flatten := List.mem_flatten.mpr ⟨_, hC, hx⟩
  obtain ⟨b', hb⟩ := total hf hj
  have hne : b' ≠ b := by
    rintro rfl
    obtain ⟨i', hl', h1, h2, -⟩ := hb
    obtain rfl := same (by omega) (by omega) hp h2 (by simp)
    simp [hi] at h1
  have all : T x 0 false ↔ b' = false :=
    ⟨fun h => unique hb (around (pass hf) (by omega) hj h),
      fun h => around (pass hf) hj (by omega) (h ▸ hb)⟩
  refine ⟨x, b, hx, ?_⟩
  cases b <;> cases b' <;> simp_all

/-! ### A satisfying assignment gives short disjoint paths -/

-- The paths for an assignment `v` under which the literal `y j` of clause `j` is true, each
-- indexed by its first vertex after `s`.
private def trail (m q : ℕ) (v : ℕ → Bool) (y : ℕ → ℕ × Bool) : Vertex → ℕ → Vertex
  | _, 0 => s
  | c j _, n + 1 => if n ≤ q + 1 then c j n else if n = q + 2 then p (y j).1 j (y j).2
      else if n = q + 3 then d j else t
  | a x j, n + 1 => if n = 0 then a x j else if n = 1 then p x j (!v x)
      else if n ≤ q + 3 then e x (next m (!v x) j) (n - 2) else t
  | _, _ => t

-- The index of the only path that may use a given vertex.
private def owner (m : ℕ) (v : ℕ → Bool) : Vertex → Vertex
  | c j _ | d j => c j 0
  | a x j => a x j
  | p x j b => if v x = b then c j 0 else a x j
  | e x j _ => a x (if v x then (j + (m - 1)) % m else j)
  | _ => s

section Trail

variable {v : ℕ → Bool} {y : ℕ → ℕ × Bool} {u : Vertex}
  (hy : ∀ j, (hj : j < φ.length) → y j ∈ φ[j] ∧ v (y j).1 = (y j).2) (hu : Arc φ q s u)

include hy hu

private theorem owner_trail (n : ℕ) : trail φ.length q v y u n = s ∨
    trail φ.length q v y u n = t ∨ owner φ.length v (trail φ.length q v y u n) = u := by
  cases n with
  | zero => exact Or.inl (by cases u <;> rfl)
  | succ n =>
    cases hu with
    | start hj =>
      have := (hy _ hj).2
      simp only [trail]
      split_ifs <;> simp [owner, this]
    | @enter j x b hj hx =>
      have back : (j + 1 + (φ.length - 1)) % φ.length = j := by
        rw [show j + 1 + (φ.length - 1) = j + φ.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      simp only [trail]
      split_ifs <;> cases h : v x <;> simp [owner, next, h, back]

private theorem route_trail :
    Route φ q (trail φ.length q v y u) (q + 5) ∧ trail φ.length q v y u 1 = u := by
  cases hu with
  | @start j hj =>
    refine ⟨⟨rfl, by simp [trail], le_rfl, fun i hi => Or.inl ?_, fun i hi i' hi' => ?_⟩,
      by simp [trail]⟩
    · obtain _ | i := i
      · simpa [trail] using .start hj
      have hm := (hy j hj).1
      obtain hi | rfl | rfl | rfl : i ≤ q ∨ i = q + 1 ∨ i = q + 2 ∨ i = q + 3 := by omega
      · simpa [trail, show i ≤ q + 1 by omega, hi] using .climb hj hi
      · simpa [trail] using .test hj hm
      · simpa [trail] using .pass hj hm
      · simpa [trail] using .leave hj
    · cases i <;> cases i' <;> grind [trail]
  | @enter j x b hj hx =>
    refine ⟨⟨rfl, by simp [trail], le_rfl, fun i hi => Or.inl ?_, fun i hi i' hi' => ?_⟩,
      by simp [trail]⟩
    · match i with
      | 0 => simpa [trail] using .enter hj hx
      | 1 => simpa [trail] using .pick (!v x) hj hx
      | 2 => simpa [trail] using .drop (!v x) hj hx
      | i + 3 =>
        have hj' : next φ.length (!v x) j < φ.length := by
          unfold next
          split_ifs <;> [exact hj; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hj)]
        obtain hi | rfl : i ≤ q ∨ i = q + 1 := by omega
        · simpa [trail, show i + 2 ≤ q + 3 by omega, hi] using .slide hj' hx hi
        · simpa [trail] using .stop hj' hx
    · cases i <;> cases i' <;> grind [trail]

end Trail

/-! ### Numbers for the vertices -/

open BitstringEncoding Computability

section Name

variable {α : Type} [BitstringEncoding α]

-- The number whose binary code is the code of `u` followed by a one.
private def name (u : α) : ℕ := decodeNat (bitEncode u ++ [true])

private theorem name_code (u : α) : bitEncode (name u) = bitEncode u ++ [true] := by
  rw [name, BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp [Cslib.Complexity.FramedCNF.normalizeNat]

private theorem name_injective : Function.Injective (name (α := α)) := fun u w h =>
  Encoding.encode_injective _ (List.append_cancel_right
    ((name_code u).symm.trans ((congrArg bitEncode h).trans (name_code w))))

-- The name of a list of pairs of numbers is above all of these numbers.
private theorem lt_name {l : List (ℕ × ℕ)} {z : ℕ × ℕ} (h : z ∈ l) :
    z.1 < name l ∧ z.2 < name l := by
  have hn : 2 ^ (bitEncode l).length ≤ name l := by
    rw [← Nat.lt_size, ← BinaryNatEncoding.length_bitEncode, name_code]
    simp
  have key {n : ℕ} (h : n.size ≤ (bitEncode l).length) : n < name l :=
    (Nat.size_le.mp h).trans_le hn
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  constructor <;> refine key ?_ <;>
    rw [PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, List.length_append,
      length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length] <;> omega

end Name

private def code : Vertex → ℕ × ℕ × ℕ × ℕ
  | s => (0, 0, 0, 0)
  | t => (1, 0, 0, 0)
  | c j k => (2, 0, j, k)
  | d j => (3, 0, j, 0)
  | a x j => (4, x, j, 0)
  | p x j b => (if b then 5 else 6, x, j, 0)
  | e x j k => (7, x, j, k)

private def decode : ℕ × ℕ × ℕ × ℕ → Vertex
  | (0, _) => s
  | (1, _) => t
  | (2, _, j, k) => c j k
  | (3, _, j, _) => d j
  | (4, x, j, _) => a x j
  | (5, x, j, _) => p x j true
  | (6, x, j, _) => p x j false
  | (_, x, j, k) => e x j k

private instance instBitstringEncodingVertex : BitstringEncoding Vertex where
  encode u := bitEncode (code u)
  decode w := (bitDecode w).map decode
  decode_encode u := by
    rw [bitDecode_bitEncode, Option.map_some]
    cases u with
    | p x j b => cases b <;> rfl
    | _ => rfl

/-! ### The instance of a formula -/

private def chain (q : ℕ) (f : ℕ → Vertex) : List (Vertex × Vertex) :=
  (List.range (q + 1)).map fun k => (f k, f (k + 1))

private def clauseArcs (q : ℕ) (C : CNFClause) (j : ℕ) : List (Vertex × Vertex) :=
  (s, c j 0) :: (d j, t) :: chain q (c j) ++
    C.flatMap fun y => [(c j (q + 1), p y.1 j y.2), (p y.1 j y.2, d j)]

private def copyArcs (m q x j : ℕ) : List (Vertex × Vertex) :=
  (s, a x j) :: (e x j (q + 1), t) :: chain q (e x j) ++
    [true, false].flatMap fun b => [(a x j, p x j b), (p x j b, e x (next m b j) 0)]

private def arcs (φ : CNF) (q : ℕ) : List (Vertex × Vertex) :=
  φ.zipIdx.flatMap fun C =>
    clauseArcs q C.1 C.2 ++ φ.flatten.flatMap fun y => copyArcs φ.length q y.1 C.2

private theorem mem_arcs {u w : Vertex} : (u, w) ∈ arcs φ q ↔ Arc φ q u w := by
  have hi {C j} : (C, j) ∈ φ.zipIdx ↔ ∃ hj : j < φ.length, φ[j] = C := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · intro h
    obtain ⟨⟨C, j⟩, hC, h⟩ := List.mem_flatMap.mp h
    obtain ⟨hj, rfl⟩ := hi.mp hC
    simp only [clauseArcs, copyArcs, chain, List.cons_append, List.mem_append, List.mem_cons,
      List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false,
      or_assoc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨b, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    exacts [.start hj, .leave hj, .climb hj (by omega), .test hj hy, .pass hj hy, .enter hj hy,
      .stop hj hy, .slide hj hy (by omega), .pick b hj hy, .drop b hj hy]
  · intro h
    have clause {j} (hj : j < φ.length) (h : (u, w) ∈ clauseArcs q φ[j] j) :
        (u, w) ∈ arcs φ q :=
      List.mem_flatMap.mpr ⟨_, hi.mpr ⟨hj, rfl⟩, List.mem_append_left _ h⟩
    have copy {j y} (hj : j < φ.length) (hy : y ∈ φ.flatten)
        (h : (u, w) ∈ copyArcs φ.length q y.1 j) : (u, w) ∈ arcs φ q :=
      List.mem_flatMap.mpr ⟨_, hi.mpr ⟨hj, rfl⟩,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hy, h⟩)⟩
    cases h with
    | start hj | leave hj => exact clause hj (by simp [clauseArcs])
    | climb hj hk => exact clause hj (by simpa [clauseArcs, chain] using Nat.lt_succ_of_le hk)
    | test hj hy | pass hj hy => exact clause hj (by simp [clauseArcs, chain, hy])
    | enter hj hy | stop hj hy => exact copy hj hy (by simp [copyArcs])
    | slide hj hy hk => exact copy hj hy (by simpa [copyArcs, chain] using Nat.lt_succ_of_le hk)
    | pick b hj hy | drop b hj hy => exact copy hj hy (by cases b <;> simp [copyArcs, chain])

-- The neighbors of `s`. The reversal makes the removal of repeated entries a left fold.
private def starts (φ : CNF) (q : ℕ) : List Vertex :=
  ((arcs φ q).flatMap fun z => if z.1 = s then [z.2] else []).reverse.dedup

private theorem mem_starts {u : Vertex} : u ∈ starts φ q ↔ Arc φ q s u := by
  simp [starts, ← mem_arcs, List.mem_flatMap]

-- The named arcs, each once, a vertex count above all names, and one path for each neighbor of `s`.
private def inst (q : ℕ) (φ : CNF) : FixedBoundInstance :=
  let E := ((arcs φ q).map fun z => (name z.1, name z.2)).reverse.dedup
  (name E + ((starts φ q).length + (q + 5)), E, name s, name t, (starts φ q).length)

private theorem mem_edges {z : ℕ × ℕ} :
    z ∈ (inst q φ).2.1 ↔ ∃ u w, Arc φ q u w ∧ (name u, name w) = z := by
  simp [inst, mem_arcs]

private theorem name_mem_edges {u w : Vertex} :
    (name u, name w) ∈ (inst q φ).2.1 ↔ Arc φ q u w := by
  simp [mem_edges, name_injective.eq_iff]

private theorem name_lt {u w : Vertex} (h : Arc φ q u w) :
    name u < (inst q φ).1 ∧ name w < (inst q φ).1 :=
  (lt_name (name_mem_edges.mpr h)).imp (Nat.lt_add_right _) (Nat.lt_add_right _)

private theorem wellFormed_inst (hφ : φ ≠ []) : WellFormed (withBound (inst q φ) (q + 5)) := by
  have hj : 0 < φ.length := List.length_pos_iff.mpr hφ
  have hst : name s ≠ name t := name_injective.ne (by simp)
  have hJ : 0 < (starts φ q).length := List.length_pos_of_mem (mem_starts.mpr (.start hj))
  refine ⟨⟨List.nodup_dedup _, fun z hz => ?_⟩, (name_lt (q := q) (.start hj)).1,
    (name_lt (q := q) (.leave hj)).2, hst, hJ, (Nat.le_add_right _ _).trans (Nat.le_add_left _ _),
    by simp, (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩
  obtain ⟨u, w, h, rfl⟩ := mem_edges.mp hz
  refine ⟨(name_lt h).1, (name_lt h).2, name_injective.ne (by cases h <;> simp), fun h' => ?_⟩
  have h' := name_mem_edges.mp h'
  cases h <;> cases h'

private theorem graph_adj {z z' : Fin (inst q φ).1} {u u' : Vertex} (hz : z.val = name u)
    (hz' : z'.val = name u') :
    (Graph (withBound (inst q φ) (q + 5))).Adj z z' ↔ Adj φ q u u' := by
  change z ≠ z' ∧ ((z.val, z'.val) ∈ (inst q φ).2.1 ∨ (z'.val, z.val) ∈ (inst q φ).2.1) ↔ _
  rw [hz, hz', name_mem_edges, name_mem_edges]
  refine and_iff_right_of_imp fun h e => ?_
  obtain rfl := name_injective (hz.symm.trans ((congrArg Fin.val e).trans hz'))
  rcases h with h | h <;> cases h

private theorem sat_of_feasible
    (h : MaximumLengthBoundedDisjointPathsFeasible (withBound (inst q φ) (q + 5))) :
    CNFSat φ := by
  obtain ⟨hs, ht, P, -, hd, hl⟩ := h
  -- The vertex of the graph of `φ` whose number is the `n`-th vertex of the `i`-th path.
  have hw (i n) (hn : n ≤ (P i).val.length) :
      ∃ u : Vertex, ((P i).val.getVert n).val = name u := by
    obtain hn | rfl := hn.lt_or_eq
    · obtain ⟨-, h | h⟩ := (P i).val.adj_getVert_succ hn <;>
        obtain ⟨u, w, -, h⟩ := mem_edges.mp h
      exacts [⟨u, (congrArg Prod.fst h).symm⟩, ⟨w, (congrArg Prod.snd h).symm⟩]
    · exact ⟨t, congrArg Fin.val (P i).val.getVert_length⟩
  have : Nonempty Vertex := ⟨s⟩
  choose! w hw using hw
  have eq (i) {n u} (hn : n ≤ (P i).val.length) {z} (h : (P i).val.getVert n = z)
      (hz : z.val = name u) : w i n = u :=
    name_injective ((hw i n hn).symm.trans ((congrArg Fin.val h).trans hz))
  have hr (i) : Route φ q (w i) (P i).val.length :=
    ⟨eq i (Nat.zero_le _) (P i).val.getVert_zero rfl, eq i le_rfl (P i).val.getVert_length rfl,
      hl i, fun n hn => (graph_adj (hw i n hn.le) (hw i (n + 1) hn)).mp
        ((P i).val.adj_getVert_succ hn), fun n hn n' hn' h => (P i).property.getVert_injOn hn hn'
          (Fin.ext (by rw [hw i n hn, hw i n' hn', h]))⟩
  have disjoint (i i') (hi : i ≠ i') (n) (hn : n ≤ (P i).val.length) (n')
      (hn' : n' ≤ (P i').val.length) (h : w i n = w i' n') : w i n = s ∨ w i n = t := by
    have he : (P i).val.getVert n = (P i').val.getVert n' :=
      Fin.ext (by rw [hw i n hn, hw i' n' hn', h])
    exact (hd i i' hi _ ((P i).val.getVert_mem_support n)
      (he ▸ (P i').val.getVert_mem_support n')).imp (eq i hn · rfl) (eq i hn · rfl)
  -- There are as many paths as neighbors of `s`, and different paths leave `s` differently.
  have pos (i) : 1 ≤ (P i).val.length := (hr i).lt (Nat.zero_le _) (by simp [(hr i).source])
  have first (i) : Arc φ q s (w i 1) := by
    have h := (hr i).adj 0 (pos i)
    rw [(hr i).source] at h
    exact h.resolve_right not_arc_s
  have inj : Function.Injective fun i => w i 1 := by
    intro i i' h
    by_contra hi
    have hs := first i
    rcases disjoint i i' hi 1 (pos i) 1 (pos i') h with h | h <;> rw [h] at hs <;> cases hs
  have perm : (List.ofFn fun i => w i 1).Perm (starts φ q) :=
    ((List.nodup_ofFn.mpr inj).subperm fun u hu => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact mem_starts.mpr (first i)).perm_of_length_le (by rw [List.length_ofFn]; exact le_rfl)
  exact sat_of_routes hr disjoint fun u hu =>
    List.mem_ofFn.mp (perm.mem_iff.mpr (mem_starts.mpr hu))

private theorem path_of_route {w : ℕ → Vertex} (hr : Route φ q w (q + 5))
    (hs : name s < (inst q φ).1) (ht : name t < (inst q φ).1) :
    ∃ p : (Graph (withBound (inst q φ) (q + 5))).Path ⟨name s, hs⟩ ⟨name t, ht⟩,
      p.val.support.map Fin.val = (List.range (q + 6)).map fun n => name (w n) := by
  have walk (n : ℕ) (hn : n ≤ q + 5) (z) (hz : z.val = name (w n)) :
      ∃ p : (Graph (withBound (inst q φ) (q + 5))).Walk ⟨name s, hs⟩ z,
        p.support.map Fin.val = (List.range (n + 1)).map fun n => name (w n) := by
    induction n generalizing z with
    | zero =>
      obtain rfl : ⟨name s, hs⟩ = z := Fin.ext (by rw [hz, hr.source])
      exact ⟨.nil, by simp [hr.source]⟩
    | succ n ih =>
      have ha := hr.adj n (by omega)
      have hlt : name (w n) < (inst q φ).1 :=
        ha.elim (fun h => (name_lt h).1) fun h => (name_lt h).2
      obtain ⟨p, hp⟩ := ih (by omega) ⟨_, hlt⟩ rfl
      have hadj := (graph_adj (z := ⟨_, hlt⟩) rfl hz).mpr ha
      exact ⟨p.concat hadj, by
        rw [SimpleGraph.Walk.support_concat, List.map_append, hp, List.range_succ (n := n + 1),
          List.map_append, List.map_singleton, List.map_singleton, hz]⟩
  obtain ⟨p, hp⟩ := walk (q + 5) le_rfl ⟨name t, ht⟩ (by rw [hr.target])
  refine ⟨⟨p, .mk' (.of_map Fin.val ?_)⟩, hp⟩
  rw [hp]
  refine List.nodup_range.map_on fun n hn n' hn' h => ?_
  rw [List.mem_range] at hn hn'
  exact hr.inj n (by omega) n' (by omega) (name_injective h)

private theorem feasible_of_sat (hφ : φ ≠ []) (h : CNFSat φ) :
    MaximumLengthBoundedDisjointPathsFeasible (withBound (inst q φ) (q + 5)) := by
  obtain ⟨v, hv⟩ := h
  have hj : 0 < φ.length := List.length_pos_iff.mpr hφ
  have hs := (name_lt (q := q) (.start hj)).1
  have ht := (name_lt (q := q) (.leave hj)).2
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ × Bool, ∀ j, (hj : j < φ.length) → y j ∈ φ[j] ∧
      v (y j).1 = (y j).2 := by
    choose! x b hx using hv
    exact ⟨fun j => (x (φ.getD j []), b (φ.getD j [])), fun j hj => by
      simpa only [List.getD_eq_getElem _ _ hj] using hx φ[j] (List.getElem_mem hj)⟩
  have hu (i : Fin (starts φ q).length) : Arc φ q s ((starts φ q).get i) :=
    mem_starts.mp (List.get_mem _ i)
  have inj {i i'} (h : (starts φ q).get i = (starts φ q).get i') : i = i' :=
    (List.nodup_dedup _).get_inj_iff.mp h
  choose P hP using fun i => path_of_route (route_trail hy (hu i)).1 hs ht
  have mem (i) {z} (hz : z ∈ (P i).val.support) : z = ⟨name s, hs⟩ ∨ z = ⟨name t, ht⟩ ∨
      ∃ x, name x = z.val ∧ owner φ.length v x = (starts φ q).get i := by
    have hz := List.mem_map_of_mem (f := Fin.val) hz
    rw [hP i] at hz
    obtain ⟨n, -, h⟩ := List.mem_map.mp hz
    refine (owner_trail hy (hu i) n).imp (fun h' => ?_) (Or.imp (fun h' => ?_) fun h' => ⟨_, h, h'⟩)
    · exact Fin.ext (by rw [← h, h'])
    · exact Fin.ext (by rw [← h, h'])
  refine ⟨hs, ht, P, fun i i' h => inj ?_, fun i i' hi z hz hz' => ?_, fun i => ?_⟩
  · have h := hP i
    rw [‹P i = P i'›, hP i'] at h
    have h := name_injective (List.map_inj_left.mp h 1 (by simp))
    rw [(route_trail hy (hu i)).2, (route_trail hy (hu i')).2] at h
    exact h.symm
  · rcases mem i hz with h | h | ⟨x, hx, h⟩
    · exact .inl h
    · exact .inr h
    rcases mem i' hz' with h' | h' | ⟨x', hx', h'⟩
    · exact .inl h'
    · exact .inr h'
    obtain rfl := name_injective (hx.trans hx'.symm)
    exact (hi (inj (h.symm.trans h'))).elim
  · have := congrArg List.length (hP i)
    simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_range] at this
    exact Nat.le_of_succ_le_succ this.le

private theorem fixedBoundDec_inst (hφ : φ ≠ []) :
    fixedBoundDec (q + 5) (bitEncode (inst q φ)) = true ↔ CNFSat φ := by
  simp only [fixedBoundDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed_inst hφ, true_and]
  exact ⟨sat_of_feasible, feasible_of_sat hφ⟩

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd succ natAdd natMul const singleton cons append listMap
  listFlatMap)

section Encoded

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyName : PolyRaw (name (α := α)) := by
  obtain ⟨F, hF, hu⟩ := const (α := α) true
  exact ⟨_, StreamScan.polyAppend polyId hF, fun u => by rw [name_code, hu]; rfl⟩

private theorem polyEq [DecidableEq α] {f g : β → α} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun z => decide (f z = g z) :=
  ((pair (hf.comp polyName) (hg.comp polyName)).comp PolyRaw.natEq).congr fun z => by
    simp only [name_injective.eq_iff]

-- Insertion into a list without repeated entries.
private theorem polyInsert [DecidableEq α] :
    PolyRaw fun z : List α × α => if z.2 ∈ z.1 then z.1 else z.2 :: z.1 := by
  have h : PolyRaw fun z : List α × α =>
      (z.1.flatMap fun u => if decide (u = z.2) then [true] else []).length :=
    (listFlatMap fst (PolyRaw.ite (polyEq snd (fst.comp snd)) (const _) (const _))).comp
      PolyRaw.length
  refine (PolyRaw.ite ((pair (const 0) h).comp PolyRaw.natLt) fst (cons snd fst)).congr fun z => ?_
  simp only [List.length_pos_iff, ne_eq, List.flatMap_eq_nil_iff, decide_eq_true_eq]
  simp

private theorem polyDedup [DecidableEq α] : PolyRaw fun l : List α => l.reverse.dedup := by
  have size (l l₀ : List α) :
      (bitEncode (l.foldl (fun l₀ u => if u ∈ l₀ then l₀ else u :: l₀) l₀)).length ≤
        (bitEncode l₀).length + (bitEncode l).length := by
    induction l generalizing l₀ with
    | nil => simp
    | cons u l ih =>
      refine (ih _).trans ?_
      dsimp only
      split_ifs <;> simp only [PolyRaw.encode_cons, List.length_append] <;> omega
  have h := PolyRaw.foldl (polyInsert (α := α)) Polynomial.X fun l₀ l => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (size l l₀).trans (by omega)
  refine ((pair (const []) PolyRaw.id).comp h).congr fun l => ?_
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l u ih => simp [ih, List.dedup_cons]

variable {f g h : β → ℕ} {b : β → Bool}

-- The code of a vertex is that of a tuple of numbers.
private theorem polyC (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun z => c (f z) (g z) :=
  pair (const 2) (pair (const 0) (pair hf hg))

private theorem polyD (hf : PolyRaw f) : PolyRaw fun z => d (f z) :=
  pair (const 3) (pair (const 0) (pair hf (const 0)))

private theorem polyA (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun z => a (f z) (g z) :=
  pair (const 4) (pair hf (pair hg (const 0)))

private theorem polyP (hf : PolyRaw f) (hg : PolyRaw g) (hb : PolyRaw b) :
    PolyRaw fun z => p (f z) (g z) (b z) :=
  pair (PolyRaw.ite hb (const 5) (const 6)) (pair hf (pair hg (const 0)))

private theorem polyE (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw fun z => e (f z) (g z) (h z) :=
  pair (const 7) (pair hf (pair hg hh))

private theorem polyNext (hf : PolyRaw f) (hb : PolyRaw b) (hg : PolyRaw g) :
    PolyRaw fun z => next (f z) (b z) (g z) :=
  PolyRaw.ite hb hg ((pair (hg.comp succ) hf).comp BinaryNatArith.natMod_raw)

private theorem polyChain (q : ℕ) {f : β → ℕ → Vertex} (hf : PolyRaw fun z : β × ℕ => f z.1 z.2) :
    PolyRaw fun z => chain q (f z) :=
  listMap (const _) (pair hf ((pair fst (snd.comp succ)).comp hf))

end Encoded

private theorem polyClauseArcs (q : ℕ) :
    PolyRaw fun z : CNFClause × ℕ => clauseArcs q z.1 z.2 := by
  have hj : PolyRaw fun z : (CNFClause × ℕ) × (ℕ × Bool) => z.1.2 := fst.comp snd
  have hp := polyP snd_fst hj snd_snd
  exact append (cons (pair (const s) (polyC snd (const 0))) (cons (pair (polyD snd) (const t))
    (polyChain q (polyC (fst.comp snd) snd))))
    (listFlatMap fst (cons (pair (polyC hj (const _)) hp) (singleton (pair hp (polyD hj)))))

private theorem polyCopyArcs (q : ℕ) :
    PolyRaw fun z : ℕ × ℕ × ℕ => copyArcs z.1 q z.2.1 z.2.2 := by
  have hx : PolyRaw fun z : (ℕ × ℕ × ℕ) × Bool => z.1.2.1 := fst.comp snd_fst
  have hj : PolyRaw fun z : (ℕ × ℕ × ℕ) × Bool => z.1.2.2 := fst.comp snd_snd
  have hp := polyP hx hj snd
  exact append (cons (pair (const s) (polyA snd_fst snd_snd))
    (cons (pair (polyE snd_fst snd_snd (const _)) (const t))
      (polyChain q (polyE (fst.comp snd_fst) (fst.comp snd_snd) snd))))
    (listFlatMap (const _) (cons (pair (polyA hx hj) hp)
      (singleton (pair hp (polyE hx (polyNext (fst.comp fst) snd hj) (const 0))))))

private theorem polyInst (q : ℕ) : PolyRaw (inst q) := by
  have hA : PolyRaw fun φ => arcs φ q := by
    refine listFlatMap PolyRaw.zipIdx (append (snd.comp (polyClauseArcs q)) (listFlatMap
      (fst.comp PolyRaw.flatten) ((pair ?_ (pair snd_fst ?_)).comp (polyCopyArcs q))))
    · exact (fst.comp fst).comp PolyRaw.length
    · exact fst.comp snd_snd
  have hM : PolyRaw fun φ => (arcs φ q).map fun z => (name z.1, name z.2) :=
    listMap hA (pair (snd_fst.comp polyName) (snd_snd.comp polyName))
  have hE := hM.comp polyDedup
  have hS : PolyRaw fun φ => (arcs φ q).flatMap fun z => if z.1 = s then [z.2] else [] :=
    (listFlatMap (f := fun _ (z : Vertex × Vertex) => if decide (z.1 = s) then [z.2] else []) hA
      (PolyRaw.ite (polyEq snd_fst (const s)) (singleton snd_snd) (const []))).congr fun φ => by
        simp only [decide_eq_true_eq]
  have hJ : PolyRaw fun φ => (starts φ q).length := (hS.comp polyDedup).comp PolyRaw.length
  exact pair (natAdd (hE.comp polyName) (natAdd hJ (const _)))
    (pair hE (pair (const _) (pair (const _) hJ)))

/-! ### 3-colorability as satisfiability -/

-- The variable `3 * u + k` says that the vertex `u` has color `k`. The first clause always holds
-- and makes the formula nonempty.
private def coloring (es : List (ℕ × ℕ)) : CNF :=
  [(0, true), (0, false)] :: es.flatMap fun z =>
    (List.range 3).map (fun k => (3 * z.1 + k, true)) ::
      (List.range 3).map (fun k => (3 * z.2 + k, true)) ::
        (List.range 3).map fun k => [(3 * z.1 + k, false), (3 * z.2 + k, false)]

private theorem sat_coloring (es : List (ℕ × ℕ)) :
    CNFSat (coloring es) ↔ ∃ f, Cslib.Complexity.Karp.ColProper f es := by
  have clause (v : ℕ → Bool) (C : CNFClause) :
      (∃ (x : ℕ) (b : Bool), (x, b) ∈ C ∧ v x = b) ↔ ∃ y ∈ C, v y.1 = y.2 := by simp
  have holds (v : ℕ → Bool) :
      (∀ C ∈ coloring es, ∃ (x : ℕ) (b : Bool), (x, b) ∈ C ∧ v x = b) ↔ ∀ z ∈ es,
        (∃ k < 3, v (3 * z.1 + k) = true) ∧ (∃ k < 3, v (3 * z.2 + k) = true) ∧
          ∀ k < 3, v (3 * z.1 + k) = false ∨ v (3 * z.2 + k) = false := by
    simp only [clause, coloring, List.forall_mem_cons, List.forall_mem_flatMap,
      List.forall_mem_map, List.exists_mem_cons_iff]
    simp
  simp only [CNFSat, holds]
  constructor
  · rintro ⟨v, hv⟩
    choose! f hf hv' using fun (u : ℕ) (h : ∃ k < 3, v (3 * u + k) = true) => h
    refine ⟨fun u => Fin.ofNat 3 (f u), fun z hz h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv z hz
    have e : f z.1 = f z.2 := by
      simpa [Nat.mod_eq_of_lt, hf _ h1, hf _ h2] using congrArg Fin.val h
    grind
  · rintro ⟨f, hf⟩
    obtain ⟨v, hv⟩ : ∃ v : ℕ → Bool, ∀ u, ∀ k < 3, v (3 * u + k) = decide (k = (f u).val) := by
      refine ⟨fun x => decide (x % 3 = (f (x / 3)).val), fun u k hk => ?_⟩
      dsimp only
      rw [show (3 * u + k) / 3 = u by omega, show (3 * u + k) % 3 = k by omega]
    refine ⟨v, fun z hz => ⟨⟨_, (f z.1).isLt, by simp [hv]⟩, ⟨_, (f z.2).isLt, by simp [hv]⟩,
      fun k hk => ?_⟩⟩
    grind [hf z hz, hv z.1 k hk, hv z.2 k hk]

private theorem polyColoring : PolyRaw coloring := by
  have hn (u : ℕ × ℕ → ℕ) (hu : PolyRaw u) :
      PolyRaw fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × ℕ => 3 * u z.1.2 + z.2 :=
    natAdd (natMul (const 3) ((fst.comp snd).comp hu)) snd
  have h1 := hn _ fst
  have h2 := hn _ snd
  exact cons (const _) (listFlatMap PolyRaw.id (cons (listMap (const _) (pair h1 (const _)))
    (cons (listMap (const _) (pair h2 (const _))) (listMap (const _)
      (cons (pair h1 (const _)) (singleton (pair h2 (const _))))))))

open GraphColoring GraphColoring.Hardness GraphColoring.Transducer Cslib.Complexity.Karp in
/-- **SAT reduces to MAXIMUM LENGTH-BOUNDED DISJOINT PATHS for every fixed `K ≥ 5`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND41], comment; Itai, Perl, and
Shiloach (1982). -/
public theorem satDec_polyManyOneRed_maximumLengthBoundedDisjointPathsFixedK (K : ℕ)
    (hK : 5 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (fixedBoundDec K) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hK
  obtain ⟨F, hF, he⟩ : PolyRaw fun g : GraphColoringInstance => inst q (coloring g.2.1) :=
    snd_fst.comp (polyColoring.comp (polyInst q))
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have ht := (gad_good n es n le_rfl hb').2
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    he, ← graphColoringDec_target hb, Bool.eq_iff_iff]
  refine .trans ?_ ((sat_coloring _).symm.trans (fixedBoundDec_inst (List.cons_ne_nil _ _)).symm)
  simp only [graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed_target hb',
    true_and]
  exact colorable_iff_exists_colProper fun e h => ⟨(ht e h).2.1, (ht e h).2.2.1, (ht e h).2.2.2.1⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK
