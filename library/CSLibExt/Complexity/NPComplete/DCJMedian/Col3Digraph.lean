/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedian.SwitchNetwork
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# 3-COLOR to tripartite Eulerian digraph triangle partition and DCJ median

For a loop-free graph `(n, es)` with `e = es.length`, `Q = 3 * (e + 2)`, and `V = 54*n*e + 111*n`,
this module constructs a tripartite Eulerian digraph `colWire n es` of max degree `6`:

- For each vertex `v < n` and color `c < 3`, an intact triangular torus `T(6, Q)` on slots
  `0, 1, 2`.
- For each `v < n`, a 12-vertex, 33-arc vertex clause gadget `G_3(v)` attached to the three
  disjoint `DOWN(0, 3*e)` triangles of `T_{v, 0}, T_{v, 1}, T_{v, 2}` plus three extra vertices
  `clauseV n e v l`.
- For each edge `j = (u, v)` in `es` and color `c < 3`, a 6-arc conflict cycle `G_2(j, c)` on
  slot `3` linking `UP(3, 3*j)` in `T_{u, c}` and `T_{v, c}`.

Combined with `SwitchNetwork.networkInstance_feasible_iff_triPartition`, this gives a computable
`DCJMedianInstance` `colInstance n es` satisfying `WellFormed (colInstance n es)` and reducing
`DCJMedianFeasible (colInstance n es)` to the existence of an exact directed triangle partition
(`colInstance_feasible_iff_triPartition`).

This 3-COLOR to tripartite Eulerian digraph construction (torus `T(6, Q)`, 12-vertex clause gadget
`G_3`, 6-cycle conflict gadget `G_2`, and the external adjacency list `colExtList`) is derived
here; the underlying four-extremity block canonicality enters through `Canonicality` and
`SwitchNetwork` (Theorem 5 of Tannier, Zheng and Sankoff (2009)).

## References

* E. Tannier, C. Zheng and D. Sankoff, *Multichromosomal median and halving problems under
  different genomic distances*, BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120
  (Theorem 5).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

-- ### Dimensions and vertex indexing

def colQ (e : ℕ) : ℕ := 3 * (e + 2)

def colV (n e : ℕ) : ℕ := 18 * colQ e * n + 3 * n

def colBudget (n e : ℕ) : ℕ := 2214 * n * e + 4567 * n + 12 * e

def torusIdx (e v c a b : ℕ) : ℕ := ((v * 3 + c) * colQ e + b) * 6 + a

def clauseIdx (n e v l : ℕ) : ℕ := 18 * colQ e * n + 3 * v + l

theorem torusIdx_lt {n e v c a b : ℕ} (hv : v < n) (hc : c < 3) (ha : a < 6)
    (hb : b < colQ e) : torusIdx e v c a b < 18 * colQ e * n := by
  unfold torusIdx
  have h1 : v * 3 + c + 1 ≤ 3 * n := by omega
  have h2 : (v * 3 + c) * colQ e + b < 3 * n * colQ e := by
    have hmul : (v * 3 + c + 1) * colQ e ≤ 3 * n * colQ e := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have h3 : ((v * 3 + c) * colQ e + b + 1) * 6 ≤ 3 * n * colQ e * 6 :=
    Nat.mul_le_mul_right 6 h2
  rw [Nat.add_mul, one_mul] at h3
  have h4 : 3 * n * colQ e * 6 = 18 * colQ e * n := by ring
  omega

theorem clauseIdx_lt {n e v l : ℕ} (hv : v < n) (hl : l < 3) :
    clauseIdx n e v l < colV n e := by
  unfold clauseIdx colV; omega

def torusV (n e : ℕ) (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ e)) :
    Fin (colV n e) :=
  ⟨torusIdx e v.val c.val a.val b.val,
    Nat.lt_of_lt_of_le (torusIdx_lt v.isLt c.isLt a.isLt b.isLt) (by unfold colV; omega)⟩

def clauseV (n e : ℕ) (v : Fin n) (l : Fin 3) : Fin (colV n e) :=
  ⟨clauseIdx n e v.val l.val, clauseIdx_lt v.isLt l.isLt⟩

def g3Idx (n e v l idx : ℕ) : ℕ :=
  if idx < 3 then
    match l with
    | 0 => torusIdx e v idx 0 (3 * e)
    | 1 => torusIdx e v idx 0 (3 * e + 1)
    | _ => torusIdx e v idx 1 (3 * e + 1)
  else clauseIdx n e v l

def g3V (n e : ℕ) (v : Fin n) (l : Fin 3) (idx : Fin 4) : Fin (colV n e) :=
  if h : idx.val < 3 then
    match l.val with
    | 0 => torusV n e v ⟨idx.val, h⟩ 0 ⟨3 * e, by unfold colQ; omega⟩
    | 1 => torusV n e v ⟨idx.val, h⟩ 0 ⟨3 * e + 1, by unfold colQ; omega⟩
    | _ => torusV n e v ⟨idx.val, h⟩ 1 ⟨3 * e + 1, by unfold colQ; omega⟩
  else clauseV n e v l

-- Vertex type equivalent to `Fin (colV n e)`: torus vertices plus extra clause vertices.
abbrev ColVert (n e : ℕ) := (Fin n × Fin 3 × Fin 6 × Fin (colQ e)) ⊕ (Fin n × Fin 3)

def colEncode (n e : ℕ) : ColVert n e → Fin (colV n e)
  | Sum.inl (v, c, a, b) => torusV n e v c a b
  | Sum.inr (v, l) => clauseV n e v l

def colDecode (n e : ℕ) (u : Fin (colV n e)) : ColVert n e :=
  if hu : u.val < 18 * colQ e * n then
    let a : Fin 6 := ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩
    let b : Fin (colQ e) := ⟨(u.val / 6) % colQ e, Nat.mod_lt _ (by unfold colQ; omega)⟩
    let vc := (u.val / 6) / colQ e
    have hvc : vc < 3 * n := by
      have h1 : u.val / 6 < 3 * colQ e * n := by
        have : 18 * colQ e * n = 3 * colQ e * n * 6 := by ring
        omega
      have h2 : u.val / 6 < colQ e * (3 * n) := by
        have : 3 * colQ e * n = colQ e * (3 * n) := by ring
        omega
      exact Nat.div_lt_of_lt_mul h2
    Sum.inl (⟨vc / 3, by omega⟩, ⟨vc % 3, Nat.mod_lt _ (by decide)⟩, a, b)
  else
    let off := u.val - 18 * colQ e * n
    have hoff : off < 3 * n := by have := u.isLt; unfold colV at this; omega
    Sum.inr (⟨off / 3, by omega⟩, ⟨off % 3, Nat.mod_lt _ (by decide)⟩)

theorem colDecode_torusV {n e : ℕ} (v : Fin n) (c : Fin 3) (a : Fin 6)
    (b : Fin (colQ e)) :
    colDecode n e (torusV n e v c a b) = Sum.inl (v, c, a, b) := by
  have hlt : (torusV n e v c a b).val < 18 * colQ e * n :=
    torusIdx_lt v.isLt c.isLt a.isLt b.isLt
  have hpos : 0 < colQ e := by unfold colQ; omega
  have hdiv6 : (torusV n e v c a b).val / 6 = (v.val * 3 + c.val) * colQ e + b.val := by
    simp only [torusV, torusIdx]; omega
  have hmod6 : (torusV n e v c a b).val % 6 = a.val := by
    simp only [torusV, torusIdx]; omega
  have hmodQ : ((torusV n e v c a b).val / 6) % colQ e = b.val := by
    rw [hdiv6, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  have hdivQ : ((torusV n e v c a b).val / 6) / colQ e = v.val * 3 + c.val := by
    rw [hdiv6, mul_comm (v.val * 3 + c.val), Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt,
      add_zero]
  unfold colDecode
  simp only [hlt, ↓reduceDIte, Sum.inl.injEq]
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext hmod6) (Fin.ext hmodQ)))
  · dsimp only; rw [hdivQ]; omega
  · dsimp only; rw [hdivQ]; omega

theorem colDecode_clauseV {n e : ℕ} (v : Fin n) (l : Fin 3) :
    colDecode n e (clauseV n e v l) = Sum.inr (v, l) := by
  have hge : ¬ (clauseV n e v l).val < 18 * colQ e * n := by simp only [clauseV, clauseIdx]; omega
  unfold colDecode
  simp only [hge, ↓reduceDIte, Sum.inr.injEq]
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [clauseV, clauseIdx] <;> omega

theorem colEncode_colDecode {n e : ℕ} (u : Fin (colV n e)) :
    colEncode n e (colDecode n e u) = u := by
  unfold colDecode
  by_cases hu : u.val < 18 * colQ e * n
  · simp only [hu, ↓reduceDIte, colEncode, torusV, torusIdx]
    apply Fin.ext
    dsimp only
    have h1 : (u.val / 6 / colQ e / 3 * 3 + u.val / 6 / colQ e % 3) = u.val / 6 / colQ e := by
      omega
    rw [h1]
    have h2 : u.val / 6 / colQ e * colQ e + u.val / 6 % colQ e = u.val / 6 := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    rw [h2]; omega
  · simp only [hu, ↓reduceDIte, colEncode, clauseV, clauseIdx]
    apply Fin.ext; dsimp only; omega

theorem torusV_inj {n e : ℕ} {v₁ v₂ : Fin n} {c₁ c₂ : Fin 3} {a₁ a₂ : Fin 6}
    {b₁ b₂ : Fin (colQ e)} (h : torusV n e v₁ c₁ a₁ b₁ = torusV n e v₂ c₂ a₂ b₂) :
    v₁ = v₂ ∧ c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have h' := congrArg (colDecode n e) h
  rw [colDecode_torusV, colDecode_torusV] at h'
  simpa using h'

private theorem clauseV_inj {n e : ℕ} {v₁ v₂ : Fin n} {l₁ l₂ : Fin 3}
    (h : clauseV n e v₁ l₁ = clauseV n e v₂ l₂) : v₁ = v₂ ∧ l₁ = l₂ := by
  have h' := congrArg (colDecode n e) h
  rw [colDecode_clauseV, colDecode_clauseV] at h'
  simpa using h'

private theorem torusV_ne_clauseV {n e : ℕ} (v₁ v₂ : Fin n) (c : Fin 3) (a : Fin 6)
    (b : Fin (colQ e)) (l : Fin 3) : torusV n e v₁ c a b ≠ clauseV n e v₂ l := by
  intro h
  have h' := congrArg (colDecode n e) h
  rw [colDecode_torusV, colDecode_clauseV] at h'
  cases h'

private theorem g3V_val (n e : ℕ) (v : Fin n) (l : Fin 3) (idx : Fin 4) :
    (g3V n e v l idx).val = g3Idx n e v.val l.val idx.val := by
  unfold g3V g3Idx
  split_ifs with h
  · fin_cases l <;> rfl
  · rfl

theorem g3V_inj {n e : ℕ} {v₁ v₂ : Fin n} {l₁ l₂ : Fin 3} {i₁ i₂ : Fin 4}
    (h : g3V n e v₁ l₁ i₁ = g3V n e v₂ l₂ i₂) : v₁ = v₂ ∧ l₁ = l₂ ∧ i₁ = i₂ := by
  unfold g3V at h
  split_ifs at h with h1 h2 h2
  · fin_cases l₁ <;> fin_cases l₂ <;> dsimp only at h
    · obtain ⟨hv, hc, -, -⟩ := torusV_inj h
      exact ⟨hv, rfl, Fin.ext (by simpa using congrArg Fin.val hc)⟩
    · obtain ⟨-, -, -, hb⟩ := torusV_inj h; simp only [Fin.ext_iff] at hb; omega
    · obtain ⟨-, -, ha, -⟩ := torusV_inj h; simp only [Fin.ext_iff] at ha; omega
    · obtain ⟨-, -, -, hb⟩ := torusV_inj h; simp only [Fin.ext_iff] at hb; omega
    · obtain ⟨hv, hc, -, -⟩ := torusV_inj h
      exact ⟨hv, rfl, Fin.ext (by simpa using congrArg Fin.val hc)⟩
    · obtain ⟨-, -, ha, -⟩ := torusV_inj h; simp only [Fin.ext_iff] at ha; omega
    · obtain ⟨-, -, ha, -⟩ := torusV_inj h; simp only [Fin.ext_iff] at ha; omega
    · obtain ⟨-, -, ha, -⟩ := torusV_inj h; simp only [Fin.ext_iff] at ha; omega
    · obtain ⟨hv, hc, -, -⟩ := torusV_inj h
      exact ⟨hv, rfl, Fin.ext (by simpa using congrArg Fin.val hc)⟩
  · fin_cases l₁ <;> (simp only at h; exact absurd h (torusV_ne_clauseV _ _ _ _ _ _))
  · fin_cases l₂ <;> (simp only at h; exact absurd h.symm (torusV_ne_clauseV _ _ _ _ _ _))
  · obtain ⟨hv, hl⟩ := clauseV_inj h
    exact ⟨hv, hl, Fin.ext (by omega)⟩

-- Tripartite layer on `Fin (colV n e)`.
def colLayer (n e : ℕ) (u : Fin (colV n e)) : ZMod 3 :=
  match colDecode n e u with
  | Sum.inl (_, _, a, b) => (a.val + b.val : ℕ)
  | Sum.inr (_, l) => (l.val : ℕ)

private theorem colLayer_torusV (n e : ℕ) (v : Fin n) (c : Fin 3) (a : Fin 6)
    (b : Fin (colQ e)) : colLayer n e (torusV n e v c a b) = (a.val + b.val : ℕ) := by
  simp [colLayer, colDecode_torusV]

private theorem colLayer_clauseV (n e : ℕ) (v : Fin n) (l : Fin 3) :
    colLayer n e (clauseV n e v l) = (l.val : ℕ) := by
  simp [colLayer, colDecode_clauseV]

private theorem colLayer_g3V (n e : ℕ) (v : Fin n) (l : Fin 3) (idx : Fin 4) :
    colLayer n e (g3V n e v l idx) = (l.val : ℕ) := by
  have h3e : ((3 * e : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_mul]; change (0 : ZMod 3) * _ = 0; rw [zero_mul]
  by_cases h : idx.val < 3
  · fin_cases l <;>
    · simp only [g3V, h, ↓reduceDIte, colLayer_torusV, Nat.cast_add, h3e]
      decide
  · simp only [g3V, h, ↓reduceDIte]
    exact colLayer_clauseV n e v l

-- ### Static finite table for the 12-vertex, 33-arc vertex clause gadget `G_3`

def g3Arcs : List ((Fin 3 × Fin 4 × Fin 6) × (Fin 3 × Fin 4 × Fin 6)) :=
  [((0, 0, 3), (1, 2, 3)), ((0, 0, 4), (1, 3, 0)), ((0, 1, 3), (1, 2, 4)), ((0, 1, 4), (1, 3, 1)),
   ((0, 2, 3), (1, 0, 3)), ((0, 2, 4), (1, 1, 3)), ((0, 2, 5), (1, 3, 2)), ((0, 3, 0), (1, 0, 4)),
   ((0, 3, 1), (1, 1, 4)), ((0, 3, 2), (1, 2, 5)), ((0, 3, 3), (1, 3, 3)),
   ((1, 0, 3), (2, 1, 3)), ((1, 0, 4), (2, 2, 3)), ((1, 1, 3), (2, 0, 3)), ((1, 1, 4), (2, 2, 4)),
   ((1, 2, 3), (2, 0, 4)), ((1, 2, 4), (2, 1, 4)), ((1, 2, 5), (2, 3, 0)), ((1, 3, 0), (2, 0, 5)),
   ((1, 3, 1), (2, 1, 5)), ((1, 3, 2), (2, 2, 5)), ((1, 3, 3), (2, 3, 1)),
   ((2, 0, 3), (0, 1, 3)), ((2, 0, 4), (0, 2, 3)), ((2, 0, 5), (0, 3, 0)), ((2, 1, 3), (0, 0, 3)),
   ((2, 1, 4), (0, 2, 4)), ((2, 1, 5), (0, 3, 1)), ((2, 2, 3), (0, 0, 4)), ((2, 2, 4), (0, 1, 4)),
   ((2, 2, 5), (0, 3, 2)), ((2, 3, 0), (0, 2, 5)), ((2, 3, 1), (0, 3, 3))]

def g3Loops : List (Fin 3 × Fin 4 × Fin 6) :=
  [(0, 0, 5), (0, 1, 5), (0, 3, 4), (0, 3, 5),
   (1, 0, 5), (1, 1, 5), (1, 3, 4), (1, 3, 5),
   (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5)]

def g3Fwd (p : Fin 3 × Fin 4 × Fin 6) : Fin 3 × Fin 4 × Fin 6 :=
  (g3Arcs.findSome? fun e => if e.1 = p then some e.2 else none).getD p

def g3Bwd (p : Fin 3 × Fin 4 × Fin 6) : Fin 3 × Fin 4 × Fin 6 :=
  (g3Arcs.findSome? fun e => if e.2 = p then some e.1 else none).getD p

def g3IsArc (p : Fin 3 × Fin 4 × Fin 6) : Bool :=
  g3Arcs.any fun e => e.1 == p

theorem g3Fwd_g3Bwd : ∀ p, g3Fwd (g3Bwd p) = p := by decide
private theorem g3Bwd_g3Fwd : ∀ p, g3Bwd (g3Fwd p) = p := by decide
theorem g3Fwd_eq_self_iff : ∀ p, g3Fwd p = p ↔ g3IsArc p = false := by decide
private theorem g3Fwd_layer : ∀ p, g3IsArc p = true →
    ((g3Fwd p).1.val : ZMod 3) = (p.1.val : ZMod 3) + 1 := by decide
private theorem g3Fwd_valid : ∀ p, (p.2.1.val = 3 ∨ 3 ≤ p.2.2.val) →
    (g3Fwd p).2.1.val = 3 ∨ 3 ≤ (g3Fwd p).2.2.val := by decide
private theorem g3Bwd_valid : ∀ p, (p.2.1.val = 3 ∨ 3 ≤ p.2.2.val) →
    (g3Bwd p).2.1.val = 3 ∨ 3 ≤ (g3Bwd p).2.2.val := by decide
private theorem g3Arcs_nodup : (g3Arcs.map Prod.fst).Nodup := by decide
theorem g3Src_iff : ∀ p, (p ∈ g3Arcs.map Prod.fst ∨ p ∈ g3Loops) ↔
    (p.2.1.val = 3 ∨ 3 ≤ p.2.2.val) := by decide
theorem g3Arcs_fst_mem_iff : ∀ p, p ∈ g3Arcs.map Prod.fst ↔ g3IsArc p = true := by decide
private theorem g3Arcs_snd_eq : ∀ e ∈ g3Arcs, g3Fwd e.1 = e.2 := by decide
theorem g3Loops_mem_iff : ∀ p, p ∈ g3Loops ↔
    (p.2.1.val = 3 ∨ 3 ≤ p.2.2.val) ∧ g3IsArc p = false := by decide

-- ### Vertex-slot wiring bijection `colWire`

def isG3Hole (e a b : ℕ) : Bool :=
  (a == 0 && b == 3 * e) || (a == 0 && b == 3 * e + 1) || (a == 1 && b == 3 * e + 1)

def g3HoleLayer (e a b : ℕ) : Fin 3 :=
  if a == 0 && b == 3 * e then 0 else if a == 0 && b == 3 * e + 1 then 1 else 2

def isG2Hole (e a b : ℕ) : Bool :=
  decide (b < 3 * e) && ((a == 3 && b % 3 == 0) || (a == 4 && (b % 3 == 0 || b % 3 == 1)))

def colWireFwd (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (p : Fin (colV n es.length) × Fin 6) : Fin (colV n es.length) × Fin 6 :=
  let e := es.length
  let Q := colQ e
  match colDecode n e p.1, p.2.val with
  | Sum.inl (v, c, a, b), 0 =>
    (torusV n e v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 0)
  | Sum.inl (v, c, a, b), 1 =>
    (torusV n e v c a ⟨(b.val + 1) % Q, Nat.mod_lt _ (by unfold Q colQ; omega)⟩, 1)
  | Sum.inl (v, c, a, b), 2 =>
    (torusV n e v c ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
      ⟨(b.val + Q - 1) % Q, Nat.mod_lt _ (by unfold Q colQ; omega)⟩, 2)
  | Sum.inl (v, c, a, b), _ =>
    if isG3Hole e a.val b.val then
      let q := g3Fwd (g3HoleLayer e a.val b.val, ⟨c.val, by omega⟩, p.2)
      (g3V n e v q.1 q.2.1, q.2.2)
    else if p.2.val = 3 ∧ isG2Hole e a.val b.val then
      if hbj : b.val / 3 < e then
        let edge := es[b.val / 3]'hbj
        have hedge := hb edge (List.getElem_mem hbj)
        let j3 := 3 * (b.val / 3)
        if v.val = edge.1 then
          let w : Fin n := ⟨edge.2, hedge.2.1⟩
          if a.val = 3 then (torusV n e w c 4 ⟨j3, by unfold colQ; omega⟩, 3)
          else if b.val % 3 = 0 then (torusV n e w c 4 ⟨j3 + 1, by unfold colQ; omega⟩, 3)
          else (torusV n e w c 3 ⟨j3, by unfold colQ; omega⟩, 3)
        else if v.val = edge.2 then
          let w : Fin n := ⟨edge.1, hedge.1⟩
          if a.val = 3 then (torusV n e w c 4 ⟨j3, by unfold colQ; omega⟩, 3)
          else if b.val % 3 = 0 then (torusV n e w c 4 ⟨j3 + 1, by unfold colQ; omega⟩, 3)
          else (torusV n e w c 3 ⟨j3, by unfold colQ; omega⟩, 3)
        else p
      else p
    else p
  | Sum.inr (v, l), _ =>
    let q := g3Fwd (l, 3, p.2)
    (g3V n e v q.1 q.2.1, q.2.2)

def colWireBwd (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (p : Fin (colV n es.length) × Fin 6) : Fin (colV n es.length) × Fin 6 :=
  let e := es.length
  let Q := colQ e
  match colDecode n e p.1, p.2.val with
  | Sum.inl (v, c, a, b), 0 =>
    (torusV n e v c ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩ b, 0)
  | Sum.inl (v, c, a, b), 1 =>
    (torusV n e v c a ⟨(b.val + Q - 1) % Q, Nat.mod_lt _ (by unfold Q colQ; omega)⟩, 1)
  | Sum.inl (v, c, a, b), 2 =>
    (torusV n e v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
      ⟨(b.val + 1) % Q, Nat.mod_lt _ (by unfold Q colQ; omega)⟩, 2)
  | Sum.inl (v, c, a, b), _ =>
    if isG3Hole e a.val b.val then
      let q := g3Bwd (g3HoleLayer e a.val b.val, ⟨c.val, by omega⟩, p.2)
      (g3V n e v q.1 q.2.1, q.2.2)
    else if p.2.val = 3 ∧ isG2Hole e a.val b.val then
      if hbj : b.val / 3 < e then
        let edge := es[b.val / 3]'hbj
        have hedge := hb edge (List.getElem_mem hbj)
        let j3 := 3 * (b.val / 3)
        if v.val = edge.1 then
          let w : Fin n := ⟨edge.2, hedge.2.1⟩
          if a.val = 3 then (torusV n e w c 4 ⟨j3 + 1, by unfold colQ; omega⟩, 3)
          else if b.val % 3 = 0 then (torusV n e w c 3 ⟨j3, by unfold colQ; omega⟩, 3)
          else (torusV n e w c 4 ⟨j3, by unfold colQ; omega⟩, 3)
        else if v.val = edge.2 then
          let w : Fin n := ⟨edge.1, hedge.1⟩
          if a.val = 3 then (torusV n e w c 4 ⟨j3 + 1, by unfold colQ; omega⟩, 3)
          else if b.val % 3 = 0 then (torusV n e w c 3 ⟨j3, by unfold colQ; omega⟩, 3)
          else (torusV n e w c 4 ⟨j3, by unfold colQ; omega⟩, 3)
        else p
      else p
    else p
  | Sum.inr (v, l), _ =>
    let q := g3Bwd (l, 3, p.2)
    (g3V n e v q.1 q.2.1, q.2.2)

theorem colWireFwd_torus_0 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) :
    colWireFwd n es hb (torusV n es.length v c a b, 0) =
      (torusV n es.length v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 0) := by
  simp [colWireFwd, colDecode_torusV]

theorem colWireFwd_torus_1 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) :
    colWireFwd n es hb (torusV n es.length v c a b, 1) =
      (torusV n es.length v c a
        ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩, 1) := by
  simp [colWireFwd, colDecode_torusV]

theorem colWireFwd_torus_2 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) :
    colWireFwd n es hb (torusV n es.length v c a b, 2) =
      (torusV n es.length v c ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
        ⟨(b.val + colQ es.length - 1) % colQ es.length,
          Nat.mod_lt _ (by unfold colQ; omega)⟩, 2) := by
  simp [colWireFwd, colDecode_torusV]

theorem colWireBwd_torus_0 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) :
    colWireBwd n es hb (torusV n es.length v c a b, 0) =
      (torusV n es.length v c ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩ b, 0) := by
  simp [colWireBwd, colDecode_torusV]

theorem colWireBwd_torus_1 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) :
    colWireBwd n es hb (torusV n es.length v c a b, 1) =
      (torusV n es.length v c a
        ⟨(b.val + colQ es.length - 1) % colQ es.length,
          Nat.mod_lt _ (by unfold colQ; omega)⟩, 1) := by
  simp [colWireBwd, colDecode_torusV]

theorem colWireBwd_torus_2 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) :
    colWireBwd n es hb (torusV n es.length v c a b, 2) =
      (torusV n es.length v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
        ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩, 2) := by
  simp [colWireBwd, colDecode_torusV]

theorem colWireFwd_g3V {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (l : Fin 3) (idx : Fin 4) (s : Fin 6)
    (hvalid : idx.val = 3 ∨ 3 ≤ s.val) :
    colWireFwd n es hb (g3V n es.length v l idx, s) =
      let q := g3Fwd (l, idx, s)
      (g3V n es.length v q.1 q.2.1, q.2.2) := by
  by_cases hidx : idx.val < 3
  · have hs3 : 3 ≤ s.val := hvalid.resolve_left (by omega)
    have hfin : (⟨idx.val, hidx⟩ : Fin 3).val = idx.val := rfl
    fin_cases s <;> dsimp only at hs3 ⊢ <;> try omega
    all_goals
      fin_cases l <;>
        simp [colWireFwd, g3V, hidx, colDecode_torusV, isG3Hole, g3HoleLayer]
  · have hidx3 : idx = 3 := Fin.ext (by omega)
    subst hidx3
    have hcl : g3V n es.length v l 3 = clauseV n es.length v l := by simp [g3V]
    rw [hcl]
    fin_cases s <;> simp [colWireFwd, colDecode_clauseV]

theorem colWireBwd_g3V {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (l : Fin 3) (idx : Fin 4) (s : Fin 6)
    (hvalid : idx.val = 3 ∨ 3 ≤ s.val) :
    colWireBwd n es hb (g3V n es.length v l idx, s) =
      let q := g3Bwd (l, idx, s)
      (g3V n es.length v q.1 q.2.1, q.2.2) := by
  by_cases hidx : idx.val < 3
  · have hs3 : 3 ≤ s.val := hvalid.resolve_left (by omega)
    fin_cases s <;> dsimp only at hs3 ⊢ <;> try omega
    all_goals
      fin_cases l <;>
        simp [colWireBwd, g3V, hidx, colDecode_torusV, isG3Hole, g3HoleLayer]
  · have hidx3 : idx = 3 := Fin.ext (by omega)
    subst hidx3
    have hcl : g3V n es.length v l 3 = clauseV n es.length v l := by simp [g3V]
    rw [hcl]
    fin_cases s <;> simp [colWireBwd, colDecode_clauseV]

theorem colWireFwd_g2 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (j : Fin es.length) (c : Fin 3) :
    let edge := es[j.val]'j.isLt
    have hedge := hb edge (List.getElem_mem j.isLt)
    let u : Fin n := ⟨edge.1, hedge.1⟩
    let v : Fin n := ⟨edge.2, hedge.2.1⟩
    let b0 : Fin (colQ es.length) := ⟨3 * j.val, by unfold colQ; omega⟩
    let b1 : Fin (colQ es.length) := ⟨3 * j.val + 1, by unfold colQ; omega⟩
    colWireFwd n es hb (torusV n es.length u c 3 b0, 3) = (torusV n es.length v c 4 b0, 3) ∧
    colWireFwd n es hb (torusV n es.length v c 4 b0, 3) = (torusV n es.length u c 4 b1, 3) ∧
    colWireFwd n es hb (torusV n es.length u c 4 b1, 3) = (torusV n es.length v c 3 b0, 3) ∧
    colWireFwd n es hb (torusV n es.length v c 3 b0, 3) = (torusV n es.length u c 4 b0, 3) ∧
    colWireFwd n es hb (torusV n es.length u c 4 b0, 3) = (torusV n es.length v c 4 b1, 3) ∧
    colWireFwd n es hb (torusV n es.length v c 4 b1, 3) = (torusV n es.length u c 3 b0, 3) := by
  intro edge hedge u v b0 b1
  have hne' : v.val ≠ u.val := hedge.2.2.symm
  have hj0 : (3 * j.val) / 3 = j.val := by omega
  have hj1 : (3 * j.val + 1) / 3 = j.val := by omega
  have hm0 : (3 * j.val) % 3 = 0 := by omega
  have hm1 : (3 * j.val + 1) % 3 = 1 := by omega
  have hlt0 : 3 * j.val < 3 * es.length := by omega
  have hlt1 : 3 * j.val + 1 < 3 * es.length := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [colWireFwd, colDecode_torusV, isG3Hole, isG2Hole, b0, b1, u, v, edge,
      hj0, hj1, hm0, hm1, hlt0, hlt1, j.isLt, hne']

theorem colWireBwd_g2 {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (j : Fin es.length) (c : Fin 3) :
    let edge := es[j.val]'j.isLt
    have hedge := hb edge (List.getElem_mem j.isLt)
    let u : Fin n := ⟨edge.1, hedge.1⟩
    let v : Fin n := ⟨edge.2, hedge.2.1⟩
    let b0 : Fin (colQ es.length) := ⟨3 * j.val, by unfold colQ; omega⟩
    let b1 : Fin (colQ es.length) := ⟨3 * j.val + 1, by unfold colQ; omega⟩
    colWireBwd n es hb (torusV n es.length v c 4 b0, 3) = (torusV n es.length u c 3 b0, 3) ∧
    colWireBwd n es hb (torusV n es.length u c 4 b1, 3) = (torusV n es.length v c 4 b0, 3) ∧
    colWireBwd n es hb (torusV n es.length v c 3 b0, 3) = (torusV n es.length u c 4 b1, 3) ∧
    colWireBwd n es hb (torusV n es.length u c 4 b0, 3) = (torusV n es.length v c 3 b0, 3) ∧
    colWireBwd n es hb (torusV n es.length v c 4 b1, 3) = (torusV n es.length u c 4 b0, 3) ∧
    colWireBwd n es hb (torusV n es.length u c 3 b0, 3) = (torusV n es.length v c 4 b1, 3) := by
  intro edge hedge u v b0 b1
  have hne' : v.val ≠ u.val := hedge.2.2.symm
  have hj0 : (3 * j.val) / 3 = j.val := by omega
  have hj1 : (3 * j.val + 1) / 3 = j.val := by omega
  have hm0 : (3 * j.val) % 3 = 0 := by omega
  have hm1 : (3 * j.val + 1) % 3 = 1 := by omega
  have hlt0 : 3 * j.val < 3 * es.length := by omega
  have hlt1 : 3 * j.val + 1 < 3 * es.length := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [colWireBwd, colDecode_torusV, isG3Hole, isG2Hole, b0, b1, u, v, edge,
      hj0, hj1, hm0, hm1, hlt0, hlt1, j.isLt, hne']

theorem colQ_add_sub_one {e b : ℕ} (hb : b < colQ e) :
    ((b + colQ e - 1) % colQ e + 1) % colQ e = b := by
  have hQ : 0 < colQ e := by unfold colQ; omega
  by_cases h0 : b = 0
  · subst h0
    rw [zero_add]
    have h1 : (colQ e - 1) % colQ e = colQ e - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show colQ e - 1 + 1 = colQ e by omega, Nat.mod_self]
  · have h1 : (b + colQ e - 1) % colQ e = b - 1 := by
      rw [show b + colQ e - 1 = (b - 1) + colQ e by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show b - 1 + 1 = b by omega, Nat.mod_eq_of_lt hb]

theorem colQ_sub_add_one {e b : ℕ} (hb : b < colQ e) :
    ((b + 1) % colQ e + colQ e - 1) % colQ e = b := by
  have hQ : 0 < colQ e := by unfold colQ; omega
  by_cases htop : b + 1 = colQ e
  · rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (b + 1) % colQ e = b + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show b + 1 + colQ e - 1 = b + colQ e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem torusV_eq_g3V_of_isG3Hole {n e : ℕ} (v : Fin n) (c : Fin 3) (a : Fin 6)
    (b : Fin (colQ e)) (hg3 : isG3Hole e a.val b.val = true) :
    ∃ l : Fin 3, torusV n e v c a b = g3V n e v l ⟨c.val, by omega⟩ := by
  have hcase : (a.val = 0 ∧ b.val = 3 * e) ∨ (a.val = 0 ∧ b.val = 3 * e + 1) ∨
      (a.val = 1 ∧ b.val = 3 * e + 1) := by
    simp only [isG3Hole, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg3; tauto
  rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
  · exact ⟨0, by simp only [g3V, c.isLt, ↓reduceDIte]; congr 1 <;> exact Fin.ext (by assumption)⟩
  · exact ⟨1, by simp only [g3V, c.isLt, ↓reduceDIte]; congr 1 <;> exact Fin.ext (by assumption)⟩
  · exact ⟨2, by simp only [g3V, c.isLt, ↓reduceDIte]; congr 1 <;> exact Fin.ext (by assumption)⟩

theorem colWireFwd_bwd {n : ℕ} (es : List (ℕ × ℕ))
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (p : Fin (colV n es.length) × Fin 6) :
    colWireFwd n es hb (colWireBwd n es hb p) = p := by
  rcases p with ⟨u, s⟩
  have hQ : 0 < colQ es.length := by unfold colQ; omega
  rw [← colEncode_colDecode u]
  rcases colDecode n es.length u with ⟨v, c, a, b⟩ | ⟨v, l⟩
  · dsimp only [colEncode]
    by_cases hs0 : s = 0
    · subst hs0; rw [colWireBwd_torus_0, colWireFwd_torus_0]
      congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
    by_cases hs1 : s = 1
    · subst hs1; rw [colWireBwd_torus_1, colWireFwd_torus_1]
      congr 1; congr 1; exact Fin.ext (colQ_add_sub_one b.isLt)
    by_cases hs2 : s = 2
    · subst hs2; rw [colWireBwd_torus_2, colWireFwd_torus_2]
      congr 1; congr 1
      · exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (colQ_sub_add_one b.isLt)
    have hs3 : 3 ≤ s.val := by
      have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
      have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
      have h2 : s.val ≠ 2 := fun h => hs2 (Fin.ext h)
      omega
    by_cases hg3 : isG3Hole es.length a.val b.val = true
    · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
      rw [heq, colWireBwd_g3V _ _ _ _ (Or.inr hs3),
        colWireFwd_g3V _ _ _ _ (g3Bwd_valid _ (Or.inr hs3)), g3Fwd_g3Bwd]
    by_cases hslot3 : s = 3 ∧ isG2Hole es.length a.val b.val = true
    · obtain ⟨rfl, hg2⟩ := hslot3
      have hblt : b.val < 3 * es.length := by
        simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
      set j : Fin es.length := ⟨b.val / 3, by omega⟩
      have hedge := hb (es[j.val]'j.isLt) (List.getElem_mem j.isLt)
      have hcase : (a.val = 3 ∧ b.val = 3 * j.val) ∨ (a.val = 4 ∧ b.val = 3 * j.val) ∨
          (a.val = 4 ∧ b.val = 3 * j.val + 1) := by
        simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hg2
        rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
        · exact Or.inl ⟨ha3, by simp [j]; omega⟩
        · exact Or.inr (Or.inl ⟨ha4, by simp [j]; omega⟩)
        · exact Or.inr (Or.inr ⟨ha4, by simp [j]; omega⟩)
      by_cases hvu : v.val = (es[j.val]'j.isLt).1
      · have hveq : v = ⟨(es[j.val]'j.isLt).1, hedge.1⟩ := Fin.ext hvu
        obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
        obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := colWireBwd_g2 (hb := hb) j c
        rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 3
                ⟨3 * j.val, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hb6, hf6]
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
                ⟨3 * j.val, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hb4, hf4]
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
                ⟨3 * j.val + 1, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hb2, hf2]
      · by_cases hvv : v.val = (es[j.val]'j.isLt).2
        · have hveq : v = ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ := Fin.ext hvv
          obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
          obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := colWireBwd_g2 (hb := hb) j c
          rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 3
                  ⟨3 * j.val, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hb3, hf3]
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
                  ⟨3 * j.val, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hb1, hf1]
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
                  ⟨3 * j.val + 1, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hb5, hf5]
        · have hbwd : colWireBwd n es hb (torusV n es.length v c a b, 3) =
              (torusV n es.length v c a b, 3) := by
            simp [colWireBwd, colDecode_torusV, hg3, hg2, show b.val / 3 < es.length by omega,
              hvu, hvv, j]
          have hfwd : colWireFwd n es hb (torusV n es.length v c a b, 3) =
              (torusV n es.length v c a b, 3) := by
            simp [colWireFwd, colDecode_torusV, hg3, hg2, show b.val / 3 < es.length by omega,
              hvu, hvv, j]
          rw [hbwd, hfwd]
    · have hnot : ¬ (s.val = 3 ∧ isG2Hole es.length a.val b.val = true) := fun ⟨h1, h2⟩ =>
        hslot3 ⟨Fin.ext h1, h2⟩
      have hbwd : colWireBwd n es hb (torusV n es.length v c a b, s) =
          (torusV n es.length v c a b, s) := by
        fin_cases s <;> simp_all [colWireBwd, colDecode_torusV]
      have hfwd : colWireFwd n es hb (torusV n es.length v c a b, s) =
          (torusV n es.length v c a b, s) := by
        fin_cases s <;> simp_all [colWireFwd, colDecode_torusV]
      rw [hbwd, hfwd]
  · dsimp only [colEncode]
    have hcl : clauseV n es.length v l = g3V n es.length v l 3 := by simp [g3V]
    rw [hcl, colWireBwd_g3V _ _ _ _ (Or.inl rfl),
      colWireFwd_g3V _ _ _ _ (g3Bwd_valid _ (Or.inl rfl)), g3Fwd_g3Bwd]

theorem colWireBwd_fwd {n : ℕ} (es : List (ℕ × ℕ))
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (p : Fin (colV n es.length) × Fin 6) :
    colWireBwd n es hb (colWireFwd n es hb p) = p := by
  rcases p with ⟨u, s⟩
  have hQ : 0 < colQ es.length := by unfold colQ; omega
  rw [← colEncode_colDecode u]
  rcases colDecode n es.length u with ⟨v, c, a, b⟩ | ⟨v, l⟩
  · dsimp only [colEncode]
    by_cases hs0 : s = 0
    · subst hs0; rw [colWireFwd_torus_0, colWireBwd_torus_0]
      congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
    by_cases hs1 : s = 1
    · subst hs1; rw [colWireFwd_torus_1, colWireBwd_torus_1]
      congr 1; congr 1; exact Fin.ext (colQ_sub_add_one b.isLt)
    by_cases hs2 : s = 2
    · subst hs2; rw [colWireFwd_torus_2, colWireBwd_torus_2]
      congr 1; congr 1
      · exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (colQ_add_sub_one b.isLt)
    have hs3 : 3 ≤ s.val := by
      have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
      have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
      have h2 : s.val ≠ 2 := fun h => hs2 (Fin.ext h)
      omega
    by_cases hg3 : isG3Hole es.length a.val b.val = true
    · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
      rw [heq, colWireFwd_g3V _ _ _ _ (Or.inr hs3),
        colWireBwd_g3V _ _ _ _ (g3Fwd_valid _ (Or.inr hs3)), g3Bwd_g3Fwd]
    by_cases hslot3 : s = 3 ∧ isG2Hole es.length a.val b.val = true
    · obtain ⟨rfl, hg2⟩ := hslot3
      have hblt : b.val < 3 * es.length := by
        simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
      set j : Fin es.length := ⟨b.val / 3, by omega⟩
      have hedge := hb (es[j.val]'j.isLt) (List.getElem_mem j.isLt)
      have hcase : (a.val = 3 ∧ b.val = 3 * j.val) ∨ (a.val = 4 ∧ b.val = 3 * j.val) ∨
          (a.val = 4 ∧ b.val = 3 * j.val + 1) := by
        simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hg2
        rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
        · exact Or.inl ⟨ha3, by simp [j]; omega⟩
        · exact Or.inr (Or.inl ⟨ha4, by simp [j]; omega⟩)
        · exact Or.inr (Or.inr ⟨ha4, by simp [j]; omega⟩)
      by_cases hvu : v.val = (es[j.val]'j.isLt).1
      · have hveq : v = ⟨(es[j.val]'j.isLt).1, hedge.1⟩ := Fin.ext hvu
        obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
        obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := colWireBwd_g2 (hb := hb) j c
        rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 3
                ⟨3 * j.val, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hf1, hb1]
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
                ⟨3 * j.val, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hf5, hb5]
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
                ⟨3 * j.val + 1, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hf3, hb3]
      · by_cases hvv : v.val = (es[j.val]'j.isLt).2
        · have hveq : v = ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ := Fin.ext hvv
          obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
          obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := colWireBwd_g2 (hb := hb) j c
          rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 3
                  ⟨3 * j.val, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hf4, hb4]
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
                  ⟨3 * j.val, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hf2, hb2]
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
                  ⟨3 * j.val + 1, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hf6, hb6]
        · have hfwd : colWireFwd n es hb (torusV n es.length v c a b, 3) =
              (torusV n es.length v c a b, 3) := by
            simp [colWireFwd, colDecode_torusV, hg3, hg2, show b.val / 3 < es.length by omega,
              hvu, hvv, j]
          have hbwd : colWireBwd n es hb (torusV n es.length v c a b, 3) =
              (torusV n es.length v c a b, 3) := by
            simp [colWireBwd, colDecode_torusV, hg3, hg2, show b.val / 3 < es.length by omega,
              hvu, hvv, j]
          rw [hfwd, hbwd]
    · have hnot : ¬ (s.val = 3 ∧ isG2Hole es.length a.val b.val = true) := fun ⟨h1, h2⟩ =>
        hslot3 ⟨Fin.ext h1, h2⟩
      have hfwd : colWireFwd n es hb (torusV n es.length v c a b, s) =
          (torusV n es.length v c a b, s) := by
        fin_cases s <;> simp_all [colWireFwd, colDecode_torusV]
      have hbwd : colWireBwd n es hb (torusV n es.length v c a b, s) =
          (torusV n es.length v c a b, s) := by
        fin_cases s <;> simp_all [colWireBwd, colDecode_torusV]
      rw [hfwd, hbwd]
  · dsimp only [colEncode]
    have hcl : clauseV n es.length v l = g3V n es.length v l 3 := by simp [g3V]
    rw [hcl, colWireFwd_g3V _ _ _ _ (Or.inl rfl),
      colWireBwd_g3V _ _ _ _ (g3Fwd_valid _ (Or.inl rfl)), g3Bwd_g3Fwd]

def colWire (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    Equiv.Perm (Fin (colV n es.length) × Fin 6) where
  toFun := colWireFwd n es hb
  invFun := colWireBwd n es hb
  left_inv := colWireBwd_fwd es hb
  right_inv := colWireFwd_bwd es hb

def colIsLoop (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (p : Fin (colV n es.length) × Fin 6) : Bool :=
  decide (colWireFwd n es hb p = p)

-- ### Layer advancement and exact actual-arc count

theorem colWire_loop {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (p : Fin (colV n es.length) × Fin 6) (h : colIsLoop n es hb p = true) :
    colWire n es hb p = p :=
  of_decide_eq_true h

private theorem zmod3_mod_colQ_add (e b : ℕ) :
    (((b + 1) % colQ e : ℕ) : ZMod 3) = (b : ZMod 3) + 1 := by
  have h3 : 3 ∣ colQ e := ⟨e + 2, rfl⟩
  rw [← ZMod.natCast_mod ((b + 1) % colQ e) 3, Nat.mod_mod_of_dvd _ h3, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_one]

private theorem zmod3_mod_colQ_sub (e b : ℕ) :
    (((b + colQ e - 1) % colQ e : ℕ) : ZMod 3) = (b : ZMod 3) + 2 := by
  have h3 : 3 ∣ colQ e := ⟨e + 2, rfl⟩
  have hQ : 1 ≤ colQ e := by unfold colQ; omega
  have hmod : (b + colQ e - 1) % 3 = (b + 2) % 3 := by unfold colQ; omega
  rw [← ZMod.natCast_mod ((b + colQ e - 1) % colQ e) 3, Nat.mod_mod_of_dvd _ h3, hmod,
    ZMod.natCast_mod, Nat.cast_add]
  rfl

theorem colWire_layer {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (p : Fin (colV n es.length) × Fin 6) (h : colIsLoop n es hb p = false) :
    colLayer n es.length (colWire n es hb p).1 = colLayer n es.length p.1 + 1 := by
  have hne : colWireFwd n es hb p ≠ p := of_decide_eq_false h
  rcases p with ⟨u, s⟩
  change colLayer n es.length (colWireFwd n es hb (u, s)).1 = colLayer n es.length u + 1
  rw [← colEncode_colDecode u] at hne ⊢
  generalize colDecode n es.length u = d at hne ⊢
  rcases d with ⟨v, c, a, b⟩ | ⟨v, l⟩
  · dsimp only [colEncode] at hne ⊢
    by_cases hs0 : s = 0
    · subst hs0; rw [colWireFwd_torus_0, colLayer_torusV, colLayer_torusV]
      have ha6 : (((a.val + 1) % 6 : ℕ) : ZMod 3) = (a.val : ZMod 3) + 1 := by
        rw [← ZMod.natCast_mod ((a.val + 1) % 6) 3, show (a.val + 1) % 6 % 3 = (a.val + 1) % 3 by
          omega, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      simp only [Nat.cast_add, ha6]; ring
    by_cases hs1 : s = 1
    · subst hs1; rw [colWireFwd_torus_1, colLayer_torusV, colLayer_torusV]
      simp only [Nat.cast_add, zmod3_mod_colQ_add]; ring
    by_cases hs2 : s = 2
    · subst hs2; rw [colWireFwd_torus_2, colLayer_torusV, colLayer_torusV]
      have ha5 : (((a.val + 5) % 6 : ℕ) : ZMod 3) = (a.val : ZMod 3) + 2 := by
        rw [← ZMod.natCast_mod ((a.val + 5) % 6) 3, show (a.val + 5) % 6 % 3 = (a.val + 2) % 3 by
          omega, ZMod.natCast_mod, Nat.cast_add]; rfl
      simp only [Nat.cast_add, ha5, zmod3_mod_colQ_sub]
      have : (2 + 2 : ZMod 3) = 1 := by decide
      calc (a.val : ZMod 3) + 2 + ((b.val : ZMod 3) + 2)
          = (a.val : ZMod 3) + b.val + (2 + 2) := by ring
        _ = (a.val : ZMod 3) + b.val + 1 := by rw [this]
    have hs3 : 3 ≤ s.val := by
      have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
      have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
      have h2 : s.val ≠ 2 := fun h => hs2 (Fin.ext h)
      omega
    by_cases hg3 : isG3Hole es.length a.val b.val = true
    · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
      rw [heq] at hne ⊢
      rw [colWireFwd_g3V _ _ _ _ (Or.inr hs3)] at hne ⊢
      dsimp only
      have harc : g3IsArc (l, ⟨c.val, by omega⟩, s) = true := by
        by_contra hna
        have hfa : g3IsArc (l, ⟨c.val, by omega⟩, s) = false := by
          cases h' : g3IsArc (l, ⟨c.val, by omega⟩, s) <;> simp_all
        have hfix := (g3Fwd_eq_self_iff _).2 hfa
        exact hne (by simp [hfix])
      rw [colLayer_g3V, colLayer_g3V]
      exact g3Fwd_layer _ harc
    by_cases hslot3 : s = 3 ∧ isG2Hole es.length a.val b.val = true
    · obtain ⟨rfl, hg2⟩ := hslot3
      have hblt : b.val < 3 * es.length := by
        simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
      set j : Fin es.length := ⟨b.val / 3, by omega⟩
      have hedge := hb (es[j.val]'j.isLt) (List.getElem_mem j.isLt)
      have hcase : (a.val = 3 ∧ b.val = 3 * j.val) ∨ (a.val = 4 ∧ b.val = 3 * j.val) ∨
          (a.val = 4 ∧ b.val = 3 * j.val + 1) := by
        simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hg2
        rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
        · exact Or.inl ⟨ha3, by simp [j]; omega⟩
        · exact Or.inr (Or.inl ⟨ha4, by simp [j]; omega⟩)
        · exact Or.inr (Or.inr ⟨ha4, by simp [j]; omega⟩)
      have h3j : ((3 * j.val : ℕ) : ZMod 3) = 0 := by
        rw [Nat.cast_mul]; change (0 : ZMod 3) * _ = 0; rw [zero_mul]
      by_cases hvu : v.val = (es[j.val]'j.isLt).1
      · have hveq : v = ⟨(es[j.val]'j.isLt).1, hedge.1⟩ := Fin.ext hvu
        obtain ⟨hf1, _, hf3, _, hf5, _⟩ := colWireFwd_g2 (hb := hb) j c
        rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 3
                ⟨3 * j.val, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hf1, colLayer_torusV, colLayer_torusV]
          simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_add, h3j]
          decide
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
                ⟨3 * j.val, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hf5, colLayer_torusV, colLayer_torusV]; simp [Nat.cast_add, h3j]
        · have heq : torusV n es.length v c a b =
              torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
                ⟨3 * j.val + 1, by unfold colQ; omega⟩ := by
            rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
          rw [heq, hf3, colLayer_torusV, colLayer_torusV]
          simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_add, h3j]
          decide
      · by_cases hvv : v.val = (es[j.val]'j.isLt).2
        · have hveq : v = ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ := Fin.ext hvv
          obtain ⟨_, hf2, _, hf4, _, hf6⟩ := colWireFwd_g2 (hb := hb) j c
          rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 3
                  ⟨3 * j.val, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hf4, colLayer_torusV, colLayer_torusV]
            simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_add, h3j]
            decide
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
                  ⟨3 * j.val, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hf2, colLayer_torusV, colLayer_torusV]; simp [Nat.cast_add, h3j]
          · have heq : torusV n es.length v c a b =
                torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
                  ⟨3 * j.val + 1, by unfold colQ; omega⟩ := by
              rw [hveq]; congr 1 <;> exact Fin.ext (by assumption)
            rw [heq, hf6, colLayer_torusV, colLayer_torusV]
            simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_add, h3j]
            decide
        · exfalso; apply hne
          simp [colWireFwd, colDecode_torusV, hg3, hg2, show b.val / 3 < es.length by omega,
            hvu, hvv, j]
    · exfalso; apply hne
      have hnot : ¬ (s.val = 3 ∧ isG2Hole es.length a.val b.val = true) := fun ⟨h1, h2⟩ =>
        hslot3 ⟨Fin.ext h1, h2⟩
      fin_cases s <;> simp_all [colWireFwd, colDecode_torusV]
  · dsimp only [colEncode] at hne ⊢
    have hcl : clauseV n es.length v l = g3V n es.length v l 3 := by simp [g3V]
    rw [hcl] at hne ⊢
    rw [colWireFwd_g3V _ _ _ _ (Or.inl rfl)] at hne ⊢
    dsimp only
    have harc : g3IsArc (l, 3, s) = true := by
      by_contra hna
      have hfa : g3IsArc (l, 3, s) = false := by cases h' : g3IsArc (l, 3, s) <;> simp_all
      have hfix := (g3Fwd_eq_self_iff _).2 hfa
      exact hne (by simp [hfix])
    rw [colLayer_g3V, colLayer_g3V]
    exact g3Fwd_layer _ harc

theorem colIsLoop_iff {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (p : Fin (colV n es.length) × Fin 6) :
    colIsLoop n es hb p = false ↔
      (∃ v c a b, p.1 = torusV n es.length v c a b ∧ p.2.val < 3) ∨
      (∃ (v : Fin n) (q : Fin 3 × Fin 4 × Fin 6), g3IsArc q = true ∧
        p = (g3V n es.length v q.1 q.2.1, q.2.2)) ∨
      (∃ (j : Fin es.length) (c : Fin 3),
        let edge := es[j.val]'j.isLt
        let b0 : Fin (colQ es.length) := ⟨3 * j.val, by unfold colQ; omega⟩
        let b1 : Fin (colQ es.length) := ⟨3 * j.val + 1, by unfold colQ; omega⟩
        p.2 = 3 ∧
        (p.1 = torusV n es.length ⟨edge.1, (hb edge (List.getElem_mem j.isLt)).1⟩ c 3 b0 ∨
         p.1 = torusV n es.length ⟨edge.1, (hb edge (List.getElem_mem j.isLt)).1⟩ c 4 b0 ∨
         p.1 = torusV n es.length ⟨edge.1, (hb edge (List.getElem_mem j.isLt)).1⟩ c 4 b1 ∨
         p.1 = torusV n es.length ⟨edge.2, (hb edge (List.getElem_mem j.isLt)).2.1⟩ c 3 b0 ∨
         p.1 = torusV n es.length ⟨edge.2, (hb edge (List.getElem_mem j.isLt)).2.1⟩ c 4 b0 ∨
         p.1 = torusV n es.length ⟨edge.2, (hb edge (List.getElem_mem j.isLt)).2.1⟩ c 4 b1)) := by
  rcases p with ⟨u, s⟩
  constructor
  · intro h
    have hne : colWireFwd n es hb (u, s) ≠ (u, s) := of_decide_eq_false h
    rw [← colEncode_colDecode u] at hne ⊢
    generalize colDecode n es.length u = d at hne ⊢
    rcases d with ⟨v, c, a, b⟩ | ⟨v, l⟩
    · dsimp only [colEncode] at hne ⊢
      by_cases hs : s.val < 3
      · exact Or.inl ⟨v, c, a, b, rfl, hs⟩
      have hs3 : 3 ≤ s.val := by omega
      by_cases hg3 : isG3Hole es.length a.val b.val = true
      · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
        rw [heq] at hne ⊢
        rw [colWireFwd_g3V _ _ _ _ (Or.inr hs3)] at hne
        have harc : g3IsArc (l, ⟨c.val, by omega⟩, s) = true := by
          by_contra hna
          have hfa : g3IsArc (l, ⟨c.val, by omega⟩, s) = false := by
            cases h' : g3IsArc (l, ⟨c.val, by omega⟩, s) <;> simp_all
          exact hne (by simp [(g3Fwd_eq_self_iff _).2 hfa])
        exact Or.inr (Or.inl ⟨v, (l, ⟨c.val, by omega⟩, s), harc, rfl⟩)
      by_cases hslot3 : s = 3 ∧ isG2Hole es.length a.val b.val = true
      · obtain ⟨rfl, hg2⟩ := hslot3
        have hblt : b.val < 3 * es.length := by
          simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
        set j : Fin es.length := ⟨b.val / 3, by omega⟩
        have hedge := hb (es[j.val]'j.isLt) (List.getElem_mem j.isLt)
        have hcase : (a.val = 3 ∧ b.val = 3 * j.val) ∨ (a.val = 4 ∧ b.val = 3 * j.val) ∨
            (a.val = 4 ∧ b.val = 3 * j.val + 1) := by
          simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq] at hg2
          rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
          · exact Or.inl ⟨ha3, by simp [j]; omega⟩
          · exact Or.inr (Or.inl ⟨ha4, by simp [j]; omega⟩)
          · exact Or.inr (Or.inr ⟨ha4, by simp [j]; omega⟩)
        by_cases hvu : v.val = (es[j.val]'j.isLt).1
        · refine Or.inr (Or.inr ⟨j, c, rfl, ?_⟩)
          rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
          · exact Or.inl (by congr 1 <;> exact Fin.ext (by assumption))
          · exact Or.inr (Or.inl (by congr 1 <;> exact Fin.ext (by assumption)))
          · exact Or.inr (Or.inr (Or.inl (by congr 1 <;> exact Fin.ext (by assumption))))
        · by_cases hvv : v.val = (es[j.val]'j.isLt).2
          · refine Or.inr (Or.inr ⟨j, c, rfl, ?_⟩)
            rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by congr 1 <;> exact Fin.ext (by assumption)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
                congr 1 <;> exact Fin.ext (by assumption))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
                congr 1 <;> exact Fin.ext (by assumption))))))
          · exfalso; apply hne
            simp [colWireFwd, colDecode_torusV, hg3, hg2, show b.val / 3 < es.length by omega,
              hvu, hvv, j]
      · exfalso; apply hne
        have hnot : ¬ (s.val = 3 ∧ isG2Hole es.length a.val b.val = true) := fun ⟨h1, h2⟩ =>
          hslot3 ⟨Fin.ext h1, h2⟩
        fin_cases s <;> simp_all [colWireFwd, colDecode_torusV]
    · dsimp only [colEncode] at hne ⊢
      have hcl : clauseV n es.length v l = g3V n es.length v l 3 := by simp [g3V]
      rw [hcl] at hne ⊢
      rw [colWireFwd_g3V _ _ _ _ (Or.inl rfl)] at hne
      have harc : g3IsArc (l, 3, s) = true := by
        by_contra hna
        have hfa : g3IsArc (l, 3, s) = false := by cases h' : g3IsArc (l, 3, s) <;> simp_all
        exact hne (by simp [(g3Fwd_eq_self_iff _).2 hfa])
      exact Or.inr (Or.inl ⟨v, (l, 3, s), harc, rfl⟩)
  · rintro (⟨v, c, a, b, rfl, hs⟩ | ⟨v, q, harc, hpeq⟩ | ⟨j, c, hs3, hcases⟩)
    · dsimp only at hs
      rw [colIsLoop, decide_eq_false_iff_not]
      intro heq
      by_cases hs0 : s = 0
      · subst hs0; rw [colWireFwd_torus_0] at heq
        have ha : (a.val + 1) % 6 = a.val :=
          congrArg Fin.val (torusV_inj (congrArg Prod.fst heq)).2.2.1
        omega
      by_cases hs1 : s = 1
      · subst hs1; rw [colWireFwd_torus_1] at heq
        have hb' : (b.val + 1) % colQ es.length = b.val :=
          congrArg Fin.val (torusV_inj (congrArg Prod.fst heq)).2.2.2
        have hQ : 2 ≤ colQ es.length := by unfold colQ; omega
        by_cases htop : b.val + 1 = colQ es.length
        · rw [htop, Nat.mod_self] at hb'; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hb'; omega
      have hs2 : s = 2 := Fin.ext (by
        have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
        omega)
      subst hs2; rw [colWireFwd_torus_2] at heq
      have ha : (a.val + 5) % 6 = a.val :=
        congrArg Fin.val (torusV_inj (congrArg Prod.fst heq)).2.2.1
      omega
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      rw [colIsLoop, decide_eq_false_iff_not]
      have hval : q.2.1.val = 3 ∨ 3 ≤ q.2.2.val :=
        (g3Src_iff q).1 (Or.inl ((g3Arcs_fst_mem_iff q).2 harc))
      rw [colWireFwd_g3V _ _ _ _ hval]
      intro heq
      have h1 := g3V_inj (congrArg Prod.fst heq)
      have h2 := congrArg Prod.snd heq
      have hq : g3Fwd q = q := Prod.ext h1.2.1 (Prod.ext h1.2.2 h2)
      rw [g3Fwd_eq_self_iff] at hq
      rw [harc] at hq; exact absurd hq (by decide)
    · subst hs3
      rw [colIsLoop, decide_eq_false_iff_not]
      obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
      have hne := (hb _ (List.getElem_mem j.isLt)).2.2
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hf1]; intro h; exact hne (congrArg Fin.val (torusV_inj (congrArg Prod.fst h)).1).symm
      · rw [hf5]; intro h; exact hne (congrArg Fin.val (torusV_inj (congrArg Prod.fst h)).1).symm
      · rw [hf3]; intro h; exact hne (congrArg Fin.val (torusV_inj (congrArg Prod.fst h)).1).symm
      · rw [hf4]; intro h; exact hne (congrArg Fin.val (torusV_inj (congrArg Prod.fst h)).1)
      · rw [hf2]; intro h; exact hne (congrArg Fin.val (torusV_inj (congrArg Prod.fst h)).1)
      · rw [hf6]; intro h; exact hne (congrArg Fin.val (torusV_inj (congrArg Prod.fst h)).1)

theorem colActual_card {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    (Finset.univ.filter (fun p => colIsLoop n es hb p = false)).card =
      162 * n * es.length + 357 * n + 18 * es.length := by
  set e := es.length
  let S1 : Finset (Fin (colV n e) × Fin 6) :=
    Finset.univ.image fun (x : Fin n × Fin 3 × Fin 6 × Fin (colQ e) × Fin 3) =>
      (torusV n e x.1 x.2.1 x.2.2.1 x.2.2.2.1, ⟨x.2.2.2.2.val, by omega⟩)
  let S2 : Finset (Fin (colV n e) × Fin 6) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (g3Arcs.map Prod.fst).toFinset).image fun x =>
      (g3V n e x.1 x.2.1 x.2.2.1, x.2.2.2)
  let g2Map : Fin e × Fin 3 × Fin 6 → Fin (colV n e) × Fin 6 := fun x =>
    let edge := es[x.1.val]'x.1.isLt
    let u : Fin n := ⟨edge.1, (hb edge (List.getElem_mem x.1.isLt)).1⟩
    let v : Fin n := ⟨edge.2, (hb edge (List.getElem_mem x.1.isLt)).2.1⟩
    let b0 : Fin (colQ e) := ⟨3 * x.1.val, by unfold colQ; omega⟩
    let b1 : Fin (colQ e) := ⟨3 * x.1.val + 1, by unfold colQ; omega⟩
    match x.2.2.val with
    | 0 => (torusV n e u x.2.1 3 b0, 3)
    | 1 => (torusV n e u x.2.1 4 b0, 3)
    | 2 => (torusV n e u x.2.1 4 b1, 3)
    | 3 => (torusV n e v x.2.1 3 b0, 3)
    | 4 => (torusV n e v x.2.1 4 b0, 3)
    | _ => (torusV n e v x.2.1 4 b1, 3)
  let S3 : Finset (Fin (colV n e) × Fin 6) := Finset.univ.image g2Map
  have hcard1 : S1.card = 162 * n * e + 324 * n := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨v₁, c₁, a₁, b₁, s₁⟩ ⟨v₂, c₂, a₂, b₂, s₂⟩ h
      obtain ⟨h1, h2, h3, h4⟩ := torusV_inj (congrArg Prod.fst h)
      have h5 : s₁ = s₂ := Fin.ext (by simpa using congrArg Fin.val (congrArg Prod.snd h))
      subst h1 h2 h3 h4 h5; rfl)]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, colQ]
    ring
  have hcard2 : S2.card = 33 * n := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨v₁, l₁, i₁, s₁⟩ ⟨v₂, l₂, i₂, s₂⟩ h
      obtain ⟨hv, hl, hi⟩ := g3V_inj (congrArg Prod.fst h)
      have hs : s₁ = s₂ := congrArg Prod.snd h
      subst hv hl hi hs; rfl)]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup
      g3Arcs_nodup]
    change n * 33 = 33 * n; ring
  have hcard3 : S3.card = 18 * e := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨j₁, c₁, t₁⟩ ⟨j₂, c₂, t₂⟩ h
      have hj : j₁ = j₂ := Fin.ext (by
        fin_cases t₁ <;> fin_cases t₂ <;> simp only [g2Map] at h <;>
          obtain ⟨-, -, ha, hbq⟩ := torusV_inj (congrArg Prod.fst h) <;>
          simp only [Fin.ext_iff] at ha hbq <;> omega)
      subst hj
      have hne1 := (hb _ (List.getElem_mem j₁.isLt)).2.2
      fin_cases t₁ <;> fin_cases t₂ <;> simp only [g2Map] at h <;>
        obtain ⟨hv, hc, ha, hbq⟩ := torusV_inj (congrArg Prod.fst h) <;>
        simp only [Fin.ext_iff] at hv ha hbq <;>
        first
        | exact Prod.ext rfl (Prod.ext hc rfl)
        | exact absurd hv hne1
        | exact absurd hv.symm hne1
        | omega)]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hd12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product,
      List.mem_toFinset] at h1 h2
    obtain ⟨x, rfl⟩ := h1
    obtain ⟨⟨v, q⟩, hq, heq⟩ := h2
    have hval := (g3Src_iff q).1 (Or.inl hq)
    rcases hval with h3 | hs3
    · have : q.2.1 = 3 := Fin.ext h3
      have hcl : g3V n e v q.1 q.2.1 = clauseV n e v q.1 := by rw [this]; simp [g3V]
      rw [hcl] at heq
      exact torusV_ne_clauseV _ _ _ _ _ _ (congrArg Prod.fst heq).symm
    · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp only at this; omega
  have hd13 : Disjoint S1 S3 := by
    refine Finset.disjoint_left.2 fun p h1 h3 => ?_
    simp only [S1, S3, Finset.mem_image, Finset.mem_univ, true_and] at h1 h3
    obtain ⟨x, rfl⟩ := h1; obtain ⟨⟨j, c, t⟩, heq⟩ := h3
    fin_cases t <;>
    · simp only [g2Map] at heq
      have := congrArg Fin.val (congrArg Prod.snd heq); dsimp only at this; omega
  have hd23 : Disjoint S2 S3 := by
    refine Finset.disjoint_left.2 fun p h2 h3 => ?_
    simp only [S2, S3, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product,
      List.mem_toFinset] at h2 h3
    obtain ⟨⟨v, q⟩, _, rfl⟩ := h2; obtain ⟨⟨j, c, t⟩, heq⟩ := h3
    have hf := congrArg Prod.fst heq
    unfold g3V at hf
    split_ifs at hf with hidx
    · fin_cases t <;> simp only [g2Map] at hf <;>
      · rcases q with ⟨l, i, s⟩
        fin_cases l <;>
        · simp only at hf
          obtain ⟨-, -, ha, -⟩ := torusV_inj hf
          simp only [Fin.ext_iff] at ha; omega
    · fin_cases t <;>
      · simp only [g2Map] at hf
        exact torusV_ne_clauseV _ _ _ _ _ _ hf
  have hunion : Finset.univ.filter (fun p => colIsLoop n es hb p = false) = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, colIsLoop_iff]
    constructor
    · rintro (⟨v, c, a, b, h1, h2⟩ | ⟨v, q, harc, rfl⟩ | ⟨j, c, hs3, hc⟩)
      · exact Or.inl (Or.inl (Finset.mem_image.2 ⟨(v, c, a, b, ⟨p.2.val, h2⟩), Finset.mem_univ _,
          Prod.ext h1.symm rfl⟩))
      · exact Or.inl (Or.inr (Finset.mem_image.2 ⟨(v, q),
          Finset.mem_product.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 ((g3Arcs_fst_mem_iff q).2
            harc)⟩, rfl⟩))
      · refine Or.inr (Finset.mem_image.2 ?_)
        rcases hc with h | h | h | h | h | h
        · exact ⟨(j, c, 0), Finset.mem_univ _, Prod.ext h.symm hs3.symm⟩
        · exact ⟨(j, c, 1), Finset.mem_univ _, Prod.ext h.symm hs3.symm⟩
        · exact ⟨(j, c, 2), Finset.mem_univ _, Prod.ext h.symm hs3.symm⟩
        · exact ⟨(j, c, 3), Finset.mem_univ _, Prod.ext h.symm hs3.symm⟩
        · exact ⟨(j, c, 4), Finset.mem_univ _, Prod.ext h.symm hs3.symm⟩
        · exact ⟨(j, c, 5), Finset.mem_univ _, Prod.ext h.symm hs3.symm⟩
    · rintro ((h1 | h2) | h3)
      · simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at h1
        obtain ⟨x, rfl⟩ := h1
        exact Or.inl ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, rfl, x.2.2.2.2.isLt⟩
      · simp only [S2, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
          List.mem_toFinset] at h2
        obtain ⟨⟨v, q⟩, hq, rfl⟩ := h2
        exact Or.inr (Or.inl ⟨v, q, (g3Arcs_fst_mem_iff q).1 hq, rfl⟩)
      · simp only [S3, Finset.mem_image, Finset.mem_univ, true_and] at h3
        obtain ⟨⟨j, c, t⟩, rfl⟩ := h3
        refine Or.inr (Or.inr ⟨j, c, ?_, ?_⟩)
        · fin_cases t <;> rfl
        · fin_cases t <;> dsimp only [g2Map]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hcard1, hcard2, hcard3]
  ring

-- ### Computable external adjacency list `colExtList` and instance `colInstance`

def portPair (u : ℕ) (su : Fin 6) (v : ℕ) (sv : Fin 6) : ℕ × ℕ :=
  (60 * u + (outPort su).val, 60 * v + (inPort sv).val)

def torusMainExtList (n e : ℕ) : List (ℕ × ℕ) :=
  let Q := colQ e
  (List.range n).flatMap fun v =>
    (List.range 3).flatMap fun c =>
      (List.range Q).flatMap fun b =>
        (List.range 6).flatMap fun a =>
          let u := torusIdx e v c a b
          let e0 := portPair u 0 (torusIdx e v c ((a + 1) % 6) b) 0
          let e1 := portPair u 1 (torusIdx e v c a ((b + 1) % Q)) 1
          let e2 := portPair u 2 (torusIdx e v c ((a + 5) % 6) ((b + Q - 1) % Q)) 2
          let loops45 := if isG3Hole e a b then [] else [portPair u 4 u 4, portPair u 5 u 5]
          let loop3 := if isG3Hole e a b || isG2Hole e a b then [] else [portPair u 3 u 3]
          [e0, e1, e2] ++ loops45 ++ loop3

def g3ExtList (n e : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v =>
    (g3Arcs.map fun arc =>
      portPair (g3Idx n e v arc.1.1.val arc.1.2.1.val) arc.1.2.2
        (g3Idx n e v arc.2.1.val arc.2.2.1.val) arc.2.2.2) ++
    (g3Loops.map fun p =>
      let u := g3Idx n e v p.1.val p.2.1.val
      portPair u p.2.2 u p.2.2)

def g2EdgeExtList (n e j u v : ℕ) : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun c =>
    let x0 := torusIdx e u c 3 (3 * j)
    let y0 := torusIdx e u c 4 (3 * j)
    let z0 := torusIdx e u c 4 (3 * j + 1)
    let x1 := torusIdx e v c 3 (3 * j)
    let y1 := torusIdx e v c 4 (3 * j)
    let z1 := torusIdx e v c 4 (3 * j + 1)
    [portPair x0 3 y1 3, portPair y1 3 z0 3, portPair z0 3 x1 3,
     portPair x1 3 y0 3, portPair y0 3 z1 3, portPair z1 3 x0 3]) ++
  ((List.range n).flatMap fun w =>
    if w = u ∨ w = v then []
    else (List.range 3).flatMap fun c =>
      let xw := torusIdx e w c 3 (3 * j)
      let yw := torusIdx e w c 4 (3 * j)
      let zw := torusIdx e w c 4 (3 * j + 1)
      [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3])

def g2ExtList (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range es.length).flatMap fun j =>
    match es[j]? with
    | some (u, v) => g2EdgeExtList n es.length j u v
    | none => []

def colExtList (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  torusMainExtList n es.length ++ g3ExtList n es.length ++ g2ExtList n es

def colInstance (n : ℕ) (es : List (ℕ × ℕ)) : DCJMedianInstance :=
  let V := colV n es.length
  (List.replicate (2 * (15 * V)) true, pi1List (15 * V), pi2List (15 * V),
    networkIntList V ++ colExtList n es, colBudget n es.length)

-- ### External adjacency list specification and budget identity

theorem colBudget_eq {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    colBudget n es.length =
      3 * (15 * colV n es.length) -
        ((Finset.univ.filter (fun p => colIsLoop n es hb p = true)).card +
         (Finset.univ.filter (fun p => colIsLoop n es hb p = false)).card / 3) := by
  have hA := colActual_card hb
  have htot : (Finset.univ.filter (fun p => colIsLoop n es hb p = true)).card +
      (Finset.univ.filter (fun p => colIsLoop n es hb p = false)).card =
      6 * colV n es.length := by
    have hd : Disjoint (Finset.univ.filter (fun p => colIsLoop n es hb p = true))
        (Finset.univ.filter (fun p => colIsLoop n es hb p = false)) := by
      refine Finset.disjoint_left.2 fun p h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact absurd h2 (by decide)
    have hu : Finset.univ.filter (fun p => colIsLoop n es hb p = true) ∪
        Finset.univ.filter (fun p => colIsLoop n es hb p = false) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases colIsLoop n es hb p <;> simp
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hAdiv : (Finset.univ.filter (fun p => colIsLoop n es hb p = false)).card / 3 =
      54 * n * es.length + 119 * n + 6 * es.length := by
    rw [hA, show 162 * n * es.length + 357 * n + 18 * es.length =
      (54 * n * es.length + 119 * n + 6 * es.length) * 3 by ring, Nat.mul_div_cancel _ (by decide)]
  set L := (Finset.univ.filter (fun p => colIsLoop n es hb p = true)).card
  set A := (Finset.univ.filter (fun p => colIsLoop n es hb p = false)).card
  set ne := n * es.length
  have hsum : colBudget n es.length + (L + A / 3) = 3 * (15 * colV n es.length) := by
    have hL : L + (162 * ne + 357 * n + 18 * es.length) = 6 * colV n es.length := by
      have : 162 * n * es.length = 162 * ne := by ring
      rw [← this, ← hA]; exact htot
    have hAd : A / 3 = 54 * ne + 119 * n + 6 * es.length := by
      rw [hAdiv]; ring
    have hV : colV n es.length = 54 * ne + 111 * n := by
      unfold colV colQ; ring
    have hB : colBudget n es.length = 2214 * ne + 4567 * n + 12 * es.length := by
      unfold colBudget; ring
    rw [hV] at hL ⊢
    rw [hAd, hB]
    omega
  omega

private theorem extPair_inj {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6)) :
    Function.Injective (extPair wire) := by
  rintro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
  have h1 : 60 * v₁.val + (outPort s₁).val = 60 * v₂.val + (outPort s₂).val :=
    congrArg Prod.fst h
  have hs1 := (outPort s₁).isLt
  have hs2 := (outPort s₂).isLt
  have hv : v₁ = v₂ := Fin.ext (by omega)
  have hs : outPort s₁ = outPort s₂ := Fin.ext (by omega)
  have hs' : s₁ = s₂ := by
    fin_cases s₁ <;> fin_cases s₂ <;> first | rfl | exact absurd hs (by decide)
  exact Prod.ext hv hs'

private def torusMainSrcList (n e : ℕ) : List (Fin (colV n e) × Fin 6) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).flatMap fun c =>
      (List.finRange (colQ e)).flatMap fun b =>
        (List.finRange 6).flatMap fun a =>
          let u := torusV n e v c a b
          [(u, 0), (u, 1), (u, 2)] ++
            (if isG3Hole e a.val b.val then [] else [(u, 4), (u, 5)]) ++
            (if isG3Hole e a.val b.val || isG2Hole e a.val b.val then [] else [(u, 3)])

private def g3SrcList (n e : ℕ) : List (Fin (colV n e) × Fin 6) :=
  (List.finRange n).flatMap fun v =>
    (g3Arcs.map fun arc => (g3V n e v arc.1.1 arc.1.2.1, arc.1.2.2)) ++
    (g3Loops.map fun p => (g3V n e v p.1 p.2.1, p.2.2))

private def g2SrcList (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) : List (Fin (colV n es.length) × Fin 6) :=
  let e := es.length
  (List.finRange e).flatMap fun j =>
    let edge := es[j.val]'j.isLt
    let u : Fin n := ⟨edge.1, (hb edge (List.getElem_mem j.isLt)).1⟩
    let v : Fin n := ⟨edge.2, (hb edge (List.getElem_mem j.isLt)).2.1⟩
    let b0 : Fin (colQ e) := ⟨3 * j.val, by unfold colQ; omega⟩
    let b1 : Fin (colQ e) := ⟨3 * j.val + 1, by unfold colQ; omega⟩
    ((List.finRange 3).flatMap fun c =>
      [(torusV n e u c 3 b0, 3), (torusV n e v c 4 b0, 3), (torusV n e u c 4 b1, 3),
       (torusV n e v c 3 b0, 3), (torusV n e u c 4 b0, 3), (torusV n e v c 4 b1, 3)]) ++
    ((List.finRange n).flatMap fun w =>
      if w.val = edge.1 ∨ w.val = edge.2 then []
      else (List.finRange 3).flatMap fun c =>
        [(torusV n e w c 3 b0, 3), (torusV n e w c 4 b0, 3), (torusV n e w c 4 b1, 3)])

private def colExtSrcList (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) : List (Fin (colV n es.length) × Fin 6) :=
  torusMainSrcList n es.length ++ g3SrcList n es.length ++ g2SrcList n es hb

private theorem colExtList_eq_map {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    colExtList n es = (colExtSrcList n es hb).map (extPair (colWire n es hb)) := by
  have hrange : ∀ (k : ℕ) (f : ℕ → List (ℕ × ℕ)),
      (List.range k).flatMap f = (List.finRange k).flatMap (fun i : Fin k => f i.val) := by
    intro k f
    have h : List.range k = (List.finRange k).map Fin.val :=
      List.ext_getElem (by simp) (fun i hi _ => by simp)
    rw [h, List.flatMap_map]
  unfold colExtList colExtSrcList
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    · unfold torusMainExtList torusMainSrcList
      simp only [hrange, List.map_flatMap]
      refine List.flatMap_congr fun v _ => List.flatMap_congr fun c _ =>
        List.flatMap_congr fun b _ => List.flatMap_congr fun a _ => ?_
      have h0 : extPair (colWire n es hb) (torusV n es.length v c a b, 0) =
          portPair (torusIdx es.length v.val c.val a.val b.val) 0
            (torusIdx es.length v.val c.val ((a.val + 1) % 6) b.val) 0 := by
        simp only [extPair, portPair, colWire, Equiv.coe_fn_mk, colWireFwd_torus_0]; rfl
      have h1 : extPair (colWire n es hb) (torusV n es.length v c a b, 1) =
          portPair (torusIdx es.length v.val c.val a.val b.val) 1
            (torusIdx es.length v.val c.val a.val ((b.val + 1) % colQ es.length)) 1 := by
        simp only [extPair, portPair, colWire, Equiv.coe_fn_mk, colWireFwd_torus_1]; rfl
      have h2 : extPair (colWire n es hb) (torusV n es.length v c a b, 2) =
          portPair (torusIdx es.length v.val c.val a.val b.val) 2
            (torusIdx es.length v.val c.val ((a.val + 5) % 6)
              ((b.val + colQ es.length - 1) % colQ es.length)) 2 := by
        simp only [extPair, portPair, colWire, Equiv.coe_fn_mk, colWireFwd_torus_2]; rfl
      rw [List.map_append, List.map_append]
      congr 1
      · congr 1
        · simp [h0, h1, h2]
        · by_cases hg3 : isG3Hole es.length a.val b.val = true
          · simp [hg3]
          · simp only [hg3, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
            have h4 : colWireFwd n es hb (torusV n es.length v c a b, 4) =
                (torusV n es.length v c a b, 4) := by
              simp [colWireFwd, colDecode_torusV, hg3]
            have h5 : colWireFwd n es hb (torusV n es.length v c a b, 5) =
                (torusV n es.length v c a b, 5) := by
              simp [colWireFwd, colDecode_torusV, hg3]
            simp only [extPair, portPair, colWire, Equiv.coe_fn_mk, h4, h5]; rfl
      · by_cases hhole : (isG3Hole es.length a.val b.val || isG2Hole es.length a.val b.val) = true
        · simp [hhole]
        · have hg3 : isG3Hole es.length a.val b.val = false := by
            simp only [Bool.or_eq_true, not_or] at hhole
            cases h : isG3Hole es.length a.val b.val <;> simp_all
          have hg2 : isG2Hole es.length a.val b.val = false := by
            simp only [Bool.or_eq_true, not_or] at hhole
            cases h : isG2Hole es.length a.val b.val <;> simp_all
          have h3 : colWireFwd n es hb (torusV n es.length v c a b, 3) =
              (torusV n es.length v c a b, 3) := by
            simp [colWireFwd, colDecode_torusV, hg3, hg2]
          simp only [hhole, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            extPair, portPair, colWire, Equiv.coe_fn_mk, h3]; rfl
    · unfold g3ExtList g3SrcList
      simp only [hrange, List.map_flatMap]
      refine List.flatMap_congr fun v _ => ?_
      rw [List.map_append, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun arc harc => ?_
        have hval : arc.1.2.1.val = 3 ∨ 3 ≤ arc.1.2.2.val :=
          (g3Src_iff arc.1).1 (Or.inl (List.mem_map.2 ⟨arc, harc, rfl⟩))
        have hfwd : g3Fwd arc.1 = arc.2 := g3Arcs_snd_eq arc harc
        simp only [Function.comp_apply, extPair, portPair, colWire, Equiv.coe_fn_mk,
          colWireFwd_g3V _ _ _ _ hval, hfwd, g3V_val]
      · refine List.map_congr_left fun p hp => ?_
        have hloop := (g3Loops_mem_iff p).1 hp
        have hfix : g3Fwd p = p := (g3Fwd_eq_self_iff p).2 hloop.2
        simp only [Function.comp_apply, extPair, portPair, colWire, Equiv.coe_fn_mk,
          colWireFwd_g3V _ _ _ _ hloop.1, hfix, g3V_val]
  · unfold g2ExtList g2EdgeExtList g2SrcList
    simp only [hrange, List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    have hj : es[j.val]? = some (es[j.val]'j.isLt) := List.getElem?_eq_getElem j.isLt
    rw [hj]
    dsimp only
    rw [List.map_append]
    congr 1
    · simp only [List.map_flatMap]
      refine List.flatMap_congr fun c _ => ?_
      obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
      simp only [List.map_cons, List.map_nil, extPair, portPair, colWire, Equiv.coe_fn_mk,
        hf1, hf2, hf3, hf4, hf5, hf6]; rfl
    · simp only [List.map_flatMap]
      refine List.flatMap_congr fun w _ => ?_
      by_cases hw : w.val = (es[j.val]'j.isLt).1 ∨ w.val = (es[j.val]'j.isLt).2
      · simp [hw]
      · push Not at hw
        simp only [hw, or_self, ↓reduceIte, List.map_flatMap]
        refine List.flatMap_congr fun c _ => ?_
        have hj0 : (3 * j.val) / 3 = j.val := by omega
        have hj1 : (3 * j.val + 1) / 3 = j.val := by omega
        have hlt0 : 3 * j.val < 3 * es.length := by omega
        have hlt1 : 3 * j.val + 1 < 3 * es.length := by omega
        have hx : colWireFwd n es hb
            (torusV n es.length w c 3 ⟨3 * j.val, by unfold colQ; omega⟩, 3) =
            (torusV n es.length w c 3 ⟨3 * j.val, by unfold colQ; omega⟩, 3) := by
          simp [colWireFwd, colDecode_torusV, isG3Hole, isG2Hole, hj0, hlt0, j.isLt, hw.1, hw.2]
        have hy : colWireFwd n es hb
            (torusV n es.length w c 4 ⟨3 * j.val, by unfold colQ; omega⟩, 3) =
            (torusV n es.length w c 4 ⟨3 * j.val, by unfold colQ; omega⟩, 3) := by
          simp [colWireFwd, colDecode_torusV, isG3Hole, isG2Hole, hj0, hlt0, j.isLt, hw.1, hw.2]
        have hz : colWireFwd n es hb
            (torusV n es.length w c 4 ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3) =
            (torusV n es.length w c 4 ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3) := by
          simp [colWireFwd, colDecode_torusV, isG3Hole, isG2Hole, hj1, hlt1, j.isLt, hw.1, hw.2]
        simp only [List.map_cons, List.map_nil, extPair, portPair, colWire, Equiv.coe_fn_mk,
          hx, hy, hz]; rfl

private theorem colExtSrcList_mem {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (p : Fin (colV n es.length) × Fin 6) : p ∈ colExtSrcList n es hb := by
  rcases p with ⟨u, s⟩
  rw [← colEncode_colDecode u]
  rcases colDecode n es.length u with ⟨v, c, a, b⟩ | ⟨v, l⟩
  · dsimp only [colEncode]
    by_cases hs : s.val < 3
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simp only [torusMainSrcList, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨v, c, b, a, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
      fin_cases s <;> simp_all
    have hs3 : 3 ≤ s.val := by omega
    by_cases hg3 : isG3Hole es.length a.val b.val = true
    · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
      rw [heq]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [g3SrcList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
        List.mem_map]
      refine ⟨v, ?_⟩
      rcases (g3Src_iff (l, ⟨c.val, by omega⟩, s)).2 (Or.inr hs3) with h1 | h2
      · obtain ⟨arc, harc, heq'⟩ := List.mem_map.1 h1
        exact Or.inl ⟨arc, harc, by rw [heq']⟩
      · exact Or.inr ⟨(l, ⟨c.val, by omega⟩, s), h2, rfl⟩
    by_cases hslot3 : s = 3 ∧ isG2Hole es.length a.val b.val = true
    · obtain ⟨rfl, hg2⟩ := hslot3
      refine List.mem_append_right _ ?_
      have hblt : b.val < 3 * es.length := by
        simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
      let j : Fin es.length := ⟨b.val / 3, by omega⟩
      have hcase : (a.val = 3 ∧ b.val = 3 * j.val) ∨ (a.val = 4 ∧ b.val = 3 * j.val) ∨
          (a.val = 4 ∧ b.val = 3 * j.val + 1) := by
        simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hg2
        rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
        · exact Or.inl ⟨ha3, by simp [j]; omega⟩
        · exact Or.inr (Or.inl ⟨ha4, by simp [j]; omega⟩)
        · exact Or.inr (Or.inr ⟨ha4, by simp [j]; omega⟩)
      simp only [g2SrcList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
      refine ⟨j, ?_⟩
      by_cases hvu : v.val = (es[j.val]'j.isLt).1
      · refine Or.inl ⟨c, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
        · left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
        · right; right; right; right; left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
        · right; right; left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
      · by_cases hvv : v.val = (es[j.val]'j.isLt).2
        · refine Or.inl ⟨c, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
          · right; right; right; left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
          · right; left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
          · right; right; right; right; right; congr 1; congr 1 <;> exact Fin.ext (by assumption)
        · refine Or.inr ⟨v, ?_⟩
          simp only [hvu, hvv, or_self, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
          refine ⟨c, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
          · left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
          · right; left; congr 1; congr 1 <;> exact Fin.ext (by assumption)
          · right; right; congr 1; congr 1 <;> exact Fin.ext (by assumption)
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simp only [torusMainSrcList, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨v, c, b, a, ?_⟩
      by_cases hs3eq : s = 3
      · subst hs3eq
        have hg2 : isG2Hole es.length a.val b.val = false := by
          cases h : isG2Hole es.length a.val b.val
          · rfl
          · exact absurd ⟨rfl, h⟩ hslot3
        have hg3f : isG3Hole es.length a.val b.val = false := by
          cases h : isG3Hole es.length a.val b.val <;> simp_all
        simp [hg3f, hg2]
      · have hs45 : s = 4 ∨ s = 5 := by
          have : s.val ≠ 3 := fun h => hs3eq (Fin.ext h)
          fin_cases s <;> simp_all
        have hg3f : isG3Hole es.length a.val b.val = false := by
          cases h : isG3Hole es.length a.val b.val <;> simp_all
        rcases hs45 with rfl | rfl <;> simp [hg3f]
  · dsimp only [colEncode]
    have hcl : clauseV n es.length v l = g3V n es.length v l 3 := by simp [g3V]
    rw [hcl]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [g3SrcList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
      List.mem_map]
    refine ⟨v, ?_⟩
    rcases (g3Src_iff (l, 3, s)).2 (Or.inl rfl) with h1 | h2
    · obtain ⟨arc, harc, heq'⟩ := List.mem_map.1 h1
      exact Or.inl ⟨arc, harc, by rw [heq']⟩
    · exact Or.inr ⟨(l, 3, s), h2, rfl⟩

private theorem colExtSrcList_length {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    (colExtSrcList n es hb).length = 6 * colV n es.length := by
  have h1 : (torusMainSrcList n es.length).length =
      108 * n * colQ es.length - 27 * n - 9 * n * es.length := by
    unfold torusMainSrcList
    have hinner : ∀ (v : Fin n) (c : Fin 3),
        ((List.finRange (colQ es.length)).flatMap fun b => (List.finRange 6).flatMap fun a =>
          let u := torusV n es.length v c a b
          [(u, (0 : Fin 6)), (u, 1), (u, 2)] ++
            (if isG3Hole es.length a.val b.val then [] else [(u, 4), (u, 5)]) ++
            (if isG3Hole es.length a.val b.val || isG2Hole es.length a.val b.val then []
             else [(u, 3)])).length =
          36 * colQ es.length - 9 - 3 * es.length := by
      intro v c
      rw [List.length_flatMap]
      have hrow : ∀ b : Fin (colQ es.length),
          ((List.finRange 6).flatMap fun a =>
            let u := torusV n es.length v c a b
            [(u, (0 : Fin 6)), (u, 1), (u, 2)] ++
              (if isG3Hole es.length a.val b.val then [] else [(u, 4), (u, 5)]) ++
              (if isG3Hole es.length a.val b.val || isG2Hole es.length a.val b.val then []
               else [(u, 3)])).length =
          if b.val < 3 * es.length then
            if b.val % 3 = 0 then 34 else if b.val % 3 = 1 then 35 else 36
          else if b.val = 3 * es.length then 33
          else if b.val = 3 * es.length + 1 then 30
          else 36 := by
        intro b
        rw [List.length_flatMap]
        have h6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
        rw [h6]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_append, List.length_cons, List.length_nil]
        by_cases hlt : b.val < 3 * es.length
        · have hmod : b.val % 3 = 0 ∨ b.val % 3 = 1 ∨ b.val % 3 = 2 := by omega
          rcases hmod with hm | hm | hm <;>
            simp [hlt, hm, isG3Hole, isG2Hole, show b.val ≠ 3 * es.length by omega,
              show b.val ≠ 3 * es.length + 1 by omega]
        · by_cases hbe : b.val = 3 * es.length
          · simp [hbe, isG3Hole, isG2Hole]
          · by_cases hbe1 : b.val = 3 * es.length + 1
            · simp [hbe1, isG3Hole, isG2Hole]
            · simp [hlt, hbe, hbe1, isG3Hole, isG2Hole]
      have hsum : ∀ m, m ≤ colQ es.length →
          ((List.range m).map fun b =>
            if b < 3 * es.length then
              if b % 3 = 0 then 34 else if b % 3 = 1 then 35 else 36
            else if b = 3 * es.length then 33
            else if b = 3 * es.length + 1 then 30
            else 36).sum =
          if m ≤ 3 * es.length then 36 * m - 2 * ((m + 2) / 3) - (m + 1) / 3
          else if m = 3 * es.length + 1 then 36 * m - 3 * es.length - 3
          else 36 * m - 3 * es.length - 9 := by
        intro m hm
        induction m with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          split_ifs <;> omega
      calc _ = ((List.range (colQ es.length)).map fun b =>
              if b < 3 * es.length then
                if b % 3 = 0 then 34 else if b % 3 = 1 then 35 else 36
              else if b = 3 * es.length then 33
              else if b = 3 * es.length + 1 then 30
              else 36).sum := by
            congr 1
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
            exact hrow ⟨i, by simpa using hi⟩
        _ = 36 * colQ es.length - 9 - 3 * es.length := by
            rw [hsum (colQ es.length) le_rfl]
            have hQ : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
            split_ifs <;> omega
    rw [List.length_flatMap]
    have hv : ∀ v : Fin n,
        ((List.finRange 3).flatMap fun c =>
          (List.finRange (colQ es.length)).flatMap fun b => (List.finRange 6).flatMap fun a =>
            ([(torusV n es.length v c a b, (0 : Fin 6)), (torusV n es.length v c a b, 1),
              (torusV n es.length v c a b, 2)] ++
              (if isG3Hole es.length a.val b.val then []
               else [(torusV n es.length v c a b, 4), (torusV n es.length v c a b, 5)])) ++
              (if isG3Hole es.length a.val b.val || isG2Hole es.length a.val b.val then []
               else [(torusV n es.length v c a b, 3)])).length =
        3 * (36 * colQ es.length - 9 - 3 * es.length) := by
      intro v
      rw [List.length_flatMap]
      have h3 : List.finRange 3 = [0, 1, 2] := by decide
      rw [h3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h0 := hinner v 0
      have h1' := hinner v 1
      have h2' := hinner v 2
      dsimp only at h0 h1' h2'
      rw [h0, h1', h2']
      omega
    calc _ = (List.replicate n (3 * (36 * colQ es.length - 9 - 3 * es.length))).sum := by
          congr 1
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          exact hv ((List.finRange n)[i]'(by simpa using hi))
      _ = 108 * n * colQ es.length - 27 * n - 9 * n * es.length := by
          rw [List.sum_replicate, smul_eq_mul]
          have hQ : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          have hsub : 36 * colQ es.length - 9 - 3 * es.length = 105 * es.length + 207 := by omega
          rw [hsub, ← hQ]
          have h108 : 108 * n * (3 * es.length + 6) =
              n * (3 * (105 * es.length + 207)) + 27 * n + 9 * n * es.length := by ring
          omega
  have h2 : (g3SrcList n es.length).length = 45 * n := by
    unfold g3SrcList
    rw [List.length_flatMap]
    calc _ = (List.replicate n 45).sum := by
          congr 1
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, List.getElem_replicate, List.length_append, List.length_map]
          decide
      _ = 45 * n := by rw [List.sum_replicate, smul_eq_mul]; ring
  have h3 : (g2SrcList n es hb).length = 9 * n * es.length := by
    unfold g2SrcList
    rw [List.length_flatMap]
    have hj : ∀ j : Fin es.length,
        (((List.finRange 3).flatMap fun c =>
           [(torusV n es.length ⟨(es[j.val]'j.isLt).1, (hb _ (List.getElem_mem j.isLt)).1⟩ c 3
              ⟨3 * j.val, by unfold colQ; omega⟩, (3 : Fin 6)),
            (torusV n es.length ⟨(es[j.val]'j.isLt).2, (hb _ (List.getElem_mem j.isLt)).2.1⟩ c 4
              ⟨3 * j.val, by unfold colQ; omega⟩, 3),
            (torusV n es.length ⟨(es[j.val]'j.isLt).1, (hb _ (List.getElem_mem j.isLt)).1⟩ c 4
              ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3),
            (torusV n es.length ⟨(es[j.val]'j.isLt).2, (hb _ (List.getElem_mem j.isLt)).2.1⟩ c 3
              ⟨3 * j.val, by unfold colQ; omega⟩, 3),
            (torusV n es.length ⟨(es[j.val]'j.isLt).1, (hb _ (List.getElem_mem j.isLt)).1⟩ c 4
              ⟨3 * j.val, by unfold colQ; omega⟩, 3),
            (torusV n es.length ⟨(es[j.val]'j.isLt).2, (hb _ (List.getElem_mem j.isLt)).2.1⟩ c 4
              ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3)]) ++
         ((List.finRange n).flatMap fun (w : Fin n) =>
           if w.val = (es[j.val]'j.isLt).1 ∨ w.val = (es[j.val]'j.isLt).2 then
             ([] : List (Fin (colV n es.length) × Fin 6))
           else (List.finRange 3).flatMap fun c =>
             [(torusV n es.length w c 3 ⟨3 * j.val, by unfold colQ; omega⟩, (3 : Fin 6)),
              (torusV n es.length w c 4 ⟨3 * j.val, by unfold colQ; omega⟩, 3),
              (torusV n es.length w c 4 ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3)])).length =
        9 * n := by
      intro j
      have hedge := hb (es[j.val]'j.isLt) (List.getElem_mem j.isLt)
      rw [List.length_append, List.length_flatMap, List.length_flatMap]
      have h3r : List.finRange 3 = [0, 1, 2] := by decide
      have hleft : ((List.finRange 3).map fun c =>
          [(torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 3
              ⟨3 * j.val, by unfold colQ; omega⟩, (3 : Fin 6)),
           (torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
              ⟨3 * j.val, by unfold colQ; omega⟩, 3),
           (torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
              ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3),
           (torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 3
              ⟨3 * j.val, by unfold colQ; omega⟩, 3),
           (torusV n es.length ⟨(es[j.val]'j.isLt).1, hedge.1⟩ c 4
              ⟨3 * j.val, by unfold colQ; omega⟩, 3),
           (torusV n es.length ⟨(es[j.val]'j.isLt).2, hedge.2.1⟩ c 4
              ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3)].length).sum =
          18 := by rw [h3r]; simp
      have hright_item : ∀ w : Fin n,
          (if w.val = (es[j.val]'j.isLt).1 ∨ w.val = (es[j.val]'j.isLt).2 then
            ([] : List (Fin (colV n es.length) × Fin 6))
           else (List.finRange 3).flatMap fun c =>
             [(torusV n es.length w c 3 ⟨3 * j.val, by unfold colQ; omega⟩, (3 : Fin 6)),
              (torusV n es.length w c 4 ⟨3 * j.val, by unfold colQ; omega⟩, 3),
              (torusV n es.length w c 4 ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3)]).length =
          if w.val = (es[j.val]'j.isLt).1 ∨ w.val = (es[j.val]'j.isLt).2 then 0 else 9 := by
        intro w
        split_ifs
        · rfl
        · rw [List.length_flatMap, h3r]; simp
      have hrange_sum : ∀ m,
          ((List.range m).map fun w =>
            if w = (es[j.val]'j.isLt).1 ∨ w = (es[j.val]'j.isLt).2 then 0 else 9).sum =
          9 * (m - (if (es[j.val]'j.isLt).1 < m then 1 else 0) -
              (if (es[j.val]'j.isLt).2 < m then 1 else 0)) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hne := hedge.2.2
          split_ifs <;> omega
      have hright : ((List.finRange n).map fun w : Fin n =>
          (if w.val = (es[j.val]'j.isLt).1 ∨ w.val = (es[j.val]'j.isLt).2 then
            ([] : List (Fin (colV n es.length) × Fin 6))
           else (List.finRange 3).flatMap fun c =>
             [(torusV n es.length w c 3 ⟨3 * j.val, by unfold colQ; omega⟩, (3 : Fin 6)),
              (torusV n es.length w c 4 ⟨3 * j.val, by unfold colQ; omega⟩, 3),
              (torusV n es.length w c 4 ⟨3 * j.val + 1, by unfold colQ; omega⟩, 3)]).length).sum =
          9 * (n - 2) := by
        calc _ = ((List.range n).map fun w =>
                if w = (es[j.val]'j.isLt).1 ∨ w = (es[j.val]'j.isLt).2 then 0 else 9).sum := by
              congr 1
              refine List.ext_getElem (by simp) fun i hi _ => ?_
              simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
              exact hright_item ⟨i, by simpa using hi⟩
          _ = 9 * (n - 2) := by
              rw [hrange_sum n]
              simp only [hedge.1, hedge.2.1, ↓reduceIte]
              omega
      exact (congrArg₂ (· + ·) hleft hright).trans (by omega)
    calc _ = (List.replicate es.length (9 * n)).sum := by
          congr 1
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          exact hj ((List.finRange es.length)[i]'(by simpa using hi))
      _ = 9 * n * es.length := by rw [List.sum_replicate, smul_eq_mul]; ring
  unfold colExtSrcList
  rw [List.length_append, List.length_append, h1, h2, h3]
  set ne := n * es.length
  have h108 : 108 * n * colQ es.length = 324 * ne + 648 * n := by unfold colQ; ring
  have h9 : 9 * n * es.length = 9 * ne := by ring
  have hV : 6 * colV n es.length = 324 * ne + 666 * n := by unfold colV colQ; ring
  rw [h108, h9, hV]
  omega

theorem colExtList_nodup {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) : (colExtList n es).Nodup := by
  rw [colExtList_eq_map hb]
  refine List.Nodup.map (extPair_inj _) ?_
  have hlen : (colExtSrcList n es hb).dedup.length = (colExtSrcList n es hb).length := by
    rw [← List.card_toFinset]
    have huniv : (colExtSrcList n es hb).toFinset = Finset.univ := by
      ext p; simp [colExtSrcList_mem hb p]
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      colExtSrcList_length hb]
    ring
  have heq : (colExtSrcList n es hb).dedup = colExtSrcList n es hb :=
    (List.dedup_sublist _).eq_of_length hlen
  rw [← heq]
  exact List.nodup_dedup _

theorem colExtList_mem_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) (pair : ℕ × ℕ) :
    pair ∈ colExtList n es ↔
      ∃ p : Fin (colV n es.length) × Fin 6, pair = extPair (colWire n es hb) p := by
  rw [colExtList_eq_map hb, List.mem_map]
  constructor
  · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨p, colExtSrcList_mem hb p, rfl⟩

-- ### Reduction from `colInstance` feasibility to directed triangle partition

theorem colInstance_feasible_iff_triPartition (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    WellFormed (colInstance n es) ∧
      (DCJMedianFeasible (colInstance n es) ↔
        ∃ σ : Fin (colV n es.length) → Equiv.Perm (Fin 6),
          (∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2) ∧
          (∀ p, colIsLoop n es hb p = false →
            netStep (colWire n es hb) σ
              (netStep (colWire n es hb) σ (netStep (colWire n es hb) σ p)) = p)) := by
  have hA3 : 3 ∣ (Finset.univ.filter (fun p => colIsLoop n es hb p = false)).card := by
    rw [colActual_card hb]
    exact ⟨54 * n * es.length + 119 * n + 6 * es.length, by ring⟩
  exact networkInstance_feasible_iff_triPartition (colWire n es hb)
    (colIsLoop n es hb) (colLayer n es.length)
    (colWire_loop (hb := hb)) (colWire_layer (hb := hb)) hA3
    (colExtList n es) (colExtList_nodup hb) (colExtList_mem_iff hb)
    (colBudget n es.length) (colBudget_eq hb)

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
