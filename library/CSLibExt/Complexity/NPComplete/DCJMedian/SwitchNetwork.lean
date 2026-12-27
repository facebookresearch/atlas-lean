/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedian.Canonicality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient

/-!
# Uniform 6-wire bubble-sort switch network and tripartite orbit bound

Every vertex of a tripartite Eulerian digraph with in-degree and out-degree at most `6` is
implemented by an identical 15-switch (60-extremity) bubble-sort network on `Fin 60`. Setting the
15 switches realizes an arbitrary permutation in `Equiv.Perm (Fin 6)`. Connecting the 6 output ports
of each vertex to the 6 input ports via a bijection `wire : Equiv.Perm (Fin V × Fin 6)` produces a
perfect genome `networkGraph wire` whose cycles against `canonGraph x` are in bijection with the
orbits of `wire * vertexPerm σ`.

When `wire` fixes all self-loop slots and advances a `ZMod 3` layer on all actual arc slots, the
number of orbits for each `σ` is at most `L + A / 3`, with equality if and only if every vertex
permutation fixes all self-loop slots and `(wire * vertexPerm σ)^3 = id` on actual arcs (an exact
directed triangle partition); `exists_perm_orbits_iff_triPartition` packages this in existential
form.

Each switch is one four-extremity block of `Canonicality` (the two-gene degree-4 gadget of
Theorem 5 of Tannier, Zheng and Sankoff (2009), set to `Π₁` or `Π₂`). The 15-switch bubble-sort
network (whose swap schedule matches `Cslib.Algorithms.Lean.SortingNetworks.Bubble.bubble 6`),
the orbit bound, and the triangle-partition equivalence are derived here, not taken from that
source.

## References

* E. Tannier, C. Zheng and D. Sankoff, *Multichromosomal median and halving problems under
  different genomic distances*, BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120
  (Theorem 5).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

-- ### Single-vertex 15-switch bubble-sort network on 6 wires

-- Adjacent wire pair swapped by switch `s : Fin 15` (five bubble-sort passes of lengths 5..1).
def switchPair : Fin 15 → Fin 6 × Fin 6
  | ⟨0, _⟩  => (0, 1)
  | ⟨1, _⟩  => (1, 2)
  | ⟨2, _⟩  => (2, 3)
  | ⟨3, _⟩  => (3, 4)
  | ⟨4, _⟩  => (4, 5)
  | ⟨5, _⟩  => (0, 1)
  | ⟨6, _⟩  => (1, 2)
  | ⟨7, _⟩  => (2, 3)
  | ⟨8, _⟩  => (3, 4)
  | ⟨9, _⟩  => (0, 1)
  | ⟨10, _⟩ => (1, 2)
  | ⟨11, _⟩ => (2, 3)
  | ⟨12, _⟩ => (0, 1)
  | ⟨13, _⟩ => (1, 2)
  | ⟨14, _⟩ => (0, 1)

-- The 6 external input ports (all even) and 6 external output ports (all odd) of one vertex.
def inPort : Fin 6 → Fin 60
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨6, by decide⟩
  | ⟨3, _⟩ => ⟨10, by decide⟩
  | ⟨4, _⟩ => ⟨14, by decide⟩
  | ⟨5, _⟩ => ⟨18, by decide⟩

def outPort : Fin 6 → Fin 60
  | ⟨0, _⟩ => ⟨57, by decide⟩
  | ⟨1, _⟩ => ⟨59, by decide⟩
  | ⟨2, _⟩ => ⟨55, by decide⟩
  | ⟨3, _⟩ => ⟨47, by decide⟩
  | ⟨4, _⟩ => ⟨35, by decide⟩
  | ⟨5, _⟩ => ⟨19, by decide⟩

-- The 24 internal wires `(odd, even)` connecting switch outputs to later switch inputs.
def internalEdges : List (Fin 60 × Fin 60) :=
  [(3, 4), (7, 8), (11, 12), (15, 16), (1, 20), (5, 22), (23, 24), (9, 26),
   (27, 28), (13, 30), (31, 32), (17, 34), (21, 36), (25, 38), (39, 40), (29, 42),
   (43, 44), (33, 46), (37, 48), (41, 50), (51, 52), (45, 54), (49, 56), (53, 58)]

-- Partial involution for the 24 internal wires (`none` on the 6 `inPort`s and 6 `outPort`s).
def intPartner (p : Fin 60) : Option (Fin 60) :=
  (internalEdges.findSome? fun e =>
    if e.1 = p then some e.2 else if e.2 = p then some e.1 else none)

-- Classify each port of `Fin 60` as an external input, external output, or internal wire endpoint.
def inPortInv (p : Fin 60) : Option (Fin 6) :=
  (List.finRange 6).find? fun k => inPort k == p

def outPortInv (p : Fin 60) : Option (Fin 6) :=
  (List.finRange 6).find? fun k => outPort k == p

-- Cumulative wire permutation after switches `0, ..., t - 1`.
def wireAt (b : Fin 15 → Bool) : ℕ → Equiv.Perm (Fin 6)
  | 0 => 1
  | s + 1 =>
    if hs : s < 15 then
      let sp := switchPair ⟨s, hs⟩
      (if b ⟨s, hs⟩ then Equiv.swap sp.1 sp.2 else (1 : Equiv.Perm (Fin 6))) * wireAt b s
    else wireAt b s

-- Permutation of the 6 wires realized by switch settings `b : Fin 15 → Bool`.
def netPerm (b : Fin 15 → Bool) : Equiv.Perm (Fin 6) :=
  wireAt b 15

-- Wire carried by port `p : Fin 60` under switch settings `b`.
def portWire (b : Fin 15 → Bool) (p : Fin 60) : Fin 6 :=
  let s : Fin 15 := ⟨p.val / 4, by omega⟩
  let sp := switchPair s
  match p.val % 4 with
  | 0 => (wireAt b s.val).symm sp.1
  | 1 => (wireAt b (s.val + 1)).symm sp.1
  | 2 => (wireAt b s.val).symm sp.2
  | _ => (wireAt b (s.val + 1)).symm sp.2

-- ### Surjectivity of `netPerm` onto `Equiv.Perm (Fin 6)` via bubble-sort passes

-- A single bubble-sort pass on wires `0..k`: moves wire `j` (`j ≤ k`) to position `k`,
-- shifting wires `j+1..k` down by 1 and fixing `0..j-1` and `k+1..5`.
private def passStep (k : ℕ) (hk : k < 6) (j : ℕ) : Equiv.Perm (Fin 6) :=
  match k with
  | 0 => 1
  | m + 1 =>
    (if j ≤ m then Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hk⟩ else (1 : Equiv.Perm (Fin 6))) *
      passStep m (by omega) j

private theorem passStep_apply_gt (k : ℕ) (hk : k < 6) (j : ℕ) (x : Fin 6) (hx : k < x.val) :
    passStep k hk j x = x := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [passStep, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [ih (by omega) (by omega)]
    split_ifs
    · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
    · rfl

private theorem passStep_apply_eq (k : ℕ) (hk : k < 6) (j : ℕ) (hj : j ≤ k) :
    passStep k hk j ⟨j, by omega⟩ = ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ m ih =>
    simp only [passStep, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hjm : j ≤ m
    · rw [ih (by omega) hjm]
      simp only [hjm, ↓reduceIte, Equiv.swap_apply_left]
    · have hjeq : j = m + 1 := by omega
      subst hjeq
      rw [passStep_apply_gt m (by omega) (m + 1) ⟨m + 1, hk⟩ (by simp)]
      simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte, Equiv.Perm.coe_one, id_eq]

private def synthBits (σ : Equiv.Perm (Fin 6)) : Fin 15 → Bool :=
  let j5 := (σ.symm 5).val
  let p5 := passStep 5 (by decide) j5
  let j4 := (p5 (σ.symm 4)).val
  let p4 := passStep 4 (by decide) j4 * p5
  let j3 := (p4 (σ.symm 3)).val
  let p3 := passStep 3 (by decide) j3 * p4
  let j2 := (p3 (σ.symm 2)).val
  let p2 := passStep 2 (by decide) j2 * p3
  let j1 := (p2 (σ.symm 1)).val
  fun s =>
    match s.val with
    | 0  => decide (j5 ≤ 0)
    | 1  => decide (j5 ≤ 1)
    | 2  => decide (j5 ≤ 2)
    | 3  => decide (j5 ≤ 3)
    | 4  => decide (j5 ≤ 4)
    | 5  => decide (j4 ≤ 0)
    | 6  => decide (j4 ≤ 1)
    | 7  => decide (j4 ≤ 2)
    | 8  => decide (j4 ≤ 3)
    | 9  => decide (j3 ≤ 0)
    | 10 => decide (j3 ≤ 1)
    | 11 => decide (j3 ≤ 2)
    | 12 => decide (j2 ≤ 0)
    | 13 => decide (j2 ≤ 1)
    | _  => decide (j1 ≤ 0)

private theorem netPerm_synthBits (σ : Equiv.Perm (Fin 6)) : netPerm (synthBits σ) = σ := by
  set j5 := (σ.symm 5).val
  set p5 := passStep 5 (by decide) j5
  set j4 := (p5 (σ.symm 4)).val
  set p4 := passStep 4 (by decide) j4 * p5
  set j3 := (p4 (σ.symm 3)).val
  set p3 := passStep 3 (by decide) j3 * p4
  set j2 := (p3 (σ.symm 2)).val
  set p2 := passStep 2 (by decide) j2 * p3
  set j1 := (p2 (σ.symm 1)).val
  set p1 := passStep 1 (by decide) j1 * p2
  have hpass : ∀ (b : Fin 15 → Bool) (a : ℕ) (k : ℕ) (hk : k < 6) (j : ℕ)
      (hbound : a + k ≤ 15)
      (hsw : ∀ t : Fin k,
        switchPair ⟨a + t.val, by omega⟩ = (⟨t.val, by omega⟩, ⟨t.val + 1, by omega⟩))
      (hbits : ∀ t : Fin k, b ⟨a + t.val, by omega⟩ = decide (j ≤ t.val)),
      wireAt b (a + k) = passStep k hk j * wireAt b a := by
    intro b a k
    induction k with
    | zero => intro _ _ _ _ _; simp [passStep]
    | succ m ih =>
      intro hk j hbound hsw hbits
      have h1 : wireAt b (a + (m + 1)) =
          (if b ⟨a + m, by omega⟩ then
            Equiv.swap (switchPair ⟨a + m, by omega⟩).1 (switchPair ⟨a + m, by omega⟩).2
          else (1 : Equiv.Perm (Fin 6))) * wireAt b (a + m) := by
        rw [← add_assoc]; simp only [wireAt, show a + m < 15 by omega, ↓reduceDIte]
      rw [h1, hbits ⟨m, by omega⟩, hsw ⟨m, by omega⟩,
        ih (by omega) j (by omega) (fun t => hsw ⟨t.val, by omega⟩)
          (fun t => hbits ⟨t.val, by omega⟩)]
      simp only [passStep, decide_eq_true_eq, mul_assoc]
  have h5 : wireAt (synthBits σ) 5 = p5 := by
    have := hpass (synthBits σ) 0 5 (by decide) j5 (by decide) (by decide) (fun t => by
      fin_cases t <;> rfl)
    simpa [wireAt, p5] using this
  have h4 : wireAt (synthBits σ) 9 = p4 := by
    have := hpass (synthBits σ) 5 4 (by decide) j4 (by decide) (by decide) (fun t => by
      fin_cases t <;> rfl)
    simpa [h5, p4] using this
  have h3 : wireAt (synthBits σ) 12 = p3 := by
    have := hpass (synthBits σ) 9 3 (by decide) j3 (by decide) (by decide) (fun t => by
      fin_cases t <;> rfl)
    simpa [h4, p3] using this
  have h2 : wireAt (synthBits σ) 14 = p2 := by
    have := hpass (synthBits σ) 12 2 (by decide) j2 (by decide) (by decide) (fun t => by
      fin_cases t <;> rfl)
    simpa [h3, p2] using this
  have h1 : wireAt (synthBits σ) 15 = p1 := by
    have := hpass (synthBits σ) 14 1 (by decide) j1 (by decide) (by decide) (fun t => by
      fin_cases t; rfl)
    simpa [h2, p1] using this
  change wireAt (synthBits σ) 15 = σ
  rw [h1]
  have hp5_5 : p5 (σ.symm 5) = 5 := by
    have hj5 : j5 ≤ 5 := Nat.lt_succ_iff.1 (σ.symm 5).isLt
    exact passStep_apply_eq 5 (by decide) j5 hj5
  have hj4 : j4 ≤ 4 := by
    have hne : p5 (σ.symm 4) ≠ 5 := by
      rw [← hp5_5]; exact p5.injective.ne (σ.symm.injective.ne (by decide))
    have hlt := (p5 (σ.symm 4)).isLt
    have : (p5 (σ.symm 4)).val ≠ 5 := fun h => hne (Fin.ext h)
    omega
  have hp4_5 : p4 (σ.symm 5) = 5 := by
    simp only [p4, Equiv.Perm.coe_mul, Function.comp_apply, hp5_5]
    exact passStep_apply_gt 4 (by decide) j4 5 (by decide)
  have hp4_4 : p4 (σ.symm 4) = 4 := by
    simp only [p4, Equiv.Perm.coe_mul, Function.comp_apply]
    exact passStep_apply_eq 4 (by decide) j4 hj4
  have hj3 : j3 ≤ 3 := by
    have hne5 : p4 (σ.symm 3) ≠ 5 := by
      rw [← hp4_5]; exact p4.injective.ne (σ.symm.injective.ne (by decide))
    have hne4 : p4 (σ.symm 3) ≠ 4 := by
      rw [← hp4_4]; exact p4.injective.ne (σ.symm.injective.ne (by decide))
    have hlt := (p4 (σ.symm 3)).isLt
    have h5' : (p4 (σ.symm 3)).val ≠ 5 := fun h => hne5 (Fin.ext h)
    have h4' : (p4 (σ.symm 3)).val ≠ 4 := fun h => hne4 (Fin.ext h)
    omega
  have hp3_5 : p3 (σ.symm 5) = 5 := by
    simp only [p3, Equiv.Perm.coe_mul, Function.comp_apply, hp4_5]
    exact passStep_apply_gt 3 (by decide) j3 5 (by decide)
  have hp3_4 : p3 (σ.symm 4) = 4 := by
    simp only [p3, Equiv.Perm.coe_mul, Function.comp_apply, hp4_4]
    exact passStep_apply_gt 3 (by decide) j3 4 (by decide)
  have hp3_3 : p3 (σ.symm 3) = 3 := by
    simp only [p3, Equiv.Perm.coe_mul, Function.comp_apply]
    exact passStep_apply_eq 3 (by decide) j3 hj3
  have hj2 : j2 ≤ 2 := by
    have hne5 : p3 (σ.symm 2) ≠ 5 := by
      rw [← hp3_5]; exact p3.injective.ne (σ.symm.injective.ne (by decide))
    have hne4 : p3 (σ.symm 2) ≠ 4 := by
      rw [← hp3_4]; exact p3.injective.ne (σ.symm.injective.ne (by decide))
    have hne3 : p3 (σ.symm 2) ≠ 3 := by
      rw [← hp3_3]; exact p3.injective.ne (σ.symm.injective.ne (by decide))
    have hlt := (p3 (σ.symm 2)).isLt
    have h5' : (p3 (σ.symm 2)).val ≠ 5 := fun h => hne5 (Fin.ext h)
    have h4' : (p3 (σ.symm 2)).val ≠ 4 := fun h => hne4 (Fin.ext h)
    have h3' : (p3 (σ.symm 2)).val ≠ 3 := fun h => hne3 (Fin.ext h)
    omega
  have hp2_5 : p2 (σ.symm 5) = 5 := by
    simp only [p2, Equiv.Perm.coe_mul, Function.comp_apply, hp3_5]
    exact passStep_apply_gt 2 (by decide) j2 5 (by decide)
  have hp2_4 : p2 (σ.symm 4) = 4 := by
    simp only [p2, Equiv.Perm.coe_mul, Function.comp_apply, hp3_4]
    exact passStep_apply_gt 2 (by decide) j2 4 (by decide)
  have hp2_3 : p2 (σ.symm 3) = 3 := by
    simp only [p2, Equiv.Perm.coe_mul, Function.comp_apply, hp3_3]
    exact passStep_apply_gt 2 (by decide) j2 3 (by decide)
  have hp2_2 : p2 (σ.symm 2) = 2 := by
    simp only [p2, Equiv.Perm.coe_mul, Function.comp_apply]
    exact passStep_apply_eq 2 (by decide) j2 hj2
  have hj1 : j1 ≤ 1 := by
    have hne5 : p2 (σ.symm 1) ≠ 5 := by
      rw [← hp2_5]; exact p2.injective.ne (σ.symm.injective.ne (by decide))
    have hne4 : p2 (σ.symm 1) ≠ 4 := by
      rw [← hp2_4]; exact p2.injective.ne (σ.symm.injective.ne (by decide))
    have hne3 : p2 (σ.symm 1) ≠ 3 := by
      rw [← hp2_3]; exact p2.injective.ne (σ.symm.injective.ne (by decide))
    have hne2 : p2 (σ.symm 1) ≠ 2 := by
      rw [← hp2_2]; exact p2.injective.ne (σ.symm.injective.ne (by decide))
    have hlt := (p2 (σ.symm 1)).isLt
    have h5' : (p2 (σ.symm 1)).val ≠ 5 := fun h => hne5 (Fin.ext h)
    have h4' : (p2 (σ.symm 1)).val ≠ 4 := fun h => hne4 (Fin.ext h)
    have h3' : (p2 (σ.symm 1)).val ≠ 3 := fun h => hne3 (Fin.ext h)
    have h2' : (p2 (σ.symm 1)).val ≠ 2 := fun h => hne2 (Fin.ext h)
    omega
  have hp1_5 : p1 (σ.symm 5) = 5 := by
    simp only [p1, Equiv.Perm.coe_mul, Function.comp_apply, hp2_5]
    exact passStep_apply_gt 1 (by decide) j1 5 (by decide)
  have hp1_4 : p1 (σ.symm 4) = 4 := by
    simp only [p1, Equiv.Perm.coe_mul, Function.comp_apply, hp2_4]
    exact passStep_apply_gt 1 (by decide) j1 4 (by decide)
  have hp1_3 : p1 (σ.symm 3) = 3 := by
    simp only [p1, Equiv.Perm.coe_mul, Function.comp_apply, hp2_3]
    exact passStep_apply_gt 1 (by decide) j1 3 (by decide)
  have hp1_2 : p1 (σ.symm 2) = 2 := by
    simp only [p1, Equiv.Perm.coe_mul, Function.comp_apply, hp2_2]
    exact passStep_apply_gt 1 (by decide) j1 2 (by decide)
  have hp1_1 : p1 (σ.symm 1) = 1 := by
    simp only [p1, Equiv.Perm.coe_mul, Function.comp_apply]
    exact passStep_apply_eq 1 (by decide) j1 hj1
  have hp1_0 : p1 (σ.symm 0) = 0 := by
    have hne5 : p1 (σ.symm 0) ≠ 5 := by
      rw [← hp1_5]; exact p1.injective.ne (σ.symm.injective.ne (by decide))
    have hne4 : p1 (σ.symm 0) ≠ 4 := by
      rw [← hp1_4]; exact p1.injective.ne (σ.symm.injective.ne (by decide))
    have hne3 : p1 (σ.symm 0) ≠ 3 := by
      rw [← hp1_3]; exact p1.injective.ne (σ.symm.injective.ne (by decide))
    have hne2 : p1 (σ.symm 0) ≠ 2 := by
      rw [← hp1_2]; exact p1.injective.ne (σ.symm.injective.ne (by decide))
    have hne1 : p1 (σ.symm 0) ≠ 1 := by
      rw [← hp1_1]; exact p1.injective.ne (σ.symm.injective.ne (by decide))
    have hlt := (p1 (σ.symm 0)).isLt
    have h5' : (p1 (σ.symm 0)).val ≠ 5 := fun h => hne5 (Fin.ext h)
    have h4' : (p1 (σ.symm 0)).val ≠ 4 := fun h => hne4 (Fin.ext h)
    have h3' : (p1 (σ.symm 0)).val ≠ 3 := fun h => hne3 (Fin.ext h)
    have h2' : (p1 (σ.symm 0)).val ≠ 2 := fun h => hne2 (Fin.ext h)
    have h1' : (p1 (σ.symm 0)).val ≠ 1 := fun h => hne1 (Fin.ext h)
    exact Fin.ext (by omega)
  apply Equiv.ext
  intro k
  rw [← σ.symm_apply_apply k]
  generalize σ k = y
  rw [σ.apply_symm_apply]
  fin_cases y
  · exact hp1_0
  · exact hp1_1
  · exact hp1_2
  · exact hp1_3
  · exact hp1_4
  · exact hp1_5

theorem exists_netPerm (σ : Equiv.Perm (Fin 6)) : ∃ b : Fin 15 → Bool, netPerm b = σ :=
  ⟨synthBits σ, netPerm_synthBits σ⟩

-- ### Properties of `portWire`, `intPartner`, `inPort`, and `outPort`

private theorem wireAt_inv_unchanged (b : Fin 15 → Bool) {s₁ s₂ : ℕ} {w : Fin 6}
    (hs₂ : s₂ ≤ 15) (hle : s₁ ≤ s₂)
    (hno : ∀ t : Fin 15, s₁ ≤ t.val → t.val < s₂ →
      w ≠ (switchPair t).1 ∧ w ≠ (switchPair t).2) :
    (wireAt b s₂).symm w = (wireAt b s₁).symm w := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    by_cases hle' : s₁ ≤ m
    · have hm : m < 15 := by omega
      have hne := hno ⟨m, hm⟩ hle' (by dsimp only; omega)
      have hstep : (wireAt b (m + 1)).symm w = (wireAt b m).symm w := by
        simp only [wireAt, hm, ↓reduceDIte]
        change ((if b ⟨m, hm⟩ then Equiv.swap (switchPair ⟨m, hm⟩).1 (switchPair ⟨m, hm⟩).2
          else (1 : Equiv.Perm (Fin 6))) * wireAt b m)⁻¹ w = (wireAt b m)⁻¹ w
        rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
        split_ifs
        · rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
        · simp
      rw [hstep]
      exact ih (by omega) hle' fun t ht1 ht2 => hno t ht1 (by omega)
    · have heq : s₁ = m + 1 := by omega
      subst heq; rfl

private theorem portWire_inPort (b : Fin 15 → Bool) (k : Fin 6) :
    portWire b (inPort k) = k := by
  fin_cases k
  · rfl
  · rfl
  · change (wireAt b 1).symm 2 = 2
    rw [wireAt_inv_unchanged b (s₁ := 0) (by decide) (by decide) (by decide)]; rfl
  · change (wireAt b 2).symm 3 = 3
    rw [wireAt_inv_unchanged b (s₁ := 0) (by decide) (by decide) (by decide)]; rfl
  · change (wireAt b 3).symm 4 = 4
    rw [wireAt_inv_unchanged b (s₁ := 0) (by decide) (by decide) (by decide)]; rfl
  · change (wireAt b 4).symm 5 = 5
    rw [wireAt_inv_unchanged b (s₁ := 0) (by decide) (by decide) (by decide)]; rfl

private theorem portWire_outPort (b : Fin 15 → Bool) (k : Fin 6) :
    portWire b (outPort k) = (netPerm b).symm k := by
  fin_cases k
  · rfl
  · rfl
  · change (wireAt b 14).symm 2 = (wireAt b 15).symm 2
    exact (wireAt_inv_unchanged b (by decide) (by decide) (by decide)).symm
  · change (wireAt b 12).symm 3 = (wireAt b 15).symm 3
    exact (wireAt_inv_unchanged b (by decide) (by decide) (by decide)).symm
  · change (wireAt b 9).symm 4 = (wireAt b 15).symm 4
    exact (wireAt_inv_unchanged b (by decide) (by decide) (by decide)).symm
  · change (wireAt b 5).symm 5 = (wireAt b 15).symm 5
    exact (wireAt_inv_unchanged b (by decide) (by decide) (by decide)).symm

private theorem portWire_internalEdge (b : Fin 15 → Bool) :
    ∀ e ∈ internalEdges, portWire b e.1 = portWire b e.2 := by
  intro e he
  simp only [internalEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (wireAt_inv_unchanged b (by decide) (by decide) (by decide)).symm

-- Finite port-partition facts on `Fin 60`, checked directly by kernel reduction.
private theorem intPartner_symm :
    ∀ p q : Fin 60, intPartner p = some q ↔ intPartner q = some p := by
  decide

private theorem intPartner_ne : ∀ p q : Fin 60, intPartner p = some q → p ≠ q := by
  decide

private theorem intPartner_mem_iff : ∀ p q : Fin 60,
    intPartner p = some q ↔ (p, q) ∈ internalEdges ∨ (q, p) ∈ internalEdges := by
  decide

private theorem inPort_parity : ∀ k : Fin 6, (inPort k).val % 2 = 0 := by decide

private theorem outPort_parity : ∀ k : Fin 6, (outPort k).val % 2 = 1 := by decide

private theorem inPortInv_inPort : ∀ k : Fin 6, inPortInv (inPort k) = some k := by decide

private theorem outPortInv_outPort : ∀ k : Fin 6, outPortInv (outPort k) = some k := by decide

private theorem inPortInv_some : ∀ p : Fin 60, ∀ k : Fin 6,
    inPortInv p = some k ↔ inPort k = p := by decide

private theorem outPortInv_some : ∀ p : Fin 60, ∀ k : Fin 6,
    outPortInv p = some k ↔ outPort k = p := by decide

private theorem port_trichotomy : ∀ p : Fin 60,
    (intPartner p ≠ none ∧ inPortInv p = none ∧ outPortInv p = none) ∨
    (intPartner p = none ∧ inPortInv p ≠ none ∧ outPortInv p = none) ∨
    (intPartner p = none ∧ inPortInv p = none ∧ outPortInv p ≠ none) := by decide

private theorem intPartner_even_lt : ∀ p q : Fin 60,
    p.val % 2 = 0 → intPartner p = some q → q.val / 4 < p.val / 4 := by decide

private theorem portWire_switch_adj (b : Fin 15 → Bool) {p q : Fin 60}
    (hpq : p.val / 4 = q.val / 4 ∧
      if b ⟨p.val / 4, by omega⟩ then p.val % 4 + q.val % 4 = 3
      else p.val / 2 = q.val / 2 ∧ p ≠ q) :
    portWire b p = portWire b q := by
  set s : Fin 15 := ⟨p.val / 4, by omega⟩
  have hqs : (⟨q.val / 4, by omega⟩ : Fin 15) = s := Fin.ext hpq.1.symm
  have hs : s.val < 15 := s.isLt
  have hstep : wireAt b (s.val + 1) =
      (if b s then Equiv.swap (switchPair s).1 (switchPair s).2 else (1 : Equiv.Perm (Fin 6))) *
        wireAt b s.val := by
    simp only [wireAt, hs, ↓reduceDIte]
  have h2 := hpq.2
  cases hbs : b s
  · simp only [hbs, Bool.false_eq_true, ↓reduceIte, one_mul] at h2 hstep
    unfold portWire
    simp only [show (⟨p.val / 4, by omega⟩ : Fin 15) = s from rfl, hqs]
    have hpne : p.val ≠ q.val := Fin.val_ne_of_ne h2.2
    have hp4 : p.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hq4 : q.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hcases : (p.val % 4 = 0 ∧ q.val % 4 = 1) ∨ (p.val % 4 = 1 ∧ q.val % 4 = 0) ∨
        (p.val % 4 = 2 ∧ q.val % 4 = 3) ∨ (p.val % 4 = 3 ∧ q.val % 4 = 2) := by omega
    rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      simp [hp, hq, ← hpq.1, show p.val / 4 = s.val from rfl, hstep]
  · simp only [hbs, ↓reduceIte] at h2 hstep
    have hstep_symm : (wireAt b (s.val + 1)).symm =
        (wireAt b s.val).symm * Equiv.swap (switchPair s).1 (switchPair s).2 := by
      rw [hstep, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.inv_def, Equiv.Perm.inv_def,
        Equiv.symm_swap]
    unfold portWire
    simp only [show (⟨p.val / 4, by omega⟩ : Fin 15) = s from rfl, hqs]
    have hp4 : p.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hq4 : q.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hcases : (p.val % 4 = 0 ∧ q.val % 4 = 3) ∨ (p.val % 4 = 3 ∧ q.val % 4 = 0) ∨
        (p.val % 4 = 1 ∧ q.val % 4 = 2) ∨ (p.val % 4 = 2 ∧ q.val % 4 = 1) := by omega
    rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      simp [hp, hq, ← hpq.1, show p.val / 4 = s.val from rfl, hstep_symm]

-- ### Multi-vertex switch network genome `networkGraph wire`

-- Pack and unpack `(v : Fin V, p : Fin 60)` into `Fin (2 * (2 * (15 * V)))`.
def extOf {V : ℕ} (v : Fin V) (p : Fin 60) : Fin (2 * (2 * (15 * V))) :=
  ⟨60 * v.val + p.val, by omega⟩

def vertOf {V : ℕ} (u : Fin (2 * (2 * (15 * V)))) : Fin V :=
  ⟨u.val / 60, by omega⟩

def portOf {V : ℕ} (u : Fin (2 * (2 * (15 * V)))) : Fin 60 :=
  ⟨u.val % 60, Nat.mod_lt _ (by decide)⟩

theorem extOf_vertOf_portOf {V : ℕ} (u : Fin (2 * (2 * (15 * V)))) :
    extOf (vertOf u) (portOf u) = u :=
  Fin.ext (by simp only [extOf, vertOf, portOf]; omega)

theorem vertOf_extOf {V : ℕ} (v : Fin V) (p : Fin 60) : vertOf (extOf v p) = v :=
  Fin.ext (by simp only [extOf, vertOf]; omega)

theorem portOf_extOf {V : ℕ} (v : Fin V) (p : Fin 60) : portOf (extOf v p) = p :=
  Fin.ext (by simp only [extOf, portOf]; omega)

-- Explicit fixed-point-free involution for `P₃` given external wiring `wire`.
def netPartner {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (u : Fin (2 * (2 * (15 * V)))) : Fin (2 * (2 * (15 * V))) :=
  let v := vertOf u
  let p := portOf u
  match intPartner p with
  | some q => extOf v q
  | none =>
    match outPortInv p with
    | some s =>
      let t := wire (v, s)
      extOf t.1 (inPort t.2)
    | none =>
      match inPortInv p with
      | some s =>
        let t := wire.symm (v, s)
        extOf t.1 (outPort t.2)
      | none => u

theorem netPartner_int {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (v : Fin V) {p q : Fin 60} (h : intPartner p = some q) :
    netPartner wire (extOf v p) = extOf v q := by
  simp only [netPartner, vertOf_extOf, portOf_extOf, h]

theorem netPartner_out {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (v : Fin V) (s : Fin 6) :
    netPartner wire (extOf v (outPort s)) = extOf (wire (v, s)).1 (inPort (wire (v, s)).2) := by
  have htri := port_trichotomy (outPort s)
  have hout := outPortInv_outPort s
  have hint : intPartner (outPort s) = none := by
    rcases htri with ⟨-, -, h⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · rw [h] at hout; cases hout
    · exact h
    · exact h
  simp only [netPartner, vertOf_extOf, portOf_extOf, hint, hout]

theorem netPartner_in {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (v : Fin V) (s : Fin 6) :
    netPartner wire (extOf v (inPort s)) =
      extOf (wire.symm (v, s)).1 (outPort (wire.symm (v, s)).2) := by
  have htri := port_trichotomy (inPort s)
  have hin := inPortInv_inPort s
  have hint : intPartner (inPort s) = none := by
    rcases htri with ⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · rw [h] at hin; cases hin
    · exact h
    · exact h
  have hout : outPortInv (inPort s) = none := by
    rcases htri with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · rw [h] at hin; cases hin
    · exact h
    · rw [h] at hin; cases hin
  simp only [netPartner, vertOf_extOf, portOf_extOf, hint, hout, hin]

theorem netPartner_involutive {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (u : Fin (2 * (2 * (15 * V)))) : netPartner wire (netPartner wire u) = u := by
  rw [← extOf_vertOf_portOf u]
  set v := vertOf u; set p := portOf u
  rcases port_trichotomy p with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
    rw [netPartner_int wire v hq, netPartner_int wire v ((intPartner_symm p q).1 hq)]
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h2
    have hp : inPort s = p := (inPortInv_some p s).1 hs
    rw [← hp, netPartner_in, netPartner_out]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h3
    have hp : outPort s = p := (outPortInv_some p s).1 hs
    rw [← hp, netPartner_out, netPartner_in]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]

theorem netPartner_ne_self {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (u : Fin (2 * (2 * (15 * V)))) : netPartner wire u ≠ u := by
  rw [← extOf_vertOf_portOf u]
  set v := vertOf u; set p := portOf u
  intro h
  rcases port_trichotomy p with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
    rw [netPartner_int wire v hq] at h
    have hpq : q = p := by simpa [portOf_extOf] using congrArg portOf h
    exact intPartner_ne p q hq hpq.symm
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h2
    have hp : inPort s = p := (inPortInv_some p s).1 hs
    rw [← hp, netPartner_in] at h
    have hpar := congrArg (fun x => (portOf x).val % 2) h
    simp only [portOf_extOf, outPort_parity, inPort_parity] at hpar
    omega
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h3
    have hp : outPort s = p := (outPortInv_some p s).1 hs
    rw [← hp, netPartner_out] at h
    have hpar := congrArg (fun x => (portOf x).val % 2) h
    simp only [portOf_extOf, outPort_parity, inPort_parity] at hpar
    omega

-- The third genome `P₃` constructed from `wire : Equiv.Perm (Fin V × Fin 6)`.
def networkGraph {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6)) :
    SimpleGraph (Fin (2 * (2 * (15 * V)))) where
  Adj u v := netPartner wire u = v
  symm := ⟨fun u v h => by rw [← h, netPartner_involutive]⟩
  loopless := ⟨fun u h => netPartner_ne_self wire u h⟩

theorem isPerfectGenome_networkGraph {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6)) :
    IsPerfectGenome (networkGraph wire) :=
  ⟨fun _ _ _ h1 h2 => Eq.trans (Eq.symm h1) h2, fun v => ⟨netPartner wire v, rfl⟩⟩

-- ### Component count equals orbit count

-- Apply vertex-local permutations `σ v` on `Fin V × Fin 6`.
def vertexPerm {V : ℕ} (σ : Fin V → Equiv.Perm (Fin 6)) : Equiv.Perm (Fin V × Fin 6) where
  toFun p := (p.1, σ p.1 p.2)
  invFun p := (p.1, (σ p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

-- Slice `x : Fin (15 * V) → Bool` to vertex `v : Fin V`.
def sliceBits {V : ℕ} (x : Fin (15 * V) → Bool) (v : Fin V) : Fin 15 → Bool :=
  fun s => x ⟨15 * v.val + s.val, by omega⟩

-- Combined orbit permutation `wire * vertexPerm σ`.
def netStep {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (σ : Fin V → Equiv.Perm (Fin 6)) : Equiv.Perm (Fin V × Fin 6) :=
  wire * vertexPerm σ

private theorem extOf_canon_adj {V : ℕ} (x : Fin (15 * V) → Bool) {v : Fin V} {p q : Fin 60}
    (hpq : (canonGraph x).Adj (extOf v p) (extOf v q)) :
    portWire (sliceBits x v) p = portWire (sliceBits x v) q := by
  have h1 := hpq.1
  have h2 := hpq.2
  have hdiv : p.val / 4 = q.val / 4 := by simp only [extOf] at h1; omega
  have hidx : (⟨(extOf v p).val / 4, by omega⟩ : Fin (15 * V)) =
      ⟨15 * v.val + p.val / 4, by omega⟩ := Fin.ext (by simp only [extOf]; omega)
  refine portWire_switch_adj (sliceBits x v) ⟨hdiv, ?_⟩
  change if x ⟨15 * v.val + p.val / 4, by omega⟩ then _ else _
  rw [hidx] at h2
  split_ifs at h2 ⊢ with hx
  · simp only [extOf] at h2; omega
  · refine ⟨by simp only [extOf] at h2; omega, fun h => h2.2 (h ▸ rfl)⟩

private theorem canon_same_vert {V : ℕ} (x : Fin (15 * V) → Bool)
    {u w : Fin (2 * (2 * (15 * V)))} (h : (canonGraph x).Adj u w) :
    vertOf u = vertOf w :=
  Fin.ext (by have h1 := h.1; simp only [vertOf]; omega)

private theorem reach_inPort_of_port {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (x : Fin (15 * V) → Bool) (v : Fin V) :
    ∀ p : Fin 60, (networkGraph wire ⊔ canonGraph x).Reachable
      (extOf v (inPort (portWire (sliceBits x v) p))) (extOf v p) := by
  suffices h : ∀ (n : ℕ) (p : Fin 60), p.val / 4 < n →
      (networkGraph wire ⊔ canonGraph x).Reachable
        (extOf v (inPort (portWire (sliceBits x v) p))) (extOf v p) by
    intro p; exact h 15 p (by omega)
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp
    suffices heven : ∀ q : Fin 60, q.val / 4 < m + 1 → q.val % 2 = 0 →
        (networkGraph wire ⊔ canonGraph x).Reachable
          (extOf v (inPort (portWire (sliceBits x v) q))) (extOf v q) by
      by_cases hpar : p.val % 2 = 0
      · exact heven p hp hpar
      · obtain ⟨w, hpw⟩ := (isPerfectGenome_canonGraph x).2 (extOf v p)
        have hvw : vertOf w = v := (canon_same_vert x hpw).symm.trans (vertOf_extOf v p)
        set q := portOf w
        have hweq : w = extOf v q := by rw [← hvw, extOf_vertOf_portOf]
        rw [hweq] at hpw
        have hqdiv : q.val / 4 = p.val / 4 := by
          have h1 := hpw.1; simp only [extOf] at h1; omega
        have hqeven : q.val % 2 = 0 := by
          have h2 := hpw.2
          split_ifs at h2 with hx
          · simp only [extOf] at h2; omega
          · have hne : (extOf v p).val ≠ (extOf v q).val := Fin.val_ne_of_ne h2.2
            simp only [extOf] at h2 hne; omega
        have hpw_eq : portWire (sliceBits x v) p = portWire (sliceBits x v) q :=
          extOf_canon_adj x hpw
        rw [hpw_eq]
        exact (heven q (by omega) hqeven).trans (SimpleGraph.Adj.reachable (Or.inr hpw.symm))
    intro q hq hqeven
    rcases port_trichotomy q with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h1
      have hrlt : r.val / 4 < q.val / 4 := intPartner_even_lt q r hqeven hr
      have hpw_eq : portWire (sliceBits x v) r = portWire (sliceBits x v) q := by
        rcases (intPartner_mem_iff q r).1 hr with hmem | hmem
        · exact (portWire_internalEdge (sliceBits x v) (q, r) hmem).symm
        · exact portWire_internalEdge (sliceBits x v) (r, q) hmem
      rw [← hpw_eq]
      exact (ih r (by omega)).trans (SimpleGraph.Adj.reachable
        (Or.inl (netPartner_int wire v ((intPartner_symm q r).1 hr))))
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h2
      have hkq : inPort k = q := (inPortInv_some q k).1 hk
      rw [← hkq, portWire_inPort]
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h3
      have hkq : outPort k = q := (outPortInv_some q k).1 hk
      have := outPort_parity k
      rw [hkq] at this; omega

theorem card_components_eq_card_orbits {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6))
    (x : Fin (15 * V) → Bool) :
    Nat.card (networkGraph wire ⊔ canonGraph x).ConnectedComponent =
      Nat.card (Quotient
        (Equiv.Perm.SameCycle.setoid (netStep wire (fun v => netPerm (sliceBits x v))))) := by
  set σ : Fin V → Equiv.Perm (Fin 6) := fun v => netPerm (sliceBits x v)
  set f := netStep wire σ
  let toF : (networkGraph wire ⊔ canonGraph x).ConnectedComponent →
      Quotient (Equiv.Perm.SameCycle.setoid f) :=
    Quot.lift (fun u => Quotient.mk (Equiv.Perm.SameCycle.setoid f)
      (vertOf u, portWire (sliceBits x (vertOf u)) (portOf u))) (by
      intro a b hab
      obtain ⟨w⟩ := hab
      induction w with
      | nil => rfl
      | @cons u₁ u₂ u₃ hadj _ ih =>
        refine Eq.trans ?_ ih
        apply Quotient.sound
        rcases hadj with hP | hC
        · change netPartner wire u₁ = u₂ at hP
          rw [← hP, ← extOf_vertOf_portOf u₁]
          set v := vertOf u₁; set p := portOf u₁
          rcases port_trichotomy p with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
          · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
            rw [netPartner_int wire v hq, vertOf_extOf, portOf_extOf, vertOf_extOf, portOf_extOf]
            have hpw : portWire (sliceBits x v) p = portWire (sliceBits x v) q := by
              rcases (intPartner_mem_iff p q).1 hq with hmem | hmem
              · exact portWire_internalEdge (sliceBits x v) (p, q) hmem
              · exact (portWire_internalEdge (sliceBits x v) (q, p) hmem).symm
            rw [hpw]
          · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h2
            have hp : inPort s = p := (inPortInv_some p s).1 hs
            rw [← hp, netPartner_in, vertOf_extOf, portOf_extOf, vertOf_extOf, portOf_extOf,
              portWire_inPort, portWire_outPort]
            set z := ((wire.symm (v, s)).1,
              (σ (wire.symm (v, s)).1).symm (wire.symm (v, s)).2)
            have hfeq : f z = (v, s) := by simp [f, netStep, vertexPerm, σ, z]
            change f.SameCycle (v, s) z
            rw [← hfeq]
            exact Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl
          · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h3
            have hp : outPort s = p := (outPortInv_some p s).1 hs
            rw [← hp, netPartner_out, vertOf_extOf, portOf_extOf, vertOf_extOf, portOf_extOf,
              portWire_outPort, portWire_inPort]
            have hfeq : f (v, (σ v).symm s) = wire (v, s) := by
              simp [f, netStep, vertexPerm, σ]
            rw [← hfeq]
            exact Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl
        · have hv : vertOf u₁ = vertOf u₂ := canon_same_vert x hC
          have hC' : (canonGraph x).Adj (extOf (vertOf u₁) (portOf u₁))
              (extOf (vertOf u₁) (portOf u₂)) := by
            rw [extOf_vertOf_portOf, hv, extOf_vertOf_portOf]; exact hC
          have hpw := extOf_canon_adj x hC'
          rw [hv] at hpw ⊢
          rw [hpw])
  let invF : Quotient (Equiv.Perm.SameCycle.setoid f) →
      (networkGraph wire ⊔ canonGraph x).ConnectedComponent :=
    Quotient.lift (fun p => (networkGraph wire ⊔ canonGraph x).connectedComponentMk
      (extOf p.1 (inPort p.2))) (by
      intro a b hab
      obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
      clear hab
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
        refine ih.trans (SimpleGraph.ConnectedComponent.eq.2 ?_)
        set c := (f ^ k) a
        have h1 := reach_inPort_of_port wire x c.1 (outPort (σ c.1 c.2))
        rw [portWire_outPort, Equiv.symm_apply_apply] at h1
        have h2 : (networkGraph wire ⊔ canonGraph x).Adj (extOf c.1 (outPort (σ c.1 c.2)))
            (extOf (f c).1 (inPort (f c).2)) :=
          Or.inl (netPartner_out wire c.1 (σ c.1 c.2))
        exact h1.trans h2.reachable)
  refine Nat.card_congr ⟨toF, invF, ?_, ?_⟩
  · intro K
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      change (networkGraph wire ⊔ canonGraph x).connectedComponentMk
        (extOf (vertOf u) (inPort (portWire (sliceBits x (vertOf u)) (portOf u)))) =
        (networkGraph wire ⊔ canonGraph x).connectedComponentMk u
      rw [SimpleGraph.ConnectedComponent.eq]
      have h := reach_inPort_of_port wire x (vertOf u) (portOf u)
      rwa [extOf_vertOf_portOf] at h
  · intro q
    induction q using Quotient.ind with
    | _ p =>
      change Quotient.mk (Equiv.Perm.SameCycle.setoid f)
        (vertOf (extOf p.1 (inPort p.2)),
          portWire (sliceBits x (vertOf (extOf p.1 (inPort p.2))))
            (portOf (extOf p.1 (inPort p.2)))) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid f) p
      rw [vertOf_extOf, portOf_extOf, portWire_inPort]

theorem exists_canon_cycles_iff_exists_perm {V k : ℕ} (wire : Equiv.Perm (Fin V × Fin 6)) :
    (∃ x : Fin (15 * V) → Bool,
      k ≤ Nat.card (networkGraph wire ⊔ canonGraph x).ConnectedComponent) ↔
    (∃ σ : Fin V → Equiv.Perm (Fin 6),
      k ≤ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (netStep wire σ)))) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [card_components_eq_card_orbits] at hx
    exact ⟨fun v => netPerm (sliceBits x v), hx⟩
  · rintro ⟨σ, hσ⟩
    let x : Fin (15 * V) → Bool := fun idx =>
      synthBits (σ ⟨idx.val / 15, by omega⟩) ⟨idx.val % 15, Nat.mod_lt _ (by decide)⟩
    refine ⟨x, ?_⟩
    rw [card_components_eq_card_orbits]
    have hslice : ∀ v : Fin V, netPerm (sliceBits x v) = σ v := by
      intro v
      have hfun : sliceBits x v = synthBits (σ v) := by
        funext s
        simp only [sliceBits, x]
        have h1 : (⟨(15 * v.val + s.val) / 15, by omega⟩ : Fin V) = v :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨(15 * v.val + s.val) % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = s :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2]
      rw [hfun, netPerm_synthBits]
    have hfun : (fun v => netPerm (sliceBits x v)) = σ := funext hslice
    rwa [hfun]

-- ### Tripartite + self-loop orbit bound

theorem exists_perm_orbits_iff_triPartition {V : ℕ}
    (wire : Equiv.Perm (Fin V × Fin 6))
    (isLoop : Fin V × Fin 6 → Bool)
    (layer : Fin V → ZMod 3)
    (hloop : ∀ p, isLoop p = true → wire p = p)
    (hlayer : ∀ p, isLoop p = false → layer (wire p).1 = layer p.1 + 1)
    (hA3 : 3 ∣ (Finset.univ.filter (fun p => isLoop p = false)).card) :
    (∃ σ : Fin V → Equiv.Perm (Fin 6),
      (Finset.univ.filter (fun p => isLoop p = true)).card +
        (Finset.univ.filter (fun p => isLoop p = false)).card / 3 ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (netStep wire σ)))) ↔
    (∃ σ : Fin V → Equiv.Perm (Fin 6),
      (∀ p, isLoop p = true → σ p.1 p.2 = p.2) ∧
      (∀ p, isLoop p = false →
        netStep wire σ (netStep wire σ (netStep wire σ p)) = p)) := by
  classical
  have hz3 : ∀ a : ZMod 3, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide
  set Loop : Finset (Fin V × Fin 6) := Finset.univ.filter (fun p => isLoop p = true)
  set Actual : Finset (Fin V × Fin 6) := Finset.univ.filter (fun p => isLoop p = false)
  have hmemL : ∀ p, p ∈ Loop ↔ isLoop p = true := fun p => by simp [Loop]
  have hmemA : ∀ p, p ∈ Actual ↔ isLoop p = false := fun p => by simp [Actual]
  have orbit_bound : ∀ (σ : Fin V → Equiv.Perm (Fin 6)),
      let f := netStep wire σ
      let : Fintype (Quotient (Equiv.Perm.SameCycle.setoid f)) := Fintype.ofFinite _
      let orb : Quotient (Equiv.Perm.SameCycle.setoid f) → Finset (Fin V × Fin 6) :=
        fun O => Finset.univ.filter (fun p => Quotient.mk (Equiv.Perm.SameCycle.setoid f) p = O)
      (∀ O, 3 ≤ 3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card) ∧
      (∑ O : Quotient (Equiv.Perm.SameCycle.setoid f),
          (3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card) =
        3 * Loop.card + Actual.card) := by
    intro σ
    set f := netStep wire σ
    let : Fintype (Quotient (Equiv.Perm.SameCycle.setoid f)) := Fintype.ofFinite _
    set orb : Quotient (Equiv.Perm.SameCycle.setoid f) → Finset (Fin V × Fin 6) :=
      fun O => Finset.univ.filter (fun p => Quotient.mk (Equiv.Perm.SameCycle.setoid f) p = O)
    refine ⟨?_, ?_⟩
    · intro O
      induction O using Quotient.ind with
      | _ p₀ =>
        change 3 ≤ 3 * (orb (Quotient.mk _ p₀) ∩ Loop).card + (orb (Quotient.mk _ p₀) ∩ Actual).card
        by_cases hl : 0 < (orb (Quotient.mk _ p₀) ∩ Loop).card
        · omega
        · have hnoL : ∀ q ∈ orb (Quotient.mk _ p₀), isLoop q = false := by
            intro q hq
            by_cases hql : isLoop q = true
            · exfalso
              have : q ∈ orb (Quotient.mk _ p₀) ∩ Loop :=
                Finset.mem_inter.2 ⟨hq, (hmemL q).2 hql⟩
              have := Finset.card_pos.2 ⟨q, this⟩
              omega
            · cases h : isLoop q <;> simp_all
          have hmem_orb : ∀ q, q ∈ orb (Quotient.mk _ p₀) ↔ f.SameCycle q p₀ := fun q => by
            simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
            rfl
          have hp0 : p₀ ∈ orb (Quotient.mk _ p₀) := (hmem_orb p₀).2 Equiv.Perm.SameCycle.rfl
          have hp1 : f p₀ ∈ orb (Quotient.mk _ p₀) :=
            (hmem_orb (f p₀)).2 (Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl)
          have hp2 : f (f p₀) ∈ orb (Quotient.mk _ p₀) :=
            (hmem_orb (f (f p₀))).2 (Equiv.Perm.sameCycle_apply_left.2
              (Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl))
          have hstep_layer : ∀ q ∈ orb (Quotient.mk _ p₀), layer (f q).1 = layer q.1 + 1 := by
            intro q hq
            have hfq : f q ∈ orb (Quotient.mk _ p₀) :=
              (hmem_orb (f q)).2 (Equiv.Perm.sameCycle_apply_left.2 ((hmem_orb q).1 hq))
            have hnotL : isLoop (q.1, σ q.1 q.2) = false := by
              by_cases h : isLoop (q.1, σ q.1 q.2) = true
              · have hfq_eq : f q = (q.1, σ q.1 q.2) := hloop _ h
                have := hnoL (f q) hfq
                rw [hfq_eq, h] at this
                exact absurd this (by decide)
              · cases h' : isLoop (q.1, σ q.1 q.2) <;> simp_all
            exact hlayer (q.1, σ q.1 q.2) hnotL
          have hl1 : layer (f p₀).1 = layer p₀.1 + 1 := hstep_layer p₀ hp0
          have hl2 : layer (f (f p₀)).1 = layer p₀.1 + 2 := by
            rw [hstep_layer (f p₀) hp1, hl1, add_assoc]; rfl
          have h01 : p₀ ≠ f p₀ := fun h =>
            (hz3 (layer p₀.1)).1 (by rw [← hl1]; exact congrArg (fun q => layer q.1) h)
          have h02 : p₀ ≠ f (f p₀) := fun h =>
            (hz3 (layer p₀.1)).2.1 (by rw [← hl2]; exact congrArg (fun q => layer q.1) h)
          have h12 : f p₀ ≠ f (f p₀) := fun h =>
            (hz3 (layer p₀.1)).2.2
              (by rw [← hl1, ← hl2]; exact congrArg (fun q => layer q.1) h)
          have hsub : ({p₀, f p₀, f (f p₀)} : Finset _) ⊆ orb (Quotient.mk _ p₀) ∩ Actual := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact Finset.mem_inter.2 ⟨hp0, (hmemA _).2 (hnoL _ hp0)⟩
            · exact Finset.mem_inter.2 ⟨hp1, (hmemA _).2 (hnoL _ hp1)⟩
            · exact Finset.mem_inter.2 ⟨hp2, (hmemA _).2 (hnoL _ hp2)⟩
          have hcard3 : ({p₀, f p₀, f (f p₀)} : Finset _).card = 3 := by
            simp [h01, h02, h12]
          have hle := Finset.card_le_card hsub
          omega
    · have hpart : ∀ S : Finset (Fin V × Fin 6),
          ∑ O : Quotient (Equiv.Perm.SameCycle.setoid f), (orb O ∩ S).card = S.card := by
        intro S
        rw [← Finset.card_biUnion (by
          intro O₁ _ O₂ _ hne
          refine Finset.disjoint_left.2 fun p hp1 hp2 => hne ?_
          have h1 := (Finset.mem_filter.1 (Finset.mem_inter.1 hp1).1).2
          have h2 := (Finset.mem_filter.1 (Finset.mem_inter.1 hp2).1).2
          exact h1.symm.trans h2)]
        congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, orb,
          Finset.mem_filter]
        exact ⟨fun ⟨_, ⟨_, hp⟩⟩ => hp, fun hp => ⟨Quotient.mk _ p, ⟨rfl, hp⟩⟩⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpart Loop, hpart Actual]
  constructor
  · rintro ⟨σ, hcard⟩
    set f := netStep wire σ
    let : Fintype (Quotient (Equiv.Perm.SameCycle.setoid f)) := Fintype.ofFinite _
    let orb : Quotient (Equiv.Perm.SameCycle.setoid f) → Finset (Fin V × Fin 6) :=
      fun O => Finset.univ.filter (fun p => Quotient.mk (Equiv.Perm.SameCycle.setoid f) p = O)
    obtain ⟨hge, hsum⟩ := orbit_bound σ
    change ∀ O, 3 ≤ 3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card at hge
    change ∑ O, (3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card) =
      3 * Loop.card + Actual.card at hsum
    rw [Nat.card_eq_fintype_card] at hcard
    have hsum_ge : ∑ _O : Quotient (Equiv.Perm.SameCycle.setoid f), 3 =
        3 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hsum_le : 3 * Loop.card + Actual.card ≤
        ∑ _O : Quotient (Equiv.Perm.SameCycle.setoid f), 3 := by
      rw [hsum_ge]; obtain ⟨q, hq⟩ := hA3; omega
    have hall_eq : ∀ O : Quotient (Equiv.Perm.SameCycle.setoid f),
        3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card = 3 := by
      intro O
      by_contra hne
      have hgt : 3 < 3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card :=
        lt_of_le_of_ne (hge O) (Ne.symm hne)
      have hlt : ∑ _O : Quotient (Equiv.Perm.SameCycle.setoid f), 3 <
          ∑ O : Quotient (Equiv.Perm.SameCycle.setoid f),
            (3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card) :=
        Finset.sum_lt_sum (fun O' _ => hge O') ⟨O, Finset.mem_univ O, hgt⟩
      omega
    refine ⟨σ, ?_, ?_⟩
    · intro p hp
      set O := Quotient.mk (Equiv.Perm.SameCycle.setoid f) p
      have heq := hall_eq O
      have hpO : p ∈ orb O ∩ Loop :=
        Finset.mem_inter.2 ⟨by simp [orb, O], (hmemL p).2 hp⟩
      have hLpos : 1 ≤ (orb O ∩ Loop).card := Finset.card_pos.2 ⟨p, hpO⟩
      have hL1 : (orb O ∩ Loop).card = 1 := by omega
      have hA0 : (orb O ∩ Actual).card = 0 := by omega
      have hfpO : f p ∈ orb O := by
        simp only [orb, O, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl
      have hfpL : f p ∈ orb O ∩ Loop := by
        refine Finset.mem_inter.2 ⟨hfpO, ?_⟩
        by_cases hfl : isLoop (f p) = true
        · exact (hmemL _).2 hfl
        · exfalso
          have hfa : isLoop (f p) = false := by cases h : isLoop (f p) <;> simp_all
          have : f p ∈ orb O ∩ Actual := Finset.mem_inter.2 ⟨hfpO, (hmemA _).2 hfa⟩
          have := Finset.card_pos.2 ⟨f p, this⟩
          omega
      have hfp_eq : f p = p := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hL1
        have h1 : p = x := Finset.mem_singleton.1 (hx ▸ hpO)
        have h2 : f p = x := Finset.mem_singleton.1 (hx ▸ hfpL)
        exact h2.trans h1.symm
      have hw : wire (p.1, σ p.1 p.2) = wire p := hfp_eq.trans (hloop p hp).symm
      exact congrArg Prod.snd (wire.injective hw)
    · intro p hp
      set O := Quotient.mk (Equiv.Perm.SameCycle.setoid f) p
      have heq := hall_eq O
      have hpA : p ∈ orb O ∩ Actual :=
        Finset.mem_inter.2 ⟨by simp [orb, O], (hmemA p).2 hp⟩
      have hApos : 1 ≤ (orb O ∩ Actual).card := Finset.card_pos.2 ⟨p, hpA⟩
      have hL0 : (orb O ∩ Loop).card = 0 := by omega
      have hA3_eq : (orb O ∩ Actual).card = 3 := by omega
      have hnoL : ∀ q ∈ orb O, isLoop q = false := by
        intro q hq
        by_cases hql : isLoop q = true
        · exfalso
          have : q ∈ orb O ∩ Loop := Finset.mem_inter.2 ⟨hq, (hmemL q).2 hql⟩
          have := Finset.card_pos.2 ⟨q, this⟩
          omega
        · cases h : isLoop q <;> simp_all
      have hmemO : ∀ q, q ∈ orb O ↔ f.SameCycle q p := fun q => by
        simp only [orb, O, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]; rfl
      have hstep_layer : ∀ q ∈ orb O, layer (f q).1 = layer q.1 + 1 := by
        intro q hq
        have hfq : f q ∈ orb O :=
          (hmemO (f q)).2 (Equiv.Perm.sameCycle_apply_left.2 ((hmemO q).1 hq))
        have hnotL : isLoop (q.1, σ q.1 q.2) = false := by
          by_cases h : isLoop (q.1, σ q.1 q.2) = true
          · have hfq_eq : f q = (q.1, σ q.1 q.2) := hloop _ h
            have := hnoL (f q) hfq
            rw [hfq_eq, h] at this; exact absurd this (by decide)
          · cases h' : isLoop (q.1, σ q.1 q.2) <;> simp_all
        exact hlayer (q.1, σ q.1 q.2) hnotL
      have hp0 : p ∈ orb O := (hmemO p).2 Equiv.Perm.SameCycle.rfl
      have hp1 : f p ∈ orb O :=
        (hmemO (f p)).2 (Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl)
      have hp2 : f (f p) ∈ orb O :=
        (hmemO (f (f p))).2 (Equiv.Perm.sameCycle_apply_left.2
          (Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl))
      have hp3 : f (f (f p)) ∈ orb O :=
        (hmemO (f (f (f p)))).2 (Equiv.Perm.sameCycle_apply_left.2
          (Equiv.Perm.sameCycle_apply_left.2
            (Equiv.Perm.sameCycle_apply_left.2 Equiv.Perm.SameCycle.rfl)))
      have hl1 : layer (f p).1 = layer p.1 + 1 := hstep_layer p hp0
      have hl2 : layer (f (f p)).1 = layer p.1 + 2 := by
        rw [hstep_layer (f p) hp1, hl1, add_assoc]; rfl
      have hl3 : layer (f (f (f p))).1 = layer p.1 := by
        rw [hstep_layer (f (f p)) hp2, hl2, add_assoc]
        have : (2 + 1 : ZMod 3) = 0 := by decide
        rw [this, add_zero]
      have h01 : p ≠ f p := fun h =>
        (hz3 (layer p.1)).1 (by rw [← hl1]; exact congrArg (fun q => layer q.1) h)
      have h02 : p ≠ f (f p) := fun h =>
        (hz3 (layer p.1)).2.1 (by rw [← hl2]; exact congrArg (fun q => layer q.1) h)
      have h12 : f p ≠ f (f p) := fun h =>
        (hz3 (layer p.1)).2.2
          (by rw [← hl1, ← hl2]; exact congrArg (fun q => layer q.1) h)
      have hsub : ({p, f p, f (f p)} : Finset _) ⊆ orb O ∩ Actual := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Finset.mem_inter.2 ⟨hp0, (hmemA _).2 (hnoL _ hp0)⟩
        · exact Finset.mem_inter.2 ⟨hp1, (hmemA _).2 (hnoL _ hp1)⟩
        · exact Finset.mem_inter.2 ⟨hp2, (hmemA _).2 (hnoL _ hp2)⟩
      have hcard3 : ({p, f p, f (f p)} : Finset _).card = 3 := by simp [h01, h02, h12]
      have heqset : ({p, f p, f (f p)} : Finset _) = orb O ∩ Actual :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have h3mem : f (f (f p)) ∈ ({p, f p, f (f p)} : Finset _) := by
        rw [heqset]; exact Finset.mem_inter.2 ⟨hp3, (hmemA _).2 (hnoL _ hp3)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3mem
      rcases h3mem with h | h | h
      · exact h
      · exfalso
        have h' := congrArg (fun q => layer q.1) h
        rw [hl3, hl1] at h'
        exact (hz3 (layer p.1)).1 h'
      · exfalso
        have h' := congrArg (fun q => layer q.1) h
        rw [hl3, hl2] at h'
        exact (hz3 (layer p.1)).2.1 h'
  · rintro ⟨σ, hfix, htri⟩
    refine ⟨σ, ?_⟩
    set f := netStep wire σ
    let : Fintype (Quotient (Equiv.Perm.SameCycle.setoid f)) := Fintype.ofFinite _
    let orb : Quotient (Equiv.Perm.SameCycle.setoid f) → Finset (Fin V × Fin 6) :=
      fun O => Finset.univ.filter (fun p => Quotient.mk (Equiv.Perm.SameCycle.setoid f) p = O)
    obtain ⟨_, hsum⟩ := orbit_bound σ
    have hfix_f : ∀ p, isLoop p = true → f p = p := fun p hp => by
      change wire (p.1, σ p.1 p.2) = p
      rw [hfix p hp, hloop p hp]
    have hact_f : ∀ p, isLoop p = false → isLoop (f p) = false := by
      intro p hp
      by_cases h : isLoop (f p) = true
      · exfalso
        have h1 : f (f p) = f p := hfix_f (f p) h
        have h2 : f p = p := f.injective h1
        rw [h2, hp] at h
        exact absurd h (by decide)
      · cases h' : isLoop (f p) <;> simp_all
    have hle3 : ∀ O : Quotient (Equiv.Perm.SameCycle.setoid f),
        3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card ≤ 3 := by
      intro O
      induction O using Quotient.ind with
      | _ p₀ =>
        have hmemO : ∀ q, q ∈ orb (Quotient.mk _ p₀) ↔ f.SameCycle q p₀ := fun q => by
          simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]; rfl
        by_cases hL : isLoop p₀ = true
        · have hf0 : f p₀ = p₀ := hfix_f p₀ hL
          have hsub : orb (Quotient.mk _ p₀) ⊆ {p₀} := by
            intro q hq
            have hsc : f.SameCycle p₀ q := ((hmemO q).1 hq).symm
            exact Finset.mem_singleton.2 (hsc.eq_of_left hf0).symm
          have hLle : (orb (Quotient.mk _ p₀) ∩ Loop).card ≤ 1 := by
            calc (orb (Quotient.mk _ p₀) ∩ Loop).card ≤ (orb (Quotient.mk _ p₀)).card :=
                  Finset.card_le_card Finset.inter_subset_left
              _ ≤ ({p₀} : Finset _).card := Finset.card_le_card hsub
              _ = 1 := by simp
          have hA0 : (orb (Quotient.mk _ p₀) ∩ Actual).card = 0 := by
            refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun q hq => ?_)
            obtain ⟨hqO, hqA⟩ := Finset.mem_inter.1 hq
            have hqp : q = p₀ := Finset.mem_singleton.1 (hsub hqO)
            have := (hmemA q).1 hqA
            rw [hqp, hL] at this; exact absurd this (by decide)
          omega
        · have hA : isLoop p₀ = false := by cases h : isLoop p₀ <;> simp_all
          have hpow : ∀ n : ℕ, (f ^ n) p₀ = p₀ ∨ (f ^ n) p₀ = f p₀ ∨ (f ^ n) p₀ = f (f p₀) := by
            intro n
            induction n with
            | zero => exact Or.inl rfl
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
              rcases ih with h | h | h
              · exact Or.inr (Or.inl (congrArg f h))
              · exact Or.inr (Or.inr (congrArg f h))
              · exact Or.inl ((congrArg f h).trans (htri p₀ hA))
          have hsub : orb (Quotient.mk _ p₀) ⊆ {p₀, f p₀, f (f p₀)} := by
            intro q hq
            obtain ⟨n, hn⟩ := ((hmemO q).1 hq).symm.exists_nat_pow_eq
            subst hn
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hpow n
          have hL0 : (orb (Quotient.mk _ p₀) ∩ Loop).card = 0 := by
            refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun q hq => ?_)
            obtain ⟨hqO, hqL⟩ := Finset.mem_inter.1 hq
            have hqmem := hsub hqO
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
            have hql := (hmemL q).1 hqL
            rcases hqmem with rfl | rfl | rfl
            · rw [hA] at hql; exact absurd hql (by decide)
            · rw [hact_f p₀ hA] at hql; exact absurd hql (by decide)
            · rw [hact_f (f p₀) (hact_f p₀ hA)] at hql; exact absurd hql (by decide)
          have hAle : (orb (Quotient.mk _ p₀) ∩ Actual).card ≤ 3 := by
            calc (orb (Quotient.mk _ p₀) ∩ Actual).card ≤ (orb (Quotient.mk _ p₀)).card :=
                  Finset.card_le_card Finset.inter_subset_left
              _ ≤ ({p₀, f p₀, f (f p₀)} : Finset _).card := Finset.card_le_card hsub
              _ ≤ 3 := by
                calc ({p₀, f p₀, f (f p₀)} : Finset _).card
                    ≤ ({f p₀, f (f p₀)} : Finset _).card + 1 := Finset.card_insert_le _ _
                  _ ≤ ({f (f p₀)} : Finset _).card + 1 + 1 := by
                      gcongr; exact Finset.card_insert_le _ _
                  _ = 3 := by simp
          omega
    have htot : 3 * Loop.card + Actual.card ≤
        3 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
      rw [← hsum]
      calc ∑ O : Quotient (Equiv.Perm.SameCycle.setoid f),
            (3 * (orb O ∩ Loop).card + (orb O ∩ Actual).card)
          ≤ ∑ _O : Quotient (Equiv.Perm.SameCycle.setoid f), 3 :=
            Finset.sum_le_sum fun O _ => hle3 O
        _ = 3 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [Nat.card_eq_fintype_card]
    obtain ⟨q, hq⟩ := hA3
    omega

-- ### Concrete adjacency lists and `DCJMedianInstance` bridge

-- Adjacency list of `pi1Graph m`: `(2j, 2j + 1)` for `j < 2 * m`.
def pi1List (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * m)).map fun j => (2 * j, 2 * j + 1)

-- Adjacency list of `pi2Graph m`: `(4i, 4i + 3)` and `(4i + 1, 4i + 2)` for `i < m`.
def pi2List (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => [(4 * i, 4 * i + 3), (4 * i + 1, 4 * i + 2)]

-- Internal `P₃` adjacency list for `V` vertices (`24` fixed pairs per vertex).
def networkIntList (V : ℕ) : List (ℕ × ℕ) :=
  (List.range V).flatMap fun v =>
    internalEdges.map fun e => (60 * v + e.1.val, 60 * v + e.2.val)

-- External `P₃` pair `(60 * v + outPort s, 60 * v' + inPort s')` for `wire (v, s) = (v', s')`.
def extPair {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6)) (p : Fin V × Fin 6) : ℕ × ℕ :=
  (60 * p.1.val + (outPort p.2).val, 60 * (wire p).1.val + (inPort (wire p).2).val)

private theorem internalEdges_nodup : internalEdges.Nodup := by decide

private theorem internalEdges_parity :
    ∀ e ∈ internalEdges, e.1.val % 2 = 1 ∧ e.2.val % 2 = 0 := by
  intro e he
  simp only [internalEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem internalEdges_not_outPort :
    ∀ e ∈ internalEdges, ∀ s : Fin 6, e.1 ≠ outPort s := by
  intro e he s
  simp only [internalEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (fin_cases s <;> decide)

theorem networkInstance_feasible_iff_triPartition {V : ℕ}
    (wire : Equiv.Perm (Fin V × Fin 6))
    (isLoop : Fin V × Fin 6 → Bool)
    (layer : Fin V → ZMod 3)
    (hloop : ∀ p, isLoop p = true → wire p = p)
    (hlayer : ∀ p, isLoop p = false → layer (wire p).1 = layer p.1 + 1)
    (hA3 : 3 ∣ (Finset.univ.filter (fun p => isLoop p = false)).card)
    (extAdj : List (ℕ × ℕ)) (hext_nodup : extAdj.Nodup)
    (hext_iff : ∀ e, e ∈ extAdj ↔ ∃ p : Fin V × Fin 6, e = extPair wire p)
    (K : ℕ)
    (hK : K = 3 * (15 * V) -
      ((Finset.univ.filter (fun p => isLoop p = true)).card +
       (Finset.univ.filter (fun p => isLoop p = false)).card / 3)) :
    let inst : DCJMedianInstance :=
      (List.replicate (2 * (15 * V)) true, pi1List (15 * V), pi2List (15 * V),
        networkIntList V ++ extAdj, K)
    WellFormed inst ∧ (DCJMedianFeasible inst ↔
      ∃ σ : Fin V → Equiv.Perm (Fin 6),
        (∀ p, isLoop p = true → σ p.1 p.2 = p.2) ∧
        (∀ p, isLoop p = false →
          netStep wire σ (netStep wire σ (netStep wire σ p)) = p)) := by
  intro inst
  have hcast : ∀ {n m : ℕ} (hn : n = m) {G : SimpleGraph (Fin (2 * n))}
      {H : SimpleGraph (Fin (2 * m))},
      (∀ u v : Fin (2 * n), G.Adj u v ↔ H.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) →
      G = hn ▸ H := by
    intro n m hn G H hadj
    subst hn
    ext u v
    exact hadj u v
  have hN : numGenes inst = 2 * (15 * V) := List.length_replicate
  have hpi1_eq : genome inst inst.2.1 = hN ▸ pi1Graph (15 * V) := by
    refine hcast hN fun u v => ?_
    change (u ≠ v ∧ (((u.val, v.val) ∈ pi1List (15 * V)) ∨
        ((v.val, u.val) ∈ pi1List (15 * V)))) ↔
      (u.val / 2 = v.val / 2 ∧ (⟨u.val, by omega⟩ : Fin (2 * (2 * (15 * V)))) ≠ ⟨v.val, by omega⟩)
    simp only [pi1List, List.mem_map, List.mem_range, Prod.mk.injEq, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩⟩ <;> exact ⟨by omega, hne⟩
    · rintro ⟨hdiv, hne⟩
      refine ⟨hne, ?_⟩
      by_cases hlt : u.val < v.val
      · exact Or.inl ⟨u.val / 2, by omega, by omega, by omega⟩
      · exact Or.inr ⟨v.val / 2, by omega, by omega, by omega⟩
  have hpi2_eq : genome inst inst.2.2.1 = hN ▸ pi2Graph (15 * V) := by
    refine hcast hN fun u v => ?_
    change (u ≠ v ∧ (((u.val, v.val) ∈ pi2List (15 * V)) ∨
        ((v.val, u.val) ∈ pi2List (15 * V)))) ↔
      (u.val / 4 = v.val / 4 ∧ u.val % 4 + v.val % 4 = 3)
    simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨-, ⟨i, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ <;> omega
    · rintro ⟨hdiv, hsum⟩
      refine ⟨by omega, ?_⟩
      by_cases h0 : u.val % 4 = 0
      · exact Or.inl ⟨u.val / 4, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · by_cases h1 : u.val % 4 = 1
        · exact Or.inl ⟨u.val / 4, by omega, Or.inr ⟨by omega, by omega⟩⟩
        · by_cases h2 : u.val % 4 = 2
          · exact Or.inr ⟨u.val / 4, by omega, Or.inr ⟨by omega, by omega⟩⟩
          · exact Or.inr ⟨u.val / 4, by omega, Or.inl ⟨by omega, by omega⟩⟩
  have hpi3_eq : genome inst inst.2.2.2.1 = hN ▸ networkGraph wire := by
    refine hcast hN fun u v => ?_
    set u' : Fin (2 * (2 * (15 * V))) := ⟨u.val, by omega⟩
    set v' : Fin (2 * (2 * (15 * V))) := ⟨v.val, by omega⟩
    change (u ≠ v ∧ (((u.val, v.val) ∈ networkIntList V ++ extAdj) ∨
        ((v.val, u.val) ∈ networkIntList V ++ extAdj))) ↔
      netPartner wire u' = v'
    have hmem_pair : ∀ a b : Fin (2 * (2 * (15 * V))),
        (a.val, b.val) ∈ networkIntList V ++ extAdj ↔
          netPartner wire a = b ∧ a.val % 2 = 1 := by
      intro a b
      rw [List.mem_append, hext_iff]
      constructor
      · rintro (hint | ⟨p, hp⟩)
        · simp only [networkIntList, List.mem_flatMap, List.mem_range, List.mem_map,
            Prod.mk.injEq] at hint
          obtain ⟨w, hw, e, he, h1, h2⟩ := hint
          have ha : a = extOf ⟨w, hw⟩ e.1 := Fin.ext (by simp [extOf, h1])
          have hb : b = extOf ⟨w, hw⟩ e.2 := Fin.ext (by simp [extOf, h2])
          have hpar := internalEdges_parity e he
          have hip : intPartner e.1 = some e.2 := (intPartner_mem_iff e.1 e.2).2 (Or.inl he)
          refine ⟨?_, by omega⟩
          rw [ha, hb, netPartner_int wire ⟨w, hw⟩ hip]
        · simp only [extPair, Prod.mk.injEq] at hp
          have ha : a = extOf p.1 (outPort p.2) := Fin.ext (by simp [extOf, hp.1])
          have hb : b = extOf (wire p).1 (inPort (wire p).2) := Fin.ext (by simp [extOf, hp.2])
          have hpar := outPort_parity p.2
          refine ⟨?_, by omega⟩
          rw [ha, hb, netPartner_out wire p.1 p.2]
      · rintro ⟨hnp, hodd⟩
        rw [← extOf_vertOf_portOf a] at hnp ⊢
        set w := vertOf a; set p := portOf a
        have hpodd : p.val % 2 = 1 := by
          have : (extOf w p).val % 2 = 1 := by rwa [extOf_vertOf_portOf]
          simp only [extOf] at this; omega
        rcases port_trichotomy p with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
        · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
          rw [netPartner_int wire w hq] at hnp
          subst hnp
          refine Or.inl ?_
          simp only [networkIntList, List.mem_flatMap, List.mem_range, List.mem_map,
            Prod.mk.injEq]
          rcases (intPartner_mem_iff p q).1 hq with hmem | hmem
          · exact ⟨w.val, w.isLt, (p, q), hmem, rfl, rfl⟩
          · have := (internalEdges_parity (q, p) hmem).2; dsimp only at this; omega
        · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h2
          have hp : inPort s = p := (inPortInv_some p s).1 hs
          have := inPort_parity s; rw [hp] at this; omega
        · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h3
          have hp : outPort s = p := (outPortInv_some p s).1 hs
          rw [← hp, netPartner_out] at hnp
          subst hnp
          exact Or.inr ⟨(w, s), by rw [← hp]; rfl⟩
    have hpar_np : ∀ a : Fin (2 * (2 * (15 * V))),
        (netPartner wire a).val % 2 ≠ a.val % 2 := by
      intro a
      rw [← extOf_vertOf_portOf a]
      set w := vertOf a; set p := portOf a
      rcases port_trichotomy p with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
      · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
        rw [netPartner_int wire w hq]
        simp only [extOf]
        rcases (intPartner_mem_iff p q).1 hq with hmem | hmem
        · have := internalEdges_parity (p, q) hmem; dsimp only at this; omega
        · have := internalEdges_parity (q, p) hmem; dsimp only at this; omega
      · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h2
        have hp : inPort s = p := (inPortInv_some p s).1 hs
        rw [← hp, netPartner_in]
        have h1 := inPort_parity s; have h2 := outPort_parity (wire.symm (w, s)).2
        simp only [extOf]; omega
      · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h3
        have hp : outPort s = p := (outPortInv_some p s).1 hs
        rw [← hp, netPartner_out]
        have h1 := outPort_parity s; have h2 := inPort_parity (wire (w, s)).2
        simp only [extOf]; omega
    constructor
    · rintro ⟨-, h | h⟩
      · exact ((hmem_pair u' v').1 h).1
      · have h1 := ((hmem_pair v' u').1 h).1
        rw [← h1, netPartner_involutive]
    · intro h
      refine ⟨fun heq => netPartner_ne_self wire u' (h.trans (Fin.ext (congrArg Fin.val heq).symm)),
        ?_⟩
      by_cases hodd : u'.val % 2 = 1
      · exact Or.inl ((hmem_pair u' v').2 ⟨h, hodd⟩)
      · have hvodd : v'.val % 2 = 1 := by
          have := hpar_np u'; rw [h] at this; omega
        have hrev : netPartner wire v' = u' := by rw [← h, netPartner_involutive]
        exact Or.inr ((hmem_pair v' u').2 ⟨hrev, hvodd⟩)
  have hwf : WellFormed inst := by
    have isGenome_cast : ∀ {n m : ℕ} (hn : n = m) {G : SimpleGraph (Fin (2 * m))},
        IsGenome G → IsGenome (hn ▸ G) := by rintro _ _ rfl _ h; exact h
    have hG1 : IsGenome (genome inst inst.2.1) :=
      hpi1_eq ▸ isGenome_cast hN (isPerfectGenome_pi1Graph (15 * V)).1
    have hG2 : IsGenome (genome inst inst.2.2.1) :=
      hpi2_eq ▸ isGenome_cast hN (isPerfectGenome_pi2Graph (15 * V)).1
    have hG3 : IsGenome (genome inst inst.2.2.2.1) :=
      hpi3_eq ▸ isGenome_cast hN (isPerfectGenome_networkGraph wire).1
    refine ⟨fun b hb => (List.mem_replicate.1 hb).2, ⟨?_, ?_, hG1⟩, ⟨?_, ?_, hG2⟩, ⟨?_, ?_, hG3⟩⟩
    · refine List.nodup_range.map fun a b h => ?_
      simp only [Prod.mk.injEq] at h; omega
    · intro e he
      change e ∈ pi1List (15 * V) at he
      simp only [pi1List, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      refine ⟨by omega, by omega, by omega, ?_⟩
      change (2 * j + 1, 2 * j) ∉ pi1List (15 * V)
      simp only [pi1List, List.mem_map, List.mem_range, Prod.mk.injEq, not_exists, not_and]
      intro j' _; omega
    · change (pi2List (15 * V)).Nodup
      rw [pi2List, List.nodup_flatMap]
      refine ⟨fun i _ => by
        simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.nodup_nil,
          List.not_mem_nil, not_false_eq_true, and_true, not_and]
        intro h; omega,
        List.nodup_range.imp fun {a b} hab => List.disjoint_left.2 fun x hx1 hx2 => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
    · intro e he
      change e ∈ pi2List (15 * V) at he
      simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at he
      obtain ⟨i, hi, rfl | rfl⟩ := he
      · refine ⟨by omega, by omega, by omega, ?_⟩
        change (4 * i + 3, 4 * i) ∉ pi2List (15 * V)
        simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq, not_exists, not_and]
        intro j _; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      · refine ⟨by omega, by omega, by omega, ?_⟩
        change (4 * i + 2, 4 * i + 1) ∉ pi2List (15 * V)
        simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq, not_exists, not_and]
        intro j _; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rw [List.nodup_append]
      refine ⟨?_, hext_nodup, fun a ha b hb hab => ?_⟩
      · rw [networkIntList, List.nodup_flatMap]
        refine ⟨fun v _ => internalEdges_nodup.map fun e₁ e₂ h => ?_,
          List.nodup_range.imp fun {v₁ v₂} hv => List.disjoint_left.2 fun x hx1 hx2 => ?_⟩
        · simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · simp only [List.mem_map] at hx1 hx2
          obtain ⟨e₁, _, rfl⟩ := hx1
          obtain ⟨e₂, _, h2⟩ := hx2
          simp only [Prod.mk.injEq] at h2
          exact hv (by omega)
      · subst hab
        simp only [networkIntList, List.mem_flatMap, List.mem_range, List.mem_map] at ha
        obtain ⟨w, hw, e, he, rfl⟩ := ha
        obtain ⟨p, hp⟩ := (hext_iff _).1 hb
        simp only [extPair, Prod.mk.injEq] at hp
        have hpeq : e.1 = outPort p.2 := Fin.ext (by omega)
        exact internalEdges_not_outPort e he p.2 hpeq
    · have hpar_all : ∀ e ∈ networkIntList V ++ extAdj,
          e.1 < 2 * numGenes inst ∧ e.2 < 2 * numGenes inst ∧ e.1 % 2 = 1 ∧ e.2 % 2 = 0 := by
        intro e he
        rw [List.mem_append] at he
        rcases he with hint | hext
        · simp only [networkIntList, List.mem_flatMap, List.mem_range, List.mem_map] at hint
          obtain ⟨w, hw, e', he', rfl⟩ := hint
          have hpar := internalEdges_parity e' he'
          exact ⟨by omega, by omega, by omega, by omega⟩
        · obtain ⟨p, rfl⟩ := (hext_iff e).1 hext
          have h1 := outPort_parity p.2; have h2 := inPort_parity (wire p).2
          simp only [extPair]
          exact ⟨by omega, by omega, by omega, by omega⟩
      intro e he
      obtain ⟨h1, h2, h3, h4⟩ := hpar_all e he
      exact ⟨h1, h2, by omega, fun hrev => by
        obtain ⟨_, _, hr3, _⟩ := hpar_all (e.2, e.1) hrev; omega⟩
  refine ⟨hwf, ?_⟩
  have hkle : (Finset.univ.filter (fun p => isLoop p = true)).card +
      (Finset.univ.filter (fun p => isLoop p = false)).card / 3 ≤ 3 * (15 * V) := by
    have hsum : (Finset.univ.filter (fun p : Fin V × Fin 6 => isLoop p = true)).card +
        (Finset.univ.filter (fun p : Fin V × Fin 6 => isLoop p = false)).card = 6 * V := by
      have hdisj : Disjoint (Finset.univ.filter (fun p : Fin V × Fin 6 => isLoop p = true))
          (Finset.univ.filter (fun p : Fin V × Fin 6 => isLoop p = false)) := by
        refine Finset.disjoint_left.2 fun p h1 h2 => ?_
        have h1' := (Finset.mem_filter.1 h1).2
        have h2' := (Finset.mem_filter.1 h2).2
        rw [h1'] at h2'; exact absurd h2' (by decide)
      have hunion : Finset.univ.filter (fun p : Fin V × Fin 6 => isLoop p = true) ∪
          Finset.univ.filter (fun p : Fin V × Fin 6 => isLoop p = false) = Finset.univ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases isLoop p <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      omega
    omega
  rw [dcjMedianFeasible_iff_cycles hkle hN hpi1_eq hpi2_eq (isPerfectGenome_networkGraph wire)
    hpi3_eq hK, exists_canon_cycles_iff_exists_perm,
    exists_perm_orbits_iff_triPartition wire isLoop layer hloop hlayer hA3]

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
