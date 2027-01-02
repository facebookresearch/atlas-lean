/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# SAT reduces to 3-colorability on regular Hamiltonian graphs

For each fixed `k ≥ 4`, the reduction from SAT starts with a 3-colorability instance.
Chains of equality gadgets put the occurrences of each vertex on a spanning path.
Bipartite connections between copies of the path graph fill the degree deficits
and join the paths into a Hamiltonian cycle. Enumerating and encoding the edges
takes polynomial time in the input length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian

open SimpleGraph

/-! ## Equality gadgets on a spanning path -/

-- A row represents one source vertex. Cell j occupies the four columns starting at 4*j
-- and shares its last terminal, at column 4*j+4, with the next cell.
private abbrev Site (n : ℕ) := Fin n × Fin (4 * n + 2)

private def siteIndex {n : ℕ} (x : Site n) : ℕ := x.1.val * (4 * n + 2) + x.2.val

private theorem siteIndex_injective {n : ℕ} :
    Function.Injective (siteIndex : Site n → ℕ) := by
  intro x y h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa only [finProdFinEquiv_apply_val, siteIndex, Nat.mul_comm, Nat.add_comm] using h

private def step {n : ℕ} (x y : Site n) : Prop := siteIndex x + 1 = siteIndex y

private theorem step_iff {n : ℕ} (x y : Site n) : step x y ↔
    (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
      (x.1.val + 1 = y.1.val ∧ x.2.val = 4 * n + 1 ∧ y.2.val = 0) := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  refine ⟨fun h => ?_, ?_⟩
  · change x.1.val * (4 * n + 2) + x.2.val + 1 =
      y.1.val * (4 * n + 2) + y.2.val at h
    rcases lt_trichotomy x.1.val y.1.val with hlt | heq | hgt
    · have hb : (x.1.val + 1) * (4 * n + 2) ≤ y.1.val * (4 * n + 2) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hb
      have hc : x.1.val + 1 = y.1.val := by
        by_contra hne
        have hd : (x.1.val + 2) * (4 * n + 2) ≤ y.1.val * (4 * n + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at hd
        omega
      exact .inr ⟨hc, by omega, by omega⟩
    · rw [heq] at h
      exact .inl ⟨Fin.ext heq, by omega⟩
    · have hb : (y.1.val + 1) * (4 * n + 2) ≤ x.1.val * (4 * n + 2) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hb
      omega
  · rintro (⟨h, e⟩ | ⟨h, i, j⟩)
    · simp [step, siteIndex, h, ← e, Nat.add_assoc]
    · simp [step, siteIndex, ← h, i, j, Nat.add_mul]
      omega

-- In one cell, the two middle vertices at offsets 1 and 3 are adjacent to each other
-- and to all three terminals at offsets 0, 2, and 4. The path supplies four of these edges.
private def chord (a b : ℕ) : Prop :=
  (a % 4 = 0 ∧ b = a + 3) ∨ (a % 4 = 1 ∧ (b = a + 2 ∨ b = a + 3))

private def wire {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Site n) : Prop :=
  x.2.val = 4 * y.1.val + 2 ∧ y.2.val = 4 * x.1.val + 2 ∧ G.Adj x.1 y.1

private def core {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Site n) :=
  SimpleGraph.fromRel fun x y =>
    step x y ∨ (x.1 = y.1 ∧ chord x.2.val y.2.val) ∨ wire G x y

private theorem core_step {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Site n} (h : step x y) :
    (core G).Adj x y :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => by simp [step, e] at h, .inl (.inl h)⟩

private theorem core_chord {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Site n}
    (h : x.1 = y.1) (hc : chord x.2.val y.2.val) : (core G).Adj x y :=
  (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨fun e => by subst y; unfold chord at hc; omega, .inl (.inr (.inl ⟨h, hc⟩))⟩

private theorem core_wire {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Site n}
    (h : wire G x y) : (core G).Adj x y :=
  (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨fun e => h.2.2.ne (congrArg Prod.fst e), .inl (.inr (.inr h))⟩

private def terminal {n : ℕ} (v : Fin n) (j : ℕ) (hj : j ≤ n) : Site n :=
  (v, ⟨4 * j, by omega⟩)

private def cell {n : ℕ} (v j : Fin n) (p : Fin 4) : Site n :=
  (v, ⟨4 * j.val + p.val, by omega⟩)

private theorem sameColor (a b c d : Fin 3) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d :=
  (by decide : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d)
    a b c d hab hca hcb hda hdb

private theorem cell_colors {n : ℕ} {G : SimpleGraph (Fin n)}
    (c : (core G).Coloring (Fin 3)) (v j : Fin n) :
    c (terminal v j.val j.isLt.le) = c (cell v j 2) ∧
      c (terminal v (j.val + 1) j.isLt) = c (cell v j 2) := by
  let a := cell v j 1
  let b := cell v j 3
  let t := cell v j 2
  have hab : (core G).Adj a b := core_chord rfl (by
    change chord (4 * j.val + 1) (4 * j.val + 3)
    unfold chord
    omega)
  have hta : (core G).Adj t a := (core_step ((step_iff a t).2 (.inl ⟨rfl, rfl⟩))).symm
  have htb : (core G).Adj t b := core_step ((step_iff t b).2 (.inl ⟨rfl, rfl⟩))
  constructor
  · let x := terminal v j.val j.isLt.le
    have hxa : (core G).Adj x a := core_step ((step_iff x a).2 (.inl ⟨rfl, rfl⟩))
    have hxb : (core G).Adj x b := core_chord rfl (by
      change chord (4 * j.val) (4 * j.val + 3)
      unfold chord
      omega)
    exact sameColor _ _ _ _ (c.valid hab) (c.valid hxa) (c.valid hxb) (c.valid hta) (c.valid htb)
  · let x := terminal v (j.val + 1) j.isLt
    have hxa : (core G).Adj x a := (core_chord (x := a) (y := x) rfl (by
      change chord (4 * j.val + 1) (4 * (j.val + 1))
      unfold chord
      omega)).symm
    have hxb : (core G).Adj x b := (core_step ((step_iff b x).2 (.inl ⟨rfl, by
      change 4 * j.val + 3 + 1 = 4 * (j.val + 1)
      omega⟩))).symm
    exact sameColor _ _ _ _ (c.valid hab) (c.valid hxa) (c.valid hxb) (c.valid hta) (c.valid htb)

private theorem core_reflects_colorable {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : (core G).Colorable 3) : G.Colorable 3 := by
  obtain ⟨c⟩ := h
  have ht (v : Fin n) (j : ℕ) (hj : j ≤ n) :
      c (terminal v j hj) = c (terminal v 0 (Nat.zero_le n)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hc := cell_colors c v ⟨j, hj⟩
      exact hc.2.trans (hc.1.symm.trans (ih (by omega)))
  have hp (v j : Fin n) : c (cell v j 2) = c (terminal v 0 (Nat.zero_le n)) :=
    (cell_colors c v j).1.symm.trans (ht v j.val j.isLt.le)
  refine ⟨⟨fun v => c (terminal v 0 (Nat.zero_le n)), ?_⟩⟩
  intro x y hxy
  rw [← hp x y, ← hp y x]
  exact c.valid (core_wire ⟨rfl, rfl, hxy⟩)

private def spareColor (a b : Fin 3) : Fin 3 := if a + 1 = b then a + 2 else a + 1

private theorem spareColor_ne (a b : Fin 3) : spareColor a b ≠ a ∧ spareColor a b ≠ b :=
  (by decide : ∀ a b : Fin 3, spareColor a b ≠ a ∧ spareColor a b ≠ b) a b

private def shiftColor (a : Fin 3) (r : ℕ) : Fin 3 :=
  if r = 1 then a + 1 else if r = 3 then a + 2 else a

private theorem shiftColor_step (a : Fin 3) (r : Fin 4) :
    shiftColor a r.val ≠ shiftColor a (r + 1).val :=
  (by decide : ∀ (a : Fin 3) (r : Fin 4), shiftColor a r.val ≠ shiftColor a (r + 1).val) a r

private theorem shiftColor_chord (a : Fin 3) {i j : ℕ} (h : chord i j) :
    shiftColor a (i % 4) ≠ shiftColor a (j % 4) := by
  rcases h with ⟨h, e⟩ | ⟨h, e | e⟩
  · have hj : j % 4 = 3 := by omega
    rw [h, hj]
    exact (by decide : ∀ a : Fin 3, shiftColor a 0 ≠ shiftColor a 3) a
  · have hj : j % 4 = 3 := by omega
    rw [h, hj]
    exact (by decide : ∀ a : Fin 3, shiftColor a 1 ≠ shiftColor a 3) a
  · have hj : j % 4 = 0 := by omega
    rw [h, hj]
    exact (by decide : ∀ a : Fin 3, shiftColor a 1 ≠ shiftColor a 0) a

private def extendColor {n : ℕ} [NeZero n] (c : Fin n → Fin 3) (x : Site n) : Fin 3 :=
  if x.2.val = 4 * n + 1 then spareColor (c x.1) (c (x.1 + Fin.ofNat n 1))
  else shiftColor (c x.1) (x.2.val % 4)

private theorem extendColor_step {n : ℕ} [NeZero n] (c : Fin n → Fin 3)
    {x y : Site n} (h : step x y) : extendColor c x ≠ extendColor c y := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  rcases (step_iff x y).1 h with ⟨hr, hs⟩ | ⟨hr, hs, hz⟩
  · by_cases he : y.2.val = 4 * n + 1
    · have hmod : x.2.val % 4 = 0 := by omega
      simp only [extendColor, he, ite_true, show x.2.val ≠ 4 * n + 1 by omega, ite_false,
        hmod, shiftColor, Nat.zero_ne_one, reduceCtorEq, hr]
      exact (spareColor_ne _ _).1.symm
    · have hm : x.2.val ≠ 4 * n + 1 := by omega
      let r : Fin 4 := ⟨x.2.val % 4, Nat.mod_lt _ (by decide)⟩
      have hy' : (r + 1).val = y.2.val % 4 := by
        simp only [Fin.val_add, r, Fin.val_one]
        omega
      simpa only [extendColor, hm, he, ite_false, hr, hy', r] using shiftColor_step (c y.1) r
  · have hnext : x.1 + Fin.ofNat n 1 = y.1 := by
      apply Fin.ext
      have hn : 1 < n := by have := y.1.isLt; omega
      rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hn, hr, Nat.mod_eq_of_lt y.1.isLt]
    simp only [extendColor, hs, ite_true, hz, show 0 ≠ 4 * n + 1 by omega, ite_false,
      Nat.zero_mod, shiftColor, Nat.zero_ne_one, reduceCtorEq, ← hnext]
    exact (spareColor_ne _ _).2

private theorem core_preserves_colorable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (h : G.Colorable 3) : (core G).Colorable 3 := by
  obtain ⟨c⟩ := h
  have forward {x y : Site n}
      (e : step x y ∨ (x.1 = y.1 ∧ chord x.2.val y.2.val) ∨ wire G x y) :
      extendColor c x ≠ extendColor c y := by
    rcases e with hs | ⟨hr, hc⟩ | ⟨hx, hy, ha⟩
    · exact extendColor_step c hs
    · have hy := y.2.isLt
      have hx' : x.2.val ≠ 4 * n + 1 := by unfold chord at hc; omega
      have hy' : y.2.val ≠ 4 * n + 1 := by unfold chord at hc; omega
      simpa only [extendColor, hx', hy', ite_false, hr] using shiftColor_chord (c y.1) hc
    · have hx' : x.2.val ≠ 4 * n + 1 := by omega
      have hy' : y.2.val ≠ 4 * n + 1 := by omega
      have hx'' : x.2.val % 4 = 2 := by omega
      have hy'' : y.2.val % 4 = 2 := by omega
      simpa [extendColor, hx', hy', hx'', hy'', shiftColor]
        using c.valid ha
  refine ⟨⟨extendColor c, fun e => ?_⟩⟩
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp e).2 with h | h
  · exact forward h
  · exact (forward h).symm

open scoped Classical in
private theorem core_degree_bound {n : ℕ} {G : SimpleGraph (Fin n)} (x : Site n) :
    (core G).degree x ≤
      if siteIndex x = 0 ∨ x.2.val = 4 * n + 1 then 3 else 4 := by
  let i := siteIndex x
  let a := x.2.val
  let p := x.1.val * (4 * n + 2)
  let w := (a / 4) * (4 * n + 2) + (4 * x.1.val + 2)
  have index (y : Site n) : siteIndex y = y.1.val * (4 * n + 2) + y.2.val := rfl
  have mem_bound (l : List ℕ) (h : ∀ y, (core G).Adj x y → siteIndex y ∈ l) :
      (core G).degree x ≤ l.length := by
    exact (Finset.card_le_card_of_injOn (siteIndex : Site n → ℕ)
      (t := l.toFinset) (fun y hy => List.mem_toFinset.mpr
        (h y ((mem_neighborFinset _ _ _).mp hy))) siteIndex_injective.injOn).trans
      (List.toFinset_card_le l)
  have alternatives {y : Site n} (h : (core G).Adj x y) :
      (i + 1 = siteIndex y ∨ siteIndex y + 1 = i) ∨
        (x.1 = y.1 ∧ (chord a y.2.val ∨ chord y.2.val a)) ∨
        wire G x y := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with hxy | hyx
    · rcases hxy with hs | ⟨hr, hc⟩ | hw
      · exact .inl (.inl hs)
      · exact .inr (.inl ⟨hr, .inl hc⟩)
      · exact .inr (.inr hw)
    · rcases hyx with hs | ⟨hr, hc⟩ | ⟨hw₁, hw₂, hw₃⟩
      · exact .inl (.inr hs)
      · exact .inr (.inl ⟨hr.symm, .inr hc⟩)
      · exact .inr (.inr ⟨hw₂, hw₁, hw₃.symm⟩)
  have wires (y : Site n) (h : wire G x y) : a % 4 = 2 ∧ siteIndex y = w := by
    obtain ⟨hx, hy, _⟩ := h
    have hi : y.1.val = a / 4 := by dsimp [a]; omega
    exact ⟨by dsimp [a]; omega, by rw [index, hi, hy]⟩
  have localIndex (y : Site n) (h : x.1 = y.1) : siteIndex y = p + y.2.val := by
    rw [index, ← h]
  have hp : i = p + a := rfl
  have ha : a < 4 * n + 2 := x.2.isLt
  by_cases he : i = 0 ∨ a = 4 * n + 1
  · rw [ite_eq_left he]
    rcases he with h0 | hs
    · have hzero : a = 0 := by omega
      apply mem_bound [1, 3, 0]
      intro y hy
      rcases alternatives hy with (h | h) | ⟨hr, hc | hc⟩ | h
      · simp [← h, h0]
      · omega
      · rw [localIndex y hr]
        unfold chord at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · unfold chord at hc
        omega
      · have := (wires y h).1
        omega
    · refine le_trans (mem_bound [i - 1, i + 1] ?_) (by simp)
      intro y hy
      have hy' := y.2.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases alternatives hy with (h | h) | ⟨hr, hc | hc⟩ | h
      · exact .inr h.symm
      · exact .inl (by omega)
      · unfold chord at hc
        omega
      · unfold chord at hc
        omega
      · have := (wires y h).1
        omega
  · rw [ite_eq_right he]
    let r := a % 4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    let extra₁ := if r = 1 then i + 2 else if r = 2 then w else i - 3
    let extra₂ := if r = 3 then i - 2 else i + 3
    apply mem_bound [i - 1, i + 1, extra₁, extra₂]
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases alternatives hy with (h | h) | ⟨hrow, hc | hc⟩ | h
    · exact .inr (.inl h.symm)
    · exact .inl (by omega)
    · rw [localIndex y hrow]
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂ | h₂⟩
      · refine .inr (.inr (.inr ?_))
        simp [extra₂, r, h₁]
        omega
      · refine .inr (.inr (.inl ?_))
        simp only [extra₁, r, h₁, ite_true]
        omega
      · refine .inr (.inr (.inr ?_))
        simp [extra₂, r, h₁]
        omega
    · rw [localIndex y hrow]
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂ | h₂⟩
      · have e : r = 3 := by dsimp [r]; omega
        refine .inr (.inr (.inl ?_))
        simp [extra₁, e]
        omega
      · have e : r = 3 := by dsimp [r]; omega
        refine .inr (.inr (.inr ?_))
        simp only [extra₂, e, ite_true]
        omega
      · have e : r = 0 := by dsimp [r]; omega
        refine .inr (.inr (.inl ?_))
        simp [extra₁, e]
        omega
    · obtain ⟨h₁, h₂⟩ := wires y h
      exact .inr (.inr (.inl (by simp [extra₁, r, h₁, h₂])))

/-! ## Regularity and Hamiltonicity -/

-- The second coordinate is the side of a bipartite graph on the copies. Within each fiber,
-- cyclic shifts match pairs of copies until all vertices in the fiber have degree k.
private abbrev Layer (k : ℕ) := Fin (k + 1) × Fin 2
private abbrev Lift (k : ℕ) (V : Type) := Layer k × V

private def offset {k n : ℕ} (x : Site n) : Fin (k + 1) :=
  if siteIndex x = 0 then 1 else 0

private def layerDistance {k : ℕ} (o : Fin (k + 1)) (a b : Layer k) : Fin (k + 1) :=
  if a.2 = 0 then a.1 - b.1 - o else b.1 - a.1 - o

private theorem fin_two_ne {a b : Fin 2} (h : a ≠ b) : b = 1 - a := by
  exact (by decide : ∀ a b : Fin 2, a ≠ b → b = 1 - a) a b h

private theorem layerDistance_symm {k : ℕ} (o : Fin (k + 1)) {a b : Layer k}
    (h : a.2 ≠ b.2) : layerDistance o a b = layerDistance o b a := by
  have h' := fin_two_ne h
  have ha : a.2 = 0 ∨ a.2 = 1 := by
    have := a.2.isLt
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  rcases ha with ha | ha <;> simp [layerDistance, h', ha]

private def lifted {n k : ℕ} (G : SimpleGraph (Site n)) (d : Site n → ℕ) :
    SimpleGraph (Lift k (Site n)) where
  Adj x y :=
    (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
      (x.1.2 ≠ y.1.2 ∧ x.2 = y.2 ∧
        (layerDistance (offset x.2) x.1 y.1).val < k - d x.2)
  symm.symm := by
    intro x y h
    rcases h with ⟨h, hG⟩ | ⟨hb, hxy, hd⟩
    · exact .inl ⟨h.symm, hG.symm⟩
    · exact .inr ⟨hb.symm, hxy.symm, by rwa [← hxy, ← layerDistance_symm _ hb]⟩
  loopless.irrefl := by intro x; simp

private def otherLayer {k : ℕ} (a : Layer k) (o j : Fin (k + 1)) : Layer k :=
  (if a.2 = 0 then a.1 - o - j else j + o + a.1, 1 - a.2)

private theorem otherLayer_ne {k : ℕ} (a : Layer k) (o j : Fin (k + 1)) :
    a.2 ≠ (otherLayer a o j).2 := by
  have hc : ∀ a : Fin 2, a ≠ 1 - a := by decide
  exact hc a.2

private theorem distance_otherLayer {k : ℕ} (a : Layer k) (o j : Fin (k + 1)) :
    layerDistance o a (otherLayer a o j) = j := by
  by_cases ha : a.2 = 0 <;> simp only [layerDistance, otherLayer, ha, ite_true, ite_false] <;> abel

private theorem otherLayer_distance {k : ℕ} {a b : Layer k} (h : a.2 ≠ b.2) (o : Fin (k + 1)) :
    otherLayer a o (layerDistance o a b) = b := by
  apply Prod.ext
  · by_cases ha : a.2 = 0 <;>
      simp only [layerDistance, otherLayer, ha, ite_true, ite_false] <;> abel
  · exact (fin_two_ne h).symm

open scoped Classical in
private theorem lifted_regular {k n : ℕ} (G : SimpleGraph (Site n))
    (hk : ∀ x, G.degree x ≤ k) : (lifted (k := k) G (fun x => G.degree x)).IsRegularOfDegree k := by
  intro x
  let H : SimpleGraph (Lift k (Site n)) := lifted G (fun x => G.degree x)
  let b := k - G.degree x.2
  let o : Fin (k + 1) := offset x.2
  let f (v : G.neighborSet x.2 ⊕ Fin b) : H.neighborSet x :=
    match v with
    | .inl u => ⟨(x.1, u.val), .inl ⟨rfl, u.property⟩⟩
    | .inr j =>
      let t : Fin (k + 1) := ⟨j.val, by have := j.isLt; dsimp [b] at this; omega⟩
      ⟨(otherLayer x.1 o t, x.2), .inr
        ⟨otherLayer_ne _ _ _, rfl, by
          rw [← show o = offset x.2 from rfl, distance_otherLayer]
          exact j.isLt⟩⟩
  have fi : Function.Injective f := by
    intro u v h
    have h' := congrArg Subtype.val h
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd h'))
      | inr j => exact (otherLayer_ne x.1 o _ (congrArg (fun q : Lift k (Site n) =>
          q.1.2) h')).elim
    | inr i =>
      cases v with
      | inl u => exact (otherLayer_ne x.1 o _ (congrArg (fun q : Lift k (Site n) =>
          q.1.2) h').symm).elim
      | inr j =>
        have ht := congrArg (fun q : Lift k (Site n) => (layerDistance o x.1 q.1).val) h'
        change (layerDistance o x.1 (otherLayer x.1 o _)).val =
          (layerDistance o x.1 (otherLayer x.1 o _)).val at ht
        simp only [distance_otherLayer] at ht
        exact congrArg Sum.inr (Fin.ext ht)
  have fs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases hy with ⟨hl, hG⟩ | ⟨hn, he, hd⟩
    · refine ⟨.inl ⟨y.2, hG⟩, Subtype.ext ?_⟩
      exact Prod.ext hl rfl
    · refine ⟨.inr ⟨(layerDistance o x.1 y.1).val, hd⟩, Subtype.ext ?_⟩
      exact Prod.ext (otherLayer_distance hn o) he
  change H.degree x = k
  rw [← H.card_neighborSet_eq_degree,
    ← Fintype.card_congr (Equiv.ofBijective f ⟨fi, fs⟩), Fintype.card_sum,
    G.card_neighborSet_eq_degree, Fintype.card_fin]
  exact Nat.add_sub_of_le (hk x.2)

private theorem lifted_colorable {n k : ℕ} (G : SimpleGraph (Site n)) (d : Site n → ℕ) :
    (lifted (k := k) G d).Colorable 3 ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨c⟩
    exact ⟨⟨fun v => c ((0, 0), v), fun h => c.valid (.inl ⟨rfl, h⟩)⟩⟩
  · rintro ⟨c⟩
    refine ⟨⟨fun v => if v.1.2 = 0 then c v.2 else c v.2 + 1, ?_⟩⟩
    intro x y h
    rcases h with ⟨he, hg⟩ | ⟨hs, he, _⟩
    · change (if x.1.2 = 0 then c x.2 else c x.2 + 1) ≠
        (if y.1.2 = 0 then c y.2 else c y.2 + 1)
      by_cases hx : x.1.2 = 0
      · simpa only [← he, hx, ite_true] using c.valid hg
      · simpa [← he, hx] using c.valid hg
    · have hs' := fin_two_ne hs
      change (if x.1.2 = 0 then c x.2 else c x.2 + 1) ≠
        (if y.1.2 = 0 then c y.2 else c y.2 + 1)
      rw [hs', ← he]
      have hb : x.1.2 = 0 ∨ x.1.2 = 1 := by
        have := x.1.2.isLt
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      rcases hb with hb | hb
      · simp [hb]
      · simp [hb]

private def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cyclicNext_prod {a b : ℕ} (x : Fin a) (y : Fin b) :
    cyclicNext (finProdFinEquiv (x, y)) =
      if y.val + 1 = b then
        finProdFinEquiv (cyclicNext x, ⟨0, Nat.zero_lt_of_lt y.isLt⟩)
      else
        finProdFinEquiv (x, cyclicNext y) := by
  have hy := y.isLt
  have hx := x.isLt
  by_cases h : y.val + 1 = b
  · rw [ite_eq_left h]
    apply Fin.ext
    simp only [cyclicNext, finProdFinEquiv_apply_val, Nat.zero_add]
    have he : y.val + b * x.val + 1 = b * (x.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [he, Nat.mul_comm a b, Nat.mul_mod_mul_left]
  · rw [ite_eq_right h]
    apply Fin.ext
    have hlt : y.val + 1 < b := by omega
    have hp : b * (x.val + 1) ≤ a * b := by
      rw [Nat.mul_comm a b]
      exact Nat.mul_le_mul_left _ hx
    have ht : y.val + b * x.val + 1 < a * b := by
      rw [Nat.mul_add, Nat.mul_one] at hp
      omega
    simp only [cyclicNext, finProdFinEquiv_apply_val, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt hlt]
    omega

private theorem siteIndex_unpack {n : ℕ} (i : Fin (n * (4 * n + 2))) :
    siteIndex (finProdFinEquiv.symm i) = i.val := by
  obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
  simp [siteIndex, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

private theorem last_site {n : ℕ} (x : Site n) (h : siteIndex x + 1 = n * (4 * n + 2)) :
    x.2.val = 4 * n + 1 := by
  have hb := Nat.mul_le_mul_right (4 * n + 2) x.1.isLt
  have hx := x.2.isLt
  rw [Nat.succ_mul] at hb
  unfold siteIndex at h
  omega

private def orient {m : ℕ} (b : Fin 2) (v : Fin m) : Fin m := if b = 0 then v else v.rev

private theorem orient_injective {m : ℕ} (b : Fin 2) : Function.Injective (orient (m := m) b) := by
  intro x y h
  by_cases hb : b = 0
  · simpa [orient, hb] using h
  · apply Fin.rev_injective
    simpa [orient, hb] using h

-- Traverse each path forward on side zero and backward on side one. The links at the last
-- site stay at the same copy index, and the links at the first site advance that index.
private def tour {k n : ℕ} (x : Fin (((k + 1) * 2) * (n * (4 * n + 2)))) :
    Lift k (Site n) :=
  let q := finProdFinEquiv.symm x
  let l : Layer k := finProdFinEquiv.symm q.1
  (l, finProdFinEquiv.symm (orient l.2 q.2))

private theorem tour_injective {k n : ℕ} : Function.Injective (tour (k := k) (n := n)) := by
  intro x y h
  let e := finProdFinEquiv (m := (k + 1) * 2) (n := n * (4 * n + 2))
  apply e.symm.injective
  have hl : (finProdFinEquiv (m := k + 1) (n := 2)).symm (e.symm x).1 =
      finProdFinEquiv.symm (e.symm y).1 := congrArg Prod.fst h
  refine Prod.ext (finProdFinEquiv.symm.injective hl) ?_
  apply orient_injective (finProdFinEquiv.symm (e.symm x).1).2
  have hv := congrArg Prod.snd h
  change finProdFinEquiv.symm (orient _ (e.symm x).2) =
    finProdFinEquiv.symm (orient _ (e.symm y).2) at hv
  rw [← hl] at hv
  exact finProdFinEquiv.symm.injective hv

private theorem tour_pack {k n : ℕ} (l : Layer k) (p : Fin (n * (4 * n + 2))) :
    tour (finProdFinEquiv (finProdFinEquiv l, p)) =
      (l, finProdFinEquiv.symm (orient l.2 p)) := by simp [tour]

private theorem tour_adj {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Site n → ℕ)
    (hk : 4 ≤ k) (hn : 0 < n)
    (hd : ∀ x, siteIndex x = 0 ∨ x.2.val = 4 * n + 1 → d x ≤ 3)
    (j : Fin (((k + 1) * 2) * (n * (4 * n + 2)))) :
    (lifted (core G) d).Adj (tour j) (tour (cyclicNext j)) := by
  let m := n * (4 * n + 2)
  have hm : 1 < m := by dsimp [m]; nlinarith
  obtain ⟨⟨l, p⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [cyclicNext_prod]
  by_cases hp : p.val + 1 = m
  · rw [ite_eq_left hp, cyclicNext_prod]
    have hb : b = 0 ∨ b = 1 := by
      have := b.isLt
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases hb with rfl | rfl
    · rw [ite_eq_right (by decide), tour_pack, tour_pack]
      have he : orient 0 p = orient (cyclicNext (0 : Fin 2)) ⟨0, by omega⟩ := by
        apply Fin.ext
        change p.val = m - (0 + 1)
        omega
      rw [← he]
      let x := (finProdFinEquiv (m := n) (n := 4 * n + 2)).symm (orient 0 p)
      have hx : siteIndex x + 1 = m := by
        change siteIndex (finProdFinEquiv.symm (orient 0 p)) + 1 = m
        rw [siteIndex_unpack]
        exact hp
      have h0 : siteIndex x ≠ 0 := by omega
      refine .inr ⟨(by decide : (0 : Fin 2) ≠ cyclicNext 0), rfl, ?_⟩
      change (layerDistance (offset x) (i, 0) (i, cyclicNext 0)).val < k - d x
      have hz : layerDistance (offset x) (i, 0) (i, cyclicNext 0) = 0 := by
        simp [layerDistance, offset, h0]
      rw [hz, Fin.val_zero]
      have := hd x (.inr (last_site x hx))
      omega
    · rw [ite_eq_left (by decide), tour_pack, tour_pack]
      have he : orient 1 p = orient 0 ⟨0, by omega⟩ := by
        apply Fin.ext
        change m - (p.val + 1) = 0
        omega
      change (lifted (core G) d).Adj ((i, 1), finProdFinEquiv.symm (orient 1 p))
        ((cyclicNext i, 0), finProdFinEquiv.symm (orient 0 ⟨0, by omega⟩))
      rw [← he]
      let x := (finProdFinEquiv (m := n) (n := 4 * n + 2)).symm (orient 1 p)
      have hx : siteIndex x = 0 := by
        change siteIndex (finProdFinEquiv.symm (orient 1 p)) = 0
        rw [he, siteIndex_unpack]
        rfl
      refine .inr ⟨(by decide : (1 : Fin 2) ≠ 0), rfl, ?_⟩
      change (layerDistance (offset x) (i, 1) (cyclicNext i, 0)).val < k - d x
      have hnxt : cyclicNext i = i + 1 := by
        apply Fin.ext
        change _ = (i.val + (Fin.ofNat (k + 1) 1).val) % (k + 1)
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
        rfl
      have hz : layerDistance (offset x) (i, 1) (cyclicNext i, 0) = 0 := by
        simp [layerDistance, offset, hx, hnxt]
      rw [hz, Fin.val_zero]
      have := hd x (.inl hx)
      omega
  · rw [ite_eq_right hp, tour_pack, tour_pack]
    apply Or.inl
    refine ⟨rfl, ?_⟩
    have hq : (cyclicNext p).val = p.val + 1 := by
      exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
    by_cases hb : b = 0
    · apply core_step
      simp only [step, siteIndex_unpack, orient, hb, ite_true, hq]
    · apply Adj.symm
      apply core_step
      simp only [step, siteIndex_unpack, orient, hb, ite_false, Fin.val_rev, hq]
      have := p.isLt
      omega

private theorem lifted_hamiltonian {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Site n → ℕ)
    (hk : 4 ≤ k) (hn : 0 < n)
    (hd : ∀ x, siteIndex x = 0 ∨ x.2.val = 4 * n + 1 → d x ≤ 3) :
    (lifted (k := k) (core G) d).IsHamiltonian := by
  let m := ((k + 1) * 2) * (n * (4 * n + 2))
  have hm : 3 ≤ m := by
    have ha : 3 ≤ (k + 1) * 2 := by omega
    have hb : 0 < n * (4 * n + 2) := Nat.mul_pos hn (by omega)
    exact ha.trans (Nat.le_mul_of_pos_right _ hb)
  have hc : Fintype.card (Lift k (Site n)) = m := by simp [Lift, Layer, Site, m]
  apply (isHamiltonian_iff_cycleGraph_isContained (by rwa [hc])).mpr
  rw [hc]
  refine ⟨⟨⟨tour, ?_⟩, tour_injective⟩⟩
  have one_step (a b : Fin m) (h : (b - a).val = 1) : b = cyclicNext a := by
    let instLocalAuto1 : NeZero m := ⟨by omega⟩
    have hv : b - a = Fin.ofNat m 1 := Fin.ext (by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact h)
    rw [sub_eq_iff_eq_add] at hv
    rw [hv, add_comm]
    apply Fin.ext
    simp [cyclicNext, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
  intro a b hab
  rcases cycleGraph_adj'.mp hab with h | h
  · rw [one_step b a h]
    exact (tour_adj G d hk hn hd b).symm
  · rw [one_step a b h]
    exact tour_adj G d hk hn hd a

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private def tally (n : ℕ) : Bits := List.replicate n false

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

/-! ## Polynomial-time enumeration -/

-- The countdown loses enough padding at every step to accommodate one output block.
-- The length check in the transition also bounds its growth on arbitrary inputs.
private def pad (p : Polynomial ℕ) (c r : Bits) : Bits :=
  let w := (delimit c ++ r).length
  tally (w * p.eval w)

private def loopState (p : Polynomial ℕ) (c r out : Bits) : Bits :=
  delimit c ++ delimit r ++ delimit (pad p c r) ++ out

private def loopOut (s : Bits) : Bits := afterFrame (afterFrame (afterFrame s))

private abbrev loopUpdate (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let r := (firstFrame (afterFrame s)).tail
  loopState p c r (f c r.length ++ loopOut s)

private def loopStep (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty || decide (s.length < (loopUpdate p f s).length) then s
  else loopUpdate p f s

private theorem polyPad (p : Polynomial ℕ) {c r : Bits → Bits}
    (hc : IsPolyTime c) (hr : IsPolyTime r) :
    IsPolyTime (fun s => pad p (c s) (r s)) := by
  have h := (polyPack hc hr).comp (polySize (Polynomial.X * p))
  simpa [pad, tally, Function.comp_def, Polynomial.eval_mul] using h

private theorem polyLoopState (p : Polynomial ℕ) {c r a : Bits → Bits}
    (hc : IsPolyTime c) (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime (fun s => loopState p (c s) (r s) (a s)) := by
  simpa only [loopState, List.append_assoc] using
    polyPack hc (polyPack hr (polyPack (polyPad p hc hr) ha))

private theorem polyLoopOut : IsPolyTime loopOut :=
  polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)

private theorem polyLoopStep {p : Polynomial ℕ} {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (loopStep p f) := by
  have hc := polyFirstFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have ht := hr.comp polyTail
  have hu := polyLoopState p hc ht
    (polyAppend ((polyPack hc ht).comp (g := fun s => f (firstFrame s) (afterFrame s).length) hf)
      polyLoopOut)
  have hu' : IsPolyTime (loopUpdate p f) := by
    change IsPolyTime (fun s => loopUpdate p f s)
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hu
  have hlt : IsPolyTime (fun s => decide (s.length < (loopUpdate p f s).length)) := by
    simpa only [Function.comp_def, id_eq, ← decide_not, Nat.not_le] using
      polyNotB ((polyPair polyId hu').comp polyLengthLe)
  exact polyIte (combine Bool.or (hr.comp polyIsEmpty) hlt) polyId hu'

private theorem loop_length (p : Polynomial ℕ) (c r a : Bits) :
    (loopState p c r a).length =
      2 * c.length + 1 + (2 * r.length + 1) + (2 * (pad p c r).length + 1) + a.length := by
  simp [loopState, Nat.add_assoc]

private theorem loop_run (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (hf : ∀ w : Bits, (f (firstFrame w) (afterFrame w).length).length ≤ p.eval w.length)
    (c r a : Bits) (t : ℕ) (ht : r.length ≤ t) :
    loopOut ((loopStep p f)^[t] (loopState p c r a)) =
      (List.range r.length).flatMap (f c) ++ a := by
  induction t generalizing r a with
  | zero =>
    have he : r = [] := by simpa using ht
    simp [he, loopOut, loopState, List.append_assoc]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | nil =>
      rw [show loopStep p f (loopState p c [] a) = loopState p c [] a by
        simp [loopStep, loopState, List.append_assoc]]
      exact ih [] a (by simp)
    | cons bit rest =>
      let w := (delimit c ++ rest).length
      have hf' : (f c rest.length).length ≤ p.eval w := by
        simpa [w] using hf (delimit c ++ rest)
      have hmono : p.eval w ≤ p.eval (w + 1) :=
        TM2Composition.eval_mono p (Nat.le_succ _)
      have hmul := Nat.mul_le_mul_left w hmono
      have hpad : (pad p c rest).length + (f c rest.length).length ≤
          (pad p c (bit :: rest)).length := by
        have hw : (delimit c ++ bit :: rest).length = w + 1 := by
          simp [w, Nat.add_assoc]
        simp only [pad, tally, List.length_replicate, hw, w]
        change w * p.eval w + (f c rest.length).length ≤ (w + 1) * p.eval (w + 1)
        rw [Nat.succ_mul]
        omega
      have hle : (loopState p c rest (f c rest.length ++ a)).length ≤
          (loopState p c (bit :: rest) a).length := by
        simp only [loop_length, List.length_append, List.length_cons]
        omega
      have hstep : loopStep p f (loopState p c (bit :: rest) a) =
          loopState p c rest (f c rest.length ++ a) := by
        have hu : loopUpdate p f (loopState p c (bit :: rest) a) =
            loopState p c rest (f c rest.length ++ a) := by
          simp [loopUpdate, loopState, loopOut, List.append_assoc]
        have he : (firstFrame (afterFrame (loopState p c (bit :: rest) a))).isEmpty = false := by
          simp [loopState, List.append_assoc]
        rw [loopStep, he, hu, Bool.false_or, decide_eq_false (Nat.not_lt_of_ge hle)]
        rfl
      rw [hstep, ih _ _ (by simpa using ht), List.length_cons, List.range_succ]
      simp [List.flatMap_append, List.append_assoc]

private theorem polyTabulate {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {c r : Bits → Bits} (hc : IsPolyTime c) (hr : IsPolyTime r) :
    IsPolyTime (fun s => (List.range (r s).length).flatMap (f (c s))) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hi := (polyLoopStep (p := p) hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    unfold loopStep
    split
    · exact le_rfl
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega)
  have hh := ((polyLoopState p hc hr (polyConst [])).comp hi).comp polyLoopOut
  convert hh using 2 with s
  simp only [Function.comp_apply]
  rw [loop_run p f hp _ _ _ _ ?_, List.append_nil]
  simp only [length_bitEncode_bits, loop_length, List.length_nil]
  omega

private abbrev PolyUnary (f : Bits → ℕ) : Prop := IsPolyTime fun s => tally (f s)

private theorem PolyUnary.ofLength {f : Bits → Bits} (h : IsPolyTime f) :
    PolyUnary fun s => (f s).length := by
  simpa [PolyUnary, tally, Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem PolyUnary.const (k : ℕ) : PolyUnary fun _ => k := polyConst (tally k)

private theorem PolyUnary.add {f g : Bits → ℕ} (hf : PolyUnary f) (hg : PolyUnary g) :
    PolyUnary fun s => f s + g s := by
  simpa only [PolyUnary, tally, List.replicate_add] using polyAppend hf hg

private theorem PolyUnary.mul {f g : Bits → ℕ} (hf : PolyUnary f) (hg : PolyUnary g) :
    PolyUnary fun s => f s * g s := by
  have h (n m : ℕ) :
      (List.range n).flatMap (fun _ => tally m) = tally (n * m) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, tally, List.replicate_add]
  have hh := polyTabulate (f := fun s _ => s) polyFirstFrame hf hg
  change IsPolyTime (fun s => tally (f s * g s))
  convert hh using 2 with s
  rw [h, Nat.mul_comm (f s)]
  simp [tally]

private theorem PolyUnary.le {f g : Bits → ℕ} (hf : PolyUnary f) (hg : PolyUnary g) :
    IsPolyTime fun s => decide (f s ≤ g s) := by
  simpa [Function.comp_def, tally] using (polyPair hg hf).comp polyLengthLe

private theorem PolyUnary.lt {f g : Bits → ℕ} (hf : PolyUnary f) (hg : PolyUnary g) :
    IsPolyTime fun s => decide (f s < g s) :=
  (hf.add (.const 1)).le hg

private theorem PolyUnary.eq {f g : Bits → ℕ} (hf : PolyUnary f) (hg : PolyUnary g) :
    IsPolyTime fun s => decide (f s = g s) := by
  simpa only [← Bool.decide_and, le_antisymm_iff] using combine Bool.and (hf.le hg) (hg.le hf)

private theorem polyResidue : IsPolyTime fun s : Bits => tally (s.length % 4) := by
  let advance (q : Fin 4) (_ : Bool) : Fin 4 × Bits := (q + 1, [])
  have hd (q : Fin 4) (s : Bits) :
      scan advance (fun p => tally p.val) q s = tally ((q.val + s.length) % 4) := by
    induction s generalizing q with
    | nil => simp [scan, Nat.mod_eq_of_lt q.isLt]
    | cons b s ih =>
      simp only [scan, advance, List.nil_append, ih, Fin.val_add, Fin.val_one, List.length_cons]
      congr 1
      rw [Nat.mod_add_mod]
      congr 1
      omega
  have h := polyScan advance (fun p => tally p.val) 0
  change IsPolyTime (fun s => scan advance (fun p => tally p.val) 0 s) at h
  simpa [hd] using h

private theorem PolyUnary.residue {f : Bits → ℕ} (hf : PolyUnary f) :
    PolyUnary fun s => f s % 4 := by
  simpa [PolyUnary, Function.comp_def, tally] using hf.comp polyResidue

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.TM2Program in
private theorem polyBinaryLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  let framed (s : Bits) := delimit (encodeNat s.length)
  have hframe : IsPolyTime framed := by
    apply Host.isPolyTime_reduction (c := UnaryNat.component true)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool) framed
      (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro x
    let st : ∀ k, List (EmitSS.Γ k) :=
      Function.update (fun _ => []) .A (List.map (fun _ => EmitSS.U) x)
    have ha : st .A = cnt EmitSS.U x.length := by simp [st, cnt]
    obtain ⟨u, hu, ho, -⟩ := UnaryNat.run_framed x.length [] false st ha
      (by simp [st]) (by simp [st]) (by simp [st])
    refine ⟨false, u, ?_, ?_⟩
    · simpa [st, UnaryNat.component] using hu
    · simpa [framed] using ho
  have h (s : Bits) : firstFrame (framed s) = encodeNat s.length := by
    simpa only [List.append_nil] using firstFrame_delimit (encodeNat s.length) []
  simpa only [Function.comp_def, h] using hframe.comp polyFirstFrame

private theorem PolyUnary.binary {f : Bits → ℕ} (hf : PolyUnary f) :
    IsPolyTime fun s => bitEncode (f s) := by
  simpa [Function.comp_def, tally, BinaryNatEncoding.bitEncode_nat] using
    hf.comp polyBinaryLength

/-! ## Bitstring representation of the graph -/

private def equalEndpoints (ab p : Bits) : Bool :=
  decide (decodeNat (firstFrame ab) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame ab) = decodeNat (afterFrame p))

private def sourceArc (es : Bits) (u v : ℕ) : Bool :=
  anyF equalEndpoints (delimit (bitEncode u) ++ bitEncode v) es

private theorem polySourceArc {es : Bits → Bits} {u v : Bits → ℕ}
    (he : IsPolyTime es) (hu : PolyUnary u) (hv : PolyUnary v) :
    IsPolyTime fun s => sourceArc (es s) (u s) (v s) :=
  polyAnyF (P := equalEndpoints)
    (combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack hu.binary hv.binary) he

private theorem sourceArc_encode (es : List (ℕ × ℕ)) (u v : ℕ) :
    sourceArc (bitEncode es) u v = true ↔ (u, v) ∈ es := by
  have hb : bitDecode (bitEncode es) = some es := bitDecode_bitEncode es
  have hh (b : Bits) (e : ℕ × ℕ) (he : bitDecode b = some e) :
      equalEndpoints (delimit (bitEncode u) ++ bitEncode v) b = decide ((u, v) = e) := by
    obtain ⟨a, c⟩ := e
    obtain ⟨ha, hc⟩ := decode_pair_fields he
    change some (decodeNat (firstFrame b)) = some a at ha
    change some (decodeNat (afterFrame b)) = some c at hc
    simp [equalEndpoints, decode_encodeNat, Option.some.inj ha, Option.some.inj hc,
      Prod.mk.injEq]
  rw [sourceArc, anyF_decode hb hh]
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun hp => ⟨_, hp, rfl⟩⟩

private def source (n : ℕ) (es : Bits) : SimpleGraph (Fin n) :=
  fromRel fun u v => sourceArc es u.val v.val = true

private theorem source_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    source n (bitEncode es) = Cslib.Complexity.Karp.edgeGraph n es := by
  ext x y
  simp [source, Cslib.Complexity.Karp.edgeGraph, sourceArc_encode]

private abbrev within (n : ℕ) := 4 * n + 2

private def index (n : ℕ) (x : ℕ × ℕ) := x.1 * within n + x.2

private abbrev rawSite {n : ℕ} (x : Site n) : ℕ × ℕ := (x.1.val, x.2.val)

private def chordB (a b : ℕ) : Bool :=
  (decide (a % 4 = 0) && decide (b = a + 3)) ||
    (decide (a % 4 = 1) && (decide (b = a + 2) || decide (b = a + 3)))

private def sourceAdj (es : Bits) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (sourceArc es u v || sourceArc es v u)

private def coreArc (n : ℕ) (es : Bits) (x y : ℕ × ℕ) : Bool :=
  decide (index n x + 1 = index n y) ||
    (decide (x.1 = y.1) && chordB x.2 y.2) ||
    (decide (x.2 = 4 * y.1 + 2) && decide (y.2 = 4 * x.1 + 2) && sourceAdj es x.1 y.1)

private def coreAdj (n : ℕ) (es : Bits) (x y : ℕ × ℕ) : Bool :=
  coreArc n es x y || coreArc n es y x

private theorem coreAdj_iff (n : ℕ) (es : Bits) (x y : Site n) :
    coreAdj n es (rawSite x) (rawSite y) = true ↔ (core (source n es)).Adj x y := by
  have hArc (u v : Site n) :
      coreArc n es (rawSite u) (rawSite v) = true ↔
        step u v ∨ (u.1 = v.1 ∧ chord u.2.val v.2.val) ∨ wire (source n es) u v := by
    simp only [coreArc, chordB, sourceAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [index, within, siteIndex, step, chord, wire, source, fromRel_adj, ne_eq,
      Fin.val_inj]
    tauto
  simp only [coreAdj, Bool.or_eq_true, hArc, core, fromRel_adj]
  have hNe (u v : Site n) :
      (step u v ∨ (u.1 = v.1 ∧ chord u.2.val v.2.val) ∨ wire (source n es) u v) →
      u ≠ v := by
    rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩) rfl
    · simp [step] at h
    · unfold chord at h
      omega
    · exact (source n es).loopless.irrefl _ h
  exact ⟨fun h => ⟨h.elim (hNe x y) (fun e => (hNe y x e).symm), h⟩, And.right⟩

private theorem polyWithin {n : Bits → ℕ} (hn : PolyUnary n) :
    PolyUnary fun s => within (n s) := ((PolyUnary.const 4).mul hn).add (.const 2)

private theorem polyIndex {n : Bits → ℕ} {x : Bits → ℕ × ℕ} (hn : PolyUnary n)
    (h₁ : PolyUnary fun s => (x s).1) (h₂ : PolyUnary fun s => (x s).2) :
    PolyUnary fun s => index (n s) (x s) := (h₁.mul (polyWithin hn)).add h₂

private theorem polyCoreArc {n : Bits → ℕ} {es : Bits → Bits} {x y : Bits → ℕ × ℕ}
    (hn : PolyUnary n) (he : IsPolyTime es)
    (hx : PolyUnary fun s => (x s).1) (hx' : PolyUnary fun s => (x s).2)
    (hy : PolyUnary fun s => (y s).1) (hy' : PolyUnary fun s => (y s).2) :
    IsPolyTime fun s => coreArc (n s) (es s) (x s) (y s) := by
  have hstep := ((polyIndex hn hx hx').add (.const 1)).eq (polyIndex hn hy hy')
  have hchord := combine Bool.or
    (combine Bool.and (hx'.residue.eq (.const 0)) (hy'.eq (hx'.add (.const 3))))
    (combine Bool.and (hx'.residue.eq (.const 1))
      (combine Bool.or (hy'.eq (hx'.add (.const 2))) (hy'.eq (hx'.add (.const 3)))))
  have hadj := combine Bool.and (polyNotB (hx.eq hy))
    (combine Bool.or (polySourceArc he hx hy) (polySourceArc he hy hx))
  exact combine Bool.or (combine Bool.or hstep (combine Bool.and (hx.eq hy) hchord))
    (combine Bool.and
      (combine Bool.and (hx'.eq (((PolyUnary.const 4).mul hy).add (.const 2)))
        (hy'.eq (((PolyUnary.const 4).mul hx).add (.const 2)))) hadj)

private theorem polyCoreAdj {n : Bits → ℕ} {es : Bits → Bits} {x y : Bits → ℕ × ℕ}
    (hn : PolyUnary n) (he : IsPolyTime es)
    (hx : PolyUnary fun s => (x s).1) (hx' : PolyUnary fun s => (x s).2)
    (hy : PolyUnary fun s => (y s).1) (hy' : PolyUnary fun s => (y s).2) :
    IsPolyTime fun s => coreAdj (n s) (es s) (x s) (y s) :=
  combine Bool.or (polyCoreArc hn he hx hx' hy hy') (polyCoreArc hn he hy hy' hx hx')

private abbrev Address := ℕ × ℕ

private def addresses (n : ℕ) : List Address :=
  (List.range n).product (List.range (within n))

private theorem addresses_nodup (n : ℕ) : (addresses n).Nodup :=
  List.Nodup.product List.nodup_range List.nodup_range

private theorem mem_addresses {n : ℕ} {x : Address} :
    x ∈ addresses n ↔ x.1 < n ∧ x.2 < within n := by
  rcases x with ⟨a, b⟩
  simp [addresses]

private theorem polyAddresses {n : Bits → ℕ} {ctx : Bits → Bits}
    (hn : PolyUnary n) (hc : IsPolyTime ctx)
    (f : Bits → Address → Bits)
    (hf : IsPolyTime fun s => f (firstFrame (firstFrame s))
      ((afterFrame (firstFrame s)).length, (afterFrame s).length)) :
    IsPolyTime fun s => (addresses (n (ctx s))).flatMap (f (ctx s)) := by
  let row (t : Bits) (i : ℕ) :=
    (List.range (within (n t))).flatMap fun j => f t (i, j)
  have hn' : PolyUnary (fun s => n (firstFrame s)) := polyFirstFrame.comp hn
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s).length := by
    have h := polyTabulate (f := fun t j => f (firstFrame t) ((afterFrame t).length, j))
      hf polyId (polyWithin hn')
    simpa [row, tally] using h
  have h := polyTabulate (f := row) hr hc (hc.comp hn)
  simpa only [addresses, List.product, List.flatMap_assoc, List.flatMap_map, tally,
    List.length_replicate, row, Function.comp_def, id_eq] using h

private theorem polyFiniteTable {α : Type} (l : List α) (f : α → Bits → Bits)
    (hf : ∀ a, IsPolyTime (f a)) : IsPolyTime fun s => l.flatMap (fun a => f a s) := by
  induction l with
  | nil => exact polyConst []
  | cons a l ih => exact polyAppend (hf a) ih

private def degreeBits (n : ℕ) (es : Bits) (x : Address) : Bits :=
  (addresses n).flatMap fun y => if coreAdj n es x y then [false] else []

open scoped Classical in
private theorem degreeBits_eq (n : ℕ) (es : Bits) (x : Site n) :
    (degreeBits n es (rawSite x)).length = (core (source n es)).degree x := by
  let ys := (addresses n).filter (coreAdj n es (rawSite x))
  have hlen : (degreeBits n es (rawSite x)).length = ys.length := by
    dsimp [degreeBits, ys]
    induction addresses n with
    | nil => rfl
    | cons a l ih => cases he : coreAdj n es (rawSite x) a <;> simp [he, ih]
  rw [hlen, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup ((addresses_nodup n).filter _)]
  let e : Site n ↪ Address :=
    ⟨rawSite, fun a b h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  have hset : ys.toFinset = ((core (source n es)).neighborFinset x).map e := by
    ext y
    simp only [ys, List.mem_toFinset, List.mem_filter, mem_addresses, Finset.mem_map,
      mem_neighborFinset]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hb⟩
      exact ⟨(⟨y.1, h₁⟩, ⟨y.2, h₂⟩), (coreAdj_iff _ _ _ _).mp hb, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.1.isLt, z.2.isLt⟩, (coreAdj_iff _ _ _ _).mpr hz⟩
  rw [hset, Finset.card_map]

private theorem polyDegreeBits {n : Bits → ℕ} {es : Bits → Bits} {x : Bits → Address}
    (hn : PolyUnary n) (he : IsPolyTime es)
    (hu : PolyUnary fun s => (x s).1) (hv : PolyUnary fun s => (x s).2) :
    IsPolyTime fun s => degreeBits (n s) (es s) (x s) := by
  let f (s : Bits) (y : Address) :=
    if coreAdj (n s) (es s) (x s) y then [false] else []
  let proj := firstFrame ∘ firstFrame
  have hp : IsPolyTime proj := polyFirstFrame.comp polyFirstFrame
  have hi := PolyUnary.ofLength (polyFirstFrame.comp polyAfterFrame)
  have hj := PolyUnary.ofLength polyAfterFrame
  have h := polyAddresses hn polyId f
    (polyIte (polyCoreAdj (hp.comp hn) (hp.comp he) (hp.comp hu) (hp.comp hv) hi hj)
      (polyConst [false]) (polyConst []))
  exact h

private abbrev Vertex (k : ℕ) := Layer k × Address

private def layers (k : ℕ) : List (Layer k) := (List.finRange (k + 1)).product (List.finRange 2)

private def vertices (k n : ℕ) : List (Vertex k) := (layers k).product (addresses n)

private theorem vertices_nodup (k n : ℕ) : (vertices k n).Nodup :=
  List.Nodup.product
    (List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _)) (addresses_nodup n)

private theorem mem_vertices {k n : ℕ} {x : Vertex k} :
    x ∈ vertices k n ↔ x.2.1 < n ∧ x.2.2 < within n := by
  rcases x with ⟨⟨a, b⟩, x⟩
  simp [vertices, layers, mem_addresses, List.mem_finRange]

private abbrev total (k n : ℕ) : ℕ := ((k + 1) * 2) * (n * within n)

private def label {k : ℕ} (n : ℕ) (x : Vertex k) : ℕ :=
  (2 * x.1.1.val + x.1.2.val) * (n * within n) + index n x.2

private abbrev vertexOf {n k : ℕ} (x : Lift k (Site n)) : Vertex k := (x.1, rawSite x.2)

private def packVertex {n k : ℕ} (x : Lift k (Site n)) : Fin (total k n) :=
  finProdFinEquiv (finProdFinEquiv x.1, finProdFinEquiv x.2)

private theorem packVertex_val {n k : ℕ} (x : Lift k (Site n)) :
    (packVertex x).val = label n (vertexOf x) := by
  simp [packVertex, label, index, within, finProdFinEquiv_apply_val,
    Nat.mul_comm, Nat.add_comm]

private theorem packVertex_bijective {n k : ℕ} :
    Function.Bijective (packVertex (n := n) (k := k)) := by
  exact (finProdFinEquiv.bijective.comp
    ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).bijective))

private theorem vertex_lift {n k : ℕ} {x : Vertex k} (hx : x ∈ vertices k n) :
    ∃ y : Lift k (Site n), vertexOf y = x := by
  have hx' := mem_vertices.mp hx
  exact ⟨(x.1, (⟨x.2.1, hx'.1⟩, ⟨x.2.2, hx'.2⟩)), rfl⟩

private theorem vertexOf_mem {n k : ℕ} (x : Lift k (Site n)) : vertexOf x ∈ vertices k n :=
  mem_vertices.mpr ⟨x.2.1.isLt, x.2.2.isLt⟩

private theorem label_inj {n k : ℕ} {x y : Vertex k}
    (hx : x ∈ vertices k n) (hy : y ∈ vertices k n) (h : label n x = label n y) : x = y := by
  obtain ⟨a, rfl⟩ := vertex_lift hx
  obtain ⟨b, rfl⟩ := vertex_lift hy
  exact congrArg vertexOf (packVertex_bijective.injective (Fin.ext (by simpa [packVertex_val]
    using h)))

private def links {k : ℕ} (n : ℕ) (es : Bits) (x y : Vertex k) : Bool :=
  (decide (x.1 = y.1) && coreAdj n es x.2 y.2) ||
  (decide (x.1.2 ≠ y.1.2) && decide (x.2.1 = y.2.1) && decide (x.2.2 = y.2.2) &&
    let o : Fin (k + 1) := if index n x.2 = 0 then 1 else 0
    decide ((layerDistance o x.1 y.1).val + (degreeBits n es x.2).length < k))

open scoped Classical in
private theorem links_iff {n k : ℕ} (es : Bits) (x y : Lift k (Site n)) :
    links n es (vertexOf x) (vertexOf y) = true ↔
      (lifted (core (source n es)) fun w => (core (source n es)).degree w).Adj x y := by
  have hxy : (rawSite x.2).1 = (rawSite y.2).1 ∧ (rawSite x.2).2 = (rawSite y.2).2 ↔
      x.2 = y.2 := by simp only [Fin.val_inj, Prod.ext_iff]
  have ho : (if index n (rawSite x.2) = 0 then (1 : Fin (k + 1)) else 0) = offset x.2 := rfl
  simp only [links, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    coreAdj_iff, degreeBits_eq, ho, lifted, Nat.lt_sub_iff_add_lt]
  tauto

private def kept {k : ℕ} (n : ℕ) (es : Bits) (x y : Vertex k) : Bool :=
  decide (label n x < label n y) && links n es x y

private abbrev graphInstance (k n : ℕ) (es : Bits) : GraphColoring.GraphColoringInstance :=
  (total k n, (((vertices k n).product (vertices k n)).filter fun p =>
    kept n es p.1 p.2).map (Prod.map (label n) (label n)), 3)

private theorem mem_edges {n k : ℕ} {es : Bits} {u v : ℕ} :
    (u, v) ∈ (graphInstance k n es).2.1 ↔
      ∃ x y : Vertex k, x ∈ vertices k n ∧ y ∈ vertices k n ∧
        kept n es x y = true ∧ label n x = u ∧ label n y = v := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hm, he⟩
    obtain ⟨hp, hk⟩ := List.mem_filter.mp hm
    obtain ⟨hx, hy⟩ := List.mem_product.mp hp
    exact ⟨x, y, hx, hy, hk, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨x, y, hx, hy, hk, hu, hv⟩
    exact ⟨(x, y), List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hx, hy⟩, hk⟩, Prod.ext hu hv⟩

private theorem graph_wellFormed (k n : ℕ) (es : Bits) :
    GraphColoring.WellFormed (graphInstance k n es) := by
  constructor
  · apply List.Nodup.map_on
    · intro a ha b hb h
      have h₁ := (List.mem_product.mp (List.mem_filter.mp ha).1)
      have h₂ := (List.mem_product.mp (List.mem_filter.mp hb).1)
      exact Prod.ext
        (label_inj h₁.1 h₂.1 (congrArg Prod.fst h))
        (label_inj h₁.2 h₂.2 (congrArg Prod.snd h))
    · exact ((vertices_nodup k n).product (vertices_nodup k n)).filter _
  · rintro ⟨u, v⟩ h
    obtain ⟨x, y, hx, hy, he, rfl, rfl⟩ := mem_edges.mp h
    obtain ⟨a, rfl⟩ := vertex_lift hx
    obtain ⟨b, rfl⟩ := vertex_lift hy
    have hlt : label n (vertexOf a) < label n (vertexOf b) := by
      simpa [kept] using (Bool.and_eq_true_iff.mp he).1
    refine ⟨by simpa [packVertex_val] using (packVertex a).isLt,
      by simpa [packVertex_val] using (packVertex b).isLt, hlt.ne, ?_⟩
    intro h
    obtain ⟨p, q, _, _, hkeep, hp, hq⟩ := mem_edges.mp h
    have hlt' := of_decide_eq_true (Bool.and_eq_true_iff.mp hkeep).1
    omega

open scoped Classical in
private theorem graph_adj {n k : ℕ} (es : Bits) (x y : Lift k (Site n)) :
    (GraphColoring.Graph (graphInstance k n es)).Adj (packVertex x) (packVertex y) ↔
      (lifted (core (source n es)) fun w => (core (source n es)).degree w).Adj x y := by
  have side (x y : Lift k (Site n)) :
      ((packVertex x).val, (packVertex y).val) ∈ (graphInstance k n es).2.1 ↔
        kept n es (vertexOf x) (vertexOf y) = true := by
    rw [mem_edges]
    constructor
    · rintro ⟨a, b, ha, hb, hab, hax, hby⟩
      have e₁ := label_inj ha (vertexOf_mem x) (hax.trans (packVertex_val x))
      have e₂ := label_inj hb (vertexOf_mem y) (hby.trans (packVertex_val y))
      simpa [e₁, e₂] using hab
    · exact fun h => ⟨_, _, vertexOf_mem x, vertexOf_mem y, h,
        (packVertex_val x).symm, (packVertex_val y).symm⟩
  rw [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, side, side]
  simp only [kept, Bool.and_eq_true, decide_eq_true_eq, links_iff, ← packVertex_val]
  constructor
  · rintro ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩
    · exact h
    · exact h.symm
  · intro h
    have hn : packVertex x ≠ packVertex y := fun e => h.ne (packVertex_bijective.injective e)
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ⟨hn, .inl ⟨hlt, h⟩⟩
    · exact ⟨hn, .inr ⟨hlt, h.symm⟩⟩

open scoped Classical in
private noncomputable def graphIso (k n : ℕ) (es : Bits) :
    (lifted (k := k) (core (source n es)) fun w => (core (source n es)).degree w) ≃g
      GraphColoring.Graph (graphInstance k n es) where
  toEquiv := Equiv.ofBijective packVertex packVertex_bijective
  map_rel_iff' := graph_adj es _ _

private theorem polyLabel {k : ℕ} (a : Layer k) {n : Bits → ℕ} {x : Bits → Address}
    (hn : PolyUnary n) (hx : PolyUnary fun s => (x s).1)
    (hy : PolyUnary fun s => (x s).2) :
    PolyUnary fun s => label (n s) (a, x s) :=
  ((PolyUnary.const (2 * a.1.val + a.2.val)).mul (hn.mul (polyWithin hn))).add
    (polyIndex hn hx hy)

private theorem polyLinks {k : ℕ} (a b : Layer k) {n : Bits → ℕ} {es : Bits → Bits}
    {x y : Bits → Address} (hn : PolyUnary n) (he : IsPolyTime es)
    (hx : PolyUnary fun s => (x s).1) (hy : PolyUnary fun s => (x s).2)
    (hx' : PolyUnary fun s => (y s).1) (hy' : PolyUnary fun s => (y s).2) :
    IsPolyTime fun s => links (n s) (es s) (a, x s) (b, y s) := by
  have hc (p : Bool) : IsPolyTime (fun _ : Bits => p) := polyHead (polyConst [p])
  have hd := PolyUnary.ofLength (polyDegreeBits hn he hx hy)
  have test (o : Fin (k + 1)) := ((PolyUnary.const (layerDistance o a b).val).add hd).lt
    (.const k)
  have htest := polyIteB (g := fun s => decide (index (n s) (x s) = 0))
    ((polyIndex hn hx hy).eq (.const 0)) (test 1) (test 0)
  have htest' : IsPolyTime fun s =>
      decide ((layerDistance (if index (n s) (x s) = 0 then 1 else 0) a b).val +
        (degreeBits (n s) (es s) (x s)).length < k) := by
    convert htest using 2 with s
    by_cases h : index (n s) (x s) = 0 <;> simp [h]
  exact combine Bool.or (combine Bool.and (hc (decide (a = b))) (polyCoreAdj hn he hx hy hx' hy'))
    (combine Bool.and
      (combine Bool.and (combine Bool.and (hc (decide (a.2 ≠ b.2))) (hx.eq hx')) (hy.eq hy'))
      htest')

private def emit {k : ℕ} (n : ℕ) (es : Bits) (x y : Vertex k) : Bits :=
  if kept n es x y then delimit (bitEncode (label n x, label n y)) else []

private theorem polyEmit {k : ℕ} (a b : Layer k) {n : Bits → ℕ} {es : Bits → Bits}
    {x y : Bits → Address} (hn : PolyUnary n) (he : IsPolyTime es)
    (hx : PolyUnary fun s => (x s).1) (hy : PolyUnary fun s => (x s).2)
    (hx' : PolyUnary fun s => (y s).1) (hy' : PolyUnary fun s => (y s).2) :
    IsPolyTime fun s => emit (n s) (es s) (a, x s) (b, y s) := by
  have h₁ := polyLabel a hn hx hy
  have h₂ := polyLabel b hn hx' hy'
  exact polyIte (combine Bool.and (h₁.lt h₂) (polyLinks a b hn he hx hy hx' hy'))
    ((polyPack h₁.binary h₂.binary).comp polyDelimit) (polyConst [])

private theorem polyVertices {k : ℕ} {n : Bits → ℕ} {ctx : Bits → Bits}
    (hn : PolyUnary n) (hc : IsPolyTime ctx)
    (f : Bits → Vertex k → Bits)
    (hf : ∀ a : Layer k, IsPolyTime fun s => f (firstFrame (firstFrame s))
      (a, (afterFrame (firstFrame s)).length, (afterFrame s).length)) :
    IsPolyTime fun s => (vertices k (n (ctx s))).flatMap (f (ctx s)) := by
  simpa only [vertices, List.product, List.flatMap_assoc, List.flatMap_map] using
    polyFiniteTable (layers k) (fun a s =>
      (addresses (n (ctx s))).flatMap fun x => f (ctx s) (a, x))
      (fun a => polyAddresses hn hc (fun s x => f s (a, x)) (hf a))

private theorem encode_edges (k n : ℕ) (es : Bits) :
    bitEncode (graphInstance k n es).2.1 =
      (vertices k n).flatMap (fun x => (vertices k n).flatMap (emit n es x)) := by
  have h (l : List (Vertex k × Vertex k)) :
      bitEncode ((l.filter fun p => kept n es p.1 p.2).map (Prod.map (label n) (label n))) =
        l.flatMap (fun p => emit n es p.1 p.2) := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨x, y⟩
      cases he : kept n es x y
      · simp only [List.filter_cons, he, Bool.false_eq_true, ite_false, List.flatMap_cons]
        rw [ih]
        simp [emit, he]
      · simp only [List.filter_cons, he, ite_true, List.flatMap_cons]
        rw [ih]
        simp [emit, he, Prod.map]
  rw [graphInstance, h]
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]

/-! ## Composition with the SAT reduction -/

private def sourceData : Bits → Bits :=
  firstFrame ∘ afterFrame ∘ GraphColoring.Transducer.convF

private def paddedOrder (x : Bits) := 2 * x.length + 1

private theorem polyPaddedOrder : PolyUnary paddedOrder :=
  ((PolyUnary.const 2).mul (.ofLength polyId)).add (.const 1)

private theorem polySourceData : IsPolyTime sourceData :=
  (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private theorem polyEdges (k : ℕ) :
    IsPolyTime fun s => bitEncode (graphInstance k (paddedOrder s) (sourceData s)).2.1 := by
  let input (s : Bits) := firstFrame (firstFrame s)
  let address (s : Bits) : Address := ((afterFrame (firstFrame s)).length, (afterFrame s).length)
  have hi : IsPolyTime input := polyFirstFrame.comp polyFirstFrame
  have hu : PolyUnary (fun s => (address s).1) :=
    .ofLength (polyFirstFrame.comp polyAfterFrame)
  have hv : PolyUnary (fun s => (address s).2) := .ofLength polyAfterFrame
  let row (s : Bits) (x : Vertex k) :=
    (vertices k (paddedOrder s)).flatMap (emit (paddedOrder s) (sourceData s) x)
  have hrow (a : Layer k) : IsPolyTime (fun s => row (input s) (a, address s)) := by
    exact polyVertices (n := paddedOrder ∘ input) (ctx := id) (hi.comp polyPaddedOrder)
      polyId (fun s y => emit (paddedOrder (input s)) (sourceData (input s)) (a, address s) y)
      (fun b => polyEmit a b ((hi.comp hi).comp polyPaddedOrder)
        ((hi.comp hi).comp polySourceData)
        (hi.comp hu) (hi.comp hv) hu hv)
  have h : (fun s : Bits => bitEncode (graphInstance k (paddedOrder s) (sourceData s)).2.1) =
      fun s => (vertices k (paddedOrder s)).flatMap (row s) :=
    funext fun s => encode_edges k (paddedOrder s) (sourceData s)
  rw [h]
  exact polyVertices polyPaddedOrder polyId row hrow

private def reduce (k : ℕ) (x : Bits) : Bits :=
  bitEncode (graphInstance k (paddedOrder x) (sourceData x))

private theorem polyReduce (k : ℕ) : IsPolyTime (reduce k) := by
  have hn := polyPaddedOrder
  have ht : PolyUnary fun s => total k (paddedOrder s) :=
    (PolyUnary.const ((k + 1) * 2)).mul (hn.mul (polyWithin hn))
  exact polyPack ht.binary (polyPack (polyEdges k) (polyConst (bitEncode (3 : ℕ))))

open scoped Classical in
private theorem decision_graph (k n : ℕ) (es : Bits) (hk : 4 ≤ k) (hn : 0 < n) :
    threeColorabilityRegularHamiltonianDec k (bitEncode (graphInstance k n es)) = true ↔
      (source n es).Colorable 3 := by
  let G := core (source n es)
  let H := lifted (k := k) G (fun x => G.degree x)
  let i := graphInstance k n es
  let e : H ≃g GraphColoring.Graph i := graphIso k n es
  have hd (x : Site n) := core_degree_bound (G := source n es) x
  have hk' (x : Site n) : G.degree x ≤ k := by
    exact (hd x).trans (by split <;> omega)
  have he (x : Site n) (hx : siteIndex x = 0 ∨ x.2.val = 4 * n + 1) : G.degree x ≤ 3 := by
    simpa [G, hx] using hd x
  have hreg : H.IsRegularOfDegree k := lifted_regular G hk'
  have hreg' : (GraphColoring.Graph i).IsRegularOfDegree k := by
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [e.degree_eq, hreg.degree_eq]
  have hHam : H.IsHamiltonian := lifted_hamiltonian (source n es) _ hk hn he
  have hcard : Fintype.card (Lift k (Site n)) = Fintype.card (Fin i.1) := Fintype.card_congr e
  have hsize : 3 ≤ Fintype.card (Fin i.1) := by
    rw [Fintype.card_fin]
    exact (show 3 ≤ (k + 1) * 2 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos hn (by simp [within])))
  have hh := (isHamiltonian_iff_cycleGraph_isContained (hcard ▸ hsize)).mp hHam
  have hham' : (GraphColoring.Graph i).IsHamiltonian := by
    apply (isHamiltonian_iff_cycleGraph_isContained hsize).mpr
    rw [hcard] at hh
    exact hh.trans ⟨⟨e.toHom, e.injective⟩⟩
  have hw : WellFormed k (graphInstance k n es) := ⟨graph_wellFormed _ _ _, rfl, hreg', hham'⟩
  simp only [threeColorabilityRegularHamiltonianDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  change (GraphColoring.Graph i).Colorable 3 ↔ (source n es).Colorable 3
  rw [← colorable_congr e, lifted_colorable]
  let instLocalAuto2 : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact ⟨core_reflects_colorable, core_preserves_colorable⟩

open Cslib.Complexity.Karp

private theorem reduction_correct (k : ℕ) (hk : 4 ≤ k) (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      threeColorabilityRegularHamiltonianDec k (reduce k (encodeE n es)) := by
  let m := paddedOrder (encodeE n es)
  let gs := GraphColoring.Hardness.gad n es
  have hlen (l : List (ℕ × ℕ)) : 2 * l.length ≤ (edgeBits l).length := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons] at *
      omega
  have hm : n + 3 * es.length ≤ m := by
    have := hlen es
    simp only [m, paddedOrder, encodeE_eq, List.length_append, List.length_replicate,
      List.length_cons]
    omega
  have he : sourceData (encodeE n es) = bitEncode gs := by
    unfold sourceData
    simp only [Function.comp_apply, GraphColoring.Hardness.convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode gs) ++ bitEncode (3 : ℕ)))) = bitEncode gs
    simp
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (GraphColoring.Hardness.gad_good n es n le_rfl hr).2
  have hg₁ : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hg₂ : ∀ e ∈ gs, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hg₁ e he).1.trans_le hm, (hg₁ e he).2.1.trans_le hm, (hg₁ e he).2.2⟩
  have hpos : 0 < m := by simp [m, paddedOrder]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, reduce, he,
    decision_graph k m _ hk hpos, source_encode, ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔ (edgeGraph m gs).Colorable 3
  rw [colorable_iff_exists_colProper hg₁, colorable_iff_exists_colProper hg₂]

/-- **SAT reduces to 3-COLORABILITY on `k`-regular Hamiltonian graphs for every fixed `k ≥ 4`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Fleischner and Sabidussi (2003) (`k = 4`); Cavallaro
(2019), Theorem 4.10; Garey and Johnson (1979), [GT4] (parent problem). -/
public theorem satDec_polyManyOneRed_threeColorabilityRegularHamiltonian (k : ℕ)
    (_hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (threeColorabilityRegularHamiltonianDec k)
 := by
  refine ⟨reduce k ∘ reduceCol, isPolyTime_reduceCol.comp (polyReduce k), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact reduction_correct k _hk n es hb

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian
