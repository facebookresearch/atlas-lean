/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT to minimum maximal matching on subcubic planar graphs

Use the padded dense CNF matrix from the partial-grid dominating set reduction. Each tile
has six three-leaf stars and five triangles. Each of these eleven blocks costs at least two
matched vertices. At equality a star can offer only one leaf, and a triangle must leave at
least one vertex uncovered. The four corner stars compete for a single choice, so the two
signals can cross without either gaining strength. An extra triangle lets a true literal
start the horizontal signal at a marked entry.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree

open SimpleGraph Cslib.Complexity Cslib.Complexity.DenseSAT
open MinimumMaximalMatching (Graph MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open MetaMathlibExt BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ
private abbrev Cell (m n : ℕ) := Fin m × Fin n
private abbrev Port := Fin 44
private abbrev Block := Fin 11

-- The stars are the central selector, NW, NE, SE, SW and the vertical input. The triangles
-- represent the north, east, south, west and horizontal input clauses, in that order.
private def fixed : List Edge :=
  [(0,1),(0,2),(0,3), (4,5),(4,6),(4,7), (8,9),(8,10),(8,11),
   (12,13),(12,14),(12,15), (16,17),(16,18),(16,19), (20,21),(20,22),(20,23),
   (24,25),(24,26),(25,26), (28,29),(28,30),(29,30), (32,33),(32,34),(33,34),
   (36,37),(36,38),(37,38), (40,41),(40,42),(41,42),
   (1,6),(1,10),(2,14),(2,18),(6,10),(14,18),
   (5,24),(9,25),(21,26),(9,28),(13,29),(13,32),(17,33),(17,36),(5,37),(38,40)]

private def inside (hit left right : Bool) : List Edge :=
  fixed ++ [if hit then (21,41) else (39,41)] ++
    (if left then [(42,43)] else []) ++ (if right then [(30,31)] else [])

private def possible : List Edge := fixed ++ [(21,41),(39,41),(42,43),(30,31)]

private theorem inside_spec (h l r : Bool) :
    (inside h l r).Nodup ∧ 11 ≤ (inside h l r).length ∧
      ∀ e ∈ inside h l r, e.1 < e.2 ∧ e.2 < 44 ∧ e ∈ possible := by
  cases h <;> cases l <;> cases r <;> decide +kernel

private def num (n i j a : ℕ) := a + 44 * (j + n * i)

private def localEdges (n : ℕ) (d : List Bool) (i j : ℕ) :=
  inside (d.getD (i * n + j) false) (decide (j = 0)) (decide (j + 1 = n))

private def emit (m n : ℕ) (d : List Bool) (i j : ℕ) : List Edge :=
  ((localEdges n d i j).map fun e => (num n i j e.1, num n i j e.2)) ++
    (if j + 1 < n then [(num n i j 30, num n i (j + 1) 42)] else []) ++
    (if i + 1 < m then [(num n i j 34, num n (i + 1) j 22)] else []) ++
    (if i = 0 ∧ j % 2 = 0 ∧ j + 1 < n then [(num n i j 22, num n i (j + 1) 22)] else [])

private abbrev grid (m n : ℕ) (d : List Bool) : MinimumMaximalMatchingInstance :=
  (m * n * 44, (List.range m ×ˢ List.range n).flatMap fun p => emit m n d p.1 p.2,
    m * n * 11)

variable {m n : ℕ} {d : List Bool}

private def code : Cell m n × Port ≃ Fin (m * n * 44) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl Port)).trans finProdFinEquiv

private abbrev v (p : Cell m n) (a : Port) := code (p, a)

private theorem v_val (p : Cell m n) (a : Port) : (v p a).val = num n p.1 p.2 a := by
  simp [v, code, finProdFinEquiv_apply_val, num]

private def Across (p q : Cell m n) := p.1 = q.1 ∧ p.2.val + 1 = q.2.val
private def Down (p q : Cell m n) := p.2 = q.2 ∧ p.1.val + 1 = q.1.val
private def PairTop (p q : Cell m n) := Across p q ∧ p.1.val = 0 ∧ p.2.val % 2 = 0

private abbrev Seam (p : Cell m n) (a : Port) (q : Cell m n) (b : Port) :=
  (Across p q ∧ a = 30 ∧ b = 42) ∨ (Down p q ∧ a = 34 ∧ b = 22) ∨
  (PairTop p q ∧ a = 22 ∧ b = 22)

private def Arc (d : List Bool) (p : Cell m n) (a : Port) (q : Cell m n) (b : Port) :=
  (p = q ∧ (a.val, b.val) ∈ localEdges n d p.1 p.2) ∨ Seam p a q b

private theorem emit_mem (p : Cell m n) (e : Edge) :
    e ∈ emit m n d p.1 p.2 ↔ ∃ a q b, Arc d p a q b ∧ e = ((v p a).val, (v q b).val) := by
  have single (b : Prop) [Decidable b] (x : Edge) : e ∈ (if b then [x] else []) ↔ b ∧ e = x := by
    by_cases hb : b <;> simp [hb]
  simp only [emit, List.mem_append, List.mem_map, single]
  constructor
  · rintro (((⟨⟨a,b⟩, h, rfl⟩ | ⟨hj, rfl⟩) | ⟨hi, rfl⟩) | ⟨⟨hi, he, hj⟩, rfl⟩)
    · obtain ⟨hab, hb, -⟩ := (inside_spec _ _ _).2.2 _ h
      exact ⟨⟨a, hab.trans hb⟩, p, ⟨b, hb⟩, .inl ⟨rfl, h⟩, by rw [v_val, v_val]⟩
    · exact ⟨30, (p.1, ⟨_, hj⟩), 42, .inr (.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩),
        by rw [v_val, v_val]; rfl⟩
    · exact ⟨34, (⟨_, hi⟩, p.2), 22, .inr (.inr (.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩)),
        by rw [v_val, v_val]; rfl⟩
    · exact ⟨22, (p.1, ⟨_, hj⟩), 22, .inr (.inr (.inr ⟨⟨⟨rfl, rfl⟩, hi, he⟩, rfl, rfl⟩)),
        by rw [v_val, v_val]; rfl⟩
  · rintro ⟨a, q, b, ha, rfl⟩
    rw [v_val, v_val]
    rcases ha with ⟨rfl, h⟩ | ⟨⟨hi,hj⟩, rfl,rfl⟩ | ⟨⟨hj,hi⟩,rfl,rfl⟩ |
      ⟨⟨⟨hi,hj⟩,h0,he⟩,rfl,rfl⟩
    · exact .inl (.inl (.inl ⟨_, h, rfl⟩))
    · exact .inl (.inl (.inr ⟨hj ▸ q.2.isLt, by rw [hi,hj]; rfl⟩))
    · exact .inl (.inr ⟨hi ▸ q.1.isLt, by rw [hi,hj]; rfl⟩)
    · exact .inr ⟨⟨h0, he, hj ▸ q.2.isLt⟩, by rw [hi,hj]; rfl⟩

private theorem grid_mem (e : Edge) : e ∈ (grid m n d).2.1 ↔
    ∃ p : Cell m n, ∃ a q b, Arc d p a q b ∧ e = ((v p a).val, (v q b).val) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,j⟩, hij, h⟩
    obtain ⟨hi,hj⟩ := List.mem_product.mp hij
    let p : Cell m n := (⟨i,List.mem_range.mp hi⟩, ⟨j,List.mem_range.mp hj⟩)
    exact ⟨p, (emit_mem (d := d) p _).mp h⟩
  · rintro ⟨p,h⟩
    exact ⟨(p.1.val,p.2.val), List.mem_product.mpr ⟨List.mem_range.mpr p.1.isLt,
      List.mem_range.mpr p.2.isLt⟩, (emit_mem p _).mpr h⟩

private theorem Arc.lt {p q : Cell m n} {a b : Port} (h : Arc d p a q b) :
    (v p a).val < (v q b).val := by
  rw [v_val,v_val]
  rcases h with ⟨rfl, h⟩ | ⟨⟨hi,hj⟩, rfl,rfl⟩ | ⟨⟨hj,hi⟩,rfl,rfl⟩ |
    ⟨⟨⟨hi,hj⟩,-,-⟩,rfl,rfl⟩
  · exact Nat.add_lt_add_right ((inside_spec _ _ _).2.2 _ h).1 _
  · simp only [num, hi, ← hj]; omega
  · simp only [num, hj, ← hi, Nat.mul_succ]; omega
  · simp only [num, hi, ← hj]; omega

private theorem grid_adj (p q : Cell m n) (a b : Port) :
    (Graph (grid m n d)).Adj (v p a) (v q b) ↔ Arc d p a q b ∨ Arc d q b p a := by
  have mem (r s : Cell m n) (x y : Port) :
      ((v r x).val,(v s y).val) ∈ (grid m n d).2.1 ↔ Arc d r x s y := by
    rw [grid_mem]
    constructor
    · rintro ⟨r',x',s',y',h,he⟩
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (code.injective (Fin.ext h₁))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (code.injective (Fin.ext h₂))
      exact h
    · exact fun h => ⟨_,_,_,_,h,rfl⟩
  rw [Graph, Karp.edgeGraph, fromRel_adj, mem, mem]
  exact ⟨And.right, fun h => ⟨fun he => by
    rcases h with h | h <;> have := h.lt <;> rw [he] at this <;> omega, h⟩⟩

private theorem emit_nodup (p : Cell m n) : (emit m n d p.1 p.2).Nodup := by
  let i := p.1.val
  let j := p.2.val
  have hj : j < n := p.2.isLt
  have nd : ((localEdges n d i j).map fun e => (num n i j e.1, num n i j e.2)).Nodup := by
    refine (inside_spec _ _ _).1.map ?_
    rintro ⟨a,b⟩ ⟨c,f⟩ h
    simpa [num] using h
  have far (x y : ℕ) (hy : num n i j 43 < y) :
      (x,y) ∉ ((localEdges n d i j).map fun e => (num n i j e.1, num n i j e.2)) := by
    intro h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    rw [← (Prod.mk.inj eq).2] at hy
    have hb := ((inside_spec _ _ _).2.2 _ he).2.1
    unfold num at hy
    omega
  have f₁ := far (num n i j 30) (num n i (j+1) 42) (by unfold num; omega)
  have f₂ := far (num n i j 34) (num n (i+1) j 22) (by simp only [num, Nat.mul_succ]; omega)
  have f₃ := far (num n i j 22) (num n i (j+1) 22) (by unfold num; omega)
  change (emit m n d i j).Nodup
  unfold emit
  have sn {A : List Edge} (ha : A.Nodup) (e : Edge) (he : e ∉ A) :
      (A ++ [e]).Nodup := List.nodup_append.mpr ⟨ha, by simp, by
    intro x hx y h; rw [List.mem_singleton] at h; subst y; exact fun e' => he (e' ▸ hx)⟩
  split_ifs <;> try simp only [List.append_nil]
  all_goals repeat' first | exact nd | refine sn ?_ _ ?_
  all_goals simp only [List.mem_append, List.mem_singleton, not_or, Prod.mk.injEq,
    f₁, f₂, f₃, not_false_eq_true, true_and]
  all_goals simp [num]

private theorem simple (hm : 0 < m) (hn : 0 < n) :
    MinimumMaximalMatching.WellFormed (grid m n d) := by
  have hb (e : Edge) (h : e ∈ (grid m n d).2.1) : e.1 < e.2 ∧ e.2 < m * n * 44 := by
    obtain ⟨p,a,q,b,ha,rfl⟩ := (grid_mem _).mp h
    exact ⟨ha.lt, (v q b).isLt⟩
  refine ⟨⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, fun e he => ?_⟩, Nat.mul_pos (Nat.mul_pos hm hn)
    (by decide : 0 < 11), ?_⟩
  · rintro ⟨i,j⟩ hij
    simp only [List.mem_product, List.mem_range] at hij
    exact emit_nodup (d := d) (⟨i,hij.1⟩, ⟨j,hij.2⟩)
  · apply (List.nodup_range.product List.nodup_range).imp_of_mem
    rintro ⟨i,j⟩ ⟨k,l⟩ hij hkl ne e he he'
    simp only [List.mem_product, List.mem_range] at hij hkl
    let p : Cell m n := (⟨i,hij.1⟩, ⟨j,hij.2⟩)
    let q : Cell m n := (⟨k,hkl.1⟩, ⟨l,hkl.2⟩)
    obtain ⟨a,_,_,-,rfl⟩ := (emit_mem (d := d) p e).mp he
    obtain ⟨b,_,_,-,eq⟩ := (emit_mem (d := d) q _).mp he'
    have hpq : p = q := (Prod.mk.inj (code.injective (Fin.ext (Prod.mk.inj eq).1))).1
    exact ne (congrArg (fun z : Cell m n => (z.1.val, z.2.val)) hpq)
  · obtain ⟨h,h'⟩ := hb e he
    exact ⟨h.trans h', h', h.ne, fun hrev => h.not_ge (hb _ hrev).1.le⟩
  · have len (ps : List Edge) :
        ps.length * 11 ≤ (ps.flatMap fun p => emit m n d p.1 p.2).length := by
      induction ps with
      | nil => exact Nat.le_refl _
      | cons p ps ih =>
        have hl : 11 ≤ (localEdges n d p.1 p.2).length := (inside_spec _ _ _).2.1
        rw [List.length_cons, Nat.add_mul, List.flatMap_cons, List.length_append]
        have hle : 11 ≤ (emit m n d p.1 p.2).length := by
          simp only [emit, List.length_append, List.length_map]; omega
        omega
    simpa only [List.length_product, List.length_range] using len (List.range m ×ˢ List.range n)

private def near (h l r : Bool) (a : Port) : List ℕ :=
  (inside h l r).flatMap fun e =>
    (if e.1 = a.val then [e.2] else []) ++ (if e.2 = a.val then [e.1] else [])

private def outlet (l r : Bool) (a : Port) : Prop :=
  a = 22 ∨ a = 34 ∨ (a = 30 ∧ r = false) ∨ (a = 42 ∧ l = false)

private theorem near_size (h l r : Bool) (a : Port) :
    (near h l r a).length ≤ 3 ∧ (outlet l r a → (near h l r a).length ≤ 2) := by
  unfold outlet
  revert h l r a
  decide +kernel

private def joins (p : Cell m n) (a : Port) (q : Cell m n) (b : Port) :=
  Seam p a q b ∨ Seam q b p a

private theorem joins.out {p q : Cell m n} {a b : Port} (h : joins p a q b) :
    outlet (decide (p.2.val = 0)) (decide (p.2.val + 1 = n)) a := by
  simp only [joins, Seam, PairTop, Down, Across, outlet, decide_eq_false_iff_not] at *
  grind

private theorem joins.unique {p q s : Cell m n} {a b c : Port} (h : joins p a q b)
    (h' : joins p a s c) : q = s ∧ b = c := by
  simp only [joins, Seam, PairTop, Down, Across, Prod.ext_iff, Fin.ext_iff] at *
  omega

open Classical in
private theorem degree_bound (d : List Bool) (x : Fin (m * n * 44)) :
    (Graph (grid m n d)).degree x ≤ 3 := by
  classical
  obtain ⟨⟨p,a⟩,rfl⟩ := code.surjective x
  let l := decide (p.2.val = 0)
  let r := decide (p.2.val + 1 = n)
  let h := d.getD (p.1.val * n + p.2.val) false
  let S := ((near h l r a).map fun i => v p (Fin.ofNat 44 i)).toFinset
  have hs : S.card ≤ (near h l r a).length := by
    exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  have nb (y) (hy : (Graph (grid m n d)).Adj (v p a) y) :
      y ∈ S ∨ ∃ q b, joins p a q b ∧ y = v q b := by
    obtain ⟨⟨q,b⟩,rfl⟩ := code.surjective y
    rcases (grid_adj p q a b).mp hy with (⟨rfl, he⟩ | he) | (⟨rfl, he⟩ | he)
    · left
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨b.val, List.mem_flatMap.mpr
        ⟨_, he, ?_⟩, ?_⟩)
      · simp
      · simp [v, Fin.ofNat, Nat.mod_eq_of_lt b.isLt]
    · exact .inr ⟨q,b,.inl he,rfl⟩
    · left
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨b.val, List.mem_flatMap.mpr
        ⟨_, he, ?_⟩, ?_⟩)
      · simp
      · simp [v, Fin.ofNat, Nat.mod_eq_of_lt b.isLt]
    · exact .inr ⟨q,b,.inr he,rfl⟩
  rw [← card_neighborFinset_eq_degree]
  by_cases he : ∃ q b, joins p a q b
  · obtain ⟨q,b,hb⟩ := he
    refine (Finset.card_le_card (t := insert (v q b) S) ?_).trans
      ((Finset.card_insert_le ..).trans
        (Nat.succ_le_succ (hs.trans ((near_size h l r a).2 hb.out))))
    intro y hy
    rcases nb y (by simpa using hy) with hy' | ⟨q',b',hj,rfl⟩
    · exact Finset.mem_insert_of_mem hy'
    obtain ⟨rfl,rfl⟩ := hb.unique hj
    exact Finset.mem_insert_self ..
  · refine (Finset.card_le_card ?_).trans (hs.trans (near_size h l r a).1)
    intro y hy
    exact (nb y (by simpa using hy)).resolve_right fun ⟨q,b,hb,_⟩ => he ⟨q,b,hb⟩

/-! ### Charging matching endpoints to blocks -/

private abbrev atBlock (t : Block) (a : Fin 4) : Port := finProdFinEquiv (t,a)

private noncomputable def cost (s : Port → Prop) (t : Block) : ℕ := by
  classical
  exact ∑ j : Fin 4, if s (atBlock t j) then 1 else 0

private theorem center_neighbors {t : Block} (ht : t.val < 6) {p q : Cell m n} {b : Port}
    (h : (Graph (grid m n d)).Adj (v p (atBlock t 0)) (v q b)) :
    p = q ∧ (b = atBlock t 1 ∨ b = atBlock t 2 ∨ b = atBlock t 3) := by
  have check : ∀ t : Block, t.val < 6 → ∀ e ∈ possible,
      (e.1 = (atBlock t 0).val → e.2 = (atBlock t 1).val ∨ e.2 = (atBlock t 2).val ∨
        e.2 = (atBlock t 3).val) ∧ e.2 ≠ (atBlock t 0).val := by decide +kernel
  have ne : ∀ t : Block, t.val < 6 → atBlock t 0 ≠ 22 ∧ atBlock t 0 ≠ 30 ∧
      atBlock t 0 ≠ 34 ∧ atBlock t 0 ≠ 42 := by decide
  have hn := ne t ht
  rcases (grid_adj ..).mp h with (⟨rfl, he⟩ | he) | (⟨rfl, he⟩ | he)
  · have h' := (check t ht _ ((inside_spec _ _ _).2.2 _ he).2.2).1 rfl
    exact ⟨rfl, by simpa only [Fin.val_inj] using h'⟩
  · unfold Seam at he; grind
  · exact ((check t ht _ ((inside_spec _ _ _).2.2 _ he).2.2).2 rfl).elim
  · unfold Seam at he; grind

private def Covers (d : List Bool) (s : Cell m n → Port → Prop) :=
  ∀ p a q b, Arc d p a q b → s p a ∨ s q b

private theorem Covers.local {s : Cell m n → Port → Prop} (h : Covers d s) (p : Cell m n)
    (a b : Port) (he : (a.val, b.val) ∈ fixed) : s p a ∨ s p b :=
  h _ _ _ _ (.inl ⟨rfl, by simp only [localEdges, inside, List.mem_append]; tauto⟩)

private theorem tight {M : (Graph (grid m n d)).Subgraph} (hm : M.IsMatching)
    (hk : M.edgeSet.ncard ≤ m * n * 11)
    (hc : Covers d (fun p a => v p a ∈ M.verts)) (p : Cell m n) (t : Block) :
    cost (fun a => v p a ∈ M.verts) t = 2 := by
  classical
  let f (z : Cell m n × Block) := cost (fun a => v z.1 a ∈ M.verts) z.2
  have lb (z : Cell m n × Block) (_ : z ∈ Finset.univ) : 2 ≤ f z := by
    obtain ⟨q,u⟩ := z
    let w := fun j => v q (atBlock u j)
    have he : ∀ u : Block, ((atBlock u 0).val, (atBlock u 1).val) ∈ fixed ∧
        ((atBlock u 0).val, (atBlock u 2).val) ∈ fixed ∧
        (if u.val < 6 then ((atBlock u 0).val, (atBlock u 3).val) ∈ fixed
         else ((atBlock u 1).val, (atBlock u 2).val) ∈ fixed) := by decide +kernel
    obtain ⟨e₁,e₂,e₃⟩ := he u
    have a : w 0 ∈ M.verts ∨ w 1 ∈ M.verts := hc.local q _ _ e₁
    have b : w 0 ∈ M.verts ∨ w 2 ∈ M.verts := hc.local q _ _ e₂
    change 2 ≤ ∑ j : Fin 4, if w j ∈ M.verts then 1 else 0
    rw [Fin.sum_univ_four]
    by_cases hu : u.val < 6
    · have h : w 0 ∈ M.verts → w 1 ∈ M.verts ∨ w 2 ∈ M.verts ∨ w 3 ∈ M.verts := by
        intro h₀
        obtain ⟨y,hy,-⟩ := hm h₀
        obtain ⟨⟨r,c⟩,rfl⟩ := code.surjective y
        obtain ⟨rfl,rfl | rfl | rfl⟩ := center_neighbors (p := q) (q := r) (b := c) hu hy.adj_sub
        · exact .inl hy.snd_mem
        · exact .inr (.inl hy.snd_mem)
        · exact .inr (.inr hy.snd_mem)
      grind
    · rw [ite_eq_right hu] at e₃
      have c : w 1 ∈ M.verts ∨ w 2 ∈ M.verts := hc.local q _ _ e₃
      grind
  have ub : (∑ z, f z) ≤ ∑ _ : Cell m n × Block, (2 : ℕ) := by
    let e : (Cell m n × Block) × Fin 4 ≃ Fin (m * n * 44) :=
      (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans code)
    have h := Fintype.sum_equiv e (fun z => if e z ∈ M.verts then 1 else 0)
      (fun y => if y ∈ M.verts then 1 else 0 : Fin (m*n*44) → ℕ) (fun _ => rfl)
    rw [Fintype.sum_prod_type, Finset.sum_boole, Nat.cast_id] at h
    have hs : (Finset.univ.filter (· ∈ M.verts)).card = M.verts.ncard := by
      rw [Set.ncard_eq_toFinset_card]; congr 1; ext; simp
    rw [hs, hm.ncard_verts_eq_two_mul_ncard_edgeSet] at h
    change (∑ z, f z) = _ at h
    rw [h]
    simpa [Cell, Block, mul_comm 2] using Nat.mul_le_mul_left 2 hk
  exact ((Finset.sum_eq_sum_iff_of_le lb).mp (le_antisymm (Finset.sum_le_sum lb) ub)
    (p,t) (Finset.mem_univ _)).symm

-- Each corner star offers its first leaf to the two neighboring triangles. This exposes
-- the second leaf. Edges 6–10 and 14–18 rule out a pair on one side, while the selector
-- rules out a pair on opposite sides. Thus at most one corner can make an offer.
-- At the inputs, an uncovered 22 or 42 demands a signal from the preceding tile. At the
-- outputs, covering 34 or 30 supplies one to the next tile.
private theorem tile_rule {s : Cell m n → Port → Prop} (hc : Covers d s) (p : Cell m n)
    (ht : ∀ t, cost (s p) t = 2) :
    (s p 34 → ¬ s p 22) ∧
    (s p 30 → ¬ s p 42 ∨ (d.getD (p.1.val * n + p.2.val) false ∧ ¬ s p 22)) ∧
    (p.2.val = 0 → s p 42) ∧ (p.2.val + 1 = n → s p 30) := by
  classical
  have star (t : Block) (hu : t.val < 6) : ¬ (s p (atBlock t 1) ∧ s p (atBlock t 2)) := by
    have check : ∀ i : Block, i.val < 6 → ((atBlock i 0).val, (atBlock i 3).val) ∈ fixed := by
      decide +kernel
    have h := hc.local p _ _ (check t hu)
    have a := ht t
    rw [cost, Fin.sum_univ_four] at a
    grind
  have tri (t : Block) (hu : 6 ≤ t.val) :
      ¬ s p (atBlock t 3) ∧ (s p (atBlock t 2) → ¬s p (atBlock t 0) ∨ ¬s p (atBlock t 1)) := by
    have check : ∀ i : Block, 6 ≤ i.val → ((atBlock i 0).val, (atBlock i 1).val) ∈ fixed ∧
        ((atBlock i 0).val, (atBlock i 2).val) ∈ fixed ∧
        ((atBlock i 1).val, (atBlock i 2).val) ∈ fixed := by decide +kernel
    obtain ⟨e₁,e₂,e₃⟩ := check t hu
    have a := hc.local p _ _ e₁
    have b := hc.local p _ _ e₂
    have c := hc.local p _ _ e₃
    have k := ht t
    rw [cost, Fin.sum_univ_four] at k
    grind
  have s₀ : ¬(s p 1 ∧ s p 2) := star 0 (by decide)
  have s₁ : ¬(s p 5 ∧ s p 6) := star 1 (by decide)
  have s₂ : ¬(s p 9 ∧ s p 10) := star 2 (by decide)
  have s₃ : ¬(s p 13 ∧ s p 14) := star 3 (by decide)
  have s₄ : ¬(s p 17 ∧ s p 18) := star 4 (by decide)
  have s₅ : ¬(s p 21 ∧ s p 22) := star 5 (by decide)
  have north : s p 26 → ¬s p 24 ∨ ¬s p 25 := (tri 6 (by decide)).2
  have east : ¬s p 31 ∧ (s p 30 → ¬s p 28 ∨ ¬s p 29) := tri 7 (by decide)
  have south : s p 34 → ¬s p 32 ∨ ¬s p 33 := (tri 8 (by decide)).2
  have west : ¬s p 39 ∧ (s p 38 → ¬s p 36 ∨ ¬s p 37) := tri 9 (by decide)
  have input : ¬s p 43 ∧ (s p 42 → ¬s p 40 ∨ ¬s p 41) := tri 10 (by decide)
  have h₁ := hc.local p 1 6 (by decide)
  have h₂ := hc.local p 1 10 (by decide)
  have h₃ := hc.local p 2 14 (by decide)
  have h₄ := hc.local p 2 18 (by decide)
  have h₅ := hc.local p 6 10 (by decide)
  have h₆ := hc.local p 14 18 (by decide)
  have h₇ := hc.local p 5 24 (by decide)
  have h₈ := hc.local p 9 25 (by decide)
  have h₉ := hc.local p 21 26 (by decide)
  have h₁₀ := hc.local p 9 28 (by decide)
  have h₁₁ := hc.local p 13 29 (by decide)
  have h₁₂ := hc.local p 13 32 (by decide)
  have h₁₃ := hc.local p 17 33 (by decide)
  have h₁₄ := hc.local p 17 36 (by decide)
  have h₁₅ := hc.local p 5 37 (by decide)
  have h₁₆ := hc.local p 38 40 (by decide)
  have h₁₇ : ¬s p 41 → d.getD (p.1.val * n + p.2.val) false ∧ s p 21 := by
    intro h
    cases he : d.getD (p.1.val * n + p.2.val) false with
    | false => exact (west.1 ((hc p 39 p 41 (.inl ⟨rfl, by
        rw [localEdges, he]; simp [inside]⟩)).resolve_right h)).elim
    | true => exact ⟨rfl, (hc p 21 p 41 (.inl ⟨rfl, by
        rw [localEdges, he]; simp [inside]⟩)).resolve_right h⟩
  refine ⟨by grind, by grind, fun e => ?_, fun e => ?_⟩
  · exact (hc p 42 p 43 (.inl ⟨rfl, by simp [localEdges, inside, e]⟩)).resolve_right input.1
  · exact (hc p 30 p 31 (.inl ⟨rfl, by simp [localEdges, inside, e]⟩)).resolve_right east.1

private def Satisfied (m n : ℕ) (d : List Bool) :=
  ∃ x : ℕ → Bool, ∀ i < m, ∃ j < n, d.getD (i * n + j) false = true ∧
    x (j / 2) = decide (j % 2 = 0)

-- Columns 2j and 2j+1 carry opposite literals of variable j. Follow the horizontal demand
-- back to an incidence, then the vertical demand up to row zero. The edge joining the
-- two inputs there prevents both polarities from being required.
private theorem extract (hm : 0 < m) (hn : 0 < n)
    (hf : MinimumMaximalMatchingFeasible (grid m n d)) : Satisfied m n d := by
  classical
  obtain ⟨M,hM,hk,hmax⟩ := hf
  let s (p : Cell m n) a := v p a ∈ M.verts
  have hc : Covers d s := by
    intro p a q b he
    by_cases ha : v p a ∈ M.verts
    · exact .inl ha
    obtain ⟨w,hw | hw⟩ := hmax _ _ ((grid_adj ..).mpr (.inl he)) (fun h => ha h.fst_mem)
    · exact .inl hw.fst_mem
    · exact .inr hw.fst_mem
  have step (p : Cell m n) := tile_rule hc p (tight hM hk hc p)
  let top : Fin m := ⟨0,hm⟩
  have up (j : Fin n) (i : ℕ) (hi : i < m) (h : ¬ s (⟨i,hi⟩, j) 22) : ¬s (top,j) 22 := by
    induction i with
    | zero => exact h
    | succ i ih =>
      let p : Cell m n := (⟨i, by omega⟩, j)
      have a := hc p 34 (⟨i+1,hi⟩,j) 22 (.inr (.inr (.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩)))
      exact ih p.1.isLt ((step p).1 (a.resolve_right h))
  have row (i : Fin m) (j : ℕ) (hj : j < n) (h : s (i,⟨j,hj⟩) 30) :
      ∃ c : Fin n, d.getD (i.val * n + c.val) false ∧ ¬s (top,c) 22 := by
    induction j with
    | zero =>
      let p : Cell m n := (i,⟨0,hj⟩)
      obtain ⟨e,h'⟩ := ((step p).2.1 h).resolve_left (not_not.mpr ((step p).2.2.1 rfl))
      exact ⟨p.2,e,up p.2 i i.isLt h'⟩
    | succ j ih =>
      let p : Cell m n := (i,⟨j+1,hj⟩)
      rcases (step p).2.1 h with h' | ⟨e,h'⟩
      · have hj' : j < n := by omega
        exact ih hj' ((hc (i,⟨j,hj'⟩) 30 p 42 (.inr (.inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩))).resolve_right h')
      · exact ⟨p.2,e,up p.2 i i.isLt h'⟩
  refine ⟨fun k => if h : 2*k < n then decide (¬s (top,⟨2*k,h⟩) 22) else false, ?_⟩
  intro i hi
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, hu⟩ := row ⟨i, hi⟩ last last.isLt
    ((step (⟨i, hi⟩, last)).2.2.2 (by dsimp [last]; omega))
  refine ⟨j, j.isLt, hj, ?_⟩
  have h : 2 * (j.val / 2) < n := by omega
  dsimp only
  rw [dite_eq_left h, decide_eq_decide]
  let k : Fin n := ⟨2 * (j.val / 2), h⟩
  constructor
  · intro he
    by_contra hne
    have e : PairTop (top,k) (top,j) := by
      exact ⟨⟨rfl,by dsimp [k]; omega⟩,rfl,by dsimp [k]; omega⟩
    exact he ((hc _ _ _ _ (.inr (.inr (.inr ⟨e,rfl,rfl⟩)))).resolve_right hu)
  · intro he
    have hk : k = j := Fin.ext (by dsimp [k]; omega)
    change ¬s (top,k) 22
    rwa [hk]

/-! ### Realizing a satisfying assignment -/

private abbrev Pick := Block → Fin 4 × Fin 4

-- Choose one corner from the incoming vertical bit and the outgoing horizontal bit.
-- For stars the list records the matched leaf; for triangles, the exposed vertex.
private def pick (u w hit : Bool) (t : Block) : Fin 4 × Fin 4 :=
  let r := w || (hit && u)
  let row : List ℕ :=
    match u, r with
    | false, false => [1,1,2,2,2,2,0,2,2,1,0]
    | false, true => [1,2,1,2,2,2,1,0,2,2,2]
    | true, false => [2,2,2,2,1,1,2,2,1,0,0]
    | true, true => [2,2,2,1,2,1,2,1,0,2,if w then 2 else 1]
  let j := row.getD t.val 0
  if t.val < 6 then (0, Fin.ofNat 4 j) else
    if j = 0 then (1,2) else if j = 1 then (0,2) else (0,1)

private abbrev Marks (f : Pick) (a : ℕ) :=
  ∃ t : Block, (atBlock t (f t).1).val = a ∨ (atBlock t (f t).2).val = a

private theorem pick_spec (u w hit : Bool) :
    let f := pick u w hit
    (∀ t, (atBlock t (f t).1 |>.val, atBlock t (f t).2 |>.val) ∈ fixed) ∧
    (∀ e ∈ inside hit false false, Marks f e.1 ∨ Marks f e.2) ∧
    (u = false → Marks f 22) ∧ (u = true → Marks f 34) ∧
    (w = false → Marks f 42) ∧ ((w || (hit && u)) = true → Marks f 30) := by
  cases u <;> cases w <;> cases hit <;> decide +kernel

private theorem realize (f : Cell m n → Pick)
    (he : ∀ p t, ((atBlock t (f p t).1).val, (atBlock t (f p t).2).val) ∈ fixed)
    (hc : Covers d (fun p a => Marks (f p) a.val)) :
    MinimumMaximalMatchingFeasible (grid m n d) := by
  let x (z : Cell m n × Block) := v z.1 (atBlock z.2 (f z.1 z.2).1)
  let y (z : Cell m n × Block) := v z.1 (atBlock z.2 (f z.1 z.2).2)
  have inj {p q : Cell m n} {t u : Block} {a b : Fin 4}
      (h : v p (atBlock t a) = v q (atBlock u b)) : (p,t) = (q,u) := by
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (code.injective h)
    exact Prod.ext rfl (Prod.mk.inj (finProdFinEquiv.injective h')).1
  have hx : Function.Injective x := fun _ _ h => inj h
  have hy : Function.Injective y := fun _ _ h => inj h
  have ha (z) : (Graph (grid m n d)).Adj (x z) (y z) := by
    refine (grid_adj ..).mpr (.inl (.inl ⟨rfl, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (he z.1 z.2)))
  have hd : Disjoint (Set.range x) (Set.range y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,rfl⟩ ⟨z',h⟩
    have h' : z' = z := inj h
    subst z'
    exact (ha z).ne h.symm
  let ex := Equiv.ofInjective x hx
  let ey := Equiv.ofInjective y hy
  obtain ⟨M,hv,hM⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (G := Graph (grid m n d)) hd (ex.symm.trans ey) (by
      intro a
      obtain ⟨z,rfl⟩ := ex.surjective a
      rw [Equiv.trans_apply, ex.symm_apply_apply]
      exact ha z)
  refine ⟨M,hM,?_,?_⟩
  · have h := Set.ncard_union_le (Set.range x) (Set.range y)
    rw [← hv, hM.ncard_verts_eq_two_mul_ncard_edgeSet, Set.ncard_range_of_injective hx,
      Set.ncard_range_of_injective hy, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      Nat.card_fin] at h
    change M.edgeSet.ncard ≤ m*n*11
    omega
  · have marked (p : Cell m n) (a : Port) (h : Marks (f p) a.val) : v p a ∈ M.verts := by
      rw [hv]
      obtain ⟨t,h | h⟩ := h
      · exact .inl ⟨(p,t), congrArg (v p) (Fin.ext h)⟩
      · exact .inr ⟨(p,t), congrArg (v p) (Fin.ext h)⟩
    intro a b hab _
    obtain ⟨⟨p,i⟩,rfl⟩ := code.surjective a
    obtain ⟨⟨q,j⟩,rfl⟩ := code.surjective b
    have h := ((grid_adj p q i j).mp hab).elim (hc p i q j) (fun h => (hc q j p i h).symm)
    rcases h with h | h
    · obtain ⟨w,hw,-⟩ := hM (marked p i h)
      exact ⟨w,.inl hw⟩
    · obtain ⟨w,hw,-⟩ := hM (marked q j h)
      exact ⟨w,.inr hw⟩

private theorem construct (h : Satisfied m n d) : MinimumMaximalMatchingFeasible (grid m n d) := by
  obtain ⟨x,hx⟩ := h
  choose c hc using fun i : Fin m => hx i i.isLt
  let u (p : Cell m n) := decide (x (p.2.val / 2) = decide (p.2.val % 2 = 0))
  let w (p : Cell m n) := decide (c p.1 < p.2.val)
  let hit (p : Cell m n) := d.getD (p.1.val*n + p.2.val) false
  let f (p : Cell m n) := pick (u p) (w p) (hit p)
  have spec (p) := pick_spec (u p) (w p) (hit p)
  have out (p : Cell m n) (hp : c p.1 ≤ p.2.val) : Marks (f p) 30 := by
    apply (spec p).2.2.2.2.2
    rcases hp.eq_or_lt with h' | h'
    · obtain ⟨-, hd, hv⟩ := hc p.1
      rw [h'] at hd hv
      have e : u p = true := decide_eq_true hv
      have g : hit p = true := hd
      simp [e,g]
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true h'))
  refine realize f (fun p => (spec p).1) ?_
  intro p a q b he
  change Marks (f p) a.val ∨ Marks (f q) b.val
  rcases he with ⟨rfl,he⟩ | ⟨⟨hi,hj⟩,rfl,rfl⟩ | ⟨⟨hj,-⟩,rfl,rfl⟩ | ⟨⟨⟨-,hj⟩,-,he⟩,rfl,rfl⟩
  · have h₀ := (spec p).2.1 (a.val, b.val)
    simp only [localEdges, inside, List.mem_append, List.mem_singleton, hit, Bool.false_eq_true,
      ↓reduceIte, List.not_mem_nil, or_false] at he h₀
    rcases he with ((h | h) | h) | h
    · exact h₀ (.inl h)
    · exact h₀ (.inr h)
    · split at h
      · rename_i hj
        simp only [decide_eq_true_eq] at hj
        obtain ⟨ha,-⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        rw [ha]
        exact .inl ((spec p).2.2.2.2.1 (by simp [w, hj]))
      · contradiction
    · split at h
      · rename_i hj
        simp only [decide_eq_true_eq] at hj
        obtain ⟨ha,-⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        rw [ha]
        have := (hc p.1).1
        exact .inl (out p (by omega))
      · contradiction
  · by_cases hp : c p.1 ≤ p.2.val
    · exact .inl (out p hp)
    · right
      apply (spec q).2.2.2.2.1
      simp only [w, ← hi, decide_eq_false_iff_not]; omega
  · cases ha : u p with
    | true => exact .inl ((spec p).2.2.2.1 ha)
    | false => exact .inr ((spec q).2.2.1 (by simpa only [u,hj] using ha))
  · by_cases hp : u p = false
    · exact .inl ((spec p).2.2.1 hp)
    · right
      apply (spec q).2.2.1
      have hd : q.2.val / 2 = p.2.val / 2 := by omega
      have ho : q.2.val % 2 ≠ 0 := by omega
      simp [u, he] at hp
      simp [u, hd, ho, hp]

private theorem satisfied_iff {φ : CNF} {k : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    Satisfied φ.length (2*k) (paddedBits k φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨(List.range k).map x, ?_⟩
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j,hj,h,hb⟩ := hx i hi
    refine ⟨j/2, _, (getD_paddedBits hφ hi hj).mp h, ?_⟩
    rw [List.getElem?_map, List.getElem?_range (by omega : j/2 < k)]
    simp [hb]
  · rintro ⟨a,ha⟩
    refine ⟨fun i => a.getD i false, fun i hi => ?_⟩
    obtain ⟨j,b,hj,hb⟩ := ha φ[i] (List.getElem_mem hi)
    have hj' := (List.getElem?_eq_some_iff.mp hj).choose
    have hlen := hφ _ (List.getElem_mem hi)
    let c := 2*j + if b then 0 else 1
    have hlt : c < 2*k := by unfold c; split <;> omega
    have hd : c/2 = j := by unfold c; split <;> omega
    have he : decide (c%2 = 0) = b := by cases b <;> simp [c]
    exact ⟨c,hlt,(getD_paddedBits hφ hi hlt).mpr (by rw [hd,he,hj]), by
      simp only [hd,he,List.getD_eq_getElem?_getD,hb,Option.getD_some]⟩

/-! ### Straight-line drawing

Use integer coordinates in a 120 by 120 cell. Include the three outgoing links in the
cell's template. A point interior to one segment cannot lie on a second if either axis or
either supporting line separates them (weak separation at an endpoint is sufficient).
-/

private abbrev Pt := ℤ × ℤ
private abbrev Line := Pt × Pt

private def pos (a : ℕ) : Pt :=
  ([(51,50),(50,43),(50,57),(52,50), (36,35),(30,30),(40,40),(36,33),
    (66,35),(70,30),(60,40),(64,33), (66,65),(70,70),(60,60),(64,67),
    (36,65),(30,70),(40,60),(36,67), (51,5),(50,10),(50,0),(53,5),
    (43,22),(57,22),(51,17),(47,17), (80,43),(80,57),(91,50),(98,48),
    (57,78),(43,78),(50,100),(47,89), (22,57),(22,43),(19,50),(11,39),
    (14,51),(10,45),(7,50),(1,48)] : List Pt).getD a (0,0)

private def lines : List Line :=
  (possible.map fun e => (pos e.1, pos e.2)) ++
    [(pos 30,(127,50)), (pos 34,(50,120)), (pos 22,(170,0))]

private def ori (a b c : Pt) :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private abbrev Below (a b z : ℤ) := a ≤ z ∧ b ≤ z ∧ (a < z ∨ b < z)
private abbrev Sep (a b c e : ℤ) := Below a b c ∧ Below a b e
private abbrev Apart (a b c e : ℤ) := Sep a b c e ∨ Sep (-a) (-b) (-c) (-e)
private abbrev Safe (a b c e : Pt) :=
  Apart a.1 b.1 c.1 e.1 ∨ Apart a.2 b.2 c.2 e.2 ∨
    Apart (ori c e a) (ori c e b) 0 0 ∨ Apart 0 0 (ori a b c) (ori a b e)

private def moves : List ℤ := [-120, 0, 120]

private def separated (a b c e : ℤ) : Bool := decide (Apart a b c e)

private def checkLine (x y : ℤ) (l k : Line) : Bool :=
  let a := l.1
  let b := l.2
  let c := (x,y) + k.1
  let e := (x,y) + k.2
  (a == c && b == e) || separated a.1 b.1 c.1 e.1 || separated a.2 b.2 c.2 e.2 ||
    separated (ori c e a) (ori c e b) 0 0 || separated 0 0 (ori a b c) (ori a b e)

set_option maxHeartbeats 4000000 in
-- The kernel checks 56 × 56 ordered pairs of segments at nine relative displacements.
private theorem local_check : ∀ x ∈ moves, ∀ y ∈ moves, ∀ l ∈ lines, ∀ k ∈ lines,
    checkLine x y l k = true := by decide +kernel

private abbrev Box (a : Pt) := 0 ≤ a.1 ∧ a.1 ≤ 170 ∧ 0 ≤ a.2 ∧ a.2 ≤ 120

private theorem line_bounds : ∀ l ∈ lines, Box l.1 ∧ Box l.2 := by decide +kernel

private theorem safe_check (l k : Line) (hl : l ∈ lines) (hk : k ∈ lines) (u z : ℤ)
    (hne : ¬ (l.1 = (120*u,120*z) + k.1 ∧ l.2 = (120*u,120*z) + k.2)) :
    Safe l.1 l.2 ((120*u,120*z) + k.1) ((120*u,120*z) + k.2) := by
  have hb := line_bounds _ hl
  have hb' := line_bounds _ hk
  by_cases hu : 120*u ∈ moves
  · by_cases hz : 120*z ∈ moves
    · have h := local_check _ hu _ hz _ hl _ hk
      simp only [checkLine, separated, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, or_assoc] at h
      simpa only [Safe, Apart, or_assoc] using h.resolve_left hne
    · right; left
      simp only [moves, List.mem_cons, List.not_mem_nil, Apart, Sep, Below, Box,
        Prod.snd_add] at hz hb hb' ⊢
      omega
  · left
    simp only [moves, List.mem_cons, List.not_mem_nil, Apart, Sep, Below, Box,
      Prod.fst_add] at hu hb hb' ⊢
    omega

private def mix (a b : ℤ) (r : ℝ) := (1-r) * a + r * b

private theorem Apart.ne {a b c e : ℤ} (h : Apart a b c e) {t s : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hs : 0 ≤ s) (hs' : s ≤ 1) : mix a b t ≠ mix c e s := by
  have lt {a b z : ℤ} (hz : Below a b z) : mix a b t < z := by
    obtain ⟨ha,hb,hz⟩ := hz
    have h₁ : (a : ℝ) ≤ z := by exact_mod_cast ha
    have h₂ : (b : ℝ) ≤ z := by exact_mod_cast hb
    unfold mix
    rcases hz with h | h
    · have h' : (a : ℝ) < z := by exact_mod_cast h
      linarith [mul_lt_mul_of_pos_left h' (sub_pos.mpr ht'), mul_le_mul_of_nonneg_left h₂ ht.le]
    · have h' : (b : ℝ) < z := by exact_mod_cast h
      linarith [mul_lt_mul_of_pos_left h' ht, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'.le)]
  have sep {a b c e : ℤ} (h : Sep a b c e) : mix a b t < mix c e s := by
    have h₁ := lt h.1
    have h₂ := lt h.2
    unfold mix
    unfold mix at h₁ h₂
    rcases hs.eq_or_lt with h' | h'
    · subst s; simpa using h₁
    · linarith [mul_lt_mul_of_pos_left h₂ h', mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hs')]
  rcases h with h | h
  · exact (sep h).ne
  · have h' := sep h
    unfold mix at *
    push_cast at h'
    linarith

private theorem Safe.no_meet {a b c e : Pt} (h : Safe a b c e) {t s : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : mix a.1 b.1 t = mix c.1 e.1 s) (hy : mix a.2 b.2 t = mix c.2 e.2 s) : False := by
  have cross (p q : Pt) : mix (ori p q a) (ori p q b) t = mix (ori p q c) (ori p q e) s := by
    unfold mix ori at *
    push_cast
    linear_combination ((q.1 : ℝ) - p.1) * hy - ((q.2 : ℝ) - p.2) * hx
  have zero (p q : Pt) : ori p q p = 0 ∧ ori p q q = 0 := by unfold ori; constructor <;> ring
  rcases h with h | h | h | h
  · exact h.ne ht ht' hs hs' hx
  · exact h.ne ht ht' hs hs' hy
  · exact h.ne ht ht' hs hs' (by simpa only [(zero c e).1,(zero c e).2] using cross c e)
  · exact h.ne ht ht' hs hs' (by simpa only [(zero a b).1,(zero a b).2] using cross a b)

private def realPt (p : Pt) : ℝ × ℝ := (p.1,p.2)

private def origin (p : Cell m n) : Pt := (120 * p.2.val, 120 * p.1.val)

private def draw (x : Fin (m * n * 44)) :=
  let z := (code (m := m) (n := n)).symm x
  realPt (origin z.1 + pos z.2.val)

private theorem draw_v (p : Cell m n) (a : Port) :
    draw (m := m) (n := n) (v p a) = realPt (origin p + pos a.val) := by
  simp only [draw, v, Equiv.symm_apply_apply]

private theorem draw_inj : Function.Injective (draw (m := m) (n := n)) := by
  have bounds : ∀ a : Port, 0 ≤ (pos a.val).1 ∧ (pos a.val).1 < 120 ∧
      0 ≤ (pos a.val).2 ∧ (pos a.val).2 < 120 := by decide +kernel
  have inj : ∀ a b : Port, pos a.val = pos b.val → a = b := by decide +kernel
  intro x y he
  obtain ⟨⟨p,a⟩,rfl⟩ := (code (m := m) (n := n)).surjective x
  obtain ⟨⟨q,b⟩,rfl⟩ := (code (m := m) (n := n)).surjective y
  change draw (m := m) (n := n) (v p a) = draw (m := m) (n := n) (v q b) at he
  rw [draw_v,draw_v] at he
  simp only [realPt, Prod.mk.injEq, Int.cast_inj, Prod.fst_add, Prod.snd_add, origin] at he
  have h := bounds a
  have h' := bounds b
  have hp : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hab : a = b := inj _ _ (Prod.ext (by omega) (by omega))
  rw [hp,hab]

private def Placed (x y : ℝ × ℝ) :=
  ∃ (i j : ℤ) (l : Line), l ∈ lines ∧ x = realPt ((120*i,120*j) + l.1) ∧
    y = realPt ((120*i,120*j) + l.2)

private theorem Arc.placed {p q : Cell m n} {a b : Port} (h : Arc d p a q b) :
    Placed (draw (m := m) (n := n) (v p a)) (draw (m := m) (n := n) (v q b)) := by
  rw [draw_v, draw_v]
  refine ⟨p.2.val, p.1.val, ?_⟩
  rcases h with ⟨rfl,he⟩ | ⟨⟨hi,hj⟩,rfl,rfl⟩ | ⟨⟨hj,hi⟩,rfl,rfl⟩ | ⟨⟨⟨hi,hj⟩,-,-⟩,rfl,rfl⟩
  · exact ⟨(pos a.val,pos b.val), List.mem_append_left _
      (List.mem_map.mpr ⟨_, ((inside_spec _ _ _).2.2 _ he).2.2,rfl⟩),rfl,rfl⟩
  · refine ⟨(pos 30,(127,50)), by simp [lines], rfl, congrArg realPt ?_⟩
    change origin q + ((7,50) : Pt) = origin p + (127,50)
    simp [origin, hi, ← hj, Prod.ext_iff]; ring
  · refine ⟨(pos 34,(50,120)), by simp [lines], rfl, congrArg realPt ?_⟩
    change origin q + ((50,0) : Pt) = origin p + (50,120)
    simp [origin, hj, ← hi, Prod.ext_iff]; ring
  · refine ⟨(pos 22,(170,0)), by simp [lines], rfl, congrArg realPt ?_⟩
    change origin q + ((50,0) : Pt) = origin p + (170,0)
    simp [origin, hi, ← hj, Prod.ext_iff]; ring

private theorem Placed.endpoint {a b c e x : ℝ × ℝ} (h : Placed a b) (h' : Placed c e)
    (hne : ({a,b} : Set (ℝ × ℝ)) ≠ {c,e}) (h₁ : x ∈ Segment a b) (h₂ : x ∈ Segment c e) :
    x ∈ ({a,b} : Set (ℝ × ℝ)) := by
  obtain ⟨t,ht,ht',hx,hy⟩ := h₁
  rcases ht.eq_or_lt with h₀ | ht
  · subst t; exact .inl (Prod.ext (by simpa using hx) (by simpa using hy))
  rcases ht'.eq_or_lt with h₀ | ht'
  · subst t
    exact .inr (Set.mem_singleton_iff.mpr (Prod.ext (by simpa using hx) (by simpa using hy)))
  obtain ⟨s,hs,hs',hx',hy'⟩ := h₂
  obtain ⟨i,j,l,hl,rfl,rfl⟩ := h
  obtain ⟨i',j',k,hk,rfl,rfl⟩ := h'
  have safe := safe_check l k hl hk (i'-i) (j'-j) (by
    rintro ⟨h₁,h₂⟩
    have eq : ((120*i,120*j) : Pt) + (120*(i'-i),120*(j'-j)) = (120*i',120*j') := by
      ext <;> simp <;> ring
    exact hne (by rw [h₁,h₂,← add_assoc,← add_assoc,eq]))
  exfalso
  apply safe.no_meet ht ht' hs hs'
  · simp only [mix, realPt, Prod.fst_add] at hx hx' ⊢
    push_cast at hx hx' ⊢
    linear_combination hx' - hx
  · simp only [mix, realPt, Prod.snd_add] at hy hy' ⊢
    push_cast at hy hy' ⊢
    linear_combination hy' - hy

private theorem planar : (Graph (grid m n d)).IsPlanar := by
  let f := draw (m := m) (n := n)
  have hinj : Function.Injective f := draw_inj
  have orient (x y : Fin (m*n*44)) (h : (Graph (grid m n d)).Adj x y) :
      Placed (f x) (f y) ∨ Placed (f y) (f x) := by
    obtain ⟨⟨p,a⟩,rfl⟩ := (code (m := m) (n := n)).surjective x
    obtain ⟨⟨q,b⟩,rfl⟩ := (code (m := m) (n := n)).surjective y
    exact ((grid_adj p q a b).mp h).imp Arc.placed Arc.placed
  have swap {a b x : ℝ × ℝ} (h : x ∈ Segment a b) : x ∈ Segment b a := by
    obtain ⟨t,h,h',hx,hy⟩ := h
    exact ⟨1-t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  refine Or.inr ⟨f, hinj, fun _ _ h => hinj.ne h.ne, ?_⟩
  intro a b c e ha hb hne x hx
  have ne : ({f a,f b} : Set (ℝ × ℝ)) ≠ {f c,f e} := by
    intro h
    apply hne
    ext z
    have hz := Set.ext_iff.mp h (f z)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff] using hz
  have ends {u v w z : ℝ × ℝ} (h : Placed u v ∨ Placed v u) (h' : Placed w z ∨ Placed z w)
      (he : ({u,v} : Set (ℝ × ℝ)) ≠ {w,z}) (h₁ : x ∈ Segment u v) (h₂ : x ∈ Segment w z) :
      x ∈ ({u,v} : Set (ℝ × ℝ)) := by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact h.endpoint h' he h₁ h₂
    · exact h.endpoint h' (by rwa [Set.pair_comm z w]) h₁ (swap h₂)
    · rw [Set.pair_comm]; exact h.endpoint h' (by rwa [Set.pair_comm v u]) (swap h₁) h₂
    · rw [Set.pair_comm]
      exact h.endpoint h' (by rwa [Set.pair_comm v u, Set.pair_comm z w]) (swap h₁) (swap h₂)
  exact ⟨ends (orient a b ha) (orient c e hb) ne hx.1 hx.2,
    ends (orient c e hb) (orient a b ha) ne.symm hx.2 hx.1⟩

/-! ### Polynomial-time edge emission -/

open PolynomialEncoding PolynomialEncoding.StreamScan

private theorem raw_bit : PolyRaw (fun q : List Bool × ℕ => q.1.getD q.2 false) := by
  refine (PolyRaw.dropTakeOne.comp (PolyRaw.of_bits (FrameLoop.polyHead polyId))).congr ?_
  rintro ⟨bs,k⟩
  induction bs generalizing k with
  | nil => simp
  | cons a bs ih => cases k with
    | zero => rfl
    | succ j => exact ih j

section
variable {α : Type} [BitstringEncoding α] {rows cols i j a : α → ℕ} {bits : α → List Bool}

private theorem raw_num (hn : PolyRaw cols) (hi : PolyRaw i) (hj : PolyRaw j) (ha : PolyRaw a) :
    PolyRaw fun z => num (cols z) (i z) (j z) (a z) :=
  ha.natAdd ((PolyRaw.const 44).natMul (hj.natAdd (hn.natMul hi)))

private theorem raw_emit (hm : PolyRaw rows) (hn : PolyRaw cols) (hd : PolyRaw bits)
    (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun z => emit (rows z) (cols z) (bits z) (i z) (j z) := by
  have hmod : PolyRaw (fun z : ℕ × ℕ => z.1 % z.2) := BinaryNatArith.natMod_raw
  have hit := (hd.pair ((hi.natMul hn).natAdd hj)).comp raw_bit
  have left := (hj.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have right := ((hj.natAdd (PolyRaw.const 1)).pair hn).comp PolyRaw.natEq
  have insideP : PolyRaw fun z => localEdges (cols z) (bits z) (i z) (j z) :=
    (((PolyRaw.const fixed).append
      (PolyRaw.singleton (hit.ite (PolyRaw.const (21,41)) (PolyRaw.const (39,41))))).append
      (left.ite (PolyRaw.const [(42,43)]) PolyRaw.nil)).append
      (right.ite (PolyRaw.const [(30,31)]) PolyRaw.nil)
  have hmap := PolyRaw.listMap (f := fun z (e : Edge) =>
    (num (cols z) (i z) (j z) e.1, num (cols z) (i z) (j z) e.2)) insideP
    (PolyRaw.pair (raw_num (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hj)
      (PolyRaw.snd.comp PolyRaw.fst)) (raw_num (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hi)
        (PolyRaw.fst.comp hj) (PolyRaw.snd.comp PolyRaw.snd)))
  have hj' := hj.natAdd (PolyRaw.const 1)
  have hi' := hi.natAdd (PolyRaw.const 1)
  have er := (hj'.pair hn).comp PolyRaw.natLt
  have ed := (hi'.pair hm).comp PolyRaw.natLt
  have et := PolyRaw.boolOp (· && ·) ((hi.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.boolOp (· && ·) ((((hj.pair (PolyRaw.const 2)).comp hmod).pair
      (PolyRaw.const 0)).comp PolyRaw.natEq) er)
  have fromHere (k : ℕ) := raw_num hn hi hj (PolyRaw.const k)
  have hor := er.ite (PolyRaw.singleton ((fromHere 30).pair (raw_num hn hi hj' (PolyRaw.const 42))))
    PolyRaw.nil
  have ver := ed.ite (PolyRaw.singleton ((fromHere 34).pair (raw_num hn hi' hj (PolyRaw.const 22))))
    PolyRaw.nil
  have top := et.ite (PolyRaw.singleton ((fromHere 22).pair (raw_num hn hi hj' (PolyRaw.const 22))))
    PolyRaw.nil
  refine (((hmap.append hor).append ver).append top).congr fun z => ?_
  simp only [emit, Bool.and_eq_true, decide_eq_true_eq]

private theorem raw_grid (hm : PolyRaw rows) (hn : PolyRaw cols) (hd : PolyRaw bits)
    (hr : PolyRaw fun z => List.range (rows z)) (hc : PolyRaw fun z => List.range (cols z)) :
    PolyRaw fun z => grid (rows z) (cols z) (bits z) := by
  have hp : PolyRaw fun z => List.range (rows z) ×ˢ List.range (cols z) :=
    PolyRaw.listFlatMap (f := fun z i => (List.range (cols z)).map (Prod.mk i)) hr
      (PolyRaw.listMap (f := fun z j => (z.2,j)) (PolyRaw.fst.comp hc)
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  have he := PolyRaw.listFlatMap (f := fun z p => emit (rows z) (cols z) (bits z) p.1 p.2) hp
    (raw_emit (PolyRaw.fst.comp hm) (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hd)
      (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd))
  exact ((hm.natMul hn).natMul (PolyRaw.const 44)).pair
    (he.pair ((hm.natMul hn).natMul (PolyRaw.const 11)))

end

-- Split a unary header at the first zero. The scans are total even off the padding map's range.
private def unary := scan (fun q b => (q && b, if q && b then [true] else [])) (fun _ => []) true
private def rest := scan (fun (q b : Bool) => (q && b, if q then [] else [b])) (fun _ => []) true

private theorem headers (k : ℕ) (l : List Bool) :
    unary (List.replicate k true ++ false :: l) = List.replicate k true ∧
    rest (List.replicate k true ++ false :: l) = l := by
  induction k with
  | zero =>
    change scan _ _ false l = [] ∧ scan _ _ false l = l
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons b l ih => exact ⟨ih.1, congrArg (List.cons b) ih.2⟩
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨congrArg (List.cons true) ih.1, ih.2⟩

private def assemble (w : List Bool) : MinimumMaximalMatchingInstance :=
  if w.length = 0 then grid 1 1 [true]
  else grid (unary (rest w)).length (unary w ++ unary w).length (rest (rest w))

private theorem poly_assemble : IsPolyTime (fun w => bitEncode (assemble w)) := by
  have hu : PolyRaw unary := PolyRaw.of_bits (polyScan _ _ _)
  have hr : PolyRaw rest := PolyRaw.of_bits (polyScan _ _ _)
  have hs := hu.append hu
  have h := raw_grid ((hr.comp hu).comp PolyRaw.length) (hs.comp PolyRaw.length) (hr.comp hr)
    ((hr.comp hu).comp PolyRaw.rangeLength) (hs.comp PolyRaw.rangeLength)
  have hz : PolyRaw fun w : List Bool => decide (w.length = 0) :=
    (PolyRaw.length.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have ha : PolyRaw assemble := (hz.ite (PolyRaw.const (grid 1 1 [true])) h).congr
    fun _ => by simp only [assemble, decide_eq_true_eq]
  exact ha.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem grid_dec (hm : 0 < m) (hn : 0 < n) :
    minimumMaximalMatchingPlanarDegreeThreeDec (bitEncode (grid m n d)) = true ↔
      Satisfied m n d := by
  have hw : WellFormed (grid m n d) := ⟨simple hm hn, planar, degree_bound d⟩
  simp only [minimumMaximalMatchingPlanarDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  exact ⟨extract hm hn, construct⟩

private theorem dense_red :
    PolyManyOneRed denseSatDec minimumMaximalMatchingPlanarDegreeThreeDec := by
  refine ⟨fun w => bitEncode (assemble (padDense w)), isPolyTime_padDense.comp poly_assemble,
    fun w => Bool.eq_iff_iff.mpr ?_⟩
  simp only [denseSatDec, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases he : decodeCNF w = []
  · rw [show padDense w = [] by simp [padDense, he]]
    change _ ↔ minimumMaximalMatchingPlanarDegreeThreeDec (bitEncode (grid 1 1 [true])) = true
    rw [grid_dec (by decide) (by decide)]
    exact ⟨fun _ => ⟨fun _ => true, fun i hi => ⟨0, by decide, by
      have : i = 0 := by omega
      subst i; decide, rfl⟩⟩, fun _ => ⟨[], by simp [cnfSat, he]⟩⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [he])
    let k := w.length / 2
    let φ := decodeCNF w
    let bits := paddedBits k φ
    have hp : padDense w = List.replicate k true ++ false ::
        (List.replicate φ.length true ++ false :: bits) := by simp [padDense,he,k,φ,bits]
    have ha : assemble (padDense w) = grid φ.length (2*k) bits := by
      rw [assemble, hp, ite_eq_right (by simp), (headers k _).1, (headers k _).2,
        (headers φ.length _).1, (headers φ.length _).2]
      simp [two_mul]
    rw [ha, grid_dec hm (Nat.mul_pos (by decide) hn)]
    exact (satisfied_iff (decodeCNF_clause_length_le w)).symm

/-- **SAT reduces to MINIMUM MAXIMAL MATCHING on planar graphs of maximum degree 3.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT10]; Yannakakis and Gavril
(1980). -/
public theorem satDec_polyManyOneRed_minimumMaximalMatchingPlanarDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumMaximalMatchingPlanarDegreeThreeDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans dense_red

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree
