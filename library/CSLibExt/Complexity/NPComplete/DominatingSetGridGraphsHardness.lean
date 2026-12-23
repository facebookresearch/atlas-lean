/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to DOMINATING SET for grid graphs

Scale the partial-grid embedding by four and insert three vertices on every drawn edge.
This separates even parallel edges one unit apart and leaves gaps wherever the partial grid
omitted an edge. Each subdivided edge costs exactly one extra vertex in a minimum dominating set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity PolynomialEncoding DenseSAT
open DominatingSet (DominatingSetInstance DominatingSetFeasible)
open DominatingSetPartialGrid.Gadgets DominatingSetPartialGrid.Construction
open DominatingSetPartialGrid.Correctness DominatingSetPartialGrid.PadDense
open DominatingSetPartialGrid.EmitGrid
open GridGraphHamiltonianCircuit (site)
open PlanarInterconnectionGrid (EncodedPoint)
open StatMech.Lattice (Site hypercubicLattice)

/-! ### Dominating a graph after inserting three vertices on each edge -/

private abbrev Vertex (n m : ℕ) := Fin n ⊕ (Fin m × Fin 3)

section

variable {n m : ℕ} (a b : Fin m → Fin n)

private def touches : Vertex n m → Vertex n m → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr (e, i) | .inr (e, i), .inl x =>
    (x = a e ∧ i = 0) ∨ (x = b e ∧ i = 2)
  | .inr (e, i), .inr (f, j) => e = f ∧ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

private def covered (s : Finset (Fin n)) (x : Fin n) : Prop :=
  x ∈ s ∨ ∃ e, (x = a e ∧ b e ∈ s) ∨ (x = b e ∧ a e ∈ s)

private theorem extend {s : Finset (Fin n)} (hs : ∀ x, covered a b s x) :
    ∃ t : Finset (Vertex n m), t.card ≤ s.card + m ∧ ∀ x, ∃ y ∈ t, touches a b x y := by
  let pick (e : Fin m) : Fin 3 :=
    if a e ∈ s then (if b e ∈ s then 1 else 2) else (if b e ∈ s then 0 else 1)
  let t : Finset (Vertex n m) := s.image Sum.inl ∪ Finset.univ.image (fun e => .inr (e, pick e))
  have old (x) (hx : x ∈ s) : Sum.inl x ∈ t :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have new (e) : Sum.inr (e, pick e) ∈ t :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  refine ⟨t, (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
    (Finset.card_image_le.trans (by simp))), ?_⟩
  rintro (x | ⟨e, i⟩)
  · rcases hs x with hx | ⟨e, (⟨rfl, hb⟩ | ⟨rfl, ha⟩)⟩
    · exact ⟨_, old x hx, rfl⟩
    · by_cases ha : a e ∈ s
      · exact ⟨_, old _ ha, rfl⟩
      · exact ⟨_, new e, Or.inl ⟨rfl, by simp [pick, ha, hb]⟩⟩
    · by_cases hb : b e ∈ s
      · exact ⟨_, old _ hb, rfl⟩
      · exact ⟨_, new e, Or.inr ⟨rfl, by simp [pick, ha, hb]⟩⟩
  · by_cases h : (a e ∈ s ∧ i = 0) ∨ (b e ∈ s ∧ i = 2)
    · rcases h with ⟨ha, hi⟩ | ⟨hb, hi⟩
      · exact ⟨_, old _ ha, Or.inl ⟨rfl, hi⟩⟩
      · exact ⟨_, old _ hb, Or.inr ⟨rfl, hi⟩⟩
    · refine ⟨_, new e, rfl, ?_⟩
      unfold pick
      split_ifs <;> simp_all only [true_and, false_and, not_false_eq_true, or_false,
        false_or, not_or] <;> omega

-- Reserve one selected interior vertex per edge, forced by its middle vertex.
-- Any extra selection on that edge can pay for an endpoint, which covers both ends.
private theorem contract {t : Finset (Vertex n m)} (ht : ∀ x, ∃ y ∈ t, touches a b x y) :
    ∃ s : Finset (Fin n), s.card + m ≤ t.card ∧ ∀ x, covered a b s x := by
  have mid (e : Fin m) : ∃ i, Sum.inr (e, i) ∈ t := by
    obtain ⟨x, hx, h⟩ := ht (.inr (e, 1))
    rcases x with x | ⟨f, i⟩
    · simp [touches] at h
    · obtain ⟨rfl, -⟩ := h
      exact ⟨i, hx⟩
  choose pick hp using mid
  let reserve : Finset (Vertex n m) := Finset.univ.image fun e => .inr (e, pick e)
  have hsub : reserve ⊆ t := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
    exact hp e
  have hcard : reserve.card = m := by
    have hinj : Function.Injective (fun e => (Sum.inr (e, pick e) : Vertex n m)) :=
      fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let charge : Vertex n m → Fin n := Sum.elim id (fun p => a p.1)
  let s := (t \ reserve).image charge
  have old (x) (hx : Sum.inl x ∈ t) : x ∈ s :=
    Finset.mem_image_of_mem (f := charge) (a := Sum.inl x) (by simp [reserve, hx])
  have extra (e i) (hx : Sum.inr (e, i) ∈ t) (ha : a e ∉ s) : i = pick e := by
    by_contra h
    apply ha
    exact Finset.mem_image_of_mem (f := charge) (a := Sum.inr (e, i))
      (by simp [reserve, hx, Ne.symm h])
  refine ⟨s, (Nat.add_le_add_right Finset.card_image_le m).trans ?_, fun x => ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, hcard]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy, h⟩ := ht (.inl x)
  rcases y with y | ⟨e, i⟩
  · exact Or.inl ((show x = y from h).symm ▸ old y hy)
  · suffices a e ∈ s ∨ b e ∈ s by
      unfold covered
      simp only [touches] at h
      grind
    by_contra! hab
    have hi := extra e i hy hab.1
    rcases h with ⟨-, h0⟩ | ⟨-, h2⟩
    · obtain ⟨z, hz, h⟩ := ht (.inr (e, 2))
      rcases z with z | ⟨f, j⟩
      · have heq : z = b e := by simpa [touches] using h
        exact hab.2 (heq ▸ old z hz)
      · obtain ⟨rfl, hj⟩ := h
        have := extra e j hz hab.1
        omega
    · obtain ⟨z, hz, h⟩ := ht (.inr (e, 0))
      rcases z with z | ⟨f, j⟩
      · have heq : z = a e := by simpa [touches] using h
        exact hab.1 (heq ▸ old z hz)
      · obtain ⟨rfl, hj⟩ := h
        have := extra e j hz hab.1
        omega

end

/-! ### Geometry of the subdivided edges -/

private def gap (p q : ℤ × ℤ) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

private def scale (p : ℤ × ℤ) : ℤ × ℤ := (4 * p.1, 4 * p.2)

private def inside (p q : ℤ × ℤ) (i : Fin 3) : ℤ × ℤ :=
  ((3 - (i.val : ℤ)) * p.1 + (i.val + 1 : ℤ) * q.1,
   (3 - (i.val : ℤ)) * p.2 + (i.val + 1 : ℤ) * q.2)

private theorem old_inside {p q : ℤ × ℤ} (h : gap p q = 1) (r : ℤ × ℤ) (i : Fin 3) :
    scale r ≠ inside p q i ∧ (gap (scale r) (inside p q i) ≤ 1 ↔
      (r = p ∧ i = 0) ∨ (r = q ∧ i = 2)) := by
  fin_cases i <;> simp [gap, scale, inside, Prod.ext_iff] at * <;> omega

private theorem inside_same {p q : ℤ × ℤ} (h : gap p q = 1) (i j : Fin 3) :
    (inside p q i = inside p q j → i = j) ∧
    (gap (inside p q i) (inside p q j) ≤ 1 ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) := by
  fin_cases i <;> fin_cases j <;> simp [gap, inside, Prod.ext_iff] at * <;> omega

-- Orient each segment rightwards or upwards. An interior site is strictly between
-- multiples of four along the segment and a multiple of four across it.
private def spans (p q z : ℤ × ℤ) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2 ∧ 4 * p.1 < z.1 ∧ z.1 < 4 * q.1 ∧ z.2 = 4 * p.2) ∨
  (p.2 + 1 = q.2 ∧ p.1 = q.1 ∧ 4 * p.2 < z.2 ∧ z.2 < 4 * q.2 ∧ z.1 = 4 * p.1)

private theorem inside_spans {p q : ℤ × ℤ} (h : gap p q = 1) (i : Fin 3) :
    spans p q (inside p q i) ∨ spans q p (inside p q i) := by
  have dir : (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (p.2 + 1 = q.2 ∧ p.1 = q.1) ∨
      (q.1 + 1 = p.1 ∧ q.2 = p.2) ∨ (q.2 + 1 = p.2 ∧ q.1 = p.1) := by
    unfold gap at h
    omega
  clear h
  rcases dir with d | d | d | d
  · left; left; fin_cases i <;> simp [inside] <;> omega
  · left; right; fin_cases i <;> simp [inside] <;> omega
  · right; left; fin_cases i <;> simp [inside] <;> omega
  · right; right; fin_cases i <;> simp [inside] <;> omega

private theorem spans_unique {p q r s z w : ℤ × ℤ} (h : spans p q z) (h' : spans r s w)
    (hz : gap z w ≤ 1) : p = r ∧ q = s := by
  simp only [gap, spans, Prod.ext_iff] at *
  rcases h with h | h <;> rcases h' with h' | h' <;> omega

section

variable {n m : ℕ} {a b : Fin m → Fin n} {c : Fin n → ℤ × ℤ}

private def position (a b : Fin m → Fin n) (c : Fin n → ℤ × ℤ) : Vertex n m → ℤ × ℤ
  | .inl x => scale (c x)
  | .inr (e, i) => inside (c (a e)) (c (b e)) i

private theorem positions (hc : Function.Injective c)
    (hu : ∀ e, gap (c (a e)) (c (b e)) = 1)
    (he : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f)
    (x y : Vertex n m) :
    (position a b c x = position a b c y → x = y) ∧
    (gap (position a b c x) (position a b c y) ≤ 1 ↔ touches a b x y) := by
  rcases x with x | ⟨e, i⟩ <;> rcases y with y | ⟨f, j⟩ <;> simp only [position, touches]
  · have h : gap (scale (c x)) (scale (c y)) ≤ 1 ↔ c x = c y := by
      simp only [gap, scale, Prod.ext_iff]
      omega
    exact ⟨fun hxy => congrArg Sum.inl (hc (h.mp (by rw [hxy]; simp [gap]))),
      h.trans hc.eq_iff⟩
  · obtain ⟨hne, hnear⟩ := old_inside (hu f) (c x) j
    exact ⟨fun h => (hne h).elim, by simpa only [hc.eq_iff] using hnear⟩
  · obtain ⟨hne, hnear⟩ := old_inside (hu e) (c y) i
    refine ⟨fun h => (hne h.symm).elim, ?_⟩
    rw [show ∀ p q, gap p q = gap q p from fun p q => by unfold gap; omega]
    simpa only [hc.eq_iff] using hnear
  · by_cases hef : e = f
    · subst f
      simpa using inside_same (hu e) i j
    · have far : ¬gap (inside (c (a e)) (c (b e)) i) (inside (c (a f)) (c (b f)) j) ≤ 1 := by
        intro h
        apply hef
        apply he
        rcases inside_spans (hu e) i with h₁ | h₁ <;>
          rcases inside_spans (hu f) j with h₂ | h₂ <;>
          obtain ⟨hx, hy⟩ := spans_unique h₁ h₂ h <;>
          simp only [hc.eq_iff] at hx hy <;> tauto
      exact ⟨fun h => (far (by rw [h]; simp [gap])).elim, by simp [far, hef]⟩

end

/-! ### Listing the scaled points in the grid graph encoding -/

-- Translate by six before interpolating so that only natural arithmetic is needed.
private def offset (p : ℤ × ℤ) : ℕ × ℕ := (p.1.toNat, (p.2 + 6).toNat)

private def coords (n v : ℕ) : ℕ × ℕ :=
  if v < n * varV then
    let p := offset (varCoord (v % varV))
    (2 * tileW * (v / varV) + p.1, p.2)
  else
    let t := (v - n * varV) / tileV
    let p := offset (tileCoord ((v - n * varV) % tileV))
    (tileW * (t % (2 * n)) + p.1, tileH * (t / (2 * n)) + p.2)

private theorem coords_spec (n v : ℕ) :
    ((coords n v).1 : ℤ) = (gridCoord n v).1 ∧
    ((coords n v).2 : ℤ) = (gridCoord n v).2 + 6 := by
  unfold coords gridCoord
  split
  · have h := varCoord_bounds ⟨v % varV, Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    simp only [offset, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · have h := tileCoord_bounds ⟨(v - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    simp only [offset, Nat.cast_add, Nat.cast_mul]
    omega

private def point (n u v k : ℕ) : EncodedPoint :=
  (((4 - k) * (coords n u).1 + k * (coords n v).1, 0),
   ((4 - k) * (coords n u).2 + k * (coords n v).2, 24))

private def lattice (p : ℤ × ℤ) : Site 2 := ![p.1, p.2]

private theorem point_old (n u : ℕ) :
    site (point n u u 0) = lattice (scale (gridCoord n u)) := by
  ext j
  fin_cases j <;> simp [site, point, lattice, scale, (coords_spec n u).1,
    (coords_spec n u).2]
  omega

private theorem point_inside (n u v : ℕ) (i : Fin 3) :
    site (point n u v (i.val + 1)) = lattice (inside (gridCoord n u) (gridCoord n v) i) := by
  ext j
  fin_cases j <;> fin_cases i <;>
    simp [site, point, lattice, inside, (coords_spec n u).1, (coords_spec n u).2,
      (coords_spec n v).1, (coords_spec n v).2] <;> omega

private def points (n : ℕ) (g : DominatingSetInstance) : List EncodedPoint :=
  (List.range g.1).map (fun u => point n u u 0) ++
    g.2.1.flatMap fun e => [1, 2, 3].map (point n e.1 e.2)

private theorem points_length (n : ℕ) (g : DominatingSetInstance) :
    (points n g).length = g.1 + g.2.1.length * 3 := by
  simp only [points, List.length_append, List.length_map, List.length_range]
  congr 1
  generalize g.2.1 = l
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, List.length_nil]; omega

private theorem lattice_injective : Function.Injective lattice := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

private theorem slots {n m : ℕ} {P : List EncodedPoint} {pos : Vertex n m → ℤ × ℤ}
    (hl : P.length = n + m * 3) (hi : Function.Injective pos)
    (hm : ∀ x, lattice (pos x) ∈ P.map site) :
    (P.map site).Nodup ∧ ∃ e : Vertex n m ≃ Fin P.length,
      ∀ x, site (P.get (e x)) = lattice (pos x) := by
  have hget (x) : ∃ i : Fin P.length, site (P.get i) = lattice (pos x) := by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (hm x)
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact ⟨i, he⟩
  choose f hf using hget
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => hi (lattice_injective ?_), by simp [Vertex, hl]⟩
    rw [← hf, ← hf, h]
  have hinj : Function.Injective (fun i => site (P.get i)) := by
    intro i j hij
    obtain ⟨x, rfl⟩ := hbij.2 i
    obtain ⟨y, rfl⟩ := hbij.2 j
    simp only [hf] at hij
    exact congrArg f (hi (lattice_injective hij))
  refine ⟨List.nodup_iff_injective_getElem.mpr ?_, Equiv.ofBijective f hbij, hf⟩
  intro i j hij
  simp only [List.getElem_map] at hij
  exact Fin.ext (congrArg (@Fin.val P.length)
    (@hinj ⟨i, by simpa using i.isLt⟩ ⟨j, by simpa using j.isLt⟩ hij))

private theorem transport {g : DominatingSetInstance} {n m : ℕ} {a b : Fin m → Fin n}
    (s : Vertex n m ≃ Fin g.1)
    (h : ∀ x y, touches a b x y ↔ x = y ∨ (DominatingSet.Graph g).Adj (s x) (s y)) :
    DominatingSetFeasible g ↔
      ∃ t : Finset (Vertex n m), t.card ≤ g.2.2 ∧ ∀ x, ∃ y ∈ t, touches a b x y := by
  constructor
  · rintro ⟨t, ht, hd⟩
    refine ⟨t.image s.symm, Finset.card_image_le.trans ht, fun x => ?_⟩
    rcases hd (s x) with hx | ⟨v, hv, hxy⟩
    · exact ⟨x, Finset.mem_image.mpr ⟨_, hx, s.symm_apply_apply _⟩, (h x x).mpr (.inl rfl)⟩
    · exact ⟨_, Finset.mem_image_of_mem s.symm hv,
        (h x _).mpr (.inr (by rw [s.apply_symm_apply]; exact hxy.symm))⟩
  · rintro ⟨t, ht, hd⟩
    refine ⟨t.image s, Finset.card_image_le.trans ht, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := s.surjective v
    obtain ⟨y, hy, hxy⟩ := hd x
    rcases (h x y).mp hxy with rfl | hxy
    · exact .inl (Finset.mem_image_of_mem s hy)
    · exact .inr ⟨_, Finset.mem_image_of_mem s hy, hxy.symm⟩

private theorem original {g : DominatingSetInstance} (hw : DominatingSet.WellFormed g)
    {a b : Fin g.2.1.length → Fin g.1} (hab : ∀ e, ((a e).val, (b e).val) = g.2.1.get e) :
    DominatingSetFeasible g ↔ ∃ s : Finset (Fin g.1), s.card ≤ g.2.2 ∧ ∀ x, covered a b s x := by
  have edge (e) : (DominatingSet.Graph g).Adj (a e) (b e) := by
    have he : ((a e).val, (b e).val) ∈ g.2.1 := hab e ▸ g.2.1.get_mem e
    exact ⟨fun h => (hw.2 _ he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  constructor
  · rintro ⟨s, hs, hd⟩
    refine ⟨s, hs, fun x => ?_⟩
    rcases hd x with hx | ⟨y, hy, hadj⟩
    · exact .inl hx
    right
    have he : (y.val, x.val) ∈ g.2.1 ∨ (x.val, y.val) ∈ g.2.1 := hadj.2
    rcases he with he | he <;> obtain ⟨e, he⟩ := List.get_of_mem he <;>
      obtain ⟨ha, hb⟩ := Prod.mk.inj ((hab e).trans he)
    · exact ⟨e, .inr ⟨Fin.ext hb.symm, (Fin.ext ha).symm ▸ hy⟩⟩
    · exact ⟨e, .inl ⟨Fin.ext ha.symm, (Fin.ext hb).symm ▸ hy⟩⟩
  · rintro ⟨s, hs, hd⟩
    refine ⟨s, hs, fun x => ?_⟩
    rcases hd x with hx | ⟨e, (⟨rfl, hb⟩ | ⟨rfl, ha⟩)⟩
    · exact .inl hx
    · exact .inr ⟨_, hb, (edge e).symm⟩
    · exact .inr ⟨_, ha, edge e⟩

private def subdivide (n : ℕ) (g : DominatingSetInstance) : DominatingSetGridGraphsInstance :=
  (points n g, g.2.2 + g.2.1.length)

private theorem subdivide_spec {n : ℕ} {g : DominatingSetInstance}
    (hw : DominatingSetPartialGrid.WellFormed g)
    (hg : ∀ e ∈ g.2.1, isGridEdge (gridCoord n e.1) (gridCoord n e.2) = true) :
    WellFormed (subdivide n g) ∧ (DominatingSetFeasible
      (toDominatingSetInstance (subdivide n g)) ↔ DominatingSetFeasible g) := by
  let a (e : Fin g.2.1.length) : Fin g.1 :=
    ⟨(g.2.1.get e).1, (hw.1.2 _ (g.2.1.get_mem e)).1⟩
  let b (e : Fin g.2.1.length) : Fin g.1 :=
    ⟨(g.2.1.get e).2, (hw.1.2 _ (g.2.1.get_mem e)).2.1⟩
  let c (x : Fin g.1) := gridCoord n x.val
  have hc : Function.Injective c := fun _ _ h => Fin.ext (gridCoord_injective n h)
  have hu (e) : gap (c (a e)) (c (b e)) = 1 := of_decide_eq_true (hg _ (g.2.1.get_mem e))
  have he (e f) : (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hw.1.1.get_inj_iff.mp (Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂))
    · apply False.elim
      apply (hw.1.2 _ (g.2.1.get_mem f)).2.2.2
      have h : g.2.1.get e = ((g.2.1.get f).2, (g.2.1.get f).1) :=
        Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
      exact h ▸ g.2.1.get_mem e
  have hi : Function.Injective (position a b c) := fun x y => (positions hc hu he x y).1
  have hm (x) : lattice (position a b c x) ∈ (points n g).map site := by
    apply List.mem_map.mpr
    rcases x with x | ⟨e, i⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, rfl⟩),
        point_old n x.val⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, g.2.1.get_mem e,
        List.mem_map.mpr ⟨i.val + 1, ?_, rfl⟩⟩), point_inside n _ _ i⟩
      fin_cases i <;> decide
  obtain ⟨hn, s, hs⟩ := slots (points_length n g) hi hm
  refine ⟨⟨hn, Nat.add_pos_left hw.2.1 _, ?_⟩, ?_⟩
  · change g.2.2 + g.2.1.length ≤ (points n g).length
    rw [points_length]
    have := hw.2.2.1
    omega
  · have ht (x y) : touches a b x y ↔ x = y ∨
        (DominatingSet.Graph (toDominatingSetInstance (subdivide n g))).Adj (s x) (s y) := by
      erw [← (positions hc hu he x y).2, ← hi.eq_iff,
        graph_adj (points n g) (g.2.2 + g.2.1.length) (s x) (s y), hs, hs,
        StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
      simp [lattice, gap, Prod.ext_iff]
      omega
    rw [transport s ht, original hw.1 (a := a) (b := b) (fun _ => rfl)]
    constructor
    · rintro ⟨t, hcard, hdom⟩
      obtain ⟨u, hle, hu⟩ := contract a b hdom
      exact ⟨u, Nat.le_of_add_le_add_right (hle.trans hcard), hu⟩
    · rintro ⟨u, hcard, hdom⟩
      obtain ⟨t, hle, ht⟩ := extend a b hdom
      exact ⟨t, hle.trans (Nat.add_le_add_right hcard _), ht⟩

/-! ### Composing with the dense SAT emitter -/

private def partialGrid (w : List Bool) : DominatingSetInstance :=
  if (decodeCNF w).isEmpty then trivialYesInstance
  else gridInstance (decodeCNF w).length (w.length / 2) (paddedBits (w.length / 2) (decodeCNF w))

private theorem emit_partialGrid (w : List Bool) :
    emitGrid (padDense w) = bitEncode (partialGrid w) := by
  cases h : (decodeCNF w).isEmpty with
  | true => simp [partialGrid, padDense, h, emitGrid, parseHeader_nil]
  | false =>
    obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length h
    simp only [partialGrid, padDense, h, Bool.false_eq_true, ↓reduceIte, emitGrid,
      parseHeader_padded hn hm]

private def transform (w : List Bool) : DominatingSetGridGraphsInstance :=
  subdivide (w.length / 2) (partialGrid w)

private theorem transform_correct (w : List Bool) :
    denseSatDec w = dominatingSetGridGraphsDec (bitEncode (transform w)) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, dominatingSetGridGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  unfold transform partialGrid
  split
  next h =>
    obtain ⟨hw, hf⟩ := subdivide_spec (n := w.length / 2) trivialYes_wellFormed
      (by simp [trivialYesInstance])
    have hempty : decodeCNF w = [] := List.isEmpty_iff.mp h
    exact ⟨fun _ => ⟨hw, hf.mpr trivialYes_feasible⟩,
      fun _ => ⟨[], fun c hc => by simp [hempty] at hc⟩⟩
  next h =>
    obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    obtain ⟨hw, hf⟩ := subdivide_spec (n := w.length / 2)
      (gridInstance_wellFormed hm hn (paddedBits (w.length / 2) (decodeCNF w)))
      (fun _ he => gridCoord_isGridEdge he)
    rw [hf, gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w), and_iff_right hw]

private theorem poly_partialGrid : PolyRaw partialGrid := by
  open FrameLoop in
    have hd : PolyDecodable DominatingSetInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
  have hc : PolyCanonical DominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  refine (PolyRaw.of_bits ((isPolyTime_padDense.comp isPolyTime_emitGrid).comp
    (PolyRaw.decodeElim hc hd PolyRaw.id trivialYesInstance))).congr fun w => ?_
  simp [emit_partialGrid, bitDecode_bitEncode]

-- Bound the vertex enumeration on the original word, not on an arbitrary binary order.
private theorem poly_vertices : PolyRaw fun w => List.range (partialGrid w).1 := by
  have count (w : List Bool) (c : Clause) : (decodeAux w c).length ≤ w.length := by
    induction w, c using decodeAux.induct with
    | case1 r c ih | case2 r c ih | case3 _ r c ih => simp [decodeAux]; omega
    | case4 w c h₁ h₂ h₃ => simp [decodeAux.eq_4 w c h₁ h₂ h₃]
  open Polynomial in
    refine PolyRaw.range (poly_partialGrid.comp PolyRaw.fst)
      (X * C varV + X * (C 2 * X) * C tileV + 1) fun w => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, partialGrid]
  split
  · exact Nat.le_add_left _ _
  · have hlen := PolyRaw.length_le_encode_list w
    have hm : (decodeCNF w).length ≤ (bitEncode w).length := (count w []).trans hlen
    have hn : w.length / 2 ≤ (bitEncode w).length := by omega
    exact Nat.le_add_right_of_le (Nat.add_le_add (Nat.mul_le_mul_right varV hn)
      (Nat.mul_le_mul_right tileV (Nat.mul_le_mul hm (Nat.mul_le_mul_left 2 hn))))

section

variable {α : Type} [BitstringEncoding α]

-- Lookup in either fixed gadget table is a bounded cascade of equality tests.
private theorem poly_table {f : α → ℕ} (hf : PolyRaw f) (g : ℕ → ℕ × ℕ)
    (k : ℕ) (hk : ∀ x, f x < k) : PolyRaw (fun x => g (f x)) := by
  have table (r : ℕ) : PolyRaw (fun x => if f x < r then g (f x) else g 0) := by
    induction r with
    | zero => simpa using (PolyRaw.const (α := α) (g 0))
    | succ r ih =>
      refine (((hf.pair (.const r)).comp PolyRaw.natEq).ite (.const (g r)) ih).congr fun x => ?_
      simp only [decide_eq_true_eq]
      split_ifs <;> first | rfl | omega | congr 1; omega
  exact (table k).congr fun x => ite_eq_left (hk x)

private theorem poly_coords {n v : α → ℕ} (hn : PolyRaw n) (hv : PolyRaw v) :
    PolyRaw fun x => coords (n x) (v x) := by
  have mod : PolyRaw fun p : ℕ × ℕ => p.1 % p.2 := BinaryNatArith.natMod_raw
  have hvar := poly_table ((hv.pair (.const varV)).comp mod) (fun j => offset (varCoord j))
    varV (fun _ => Nat.mod_lt _ (show 0 < varV by decide))
  have hv' := hv.natSub (hn.natMul (.const varV))
  have ht := hv'.natDiv (.const tileV)
  have hcols := (PolyRaw.const 2).natMul hn
  have htile := poly_table ((hv'.pair (.const tileV)).comp mod) (fun j => offset (tileCoord j))
    tileV (fun _ => Nat.mod_lt _ (show 0 < tileV by decide))
  have h₁ := ((PolyRaw.const (2 * tileW)).natMul (hv.natDiv (.const varV))).natAdd
    (hvar.comp PolyRaw.fst)
  have h₂ := ((PolyRaw.const tileW).natMul ((ht.pair hcols).comp mod)).natAdd
    (htile.comp PolyRaw.fst)
  have h₃ := ((PolyRaw.const tileH).natMul (ht.natDiv hcols)).natAdd (htile.comp PolyRaw.snd)
  refine (((hv.pair (hn.natMul (.const varV))).comp PolyRaw.natLt).ite
    (h₁.pair (hvar.comp PolyRaw.snd)) (h₂.pair h₃)).congr fun x => ?_
  simp only [coords, decide_eq_true_eq]

private theorem poly_point {n u v k : α → ℕ}
    (hn : PolyRaw n) (hu : PolyRaw u) (hv : PolyRaw v) (hk : PolyRaw k) :
    PolyRaw fun x => point (n x) (u x) (v x) (k x) := by
  have h := (PolyRaw.const 4).natSub hk
  have p := poly_coords hn hu
  have q := poly_coords hn hv
  exact (((h.natMul (p.comp .fst)).natAdd (hk.natMul (q.comp .fst))).pair (.const 0)).pair
    (((h.natMul (p.comp .snd)).natAdd (hk.natMul (q.comp .snd))).pair (.const 24))

end

private theorem poly_transform : PolyRaw transform := by
  have hn : PolyRaw (fun w : List Bool => w.length / 2) := PolyRaw.length.natDiv (.const 2)
  have he := poly_partialGrid.comp PolyRaw.snd_fst
  have hk := poly_partialGrid.comp PolyRaw.snd_snd
  have old : PolyRaw (fun p : List Bool × ℕ => point (p.1.length / 2) p.2 p.2 0) :=
    poly_point (PolyRaw.fst.comp hn) .snd .snd (.const 0)
  have base := PolyRaw.fst (α := List Bool × ℕ × ℕ) (β := ℕ)
  have inner := poly_point (base.comp (PolyRaw.fst.comp hn)) (base.comp PolyRaw.snd_fst)
    (base.comp PolyRaw.snd_snd) PolyRaw.snd
  have path := PolyRaw.listMap (α := List Bool × ℕ × ℕ)
    (f := fun p k => point (p.1.length / 2) p.2.1 p.2.2 k) (.const [1, 2, 3]) inner
  have vertices := PolyRaw.listMap (α := List Bool) (δ := ℕ)
    (f := fun w u => point (w.length / 2) u u 0) poly_vertices old
  have paths := PolyRaw.listFlatMap (α := List Bool) (δ := ℕ × ℕ)
    (f := fun w e => [1, 2, 3].map (point (w.length / 2) e.1 e.2)) he path
  unfold transform subdivide points
  exact (vertices.append paths).pair (hk.natAdd (he.comp .length))

/-- **SAT reduces to DOMINATING SET for grid graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Clark, Colbourn and Johnson (1990); Garey and Johnson
(1979), [GT2]. -/
public theorem satDec_polyManyOneRed_dominatingSetGridGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetGridGraphsDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => bitEncode (transform w), poly_transform.isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, transform_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
