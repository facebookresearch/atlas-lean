/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Wind
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEnclosureDuality
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.UniqueInfiniteComponent
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# A discrete Jordan theorem for simple closed grid walks

The winding number of a closed grid walk around a unit face counts the signed crossings of the walk
with the rightward ray from the centre of the face. It changes only across edges of the walk. For
a simple closed walk, the discrete Jordan–Euler count (one bounded face for a cycle) shows that
the winding number is `0` or one fixed value, `1` or `-1`. Without crossing the walk, the faces with
winding number `0` are joined to a far face, and the other faces are joined to each other.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- The crossing number of the step `e` with the rightward ray from the centre of the unit face
with lower left corner `f`: `1` for an upward vertical step to the right of `f`, `-1` for a
downward one. -/
def stepW (f : ℤ × ℤ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  if (e.1.1 : ℤ) = e.2.1 ∧ f.1 < e.1.1 ∧ (e.1.2 : ℤ) = f.2 ∧ (e.2.2 : ℤ) = f.2 + 1 then 1
  else if (e.1.1 : ℤ) = e.2.1 ∧ f.1 < e.1.1 ∧ (e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2 then -1
  else 0

/- The winding number of a list of steps around the face with lower left corner `f`. -/
def wind (S : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℤ × ℤ) : ℤ := (S.map (stepW f)).sum

theorem wind_append (S T : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℤ × ℤ) :
    wind (S ++ T) f = wind S f + wind T f := by
  simp [wind]

/- Signed count of the steps of `S` along the vertical edge on the right of the face `f`. -/
def vcross (S : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℤ × ℤ) : ℤ :=
  (S.map fun e => if (e.1.1 : ℤ) = f.1 + 1 ∧ (e.2.1 : ℤ) = f.1 + 1 ∧ (e.1.2 : ℤ) = f.2 ∧
      (e.2.2 : ℤ) = f.2 + 1 then 1
    else if (e.1.1 : ℤ) = f.1 + 1 ∧ (e.2.1 : ℤ) = f.1 + 1 ∧ (e.1.2 : ℤ) = f.2 + 1 ∧
      (e.2.2 : ℤ) = f.2 then -1 else 0).sum

/- Signed count of the steps of `S` along the horizontal edge on top of the face `f`. -/
def hcross (S : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℤ × ℤ) : ℤ :=
  (S.map fun e => if (e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2 + 1 ∧ (e.1.1 : ℤ) = f.1 ∧
      (e.2.1 : ℤ) = f.1 + 1 then 1
    else if (e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2 + 1 ∧ (e.1.1 : ℤ) = f.1 + 1 ∧
      (e.2.1 : ℤ) = f.1 then -1 else 0).sum

private theorem sum_map_sub {α : Type} (f g : α → ℤ) (l : List α) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum :=
  (l.sum_hom₂ (· - ·) add_sub_add_comm (sub_self _) f g).symm

/- Moving one face to the right changes the winding number by the steps along the edge
between the two faces. -/
theorem wind_sub_right (S : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℤ × ℤ) :
    wind S f - wind S (f.1 + 1, f.2) = vcross S f := by
  unfold wind vcross
  rw [sum_map_sub]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  unfold stepW
  simp only
  split_ifs <;> omega

private def upperW (f : ℤ × ℤ) (c : ℕ × ℕ) : ℤ := if (c.2 : ℤ) = f.2 + 1 ∧ f.1 < c.1 then 1 else 0

/- The signed step along the horizontal edge on top of the face `f`. -/
def hstep (f : ℤ × ℤ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  if (e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2 + 1 ∧ (e.1.1 : ℤ) = f.1 ∧
    (e.2.1 : ℤ) = f.1 + 1 then 1
  else if (e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2 + 1 ∧ (e.1.1 : ℤ) = f.1 + 1 ∧
    (e.2.1 : ℤ) = f.1 then -1 else 0

theorem hcross_eq (S : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℤ × ℤ) :
    hcross S f = (S.map (hstep f)).sum := rfl

private theorem stepW_up (f : ℤ × ℤ) {a b : ℕ × ℕ} (h : GridAdj a b) :
    stepW f (a, b) - stepW (f.1, f.2 + 1) (a, b) = upperW f b - upperW f a - hstep f (a, b) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨f1, f2⟩ := f
  simp only [GridAdj] at h
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> subst h <;>
    simp only [stepW, upperW, hstep, Nat.cast_add, Nat.cast_one, true_and] <;> split_ifs <;> omega

/- A list of steps forms closed chains: telescoping sums vanish. -/
def Closed (S : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  ∀ g : ℕ × ℕ → ℤ, (S.map fun e => g e.2 - g e.1).sum = 0

/- Every step is a unit step. -/
def UnitSteps (S : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop := ∀ e ∈ S, GridAdj e.1 e.2

theorem closed_csteps (l : List (ℕ × ℕ)) : Closed (csteps l) := fun g => csteps_telescope g l

/- Moving one face up changes the winding number of a closed list of unit steps by the steps along
the edge between the two faces. -/
theorem wind_sub_up' {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : Closed S) (hu : UnitSteps S) (f : ℤ × ℤ) :
    wind S f - wind S (f.1, f.2 + 1) = - hcross S f := by
  unfold wind
  rw [hcross_eq, sum_map_sub, List.map_congr_left (fun e he => stepW_up f (hu e he))]
  have ht := hc (upperW f)
  have key : (S.map fun e => upperW f e.2 - upperW f e.1 - hstep f e).sum =
      (S.map fun e => upperW f e.2 - upperW f e.1).sum - (S.map (hstep f)).sum :=
    (sum_map_sub _ _ _).symm
  rw [key, ht]
  ring

/- `wind_sub_up'` for a closed walk. -/
theorem wind_sub_up {l : List (ℕ × ℕ)} (hc : ∀ e ∈ csteps l, GridAdj e.1 e.2) (f : ℤ × ℤ) :
    wind (csteps l) f - wind (csteps l) (f.1, f.2 + 1) = - hcross (csteps l) f :=
  wind_sub_up' (closed_csteps l) hc f

theorem mem_csteps_iff {l : List (ℕ × ℕ)} (hl : l ≠ []) {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ csteps l ↔ ∃ (k : ℕ) (hk : k < l.length),
      e = (l[k], l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  unfold csteps steps
  rw [List.take_one, List.head?_cons, Option.toList_some, List.mem_iff_getElem]
  simp only [List.length_zip, List.length_append, List.length_cons, List.length_nil,
    List.length_tail, List.getElem_zip, List.getElem_tail, Nat.add_sub_cancel]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, by omega, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [List.getElem_append_left (by simp; omega)]
    · rcases Nat.lt_or_ge (k + 1) (rest.length + 1) with h | h
      · rw [List.getElem_append_left (by simpa using h)]
        congr 1
        exact (Nat.mod_eq_of_lt h).symm
      · rw [List.getElem_append_right (by simpa using h)]
        have : k + 1 = rest.length + 1 := by omega
        simp [this]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, by simp at hk ⊢; omega, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [List.getElem_append_left (by simpa using hk)]
    · rcases Nat.lt_or_ge (k + 1) (rest.length + 1) with h | h
      · rw [List.getElem_append_left (by simpa using h)]
        congr 1
        exact (Nat.mod_eq_of_lt h).symm
      · rw [List.getElem_append_right (by simpa using h)]
        have : k + 1 = rest.length + 1 := by simp at hk; omega
        simp [this]

open StatMech.Lattice

/- A grid point as a site of `ℤ²`. -/
def nsite (c : ℕ × ℕ) : Site 2 := ![(c.1 : ℤ), c.2]

/- A simple closed grid walk: at least three distinct points, consecutive points (and the last
and the first) neighbours. -/
structure SimpleLoop (l : List (ℕ × ℕ)) : Prop where
  three : 3 ≤ l.length
  nodup : l.Nodup
  adj : ∀ e ∈ csteps l, GridAdj e.1 e.2

theorem nsite_injective : Function.Injective nsite := by
  intro a b h
  exact Prod.ext (by simpa [nsite] using congrFun h 0) (by simpa [nsite] using congrFun h 1)

private theorem gridAdj_lattice {a b : ℕ × ℕ} (h : GridAdj a b) :
    (hypercubicLattice 2).Adj (nsite a) (nsite b) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [GridAdj] at h
  simp only [nsite, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

theorem succ_of_sub_eq_one {n : ℕ} {i j : Fin n} (h : (i - j).val = 1) :
    i.val = (j.val + 1) % n := by
  rw [Fin.val_sub] at h
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge (n - j.val + i.val) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h
    have : j.val + 1 = n := by omega
    rw [this, Nat.mod_self]; omega
  · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem gridAdj_of_succ {l : List (ℕ × ℕ)} (h : SimpleLoop l) {i j : Fin l.length}
    (hij : i.val = (j.val + 1) % l.length) : GridAdj l[j] l[i] := by
  have hl : l ≠ [] := by intro h'; have := h.three; simp [h'] at this
  have := h.adj _ ((mem_csteps_iff hl).mpr ⟨j.val, j.isLt, rfl⟩)
  simp only at this
  have e : l[(j.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[i.val] := by
    congr 1; exact hij.symm
  rw [e] at this
  exact this

/- The lattice graph of a simple closed walk, as a cycle embedded in `ℤ²`. -/
noncomputable def loopGraph (l : List (ℕ × ℕ)) (h : SimpleLoop l) : PlanarZ2Subgraph where
  V := Fin l.length
  finV := inferInstance
  decV := inferInstance
  G := SimpleGraph.cycleGraph l.length
  emb := ⟨fun i => nsite l[i], fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).mp
    (nsite_injective e))⟩
  isSub := by
    intro i j hij
    rcases SimpleGraph.cycleGraph_adj'.mp hij with h1 | h1
    · exact (gridAdj_lattice (gridAdj_of_succ h (succ_of_sub_eq_one h1))).symm
    · exact gridAdj_lattice (gridAdj_of_succ h (succ_of_sub_eq_one h1))

private theorem nullity_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    nullity (SimpleGraph.cycleGraph n) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hc : (SimpleGraph.cycleGraph (m + 3)).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hdeg := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hdeg
  unfold nullity
  rw [(SimpleGraph.card_connectedComponent_eq_one_iff).mpr hc, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

private theorem sub_eq_one_of_succ {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h : j.val = (i.val + 1) % n) :
    (j - i).val = 1 := by
  rw [Fin.val_sub]
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h
    rw [h, show n - i.val + (i.val + 1) = n +
      1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at h
    rw [h, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega

theorem image_adj_of_step {l : List (ℕ × ℕ)} (h : SimpleLoop l) {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ csteps l) : (imageGraph (loopGraph l h)).Adj (nsite e.1) (nsite e.2) := by
  have hl : l ≠ [] := by intro h'; have := h.three; simp [h'] at this
  obtain ⟨k, hk, rfl⟩ := (mem_csteps_iff hl).mp he
  refine ⟨⟨k, hk⟩, ⟨(k + 1) % l.length, Nat.mod_lt _ (by omega)⟩, ?_, rfl, rfl⟩
  change (SimpleGraph.cycleGraph l.length).Adj _ _
  rw [SimpleGraph.cycleGraph_adj']
  right
  exact sub_eq_one_of_succ (by have := h.three; omega) rfl

/- The case `Fin 2` of `FinVec.etaExpand_eq`. -/
theorem site_eta (f : Site 2) : f = ![f 0, f 1] := (FinVec.etaExpand_eq f).symm

/- Across an edge of the face-region graph of a simple closed walk, its winding number does
not change. -/
theorem wind_eq_of_faceRegion_adj {l : List (ℕ × ℕ)} (h : SimpleLoop l) {f g : Site 2}
    (hfg : (whb_faceRegion (imageGraph (loopGraph l h))).Adj f g) :
    wind (csteps l) (f 0, f 1) = wind (csteps l) (g 0, g 1) := by
  obtain ⟨hlat, hnot⟩ := hfg
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hlat
  -- steps of the walk are edges of the image graph
  have edge (e) (he : e ∈ csteps l) :
      s(nsite e.1, nsite e.2) ∈ (imageGraph (loopGraph l h)).edgeSet :=
    image_adj_of_step h he
  have vzero (a b : ℤ) (hs : s(faceCorner10 a b, faceCorner11 a b) ∉
      (imageGraph (loopGraph l h)).edgeSet) : vcross (csteps l) (a, b) = 0 := by
    unfold vcross
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    split_ifs with h1 h2
    · exfalso; apply hs
      have := edge e he
      convert this using 1
      simp only [faceCorner10, faceCorner11, nsite]
      rw [Sym2.eq_iff]; left
      constructor <;> funext i <;> fin_cases i <;> simp <;> omega
    · exfalso; apply hs
      have := edge e he
      convert this using 1
      simp only [faceCorner10, faceCorner11, nsite]
      rw [Sym2.eq_iff]; right
      constructor <;> funext i <;> fin_cases i <;> simp <;> omega
    · rfl
  have hzero (a b : ℤ) (hs : s(faceCorner01 a b, faceCorner11 a b) ∉
      (imageGraph (loopGraph l h)).edgeSet) : hcross (csteps l) (a, b) = 0 := by
    unfold hcross
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    split_ifs with h1 h2
    · exfalso; apply hs
      have := edge e he
      convert this using 1
      simp only [faceCorner01, faceCorner11, nsite]
      rw [Sym2.eq_iff]; left
      constructor <;> funext i <;> fin_cases i <;> simp <;> omega
    · exfalso; apply hs
      have := edge e he
      convert this using 1
      simp only [faceCorner01, faceCorner11, nsite]
      rw [Sym2.eq_iff]; right
      constructor <;> funext i <;> fin_cases i <;> simp <;> omega
    · rfl
  rw [site_eta f, site_eta g] at hnot
  set a := f 0
  set b := f 1
  rcases (show (g 0 = a + 1 ∧ g 1 = b) ∨ (g 0 = a - 1 ∧ g 1 = b) ∨ (g 0 = a ∧ g 1 = b + 1) ∨
      (g 0 = a ∧ g 1 = b - 1) by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, sharedPrimalEdge_right] at hnot
    have := wind_sub_right (csteps l) (a, b)
    rw [vzero a b hnot] at this
    rw [h0, h1]; simpa using (sub_eq_zero.mp this)
  · rw [h0, h1, sharedPrimalEdge_left] at hnot
    have := wind_sub_right (csteps l) (a - 1, b)
    have e : sharedPrimalEdge ![a, b] ![a - 1, b] =
      s(faceCorner10 (a - 1) b, faceCorner11 (a - 1) b) := by
      rw [sharedPrimalEdge_left]; simp [faceCorner00, faceCorner01, faceCorner10, faceCorner11]
    rw [sharedPrimalEdge_left] at e
    rw [e] at hnot
    rw [vzero (a - 1) b hnot] at this
    rw [h0, h1]; simp at this; linarith
  · rw [h0, h1, sharedPrimalEdge_top] at hnot
    have := wind_sub_up h.adj (a, b)
    rw [hzero a b hnot] at this
    rw [h0, h1]; simpa using (sub_eq_zero.mp (by simpa using this))
  · rw [h0, h1, sharedPrimalEdge_bottom] at hnot
    have := wind_sub_up h.adj (a, b - 1)
    have e : s(faceCorner00 a b, faceCorner10 a b) =
      s(faceCorner01 a (b - 1), faceCorner11 a (b - 1)) := by
      simp [faceCorner00, faceCorner01, faceCorner10, faceCorner11]
    rw [e] at hnot
    rw [hzero a (b - 1) hnot] at this
    rw [h0, h1]; simp at this; linarith

/- A bound on the coordinates of the points of `l`. -/
def bound (l : List (ℕ × ℕ)) : ℕ := (l.map fun c => c.1 + c.2).sum + 1

theorem le_bound {l : List (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ l) : c.1 + c.2 < bound l := by
  unfold bound
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun c : ℕ × ℕ => c.1 + c.2) hc)
  omega

theorem wind_eq_reachable {l : List (ℕ × ℕ)} (h : SimpleLoop l) {f g : Site 2}
    (hr : (whb_faceRegion (imageGraph (loopGraph l h))).Reachable f g) :
    wind (csteps l) (f 0, f 1) = wind (csteps l) (g 0, g 1) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (wind_eq_of_faceRegion_adj h hadj).trans ih

theorem wind_far {l : List (ℕ × ℕ)} {f : Site 2} (hf : (bound l : ℤ) ≤ f 0) :
    wind (csteps l) (f 0, f 1) = 0 := by
  unfold wind
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have h1 := le_bound (mem_csteps he).1
  unfold stepW
  simp only
  split_ifs <;> omega

theorem mem_image_edgeSet {l : List (ℕ × ℕ)} (h : SimpleLoop l) {p q : Site 2}
    (hpq : s(p, q) ∈ (imageGraph (loopGraph l h)).edgeSet) :
    (∃ c ∈ l, p = nsite c) ∧ (∃ c ∈ l, q = nsite c) := by
  rw [SimpleGraph.mem_edgeSet] at hpq
  obtain ⟨x, y, -, hx, hy⟩ := hpq
  exact ⟨⟨_, List.getElem_mem x.isLt, hx.symm⟩, ⟨_, List.getElem_mem y.isLt, hy.symm⟩⟩

/- One end of the shared edge of two adjacent faces is a corner of the first one. -/
theorem sharedPrimalEdge_corners {a b : Site 2} (hab : (hypercubicLattice 2).Adj a b) :
    ∃ p q : Site 2, sharedPrimalEdge a b = s(p, q) ∧ (p 0 = a 0 ∨ p 0 = a 0 + 1) ∧
      (p 1 = a 1 ∨ p 1 = a 1 + 1) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hab
  rw [site_eta a, site_eta b]
  rcases (show (b 0 = a 0 + 1 ∧ b 1 = a 1) ∨ (b 0 = a 0 - 1 ∧ b 1 = a 1) ∨
      (b 0 = a 0 ∧ b 1 = a 1 + 1) ∨ (b 0 = a 0 ∧ b 1 = a 1 - 1) by omega)
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · rw [sharedPrimalEdge_right]; exact ⟨_, _, rfl, by simp [faceCorner10], by simp [faceCorner10]⟩
  · rw [sharedPrimalEdge_left]; exact ⟨_, _, rfl, by simp [faceCorner00], by simp [faceCorner00]⟩
  · rw [sharedPrimalEdge_top]; exact ⟨_, _, rfl, by simp [faceCorner01], by simp [faceCorner01]⟩
  · rw [sharedPrimalEdge_bottom]; exact ⟨_, _, rfl, by simp [faceCorner00], by simp [faceCorner00]⟩

private theorem reachable_of_walk_induce {S : Set (Site 2)} {G : SimpleGraph (Site 2)}
    (lift : ∀ {a b : ↥S}, ((hypercubicLattice 2).induce S).Adj a b → G.Adj a.1 b.1) :
    ∀ {a b : ↥S}, ((hypercubicLattice 2).induce S).Walk a b → G.Reachable a.1 b.1
  | _, _, .nil => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj p => (lift hadj).reachable.trans (reachable_of_walk_induce lift p)

/- Exterior faces are all reachable from the beacon face. -/
theorem exterior_reachable {l : List (ℕ × ℕ)} (h : SimpleLoop l) {f : Site 2}
    (hf : f ∈ exterior 2 (bound l)) :
    (whb_faceRegion (imageGraph (loopGraph l h))).Reachable f (beacon 2 (bound l)) := by
  obtain ⟨p⟩ := exterior_reachable_beacon (bound l) (le_refl 2) f hf
  refine reachable_of_walk_induce (S := exterior 2 (bound l)) ?_ p
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hab' : (hypercubicLattice 2).Adj a b := hab
  refine ⟨hab', ?_⟩
  obtain ⟨p, q, e, hp0, hp1⟩ := sharedPrimalEdge_corners hab'
  change sharedPrimalEdge a b ∉ _
  rw [e]
  intro hmem
  obtain ⟨⟨c, hc, rfl⟩, -⟩ := mem_image_edgeSet h hmem
  have bc := le_bound hc
  rw [mem_exterior] at ha
  obtain ⟨i, hi⟩ := ha
  fin_cases i <;> simp only [nsite, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
    Fin.mk_one, Fin.isValue] at hp0 hp1 hi <;> omega

theorem csteps_eq_ofFn {l : List (ℕ × ℕ)} (hl : l ≠ []) :
    csteps l = List.ofFn fun k : Fin l.length =>
      (l[k.val], l[(k.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hl))) := by
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  refine List.ext_getElem ?_ fun k h1 h2 => ?_
  · simp [csteps, steps]
  · have hk : k < rest.length + 1 := by simpa using h2
    simp only [csteps, steps, List.take_one, List.head?_cons, Option.toList_some,
      List.getElem_zip, List.getElem_tail, List.getElem_ofFn, List.getElem_append, Prod.mk.injEq]
    constructor
    · rw [dite_eq_left (by simpa using hk)]
    · rcases Nat.lt_or_ge (k + 1) (rest.length + 1) with h | h
      · rw [dite_eq_left (by simpa using h)]
        congr 1; exact (Nat.mod_eq_of_lt h).symm
      · rw [dite_eq_right (by simpa using h)]
        have : k + 1 = rest.length + 1 := by omega
        simp [this]

/- In a simple closed walk, no lattice edge carries two steps. -/
theorem csteps_sym_nodup {l : List (ℕ × ℕ)} (h : SimpleLoop l) :
    ((csteps l).map fun e => s(e.1, e.2)).Nodup := by
  have hl : l ≠ [] := by intro h'; have := h.three; simp [h'] at this
  have h3 := h.three
  rw [csteps_eq_ofFn hl, List.map_ofFn, List.nodup_ofFn]
  intro i j hij
  simp only [Function.comp_apply, Sym2.eq_iff] at hij
  have inj := fun {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (e : l[a] = l[b]) =>
    (List.Nodup.getElem_inj_iff h.nodup).mp e
  rcases hij with ⟨e1, -⟩ | ⟨e1, e2⟩
  · exact Fin.ext (inj i.isLt j.isLt e1)
  · have a1 := inj i.isLt (Nat.mod_lt _ (by omega)) e1
    have a2 := inj (Nat.mod_lt _ (by omega)) j.isLt e2
    exfalso
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_ge (j.val + 1) l.length with c1 | c1 <;>
      rcases Nat.lt_or_ge (i.val + 1) l.length with c2 | c2
    · rw [Nat.mod_eq_of_lt c1] at a1; rw [Nat.mod_eq_of_lt c2] at a2; omega
    · rw [Nat.mod_eq_of_lt c1] at a1
      rw [show i.val + 1 = l.length by omega, Nat.mod_self] at a2; omega
    · rw [show j.val + 1 = l.length by omega, Nat.mod_self] at a1
      rw [Nat.mod_eq_of_lt c2] at a2; omega
    · rw [show j.val + 1 = l.length by omega, Nat.mod_self] at a1
      rw [show i.val + 1 = l.length by omega, Nat.mod_self] at a2; omega

theorem sum_single {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hS : (S.map fun e => s(e.1, e.2)).Nodup)
    {E : Sym2 (ℕ × ℕ)} (χ : (ℕ × ℕ) × (ℕ × ℕ) → ℤ) (hχ : ∀ e, s(e.1, e.2) ≠ E → χ e = 0)
    {e0 : (ℕ × ℕ) × (ℕ × ℕ)} (he0 : e0 ∈ S) (hE : s(e0.1, e0.2) = E) : (S.map χ).sum = χ e0 := by
  induction S with
  | nil => simp at he0
  | cons e S ih =>
    rw [List.map_cons, List.nodup_cons] at hS
    rw [List.map_cons, List.sum_cons]
    by_cases he : s(e.1, e.2) = E
    · have : (S.map χ).sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        refine hχ y fun hy' => hS.1 ?_
        rw [he, ← hy']; exact List.mem_map_of_mem hy
      rcases List.mem_cons.mp he0 with rfl | h0
      · rw [this, add_zero]
      · exact absurd (hE ▸ List.mem_map_of_mem h0) (he ▸ hS.1)
    · rw [hχ e he, zero_add]
      rcases List.mem_cons.mp he0 with rfl | h0
      · exact absurd hE he
      · exact ih hS.2 h0

/- **Discrete Jordan theorem.** On the unit faces, the winding number of a simple closed grid walk
is `0` or one fixed value `σ = ±1`. Without crossing the walk, the faces where it vanishes are all
joined to a far face, and those where it does not are joined to each other. -/
theorem jordan {l : List (ℕ × ℕ)} (h : SimpleLoop l) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    (∀ f : Site 2, wind (csteps l) (f 0, f 1) = 0 ∨ wind (csteps l) (f 0, f 1) = σ) ∧
    (∀ f : Site 2, wind (csteps l) (f 0, f 1) = 0 →
      (whb_faceRegion (imageGraph (loopGraph l h))).Reachable f (beacon 2 (bound l))) ∧
    ∀ f g : Site 2, wind (csteps l) (f 0, f 1) ≠ 0 → wind (csteps l) (g 0, g 1) ≠ 0 →
      (whb_faceRegion (imageGraph (loopGraph l h))).Reachable f g := by
  set W := whb_faceRegion (imageGraph (loopGraph l h))
  set B := beacon 2 (bound l)
  have hB : wind (csteps l) (B 0, B 1) = 0 := wind_far (by simp [B, beacon])
  -- at most one finite component
  obtain ⟨eqv⟩ := jed_faithfulDiscreteJordan (loopGraph l h)
  have hnull : nullity (loopGraph l h).G = 1 := nullity_cycleGraph l.length h.three
  have uniq : ∀ c c' : W.ConnectedComponent, c.supp.Finite → c'.supp.Finite → c = c' := by
    intro c c' hc hc'
    have := eqv.injective (a₁ := ⟨c, hc⟩) (a₂ := ⟨c', hc'⟩) (by
      apply Fin.ext; have h1 := (eqv ⟨c, hc⟩).isLt; have h2 := (eqv ⟨c', hc'⟩).isLt
      omega)
    exact congrArg Subtype.val this
  -- a face with nonzero winding has a finite component
  have fin_of_ne : ∀ f : Site 2, wind (csteps l) (f 0, f 1) ≠ 0 →
      (W.connectedComponentMk f).supp.Finite := by
    intro f hf
    refine (box_finite 2 (bound l)).subset fun g hg => ?_
    by_contra hgb
    have hge : g ∈ exterior 2 (bound l) := by rw [exterior_eq_compl_box]; exact hgb
    have r1 : W.Reachable g f := SimpleGraph.ConnectedComponent.exact hg
    have := (wind_eq_reachable h (exterior_reachable h hge)).symm.trans (wind_eq_reachable h r1)
    exact hf (by rw [← this, hB])
  -- a face with zero winding is joined to the beacon
  have reach_of_zero : ∀ f : Site 2, ∀ f0 : Site 2, wind (csteps l) (f0 0, f0 1) ≠ 0 →
      wind (csteps l) (f 0, f 1) = 0 → W.Reachable f B := by
    intro f f0 hf0 hf
    by_cases hfin : (W.connectedComponentMk f).supp.Finite
    · exfalso
      have := uniq _ _ hfin (fin_of_ne f0 hf0)
      have r := SimpleGraph.ConnectedComponent.exact this
      exact hf0 (by rw [← wind_eq_reachable h r, hf])
    · obtain ⟨g, hg, hgb⟩ := Set.not_subset.mp
        (fun hsub => hfin ((box_finite 2 (bound l)).subset hsub))
      have hge : g ∈ exterior 2 (bound l) := by rw [exterior_eq_compl_box]; exact hgb
      exact (SimpleGraph.ConnectedComponent.exact hg).symm.trans (exterior_reachable h hge)
  -- the faces on both sides of the first step have windings differing by one
  have hl : l ≠ [] := by intro h'; have := h.three; simp [h'] at this
  obtain ⟨e0, he0⟩ : ∃ e0, e0 ∈ csteps l := ⟨_, (mem_csteps_iff hl).mpr ⟨0, by
    have := h.three; omega, rfl⟩⟩
  have hadj := h.adj e0 he0
  have hnd := csteps_sym_nodup h
  obtain ⟨f0, g0, hdiff⟩ : ∃ f0 g0 : Site 2,
      wind (csteps l) (f0 0, f0 1) - wind (csteps l) (g0 0, g0 1) = 1 ∨
      wind (csteps l) (f0 0, f0 1) - wind (csteps l) (g0 0, g0 1) = -1 := by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := e0
    simp only [GridAdj] at hadj
    rcases hadj with ⟨rfl, hb | hb⟩ | ⟨rfl, hb | hb⟩
    · -- upward step at abscissa a1
      refine ⟨![(a1 : ℤ) - 1, a2], ![(a1 : ℤ), a2], ?_⟩
      have := wind_sub_right (csteps l) ((a1 : ℤ) - 1, (a2 : ℤ))
      simp only [sub_add_cancel] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this]; left
      unfold vcross
      rw [sum_single hnd _ (E := s((a1, a2), (a1, b2))) _ he0 rfl]
      · simp; omega
      · intro e he; split_ifs with c1 c2
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · rfl
    · -- downward step at abscissa a1
      refine ⟨![(a1 : ℤ) - 1, b2], ![(a1 : ℤ), b2], ?_⟩
      have := wind_sub_right (csteps l) ((a1 : ℤ) - 1, (b2 : ℤ))
      simp only [sub_add_cancel] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this]; right
      unfold vcross
      rw [sum_single hnd _ (E := s((a1, a2), (a1, b2))) _ he0 rfl]
      · simp; omega
      · intro e he; split_ifs with c1 c2
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · rfl
    · -- rightward step at height a2
      refine ⟨![(a1 : ℤ), (a2 : ℤ) - 1], ![(a1 : ℤ), a2], ?_⟩
      have := wind_sub_up h.adj ((a1 : ℤ), (a2 : ℤ) - 1)
      simp only [sub_add_cancel] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this]; right
      rw [hcross_eq, sum_single hnd _ (E := s((a1, a2), (b1, a2))) _ he0 rfl]
      · simp [hstep]; omega
      · intro e he; unfold hstep; split_ifs with c1 c2
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · rfl
    · -- leftward step at height a2
      refine ⟨![(b1 : ℤ), (a2 : ℤ) - 1], ![(b1 : ℤ), a2], ?_⟩
      have := wind_sub_up h.adj ((b1 : ℤ), (a2 : ℤ) - 1)
      simp only [sub_add_cancel] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this]; left
      rw [hcross_eq, sum_single hnd _ (E := s((a1, a2), (b1, a2))) _ he0 rfl]
      · simp [hstep]; omega
      · intro e he; unfold hstep; split_ifs with c1 c2
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · rfl
  -- a face with nonzero winding
  obtain ⟨F, hF⟩ : ∃ F : Site 2, wind (csteps l) (F 0, F 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [hall f0, hall g0] at hdiff
    omega
  have two : ∀ f : Site 2, wind (csteps l) (f 0, f 1) = 0 ∨
      wind (csteps l) (f 0, f 1) = wind (csteps l) (F 0, F 1) := by
    intro f
    by_cases hf : wind (csteps l) (f 0, f 1) = 0
    · exact .inl hf
    · right
      have := uniq _ _ (fin_of_ne f hf) (fin_of_ne F hF)
      exact wind_eq_reachable h (SimpleGraph.ConnectedComponent.exact this)
  refine ⟨wind (csteps l) (F 0, F 1), ?_, two, fun f hf => reach_of_zero f F hF hf,
    fun f g hf hg => SimpleGraph.ConnectedComponent.exact
      (uniq _ _ (fin_of_ne f hf) (fin_of_ne g hg))⟩
  rcases two f0 with h1 | h1 <;> rcases two g0 with h2 | h2 <;> rw [h1, h2] at hdiff <;> omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
