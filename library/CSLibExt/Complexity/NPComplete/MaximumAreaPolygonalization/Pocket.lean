/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalizationDefs
public import CSLibExt.Algorithms.Lean.Geometry.SurfaceMesh
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polygon edges in traversal order

Write the cyclic edges as a list so we can cut the boundary at two specified
vertices. On lists of distinct vertices, the closed-segment condition below
agrees with the indexed definition of a simple polygon when there are at
least three vertices.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

open MathlibExt.Geometry.SegmentVisibilityShared
open Cslib.Algorithms.Lean.Geometry.SurfaceMesh (directedEdgesOfFace)

local notation "V" => ℝ × ℝ
local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

/-- Directed edges from `a` through the list `l` to `b`, including both end steps. -/
def path (a : V) : List (V) → (V) → List (D)
  | [], b => [(a, b)]
  | c :: l, b => (a, c) :: path c l b

/-- Consecutive pairs, including the return to the starting vertex. -/
abbrev edges (l : List (V)) := directedEdgesOfFace l

/-- Contribution of a directed edge to twice the signed area. -/
def term (e : D) : ℝ := e.1.1 * e.2.2 - e.1.2 * e.2.1

/-- Sum of shoelace terms over the directed edges in `es`. -/
def total (es : List (D)) := (es.map term).sum

/-- Two edges coincide up to reversal or meet only at common endpoints. -/
def Fits (e f : D) : Prop :=
  e = f ∨ e = f.swap ∨ ∀ z ∈ segment ℝ e.1 e.2, z ∈ segment ℝ f.1 f.2 →
    (z = e.1 ∨ z = e.2) ∧ (z = f.1 ∨ z = f.2)

/-- Every two edges in the list satisfy `Fits`. -/
def Clear (es : List (D)) := ∀ e ∈ es, ∀ f ∈ es, Fits e f

variable {e f : D} {es fs : List (D)}

/-- Exchanging two compatible edges preserves compatibility. -/
theorem Fits.symm (h : Fits e f) : Fits f e := by
  rcases h with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr fun z hz hw => (h z hw hz).symm)

private theorem swap_fits (h : Fits e f) : Fits e.swap f.swap := by
  rcases h with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    intro z hz hw
    rw [Prod.fst_swap, Prod.snd_swap, segment_symm] at hz hw
    exact ⟨(h z hz hw).1.symm, (h z hz hw).2.symm⟩

/-- Retaining any collection of the edges preserves the intersection condition. -/
theorem Clear.subset (h : Clear es) (hs : fs ⊆ es) : Clear fs :=
  fun e he f hf => h e (hs he) f (hs hf)

/-- Adjoin one compatible edge to a clear list. -/
theorem Clear.cons (h : Clear es) (he : ∀ f ∈ es, Fits e f) : Clear (e :: es) := by
  intro x hx y hy
  rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
  · exact Or.inl rfl
  · exact he _ hy'
  · exact (he _ hx').symm
  · exact h _ hx' _ hy'

/-- The cyclic edges of a nonempty list are the path back to its head. -/
theorem edges_cons (a : V) (l : List (V)) : edges (a :: l) = path a l a := by
  have aux (b c : V) (s : List (V)) : (b :: s).zip (s ++ [c]) = path b s c := by
    induction s generalizing b with
    | nil => rfl
    | cons d s ih => simp [path, ih]
  simp [edges, directedEdgesOfFace, aux]

/-- Cutting at a specified intermediate vertex splits the edge list in order. -/
theorem path_split (a b c : V) (l r : List (V)) :
    path a (l ++ b :: r) c = path a l b ++ path b r c := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [path, ih]

/-- Both endpoints of a path edge occur on the path. -/
theorem ends {a b : V} {l : List (V)} (h : e ∈ path a l b) :
    e.1 ∈ a :: b :: l ∧ e.2 ∈ a :: b :: l := by
  induction l generalizing a with
  | nil =>
    simp [path] at h
    simp [h]
  | cons c l ih =>
    rw [path] at h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.mem_cons] at this ⊢
      tauto

/-- A rotation of the vertices permutes the cyclic edges. -/
theorem rotate (l : List (V)) (k : ℕ) :
    (edges (l.rotate k)).Perm (edges l) := by
  unfold edges directedEdgesOfFace
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith,
    show (l.rotate k).rotate 1 = (l.rotate 1).rotate k by
      rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm],
    ← List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate _ _).symm]
  exact List.rotate_perm _ _

private theorem reverse_path (a b : V) (l : List (V)) :
    path b l.reverse a = (path a l b).reverse.map Prod.swap := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => rw [List.reverse_cons, path_split, ih, path, path]; simp

private theorem swap_total (l : List (D)) : total (l.map Prod.swap) = -total l := by
  induction l with
  | nil => simp [total]
  | cons e es ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold term
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring

/-- Reversing a traversal about its first vertex preserves the intersection
condition and negates the shoelace sum. -/
theorem reverse {a : V} {l : List (V)} (h : Clear (edges (a :: l))) :
    Clear (edges (a :: l.reverse)) ∧
      total (edges (a :: l.reverse)) = -total (edges (a :: l)) := by
  rw [edges_cons] at h
  rw [edges_cons, edges_cons, reverse_path]
  constructor
  · intro e he f hf
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
    obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hf
    exact swap_fits (h e (List.mem_reverse.mp he') f (List.mem_reverse.mp hf'))
  · rw [swap_total]
    simp [total]

variable {n : ℕ} {v : Fin n → V}

private theorem indexed (v : Fin n → V) (hn : 3 ≤ n) :
    edges (List.ofFn v) = List.ofFn fun i => (v i, v (finRotate n i)) := by
  obtain _ | _ | n := n
  · omega
  · omega
  apply List.ext_getElem (by simp [edges, directedEdgesOfFace])
  intro i hi hj
  simp only [edges, directedEdgesOfFace, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn]
  congr 2
  apply Fin.ext
  simp [finRotate_apply, Fin.val_add]

private theorem distinct (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ i ∧ finRotate n (finRotate n i) ≠ i := by
  cases n with
  | zero => omega
  | succ k =>
    have h := coe_finRotate i
    have h' := coe_finRotate (finRotate _ i)
    have h₁ : (finRotate _ i).val = if i.val = k then 0 else i.val + 1 := by
      simpa only [Fin.ext_iff, Fin.val_last] using h
    have h₂ : (finRotate _ (finRotate _ i)).val =
        if (finRotate _ i).val = k then 0 else (finRotate _ i).val + 1 := by
      simpa only [Fin.ext_iff, Fin.val_last] using h'
    constructor <;> apply Fin.ne_of_val_ne <;> split_ifs at h₁ h₂ <;> omega

/-- For an injective enumeration of at least three points, the cyclic list
condition is exactly the closed-edge definition of simplicity. -/
theorem simple (hn : 3 ≤ n) (hv : Function.Injective v) :
    IsSimplePolygon v ↔ Clear (edges (List.ofFn v)) := by
  rw [indexed _ hn]
  constructor
  · rintro ⟨_, _, h⟩ e he f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    by_cases hij : i = j
    · subst j; exact Or.inl rfl
    right; right
    intro z hz hw
    have hz' : z ∈ edge v i ∩ edge v j := ⟨hz, hw⟩
    obtain ⟨h₁, h₂, h₃⟩ := h i j hij
    by_cases hji : j = finRotate n i
    · rw [h₁ hji, Set.mem_singleton_iff] at hz'
      exact ⟨Or.inr (by rw [hz', hji]), Or.inl hz'⟩
    by_cases hij' : i = finRotate n j
    · rw [h₂ hij', Set.mem_singleton_iff] at hz'
      exact ⟨Or.inl hz', Or.inr (by rw [hz', hij'])⟩
    exact (Set.disjoint_left.mp (h₃ hji hij') hz hw).elim
  · intro h
    refine ⟨hn, fun i hi => (distinct hn i).1 (hv hi.symm), ?_⟩
    intro i j hij
    have hm (i : Fin n) : (v i, v (finRotate n i)) ∈
        List.ofFn (fun k => (v k, v (finRotate n k))) := List.mem_ofFn.mpr ⟨i, rfl⟩
    have aux (z : V) (hz : z ∈ edge v i ∩ edge v j) :
        (j = finRotate n i ∧ z = v j) ∨ (i = finRotate n j ∧ z = v i) := by
      rcases h _ (hm i) _ (hm j) with he | he | he
      · exact (hij (hv (congrArg Prod.fst he))).elim
      · have h₁ : i = finRotate n j := hv (congrArg Prod.fst he)
        have h₂ : finRotate n i = j := hv (congrArg Prod.snd he)
        exact ((distinct hn i).2 (by rw [h₂, ← h₁])).elim
      rcases he z hz.1 hz.2 with ⟨ha | ha, hb | hb⟩
      · exact (hij (hv (ha.symm.trans hb))).elim
      · exact Or.inr ⟨hv (ha.symm.trans hb), ha⟩
      · exact Or.inl ⟨hv (hb.symm.trans ha), hb⟩
      · exact (hij ((finRotate n).injective (hv (ha.symm.trans hb)))).elim
    refine ⟨?_, ?_, ?_⟩
    · intro hj
      apply Set.Subset.antisymm
      · intro z hz
        rcases aux z hz with h' | ⟨hi, _⟩
        · exact h'.2
        · exact ((distinct hn i).2 (by rw [← hj, ← hi])).elim
      · rw [Set.singleton_subset_iff]
        exact ⟨by rw [hj]; exact right_mem_segment .., left_mem_segment ..⟩
    · intro hi
      apply Set.Subset.antisymm
      · intro z hz
        rcases aux z hz with ⟨hj, _⟩ | h'
        · exact ((distinct hn i).2 (by rw [← hj, ← hi])).elim
        · exact h'.2
      · rw [Set.singleton_subset_iff]
        exact ⟨left_mem_segment .., by rw [hi]; exact right_mem_segment ..⟩
    · intro hj hi
      exact Set.disjoint_left.mpr fun z hz hw =>
        (aux z ⟨hz, hw⟩).elim (fun h' => hj h'.1) (fun h' => hi h'.1)

/-- For at least three vertices the sum along the cyclic list is the indexed
shoelace sum with the successor given by `finRotate`. -/
theorem shoelace (hn : 3 ≤ n) (v : Fin n → V) :
    total (edges (List.ofFn v)) = ∑ i, term (v i, v (finRotate n i)) := by
  rw [indexed _ hn, total, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem permute {l : List (V)} (h : l.Perm (List.ofFn v))
    (hv : Function.Injective v) : ∃ σ : Equiv.Perm (Fin n), l = List.ofFn (v ∘ σ) := by
  have hl : l.length = n := h.length_eq.trans List.length_ofFn
  have hd := h.symm.nodup (List.nodup_ofFn.mpr hv)
  have hm (i : Fin n) : ∃ j, v j = l[i.val]'(hl.symm ▸ i.isLt) :=
    List.mem_ofFn.mp (h.mem_iff.mp (List.getElem_mem _))
  choose f hf using hm
  have hi : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hd.getElem_inj_iff.mp ((hf i).symm.trans ((congrArg v hij).trans (hf j)))
  refine ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, ?_⟩
  apply List.ext_getElem (by simp [hl])
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  exact (hf ⟨i, hl ▸ h₁⟩).symm

/-- For an injective enumeration of at least three points, an indexed simple
polygon of absolute twice area at least `t` exists exactly when a permutation
of the vertex list has clear edges and satisfies the same bound. -/
theorem order_iff (v : Fin n → V) (hn : 3 ≤ n) (hv : Function.Injective v) (t : ℝ) :
    (∃ σ : Equiv.Perm (Fin n), IsSimplePolygon (v ∘ σ) ∧
      t ≤ |∑ i, term (v (σ i), v (σ (finRotate n i)))|) ↔
    ∃ l, l.Perm (List.ofFn v) ∧ Clear (edges l) ∧ t ≤ |total (edges l)| := by
  constructor
  · rintro ⟨σ, hs, ht⟩
    refine ⟨_, σ.ofFn_comp_perm v, (simple hn (hv.comp σ.injective)).mp hs, ?_⟩
    rw [shoelace hn]
    exact ht
  · rintro ⟨l, hp, hs, ht⟩
    obtain ⟨σ, rfl⟩ := permute hp hv
    rw [shoelace hn] at ht
    exact ⟨σ, (simple hn (hv.comp σ.injective)).mpr hs, ht⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary
