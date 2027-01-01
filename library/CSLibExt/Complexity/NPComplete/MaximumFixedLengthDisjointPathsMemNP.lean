/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP

A certificate lists just the internal vertices of each path, in order. The verifier works on the
decoded instance and certificate. It checks that the instance is well formed, that there is one row
for each path asked for, that the rows are distinct and their concatenation has no repetitions, and
that each row, with the source prepended and the target appended, is a path with the required number
of edges. At most one row of an accepted certificate is empty: it represents the single edge from
the source to the target.

Every entry of an accepted certificate is the source or an endpoint of an input edge. So a
yes-instance has an accepted certificate whose encoded length is at most quadratic in the length of
the canonical encoding of the instance, even with a binary vertex count and arbitrarily many
isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

private abbrev Inst := MaximumFixedLengthDisjointPathsInstance
private abbrev Rows := List (List ℕ)

private def Link (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private def Row (i : Inst) (r : List ℕ) : Prop :=
  r.length + 1 = i.2.2.2.2.2 ∧ (∀ v ∈ r, v < i.1) ∧
    (i.2.2.1 :: (r ++ [i.2.2.2.1])).Nodup ∧
    (i.2.2.1 :: (r ++ [i.2.2.2.1])).IsChain (Link i.2.1)

private def Valid (i : Inst) (c : Rows) : Prop :=
  c.length = i.2.2.2.2.1 ∧ (∀ r ∈ c, Row i r) ∧ c.flatten.Nodup ∧ c.Nodup

/-! ### Walks and rows -/

private theorem link_iff {i : Inst} (a b : Fin i.1) :
    Link i.2.1 a.val b.val ↔ (Graph i).Adj a b := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Link,
    ne_eq, Fin.val_inj]

private def inside {i : Inst} {s t : Fin i.1} (p : (Graph i).Walk s t) : List ℕ :=
  p.support.tail.dropLast.map Fin.val

private theorem support_split {i : Inst} {s t : Fin i.1} (p : (Graph i).Walk s t)
    (hp : 0 < p.length) : p.support.map Fin.val = s.val :: (inside p ++ [t.val]) := by
  have ht : p.support.tail ≠ [] := by
    rw [← List.length_pos_iff, List.length_tail, p.length_support]
    omega
  have h := List.dropLast_append_getLast ht
  rw [List.getLast_tail, p.getLast_support] at h
  have hs := List.cons_head_tail p.support_ne_nil
  rw [p.head_support] at hs
  have he : s :: (p.support.tail.dropLast ++ [t]) = p.support := by rw [h, hs]
  simpa [inside] using congrArg (List.map Fin.val) he.symm

private theorem valid_of_paths {i : Inst} (hw : WellFormed i)
    (hf : MaximumFixedLengthDisjointPathsFeasible i) : ∃ c, Valid i c := by
  obtain ⟨hs, ht, P, hinj, hp, hd⟩ := hf
  have hsplit (a) := support_split (P a) (by rw [(hp a).2]; exact hw.2.2.2.2.2.2.1)
  refine ⟨List.ofFn fun a => inside (P a), List.length_ofFn, ?_,
    List.nodup_flatten.mpr ⟨?_, List.pairwise_ofFn.mpr fun a b hab =>
      List.disjoint_map Fin.val_injective (hd hab.ne)⟩,
    List.nodup_ofFn.mpr fun a b hab => hinj (SimpleGraph.Walk.ext_support
      (List.map_injective_iff.mpr Fin.val_injective (by rw [hsplit a, hsplit b, hab])))⟩
  · intro r hr
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hl := congrArg List.length (hsplit a)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil, (hp a).2] at hl
      omega
    · intro v hv
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv
      exact b.isLt
    · rw [← hsplit a]
      exact (hp a).1.support_nodup.map Fin.val_injective
    · rw [← hsplit a, List.isChain_map]
      exact (P a).isChain_adj_support.imp fun _ _ h => (link_iff (i := i) _ _).mpr h
  · intro r hr
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    exact ((hp a).1.support_nodup.tail.sublist (List.dropLast_sublist _)).map Fin.val_injective

private theorem walk_of_row {i : Inst} (hs : i.2.2.1 < i.1) (ht : i.2.2.2.1 < i.1)
    {r : List ℕ} (hr : Row i r) :
    ∃ p : (Graph i).Walk ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩,
      p.IsPath ∧ p.length = i.2.2.2.2.2 ∧ inside p = r := by
  let s : Fin i.1 := ⟨_, hs⟩
  let t : Fin i.1 := ⟨_, ht⟩
  let vs := r.pmap (fun a (h : a < i.1) => (⟨a, h⟩ : Fin i.1)) hr.2.1
  have hv : vs.map Fin.val = r := by simp [vs, List.map_pmap]
  let l := s :: (vs ++ [t])
  have hl : l.map Fin.val = i.2.2.1 :: (r ++ [i.2.2.2.1]) := by simp [l, s, t, hv]
  have hc := hr.2.2.2
  rw [← hl, List.isChain_map] at hc
  have ha : l.IsChain (Graph i).Adj := hc.imp fun _ _ h => (link_iff (i := i) _ _).mp h
  have hn : l ≠ [] := List.cons_ne_nil _ _
  have he : l.getLast hn = t := by simp [l]
  let p := (SimpleGraph.Walk.ofSupport l hn ha).copy (show l.head hn = s from rfl) he
  have hp : p.support = l := by simp [p]
  refine ⟨p, SimpleGraph.Walk.IsPath.mk' ?_, ?_, ?_⟩
  · rw [hp]
    apply List.Nodup.of_map Fin.val
    rw [hl]
    exact hr.2.2.1
  · have h := congrArg List.length hl
    rw [List.length_map, ← hp, p.length_support] at h
    simpa [hr.1] using h
  · simp [inside, hp, l, hv]

private theorem paths_of_valid {i : Inst} (hw : WellFormed i) {c : Rows} (hc : Valid i c) :
    MaximumFixedLengthDisjointPathsFeasible i := by
  let f : Fin i.2.2.2.2.1 → Fin c.length := Fin.cast hc.1.symm
  choose P hp using fun a => walk_of_row hw.2.1 hw.2.2.1 (hc.2.1 _ (c.get_mem (f a)))
  have hinj {a b} (h : inside (P a) = inside (P b)) : a = b := by
    rw [(hp a).2.2, (hp b).2.2] at h
    exact Fin.cast_injective _ (hc.2.2.2.injective_get h)
  refine ⟨_, _, P, fun a b h => hinj (congrArg inside h), fun a => ⟨(hp a).1, (hp a).2.1⟩,
    fun a b h => List.Disjoint.of_map (f := Fin.val) (?_ : (inside (P a)).Disjoint (inside (P b)))⟩
  have hne := mt hinj h
  rw [(hp a).2.2, (hp b).2.2] at hne ⊢
  exact (List.nodup_flatten.mp hc.2.2.1).2.forall (c.get_mem _) (c.get_mem _) hne

/-! ### Size in bits -/

private theorem row_subset {i : Inst} {r : List ℕ} (h : Row i r) :
    r ⊆ i.2.2.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
  let vs := i.2.2.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
  have hall := h.2.2.2.induction (· ∈ vs) _ (by
    intro a b hab _
    apply List.mem_cons_of_mem
    rcases hab.2 with he | he
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), he, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(b, a), he, rfl⟩))
    (fun _ => List.mem_cons_self)
  intro v hv
  exact hall v (List.mem_cons_of_mem _ (List.mem_append_left _ hv))

private theorem length_rows (c : Rows) :
    (bitEncode c).length = 2 * (bitEncode c.flatten).length + c.length ∧
      c.length ≤ c.flatten.length + c.count [] := by
  induction c with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons r c ih =>
    rw [length_bitEncode_cons, List.flatten_cons, PolyRaw.encode_append, List.count_cons]
    cases r <;> simp [-List.length_flatten] <;> omega

private theorem short {i : Inst} {c : Rows} (hc : Valid i c) : (bitEncode c).length ≤
    2 * (2 * (bitEncode i).length + 1) ^ 2 + 2 * (bitEncode i).length + 2 := by
  have sub : c.flatten ⊆ i.2.2.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := List.mem_flatten.mp hv
    exact row_subset (hc.2.1 r hr) hvr
  have hf := (hc.2.2.1.subperm sub).length_le
  have hE := length_le_length_bitEncode i.2.1
  have hi := length_bitEncode_prod i
  have hi' := length_bitEncode_prod i.2
  have hv : (bitEncode c.flatten).length ≤ _ := length_bitEncode_list_le (m := (bitEncode i).length)
    fun v hv => by
      obtain ⟨r, hr, hvr⟩ := List.mem_flatten.mp hv
      have h := Nat.size_le_size ((hc.2.1 r hr).2.1 v hvr).le
      rw [← BinaryNatEncoding.length_bitEncode, ← BinaryNatEncoding.length_bitEncode] at h
      omega
  obtain ⟨he, hl⟩ := length_rows c
  have h₁ := List.nodup_iff_count_le_one.mp hc.2.2.2 []
  simp only [List.length_cons, List.length_append, List.length_map] at hf
  have hm := Nat.mul_le_mul_right (2 * (bitEncode i).length + 1)
    (show c.flatten.length ≤ 2 * (bitEncode i).length + 1 by omega)
  rw [pow_two]
  omega

/-! ### The verifier -/

private theorem zip_steps (E : List (ℕ × ℕ)) (s t : ℕ) (r : List ℕ) :
    (∀ p ∈ (s :: r).zip (r ++ [t]), Link E p.1 p.2) ↔ (s :: (r ++ [t])).IsChain (Link E) := by
  induction r generalizing s with
  | nil => simp
  | cons a r ih =>
    rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, List.isChain_cons_cons, ih]

attribute [local fun_prop] PolyRaw.zip in
open Classical in
private theorem polyRaw_check :
    PolyRaw fun z : Inst × Rows => decide (WellFormed z.1 ∧ Valid z.1 z.2) := by
  simp only [WellFormed, Valid, Row, ← zip_steps]
  simp only [Link, ne_eq, ← not_lt, ← List.dedup_eq_self, List.decide_forall_mem,
    Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumFixedLengthDisjointPaths_mem_NP :
    maximumFixedLengthDisjointPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := Inst) (β := Rows) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ MaximumFixedLengthDisjointPathsFeasible i) (fun x => ?_)
    polyRaw_check (fun i c h => ?_)
    (2 * (2 * Polynomial.X + 1) ^ 2 + 2 * Polynomial.X + 2) (fun i ⟨hw, hf⟩ => ?_)
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := Inst) x <;> simp [maximumFixedLengthDisjointPathsDec, h]
  · obtain ⟨hw, hc⟩ := of_decide_eq_true h
    exact ⟨hw, paths_of_valid hw hc⟩
  · obtain ⟨c, hc⟩ := valid_of_paths hw hf
    exact ⟨c, decide_eq_true ⟨hw, hc⟩, by simpa using short hc⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
