/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ExteriorFaces
public import MathlibExt.GroupTheory.WiegoldNormalRank.PathSurgery
public import MathlibExt.GroupTheory.WiegoldNormalRank.RimTurns

/-!
# Shortening at two named relator rims

A minimum factorization is read with the distinguished exterior traversal inverse to the cut
perimeter. We can rebase each rim independently, reorder the two indicated rims first, apply
neutral-path surgery, and invert the resulting expression without changing its number of factors.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D G : Type*} [DecidableEq D] [Fintype D] [Group G] {n : ℕ}

/-- A labelled capped sphere, with ordered explicit circuits for the distinguished outer
boundary and each relator hole. This data must all refer to the same successor. -/
public structure Capped (p : Equiv.Perm D) (es : List (Band D)) (lab : D → G)
    (inside : List (List D)) (outer : List D) (rims : Fin n → List D) : Prop where
  /-- The listed circuits form a partition of the entire dart type. -/
  listed : FaceList (inside ++ outer :: (List.finRange n).map rims)
  /-- Each listed circuit traverses this map in its positive direction. -/
  successor : facePerm (inside ++ outer :: (List.finRange n).map rims) = p
  /-- No dart is paired twice. -/
  pairs : Separate es
  /-- The two labels on each edge are inverse. -/
  inverse : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1
  /-- Isolated marks carry no word. -/
  gap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1
  /-- The entire capped map is connected. -/
  connected : (sew (disks p) es).cc = ⊤
  /-- One cap is distinguished and the other `n` are relator caps. -/
  euler : cycleQuotientCount (pairing es * p) + inside.length + n = es.length + 1
  /-- Every interior face is flat; no such assumption is made about relator caps. -/
  flat : ∀ f ∈ inside, wordValue lab f = 1

/-- On the specified capped map the two based rim words may be shortened, even when they
are nonadjacent in the original factorization. The resulting expression is oriented for the
outer face itself, not its inverse. -/
public theorem Capped.shorten [Nonempty D] {p : Equiv.Perm D} {es : List (Band D)} {lab : D → G}
    {inside : List (List D)} {outer : List D} {rims : Fin n → List D}
    (H : Capped p es lab inside outer rims) (w w₀ : G) (hw : IsConj w w₀) (i j : Fin n) (ne : i ≠ j)
    (a b : D) (ha : ∃ x u, rims i = x :: u ∧ p a = x) (hb : ∃ y v, rims j = y :: v ∧ p b = y)
    (path : NeutralPath p es lab a b) (k l : ℤ) (hi : wordValue lab (rims i) = w₀ ^ k)
    (hj : wordValue lab (rims j) = w₀ ^ l)
    (hr : ∀ t, ∃ z : ℤ, IsConj (w ^ z) (wordValue lab (rims t))) :
    ∃ ds : List (ConjugateFactor G), ds.length < n ∧
      (ds.map (factorValue w)).prod = wordValue lab outer := by
  let indices := List.finRange n
  let rem := (indices.erase i).erase j
  have pi := List.perm_cons_erase (List.mem_finRange i)
  have pj := List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr (List.mem_finRange j))
  have ij : indices.Perm (i :: j :: rem) := pi.trans (pj.cons i)
  let fs := inside ++ outer :: indices.map rims
  let tail := inside ++ outer :: rem.map rims
  have perm : fs.Perm (rims i :: rims j :: tail) := by
    let pre := inside ++ [outer]
    have h₁ := (ij.map rims).append_left pre
    have h₂ : (pre ++ rims i :: rims j :: rem.map rims).Perm
        (rims i :: rims j :: (pre ++ rem.map rims)) :=
      List.perm_middle.trans (List.perm_middle.cons _)
    simpa only [pre, fs, tail, List.append_assoc, List.singleton_append] using h₁.trans h₂
  obtain ⟨x, u, hx, px⟩ := ha
  obtain ⟨y, v, hy, py⟩ := hb
  have F := H.listed.perm perm
  have eq : facePerm (rims i :: rims j :: tail) = p :=
    (facePerm_perm H.listed.nodup perm).symm.trans H.successor
  have cnt := ij.length_eq
  simp only [indices, List.length_finRange, List.length_cons] at cnt
  have euler := H.euler
  obtain ⟨cs, hlen, he⟩ := shorten_along_neutral_path w w₀ hw k l x y u v inside outer
    (rem.map rims) es lab _ (by rw [hx, hy]) F H.pairs H.inverse H.gap (eq ▸ H.connected) (by
      rw [eq]; simp only [tail, List.length_cons, List.length_append, List.length_map]; omega) (by
      rw [eq, ← px, ← py]; simpa using path) (hx ▸ hi) (hy ▸ hj) H.flat
    (fun g hm ↦ by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm; exact hr t)
  obtain ⟨ds, hd, hd'⟩ := inverse_factorization w cs
  refine ⟨ds, by simp only [List.length_map] at hlen; omega, ?_⟩
  rw [hd', he, inv_inv]

/-- The successor of the incoming last dart is the head of the indicated based rim. -/
public theorem Capped.based {p : Equiv.Perm D} {es : List (Band D)} {lab : D → G}
    {inside : List (List D)} {outer : List D} {rims : Fin n → List D}
    (H : Capped p es lab inside outer rims) (i : Fin n) (a : D)
    (ha : ∀ h : rims i ≠ [], (rims i).getLast h = a) : ∃ x u, rims i = x :: u ∧ p a = x := by
  have hm : rims i ∈ inside ++ outer :: (List.finRange n).map rims :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i)))
  have ne := H.listed.nonempty _ hm
  obtain ⟨x, u, he⟩ := List.exists_cons_of_ne_nil ne
  refine ⟨x, u, he, ?_⟩
  rw [← ha ne, ← H.successor, facePerm_on H.listed.nodup hm (List.getLast_mem ne)]
  simp [he]

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
