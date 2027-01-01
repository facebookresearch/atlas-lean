/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# From feedback sets of subdivided fans to vertex covers

Each disk has a center, four arms, three joints between consecutive arms and one port per
joint. Double the joint-to-port links and the links joining different disks. Every link,
including each copy of a doubled link, gets its own subdivision vertex.

Charge a deleted subdivision vertex to the first endpoint of its link. A pair of surviving
endpoints then retains every path through a middle vertex between them. The three doubled
links in a disk cost at least three deletions. A disk with any charged port costs at least
four: either its joint was charged too or the center or a neighboring arm was charged.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan

open SimpleGraph Finset Sum

variable {V E : Type}

/-- The two assigned ports of each edge, each specified by a disk and a port index. -/
public abbrev Wiring (V E : Type) := E → (V × Fin 3) × (V × Fin 3)

/-- Disk and local number of a site before subdivision. -/
public abbrev Site (V : Type) := V × Fin 11

/-- A separate middle vertex for each internal link and each copy of each external link. -/
public abbrev Middle (V E : Type) := (V × Fin 16) ⊕ (E × Bool)

/-- The vertices of the fully subdivided graph. -/
public abbrev Vertex (V E : Type) := Site V ⊕ Middle V E

/-- The joints are sites 5 through 7. -/
@[expose] public def joint (i : Fin 3) : Fin 11 := ⟨i.val + 5, by omega⟩

/-- The ports are sites 8 through 10. -/
@[expose] public def port (i : Fin 3) : Fin 11 := ⟨i.val + 8, by omega⟩

/-- The local endpoints of the four spokes, six arm-to-joint links and six port links. -/
@[expose] public def internal (k : Fin 16) : Fin 11 × Fin 11 :=
  if h : k.val < 4 then (0, ⟨k.val + 1, by omega⟩)
  else if h' : k.val < 10 then
    (⟨(k.val - 3) / 2 + 1, by omega⟩, ⟨(k.val - 4) / 2 + 5, by omega⟩)
  else (⟨(k.val - 10) / 2 + 5, by omega⟩, ⟨(k.val - 10) / 2 + 8, by omega⟩)

/-- The two sites joined through the given middle vertex. -/
@[expose] public def ends (w : Wiring V E) : Middle V E → Site V × Site V
  | inl (v, k) => ((v, (internal k).1), (v, (internal k).2))
  | inr (e, _) => (((w e).1.1, port (w e).1.2), ((w e).2.1, port (w e).2.2))

/-- The incidence graph of sites and individual links, with one disk per source vertex. -/
@[expose] public def graph (w : Wiring V E) : SimpleGraph (Vertex V E) where
  Adj
    | inl s, inr m | inr m, inl s => s = (ends w m).1 ∨ s = (ends w m).2
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) <;> exact id⟩
  loopless := ⟨by rintro (a | a) <;> exact id⟩

private def charge (w : Wiring V E) : Vertex V E → Site V
  | inl s => s
  | inr m => (ends w m).1

section Extraction

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {w : Wiring V E} {D : Finset (Vertex V E)}

private def keep (x : Vertex V E) (h : charge w x ∉ D.image (charge w)) :
    (↑Dᶜ : Set (Vertex V E)) :=
  ⟨x, mem_compl.mpr fun hx => h (mem_image.mpr ⟨x, hx, rfl⟩)⟩

private theorem doubled (h : ((graph w).induce (↑Dᶜ : Set (Vertex V E))).IsAcyclic)
    {a b : Site V} {x y : Middle V E} (hab : a ≠ b) (hxy : x ≠ y)
    (hx : ends w x = (a, b)) (hy : ends w y = (a, b)) :
    a ∈ D.image (charge w) ∨ b ∈ D.image (charge w) := by
  by_contra! h'
  let A := keep (w := w) (D := D) (inl a) h'.1
  let B := keep (w := w) (D := D) (inl b) h'.2
  let X := keep (w := w) (D := D) (inr x) (by simp [charge, hx, h'.1])
  let Y := keep (w := w) (D := D) (inr y) (by simp [charge, hy, h'.1])
  let G := (graph w).induce (↑Dᶜ : Set (Vertex V E))
  have ax : G.Adj A X := Or.inl (by rw [hx])
  have bx : G.Adj B X := Or.inr (by rw [hx])
  have ay : G.Adj A Y := Or.inl (by rw [hy])
  have by' : G.Adj B Y := Or.inr (by rw [hy])
  let p : G.Walk A A := .cons ax (.cons bx.symm (.cons by' (.cons ay.symm .nil)))
  apply h p
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  refine ⟨?_, by simp [p]⟩
  change [X, B, Y, A].Nodup
  simp [A, B, X, Y, keep, hab.symm, hxy]

private theorem sector (h : ((graph w).induce (↑Dᶜ : Set (Vertex V E))).IsAcyclic)
    {c a u b : Site V} {x y z t : Middle V E}
    (hs : [c, a, u, b].Nodup) (hm : [x, y, z, t].Nodup)
    (hx : ends w x = (c, a)) (hy : ends w y = (a, u))
    (hz : ends w z = (b, u)) (ht : ends w t = (c, b)) :
    c ∈ D.image (charge w) ∨ a ∈ D.image (charge w) ∨
      u ∈ D.image (charge w) ∨ b ∈ D.image (charge w) := by
  by_contra! h'
  obtain ⟨hc, ha, hu, hb⟩ := h'
  let C := keep (w := w) (D := D) (inl c) hc
  let A := keep (w := w) (D := D) (inl a) ha
  let U := keep (w := w) (D := D) (inl u) hu
  let B := keep (w := w) (D := D) (inl b) hb
  let X := keep (w := w) (D := D) (inr x) (by simp [charge, hx, hc])
  let Y := keep (w := w) (D := D) (inr y) (by simp [charge, hy, ha])
  let Z := keep (w := w) (D := D) (inr z) (by simp [charge, hz, hb])
  let T := keep (w := w) (D := D) (inr t) (by simp [charge, ht, hc])
  let G := (graph w).induce (↑Dᶜ : Set (Vertex V E))
  have cx : G.Adj C X := Or.inl (by rw [hx])
  have ax : G.Adj A X := Or.inr (by rw [hx])
  have ay : G.Adj A Y := Or.inl (by rw [hy])
  have uy : G.Adj U Y := Or.inr (by rw [hy])
  have bz : G.Adj B Z := Or.inl (by rw [hz])
  have uz : G.Adj U Z := Or.inr (by rw [hz])
  have ct : G.Adj C T := Or.inl (by rw [ht])
  have bt : G.Adj B T := Or.inr (by rw [ht])
  let p : G.Walk C C := .cons cx (.cons ax.symm (.cons ay (.cons uy.symm
    (.cons uz (.cons bz.symm (.cons bt (.cons ct.symm .nil)))))))
  apply h p
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  refine ⟨?_, by simp [p]⟩
  change [X, A, Y, U, Z, B, T, C].Nodup
  simp [C, A, U, B, X, Y, Z, T, keep] at hs hm ⊢
  grind

private theorem joint_or_port (h : ((graph w).induce (↑Dᶜ : Set (Vertex V E))).IsAcyclic)
    (v : V) (i : Fin 3) :
    (v, joint i) ∈ D.image (charge w) ∨ (v, port i) ∈ D.image (charge w) := by
  apply doubled h (x := inl (v, ⟨10 + 2 * i.val, by omega⟩))
    (y := inl (v, ⟨11 + 2 * i.val, by omega⟩))
  · simp [joint, port, Fin.ext_iff]
  · simp [Fin.ext_iff]
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

private theorem joint_or_spoke (h : ((graph w).induce (↑Dᶜ : Set (Vertex V E))).IsAcyclic)
    (v : V) (i : Fin 3) :
    (v, joint i) ∈ D.image (charge w) ∨
      ∃ j : Fin 11, j.val < 5 ∧ (v, j) ∈ D.image (charge w) := by
  have hc := sector h (c := (v, 0)) (a := (v, ⟨i.val + 1, by omega⟩)) (u := (v, joint i))
    (b := (v, ⟨i.val + 2, by omega⟩)) (x := inl (v, ⟨i.val, by omega⟩))
    (y := inl (v, ⟨4 + 2 * i.val, by omega⟩)) (z := inl (v, ⟨5 + 2 * i.val, by omega⟩))
    (t := inl (v, ⟨i.val + 1, by omega⟩))
    (by fin_cases i <;> simp [joint]) (by fin_cases i <;> simp)
    (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)
    (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)
  rcases hc with hc | ha | hu | hb
  · exact .inr ⟨0, by decide, hc⟩
  · exact .inr ⟨⟨i.val + 1, by omega⟩, by simp; omega, ha⟩
  · exact .inl hu
  · exact .inr ⟨⟨i.val + 2, by omega⟩, by simp; omega, hb⟩

omit [Fintype V] in
private theorem disk_bound (d : Finset (Site V)) (v : V)
    (hp : ∀ i, (v, joint i) ∈ d ∨ (v, port i) ∈ d)
    (hs : ∀ i, (v, joint i) ∈ d ∨ ∃ j : Fin 11, j.val < 5 ∧ (v, j) ∈ d) :
    3 + (if ∃ i, (v, port i) ∈ d then 1 else 0) ≤ #{s ∈ d | s.1 = v} := by
  let pick (i : Fin 3) := if (v, joint i) ∈ d then (v, joint i) else (v, port i)
  let s := univ.image pick
  have hinj : Function.Injective pick := by
    intro i j he
    unfold pick at he
    split at he <;> split at he <;> simp [joint, port, Fin.ext_iff] at he <;> omega
  have hc : s.card = 3 := by simp [s, card_image_of_injective _ hinj]
  have sub : s ⊆ {t ∈ d | t.1 = v} := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have := hp i
    unfold pick
    split <;> simp_all only [mem_filter, and_true, false_or]
  split
  · rename_i he
    obtain ⟨i, hi⟩ := he
    have extra : ∃ j : Fin 11, (v, j) ∈ d ∧ (v, j) ∉ s := by
      rcases hs i with hu | ⟨j, hj, hm⟩
      · refine ⟨port i, hi, ?_⟩
        intro h'
        obtain ⟨k, _, hk⟩ := mem_image.mp h'
        unfold pick at hk
        split at hk
        · simp [joint, port, Fin.ext_iff] at hk
          omega
        · have : k = i := by simpa [port, Fin.ext_iff] using hk
          subst k
          contradiction
      · refine ⟨j, hm, ?_⟩
        intro h'
        obtain ⟨k, _, hk⟩ := mem_image.mp h'
        unfold pick at hk
        split at hk <;> simp [joint, port, Fin.ext_iff] at hk <;> omega
    obtain ⟨j, hj, hn⟩ := extra
    have hm : (v, j) ∈ {t ∈ d | t.1 = v} := mem_filter.mpr ⟨hj, rfl⟩
    have hcard := card_le_card (insert_subset hm sub)
    rwa [card_insert_of_notMem hn, hc] at hcard
  · exact hc ▸ card_le_card sub

/-- With distinct end disks for every edge, deleting at most `3 * card V + k` vertices
of the subdivided graph to leave a forest yields a cover of at most `k` source vertices. -/
public theorem cover_of_feedback {k : ℕ} (hne : ∀ e, (w e).1.1 ≠ (w e).2.1)
    (hD : D.card ≤ 3 * Fintype.card V + k)
    (h : ((graph w).induce (↑Dᶜ : Set (Vertex V E))).IsAcyclic) :
    ∃ C : Finset V, C.card ≤ k ∧ ∀ e, (w e).1.1 ∈ C ∨ (w e).2.1 ∈ C := by
  let d := D.image (charge w)
  let C := univ.filter fun v => ∃ i, (v, port i) ∈ d
  refine ⟨C, ?_, fun e => ?_⟩
  · have hb := sum_le_sum (s := (univ : Finset V)) fun v _ =>
      disk_bound d v (joint_or_port h v) (joint_or_spoke h v)
    have hf : d.card = ∑ v : V, #{s ∈ d | s.1 = v} :=
      card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => mem_univ _
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole, Nat.cast_id, ← hf] at hb
    have hi : d.card ≤ D.card := card_image_le
    change #{v : V | ∃ i, (v, port i) ∈ d} ≤ k
    omega
  · have he := doubled h (x := inr (e, false)) (y := inr (e, true))
      (a := ((w e).1.1, port (w e).1.2)) (b := ((w e).2.1, port (w e).2.2))
      (fun h' => hne e (Prod.mk.inj h').1) (by simp) rfl rfl
    exact he.imp (fun hl => mem_filter.mpr ⟨mem_univ _, _, hl⟩)
      (fun hr => mem_filter.mpr ⟨mem_univ _, _, hr⟩)

end Extraction

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
