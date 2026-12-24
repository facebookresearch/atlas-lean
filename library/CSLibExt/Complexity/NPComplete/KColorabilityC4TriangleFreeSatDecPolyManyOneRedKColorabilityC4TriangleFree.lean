/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
import MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromatic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to coloring graphs without triangles or induced four-cycles

`satDec_polyManyOneRed_kColorabilityC4TriangleFree` constructs a polynomial-time many-one
reduction from SAT. An edge-critical graph of girth at least five supplies a fixed gadget:
deleting an edge forces its terminals to have equal colors in every three-coloring.

A separate copy replaces each source edge. The construction preserves three-colorability and
excludes triangles and four-cycles. Binary arithmetic and indexed list maps provide the
polynomial-time witness for the canonical graph encoding. The definitions
`MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree.WellFormed` and
`MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree.kColorabilityC4TriangleFreeDec`
specify the restricted instances and their decision problem.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open GraphColoring (GraphColoringInstance)
open Cslib.Complexity.PolynomialEncoding BinaryNatArith

/-- Well-formedness of an instance: a well-formed CHROMATIC NUMBER OF H-FREE GRAPHS instance for
`H = C_4` (a simple edge list, a positive bound `K`, and no induced `C_4` in the graph) whose graph
also has no triangle (no 3-clique). -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  ChromaticNumberHFreeGraphs.WellFormed (SimpleGraph.cycleGraph 4) i ∧
    (GraphColoring.Graph i).CliqueFree 3

open Classical in
/-- GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def kColorabilityC4TriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

private def Sparse {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) ∧
    ∀ x y z w, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x w → G.Adj y w → z = w

private theorem sparse_of_girth {V : Type*} (G : SimpleGraph V) (hg : 5 ≤ G.girth) :
    Sparse G := by
  constructor
  · intro x y z hxy hyz hzx
    let p : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
    have hc : p.IsCycle := by
      apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [p]⟩
      change [y, z, x].Nodup
      simp [hyz.ne, hzx.ne, hxy.ne.symm]
    have h := hg.trans hc.girth_le_length
    norm_num [p] at h
  · intro x y z w hxy hxz hyz hxw hyw
    by_contra hzw
    let p : G.Walk x x := .cons hxz (.cons hyz.symm (.cons hyw (.cons hxw.symm .nil)))
    have hc : p.IsCycle := by
      apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [p]⟩
      change [z, y, w, x].Nodup
      simp [hyz.ne.symm, hyw.ne, hxw.ne.symm, hxz.ne.symm, hxy.symm, hzw]
    have h := hg.trans hc.girth_le_length
    norm_num [p] at h

private theorem exists_critical {V : Type} [Finite V] (G : SimpleGraph V)
    (hn : ¬ G.Colorable 3) :
    ∃ R : SimpleGraph V, R ≤ G ∧ ¬ R.Colorable 3 ∧
      ∀ H : SimpleGraph V, H ≤ R → H ≠ R → H.Colorable 3 := by
  classical
  let S : Set (SimpleGraph V) := {R | R ≤ G ∧ ¬ R.Colorable 3}
  obtain ⟨R, hR, hmin⟩ := S.toFinite.exists_minimal ⟨G, le_rfl, hn⟩
  refine ⟨R, hR.1, hR.2, fun H hHR hne => ?_⟩
  by_contra hH
  exact hne (le_antisymm hHR (hmin ⟨hHR.trans hR.1, hH⟩ hHR))

private theorem sparse_mono {V : Type*} {G H : SimpleGraph V} (hs : Sparse G) (hle : H ≤ G) :
    Sparse H :=
  ⟨fun x y z a b c => hs.1 x y z (hle a) (hle b) (hle c),
    fun x y z w h a b c d => hs.2 x y z w h (hle a) (hle b) (hle c) (hle d)⟩

private def puncture {V : Type*} (R : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)
  symm := ⟨by intro x y h; exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

private theorem exists_gadget :
    ∃ (m : ℕ) (a b : Fin m) (R : SimpleGraph (Fin m)), Sparse R ∧ R.Adj a b ∧
      (puncture R a b).Colorable 3 ∧
      ∀ c : (puncture R a b).Coloring (Fin 3), c a = c b := by
  classical
  obtain ⟨V, fV, dV, G, hg, hchrom⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromaticWanted.erdos_high_girth_chromatic
      4 5 (by decide)
  let instFintypeV : Fintype V := fV
  let e := Fintype.equivFin V
  let J := G.comap e.symm
  have hs : Sparse J := by
    obtain ⟨ht, hq⟩ := sparse_of_girth G hg
    exact ⟨fun x y z a b c => ht _ _ _ a b c,
      fun x y z w h a b c d => e.symm.injective (hq _ _ _ _
        (fun he => h (e.symm.injective he)) a b c d)⟩
  have hn : ¬ J.Colorable 3 := by
    rintro ⟨c⟩
    have hc : G.Colorable 3 := ⟨{
      toFun := fun v => c (e v)
      map_rel' := fun {u v} h => c.valid (by simpa [J] using h) }⟩
    have hb := hchrom.trans hc.chromaticNumber_le
    exact (by decide : ¬ (4 : ℕ∞) ≤ 3) hb
  obtain ⟨R, hRJ, hnR, hcrit⟩ := exists_critical J hn
  obtain ⟨a, b, hab⟩ : ∃ a b, R.Adj a b := by
    by_contra! h
    apply hnR
    exact ⟨{ toFun := fun _ => 0, map_rel' := fun {x y} hxy => (h x y hxy).elim }⟩
  have hHR : puncture R a b ≤ R := fun _ _ h => h.1
  have hc : (puncture R a b).Colorable 3 := hcrit _ hHR (by
    intro he
    have h := he ▸ hab
    exact h.2 (Or.inl ⟨rfl, rfl⟩))
  refine ⟨_, a, b, R, sparse_mono hs hRJ, hab, hc, ?_⟩
  intro c
  by_contra hne
  apply hnR
  refine ⟨{ toFun := c, map_rel' := fun {x y} hxy => ?_ }⟩
  by_cases h : x = a ∧ y = b ∨ x = b ∧ y = a
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact fun he => hne he.symm
  · exact c.valid ⟨hxy, h⟩

private abbrev Site (n l m : ℕ) := Fin n ⊕ (Fin l × Fin m)

private def attach {n l m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (u v : Fin l → Fin n) (x : Fin n) (j : Fin l) (p : Fin m) : Prop :=
  p ≠ a ∧ ((u j = x ∧ (puncture R a b).Adj a p) ∨ (v j = x ∧ p = b))

private def netRel {n l m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (u v : Fin l → Fin n) : Site n l m → Site n l m → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr (j, p) => attach R a b u v x j p
  | .inr (j, p), .inl x => attach R a b u v x j p
  | .inr (j, p), .inr (k, q) =>
      j = k ∧ p ≠ a ∧ q ≠ a ∧ (puncture R a b).Adj p q

private def net {n l m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (u v : Fin l → Fin n) : SimpleGraph (Site n l m) where
  Adj := netRel R a b u v
  symm := ⟨by
    intro x y h
    cases x with
    | inl x => cases y <;> exact h
    | inr x =>
      cases y with
      | inl y => exact h
      | inr y => exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl x => exact h
    | inr x => exact h.2.2.2.ne rfl⟩

set_option maxHeartbeats 800000 in
-- Case analysis compares the possible common neighbors in a pair of gadget copies.
private theorem sparse_net {n l m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (u v : Fin l → Fin n) (hs : Sparse R) (hab : R.Adj a b) (huv : ∀ j, u j ≠ v j) :
    Sparse (net R a b u v) := by
  have ht := hs.1
  have hq := hs.2
  have hba := hab.ne.symm
  have hsymm : ∀ p q, R.Adj p q → R.Adj q p := fun _ _ h => h.symm
  constructor
  · intro x y z hxy hyz hzx
    rcases x with x | ⟨i, p⟩ <;> rcases y with y | ⟨j, q⟩ <;>
      rcases z with z | ⟨k, r⟩ <;> simp only [net, netRel] at hxy hyz hzx
    all_goals grind [attach, puncture]
  · intro x y z w hxy hxz hyz hxw hyw
    rcases x with x | ⟨i, p⟩ <;> rcases y with y | ⟨j, q⟩ <;>
      rcases z with z | ⟨k, r⟩ <;> rcases w with w | ⟨t, s⟩ <;>
      simp only [net, netRel] at hxz hyz hxw hyw
    all_goals grind [attach, puncture]

private theorem colorable_net {n l m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (u v : Fin l → Fin n) (hab : R.Adj a b)
    (hc : (puncture R a b).Colorable 3)
    (hf : ∀ c : (puncture R a b).Coloring (Fin 3), c a = c b) :
    (net R a b u v).Colorable 3 ↔ ∃ f : Fin n → Fin 3, ∀ j, f (u j) ≠ f (v j) := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨fun x => c (.inl x), fun j => ?_⟩
    let g : (puncture R a b).Coloring (Fin 3) := {
      toFun := fun p => if p = a then c (.inl (u j)) else c (.inr (j, p))
      map_rel' := by
        intro p q hpq
        by_cases hp : p = a <;> by_cases hq : q = a
        · subst p; subst q; exact (hpq.ne rfl).elim
        · subst p
          simpa [hq] using c.valid (show (net R a b u v).Adj (.inl (u j)) (.inr (j, q))
            from ⟨hq, Or.inl ⟨rfl, hpq⟩⟩)
        · subst q
          simpa [hp] using (c.valid
            (show (net R a b u v).Adj (.inl (u j)) (.inr (j, p))
              from ⟨hp, Or.inl ⟨rfl, hpq.symm⟩⟩)).symm
        · simpa [hp, hq] using c.valid
            (show (net R a b u v).Adj (.inr (j, p)) (.inr (j, q))
              from ⟨rfl, hp, hq, hpq⟩) }
    have he : c (.inl (u j)) = c (.inr (j, b)) := by
      simpa [g, hab.ne.symm] using hf g
    change c (.inl (u j)) ≠ c (.inl (v j))
    rw [he]
    exact c.valid ⟨hab.ne.symm, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨d⟩ := hc
    rintro ⟨f, hproper⟩
    let shift (j : Fin l) := Equiv.swap (d a) (f (u j))
    let paint : Site n l m → Fin 3
      | .inl x => f x
      | .inr (j, p) => shift j (d p)
    have hbase (j : Fin l) : shift j (d a) = f (u j) := by simp [shift]
    have hport (j : Fin l) : shift j (d b) = f (u j) := by rw [← hf d, hbase]
    refine ⟨{ toFun := paint, map_rel' := ?_ }⟩
    have ha : ∀ x j p, attach R a b u v x j p → f x ≠ shift j (d p) := by
      intro x j p hp
      rcases hp.2 with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
      · rw [← hbase]
        exact fun he => d.valid h ((shift j).injective he)
      · rw [hport]
        exact (hproper j).symm
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h.elim
      | inr y => exact ha x y.1 y.2 h
    | inr x =>
      cases y with
      | inl y => exact (ha y x.1 x.2 h).symm
      | inr y =>
        obtain ⟨j, p⟩ := x
        obtain ⟨k, q⟩ := y
        obtain ⟨rfl, -, -, h⟩ := h
        exact fun he => d.valid h ((shift j).injective he)

private theorem sparse_restrictions {V : Type*} (G : SimpleGraph V) (hs : Sparse G) :
    G.CliqueFree 3 ∧ ¬ (SimpleGraph.cycleGraph 4).IsIndContained G := by
  classical
  constructor
  · intro s hc
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hc
    exact hs.1 x y z hxy hyz hxz.symm
  · rintro ⟨f⟩
    have h := hs.2 (f 0) (f 2) (f 1) (f 3)
      (fun he => (by decide : (0 : Fin 4) ≠ 2) (f.injective he))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)

private def address (m n j p : ℕ) : ℕ := n + j * m + p

private theorem address_injective {m n j k : ℕ} {p q : Fin m}
    (h : address m n j p = address m n k q) : j = k ∧ p = q := by
  have he : j * m + p.val = k * m + q.val := by unfold address at h; omega
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hmul := Nat.mul_le_mul_right m hlt
    rw [Nat.succ_mul] at hmul
    have hp := p.isLt
    omega
  · exact ⟨rfl, Fin.ext (by omega)⟩
  · have hmul := Nat.mul_le_mul_right m hgt
    rw [Nat.succ_mul] at hmul
    have hq := q.isLt
    omega

private def label {n l m : ℕ} : Site n l m → Fin (n + l * m)
  | .inl x => ⟨x.val, by omega⟩
  | .inr (j, p) => ⟨address m n j p, by
      have h := Nat.mul_le_mul_right m j.isLt
      have hp := p.isLt
      simp only [Nat.succ_mul] at h
      unfold address
      omega⟩

private theorem label_bijective {n l m : ℕ} (hm : 0 < m) :
    Function.Bijective (label (n := n) (l := l) (m := m)) := by
  constructor
  · intro x y h
    have he := congrArg Fin.val h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Fin.ext he)
      | inr y => simp only [label, address] at he; omega
    | inr x =>
      cases y with
      | inl y => simp only [label, address] at he; omega
      | inr y =>
        obtain ⟨j, p⟩ := x
        obtain ⟨k, q⟩ := y
        obtain ⟨hjk, hpq⟩ := address_injective he
        have hjk' : j = k := Fin.ext hjk
        subst k; subst q; rfl
  · intro x
    by_cases hx : x.val < n
    · exact ⟨.inl ⟨x.val, hx⟩, Fin.ext rfl⟩
    · have hb : x.val - n < l * m := by omega
      have hj : (x.val - n) / m < l := (Nat.div_lt_iff_lt_mul hm).mpr hb
      let j : Fin l := ⟨(x.val - n) / m, hj⟩
      let p : Fin m := ⟨(x.val - n) % m, Nat.mod_lt _ hm⟩
      refine ⟨.inr (j, p), Fin.ext ?_⟩
      change n + ((x.val - n) / m) * m + (x.val - n) % m = x.val
      have h : (x.val - n) % m + ((x.val - n) / m) * m = x.val - n := by
        simpa only [Nat.mul_comm] using Nat.mod_add_div (x.val - n) m
      omega

private noncomputable def pins {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m) :
    List (Fin m) := by
  classical
  exact (Finset.univ.filter fun p => p ≠ a ∧ (puncture R a b).Adj a p).toList

private noncomputable def pairs {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m) :
    List (Fin m × Fin m) := by
  classical
  exact (Finset.univ.filter fun p : Fin m × Fin m =>
    p.1 ≠ a ∧ p.2 ≠ a ∧ p.1.val < p.2.val ∧ (puncture R a b).Adj p.1 p.2).toList

private noncomputable def cell {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (n : ℕ) (e : ℕ × ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  (pins R a b).map (fun p : Fin m => (e.1, address m n j p)) ++
    (pairs R a b).map (fun p : Fin m × Fin m => (address m n j p.1, address m n j p.2)) ++
    [(e.2, address m n j b)]

private noncomputable def output {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (n : ℕ) (es : List (ℕ × ℕ)) : GraphColoringInstance :=
  (n + es.length * m, es.zipIdx.flatMap (fun q => cell R a b n q.1 q.2), 3)

private theorem cell_mem {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (n : ℕ) (e : ℕ × ℕ) (j x y : ℕ) :
    (x, y) ∈ cell R a b n e j ↔
      (∃ p : Fin m, p ≠ a ∧ (puncture R a b).Adj a p ∧
        x = e.1 ∧ y = address m n j p) ∨
      (∃ p q : Fin m, p ≠ a ∧ q ≠ a ∧ p.val < q.val ∧
        (puncture R a b).Adj p q ∧ x = address m n j p ∧ y = address m n j q) ∨
      (x = e.2 ∧ y = address m n j b) := by
  classical
  simp only [cell, List.mem_append, List.mem_map, List.mem_singleton, pins, pairs,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
    Prod.exists]
  grind

private theorem cell_bounds {m n : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    {e : ℕ × ℕ} (he : e.1 < n ∧ e.2 < n) {j l x y : ℕ} (hj : j < l)
    (h : (x, y) ∈ cell R a b n e j) :
    x < y ∧ y < n + l * m ∧ n ≤ y := by
  have bound (p : Fin m) : address m n j p < n + l * m := by
    have hmul := Nat.mul_le_mul_right m hj
    simp only [Nat.succ_mul] at hmul
    unfold address
    omega
  rcases (cell_mem R a b n e j x y).mp h with ⟨p, -, -, rfl, rfl⟩ |
    ⟨p, q, -, -, hpq, -, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨?_, bound _, ?_⟩ <;> unfold address <;> omega

private theorem cell_endpoint {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    {n j x y : ℕ} {e : ℕ × ℕ} (h : (x, y) ∈ cell R a b n e j) :
    ∃ p : Fin m, y = address m n j p := by
  rcases (cell_mem R a b n e j x y).mp h with ⟨p, -, -, -, h⟩ |
    ⟨p, q, -, -, -, -, -, h⟩ | ⟨-, h⟩
  · exact ⟨p, h⟩
  · exact ⟨q, h⟩
  · exact ⟨b, h⟩

private theorem cell_nodup {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (hab : R.Adj a b) {n : ℕ} {e : ℕ × ℕ} (he : e.1 < n ∧ e.2 < n) (j : ℕ) :
    (cell R a b n e j).Nodup := by
  classical
  have hp : ((pins R a b).map (fun p : Fin m => (e.1, address m n j p))).Nodup :=
    (Finset.nodup_toList _).map (fun p q h =>
      (address_injective (congrArg Prod.snd h)).2)
  have hq : ((pairs R a b).map
      (fun p : Fin m × Fin m => (address m n j p.1, address m n j p.2))).Nodup :=
    (Finset.nodup_toList _).map (fun p q h => Prod.ext
      (address_injective (congrArg Prod.fst h)).2
      (address_injective (congrArg Prod.snd h)).2)
  rw [cell, List.nodup_append, List.nodup_append]
  refine ⟨⟨hp, hq, ?_⟩, by simp, ?_⟩
  · intro x hx y hy h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    have h' := congrArg Prod.fst h
    unfold address at h'
    omega
  · intro x hx y hy h
    rw [List.mem_singleton] at hy
    subst y
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hpb := (address_injective (congrArg Prod.snd h)).2
      subst p
      have hbad : (puncture R a b).Adj a b := by simpa [pins, hab.ne.symm] using hp
      exact hbad.2 (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      have h' := congrArg Prod.fst h
      unfold address at h'
      omega

private theorem output_wellFormed {m n : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (hab : R.Adj a b) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    GraphColoring.WellFormed (output R a b n es) := by
  have hd : (es.zipIdx.map Prod.snd).Nodup := by
    simpa [List.zipIdx_map_snd, List.range_eq_range'] using (List.nodup_range (n := es.length))
  have hm : ∀ e ∈ (output R a b n es).2.1,
      e.1 < e.2 ∧ e.2 < n + es.length * m := by
    intro e he
    obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
    have hj := List.snd_lt_of_mem_zipIdx hq
    have heq := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)
    exact ⟨(cell_bounds R a b (hb q.1 heq) hj he).1,
      (cell_bounds R a b (hb q.1 heq) hj he).2.1⟩
  refine ⟨List.nodup_flatMap.mpr ⟨fun q hq => cell_nodup R a b hab
    (hb q.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq))) q.2, ?_⟩,
    fun e he => ?_⟩
  · apply (List.pairwise_map.mp hd).imp
    intro q r hqr e he hf
    obtain ⟨p, hp⟩ := cell_endpoint R a b he
    obtain ⟨p', hp'⟩ := cell_endpoint R a b hf
    have haddr : address m n q.2 p = address m n r.2 p' := by
      rw [← hp, ← hp']
    exact hqr (address_injective haddr).1
  · obtain ⟨hlt, hbound⟩ := hm e he
    refine ⟨hlt.trans hbound, hbound, hlt.ne, fun hrev => ?_⟩
    exact (Nat.not_lt_of_ge hlt.le) (hm _ hrev).1

private def sourceU (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (j : Fin es.length) : Fin n :=
  ⟨es[j.val].1, (hb _ (List.getElem_mem j.isLt)).1⟩

private def sourceV (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (j : Fin es.length) : Fin n :=
  ⟨es[j.val].2, (hb _ (List.getElem_mem j.isLt)).2⟩

private theorem output_mem {m n : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (es : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ (output R a b n es).2.1 ↔
      ∃ j : Fin es.length, (x, y) ∈ cell R a b n es[j.val] j.val := by
  change (x, y) ∈ es.zipIdx.flatMap _ ↔ _
  constructor
  · intro h
    obtain ⟨⟨e, k⟩, hk, h⟩ := List.mem_flatMap.mp h
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)
    exact ⟨⟨k, hk⟩, he.symm ▸ h⟩
  · rintro ⟨j, h⟩
    exact List.mem_flatMap.mpr ⟨(es[j.val], j.val),
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt), h⟩

private theorem output_adj {m n : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hab : a ≠ b)
    (x y : Site n es.length m) :
    (GraphColoring.Graph (output R a b n es)).Adj (label x) (label y) ↔
      (net R a b (sourceU n es hb) (sourceV n es hb)).Adj x y := by
  have hm : 0 < m := by have h := a.isLt; omega
  have hinj := (label_bijective (n := n) (l := es.length) hm).1
  have sound : ∀ x y : Site n es.length m,
      ((label x).val, (label y).val) ∈ (output R a b n es).2.1 →
      (net R a b (sourceU n es hb) (sourceV n es hb)).Adj x y := by
    intro x y h
    obtain ⟨j, h⟩ := (output_mem R a b es _ _).mp h
    rcases (cell_mem R a b n es[j.val] j.val _ _).mp h with
      ⟨p, hp, hap, hx, hy⟩ | ⟨p, q, hp, hq, -, hpq, hx, hy⟩ | ⟨hx, hy⟩
    · have hxe : x = .inl (sourceU n es hb j) := hinj (Fin.ext hx)
      have hye : y = .inr (j, p) := hinj (Fin.ext hy)
      subst x; subst y
      exact ⟨hp, Or.inl ⟨rfl, hap⟩⟩
    · have hxe : x = .inr (j, p) := hinj (Fin.ext hx)
      have hye : y = .inr (j, q) := hinj (Fin.ext hy)
      subst x; subst y
      exact ⟨rfl, hp, hq, hpq⟩
    · have hxe : x = .inl (sourceV n es hb j) := hinj (Fin.ext hx)
      have hye : y = .inr (j, b) := hinj (Fin.ext hy)
      subst x; subst y
      exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
  have complete : ∀ x y : Site n es.length m,
      (net R a b (sourceU n es hb) (sourceV n es hb)).Adj x y →
      ((label x).val, (label y).val) ∈ (output R a b n es).2.1 ∨
        ((label y).val, (label x).val) ∈ (output R a b n es).2.1 := by
    intro x y h
    have cross : ∀ (x : Fin n) (j : Fin es.length) (p : Fin m),
        attach R a b (sourceU n es hb) (sourceV n es hb) x j p →
        ((label (l := es.length) (m := m) (.inl x)).val, (label (n := n) (.inr (j, p))).val) ∈
          (output R a b n es).2.1 := by
      intro x j p h
      apply (output_mem R a b es _ _).mpr
      refine ⟨j, (cell_mem R a b n es[j.val] j.val _ _).mpr ?_⟩
      rcases h.2 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨p, h.1, hp, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h.elim
      | inr y => exact Or.inl (cross x y.1 y.2 h)
    | inr x =>
      cases y with
      | inl y => exact Or.inr (cross y x.1 x.2 h)
      | inr y =>
        obtain ⟨j, p⟩ := x
        obtain ⟨k, q⟩ := y
        obtain ⟨rfl, hp, hq, hpq⟩ := h
        rcases lt_or_gt_of_ne (fun he => hpq.ne (Fin.ext he)) with hlt | hlt
        · exact Or.inl ((output_mem R a b es _ _).mpr ⟨j,
            (cell_mem R a b n es[j.val] j.val _ _).mpr (Or.inr (Or.inl
              ⟨p, q, hp, hq, hlt, hpq, rfl, rfl⟩))⟩)
        · exact Or.inr ((output_mem R a b es _ _).mpr ⟨j,
            (cell_mem R a b n es[j.val] j.val _ _).mpr (Or.inr (Or.inl
              ⟨q, p, hq, hp, hlt, hpq.symm, rfl, rfl⟩))⟩)
  change (label x ≠ label y ∧ _) ↔ _
  constructor
  · rintro ⟨-, h | h⟩
    · exact sound x y h
    · exact (sound y x h).symm
  · intro h
    exact ⟨fun he => h.ne (hinj he), complete x y h⟩

private theorem source_colorable (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3 ↔
      ∃ f : Fin n → Fin 3, ∀ j, f (sourceU n es (fun e he =>
        ⟨(hb e he).1, (hb e he).2.1⟩) j) ≠ f (sourceV n es (fun e he =>
        ⟨(hb e he).1, (hb e he).2.1⟩) j) := by
  rw [Cslib.Complexity.Karp.colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun x => c x.val, fun j => hc _ (List.getElem_mem j.isLt)⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun k => if h : k < n then f ⟨k, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
    subst e
    simpa [sourceU, sourceV, (hb _ (List.getElem_mem hj)).1,
      (hb _ (List.getElem_mem hj)).2.1] using hf ⟨j, hj⟩

private theorem output_properties {m n : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hs : Sparse R) (hab : R.Adj a b) (hc : (puncture R a b).Colorable 3)
    (hf : ∀ c : (puncture R a b).Coloring (Fin 3), c a = c b) :
    WellFormed (output R a b n es) ∧
      ((GraphColoring.Graph (output R a b n es)).Colorable 3 ↔
        (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3) := by
  let hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  let u := sourceU n es hb'
  let v := sourceV n es hb'
  let N := net R a b u v
  let G : SimpleGraph (Fin (n + es.length * m)) :=
    GraphColoring.Graph (output R a b n es)
  have hm : 0 < m := by have h := a.isLt; omega
  let e := Equiv.ofBijective (label (n := n) (l := es.length) (m := m))
    (label_bijective hm)
  have ha : ∀ x y, G.Adj (e x) (e y) ↔ N.Adj x y := output_adj R a b es hb' hab.ne
  let front : N →g G := ⟨e, fun h => ha _ _ |>.mpr h⟩
  let back : G →g N := ⟨e.symm, fun {x y} h => (ha _ _).mp (by
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h)⟩
  have hN : Sparse N := sparse_net R a b u v hs hab (fun j h =>
    (hb _ (List.getElem_mem j.isLt)).2.2 (congrArg Fin.val h))
  have hG : Sparse G :=
    ⟨fun x y z hxy hyz hzx => hN.1 _ _ _ (back.map_adj hxy) (back.map_adj hyz)
        (back.map_adj hzx),
      fun x y z w hxy hxz hyz hxw hyw => e.symm.injective (hN.2 _ _ _ _
        (fun h => hxy (e.symm.injective h)) (back.map_adj hxz) (back.map_adj hyz)
        (back.map_adj hxw) (back.map_adj hyw))⟩
  obtain ⟨ht, hq⟩ := sparse_restrictions G hG
  refine ⟨⟨⟨output_wellFormed R a b hab es hb', by change 0 < (3 : ℕ); decide, hq⟩, ht⟩, ?_⟩
  have hcol : G.Colorable 3 ↔ N.Colorable 3 :=
    ⟨SimpleGraph.Colorable.of_hom front, SimpleGraph.Colorable.of_hom back⟩
  exact hcol.trans ((colorable_net R a b u v hab hc hf).trans
    (source_colorable n es hb).symm)

private theorem poly_output {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m) :
    PolyRaw (fun i : GraphColoringInstance => output R a b i.1 i.2.1) := by
  have hAdd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw
  have hMul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  have hn : PolyRaw (fun i : GraphColoringInstance => i.1) := PolyRaw.fst
  have hes : PolyRaw (fun i : GraphColoringInstance => i.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hcount := hn.pair ((hes.comp PolyRaw.length).pair (PolyRaw.const m) |>.comp hMul)
    |>.comp hAdd
  have hcell : PolyRaw (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) =>
      cell R a b z.1.1 z.2.1 z.2.2) := by
    have hN : PolyRaw (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => z.1.1) :=
      PolyRaw.fst.comp PolyRaw.fst
    have hJ : PolyRaw (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => z.2.2) :=
      PolyRaw.snd.comp PolyRaw.snd
    have hU : PolyRaw (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => z.2.1.1) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst
    have hV : PolyRaw (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => z.2.1.2) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd
    have ha (p : Fin m) : PolyRaw
        (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => address m z.1.1 z.2.2 p) :=
      ((hN.pair ((hJ.pair (PolyRaw.const m)).comp hMul)).comp hAdd).pair
        (PolyRaw.const p.val) |>.comp hAdd
    have hp (ps : List (Fin m)) : PolyRaw
        (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) =>
          ps.map fun p : Fin m => (z.2.1.1, address m z.1.1 z.2.2 p)) := by
      induction ps with
      | nil => exact PolyRaw.nil
      | cons p ps ih => exact PolyRaw.cons (hU.pair (ha p)) ih
    have hq (qs : List (Fin m × Fin m)) : PolyRaw
        (fun z : GraphColoringInstance × ((ℕ × ℕ) × ℕ) =>
          qs.map fun p : Fin m × Fin m =>
            (address m z.1.1 z.2.2 p.1, address m z.1.1 z.2.2 p.2)) := by
      induction qs with
      | nil => exact PolyRaw.nil
      | cons q qs ih => exact PolyRaw.cons ((ha q.1).pair (ha q.2)) ih
    exact ((hp (pins R a b)).append (hq (pairs R a b))).append
      (PolyRaw.singleton (hV.pair (ha b)))
  exact hcount.pair ((PolyRaw.listFlatMapIdx hes hcell).pair (PolyRaw.const (3 : ℕ)))

private noncomputable def convert {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphColoringInstance) x).elim (0, [], 0)
    (fun i => output R a b i.1 i.2.1))

private theorem poly_convert {m : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m) :
    IsPolyTime (convert R a b) := by
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) polyCanonical_nat)
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      FrameLoop.polyDecodable_nat)
  exact ((poly_output R a b).decodeElim hc hd (0, [], 0)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem convert_correct {m n : ℕ} (R : SimpleGraph (Fin m)) (a b : Fin m)
    (es : List (ℕ × ℕ)) (hw : GraphColoring.WellFormed (n, es, 3))
    (hs : Sparse R) (hab : R.Adj a b) (hc : (puncture R a b).Colorable 3)
    (hf : ∀ c : (puncture R a b).Coloring (Fin 3), c a = c b) :
    kColorabilityC4TriangleFreeDec (convert R a b (bitEncode (n, es, (3 : ℕ)))) =
      GraphColoring.graphColoringDec (bitEncode (n, es, (3 : ℕ))) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  obtain ⟨hWF, hcolor⟩ := output_properties R a b es hb hs hab hc hf
  apply Bool.eq_iff_iff.mpr
  simp only [convert, bitDecode_bitEncode, Option.elim_some, kColorabilityC4TriangleFreeDec,
    GraphColoring.graphColoringDec, decide_eq_true_eq]
  simp only [hWF, hw, true_and]
  exact hcolor

/-- **SAT reduces to GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza
and Woeginger (2001); Kamiński and Lozin (2007), Corollary 2.4. -/
public theorem satDec_polyManyOneRed_kColorabilityC4TriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kColorabilityC4TriangleFreeDec := by
  obtain ⟨m, a, b, R, hs, hab, hc, hf⟩ := exists_gadget
  refine ⟨convert R a b ∘ (GraphColoring.Transducer.convF ∘ Cslib.Complexity.Karp.reduceCol),
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
      GraphColoring.Transducer.isPolyTime_convF).comp (poly_convert R a b), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply,
    Function.comp_apply, he, GraphColoring.Hardness.convF_encodeE]
  have hw := GraphColoring.Hardness.wellFormed_target
    (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
  change GraphColoring.WellFormed
    (n + 3 * es.length, GraphColoring.Hardness.gad n es, 3) at hw
  change Cslib.Complexity.Karp.col3Dec (Cslib.Complexity.Karp.encodeE n es) =
    kColorabilityC4TriangleFreeDec (convert R a b (bitEncode
      (n + 3 * es.length, GraphColoring.Hardness.gad n es, (3 : ℕ))))
  rw [convert_correct R a b _ hw hs hab hc hf]
  exact (GraphColoring.Hardness.graphColoringDec_target hb).symm

end MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree
