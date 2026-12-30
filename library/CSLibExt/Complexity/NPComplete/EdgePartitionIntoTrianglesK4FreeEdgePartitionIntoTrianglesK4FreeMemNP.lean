/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeDefs

import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# EDGE PARTITION INTO TRIANGLES for K₄-free graphs belongs to NP

This module proves `edgePartitionIntoTrianglesK4Free_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesInstance Graph
  EdgePartitionIntoTrianglesFeasible)

open BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Edge := ℕ × ℕ

private abbrev Triple := ℕ × ℕ × ℕ

private theorem graph_adj (i : EdgePartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ joins i.2 u.val v.val :=
  (joins_iff u v).symm

private def EndsOK (n : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private def NoCrossClique (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es,
    ¬ (joins es e.1 f.1 ∧ joins es e.1 f.2 ∧
      joins es e.2 f.1 ∧ joins es e.2 f.2)

private theorem noCrossClique_iff (i : EdgePartitionIntoTrianglesInstance)
    (hn : EndsOK i.1 i.2) : NoCrossClique i.2 ↔ (Graph i).CliqueFree 4 := by
  constructor
  · intro hc s hs
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs.2
    have adj {u v : Fin i.1} (hu : u ∈ ({a, b, c, d} : Finset (Fin i.1)))
        (hv : v ∈ ({a, b, c, d} : Finset (Fin i.1))) (hne : u ≠ v) :
        joins i.2 u.val v.val := (graph_adj i u v).mp (hs.1 hu hv hne)
    have hab' := adj (by simp : a ∈ _) (by simp : b ∈ _) hab
    have hcd' := adj (by simp : c ∈ _) (by simp : d ∈ _) hcd
    have hac' := adj (by simp : a ∈ _) (by simp : c ∈ _) hac
    have had' := adj (by simp : a ∈ _) (by simp : d ∈ _) had
    have hbc' := adj (by simp : b ∈ _) (by simp : c ∈ _) hbc
    have hbd' := adj (by simp : b ∈ _) (by simp : d ∈ _) hbd
    rcases hab'.2 with h | h <;> rcases hcd'.2 with h' | h' <;>
      exact hc _ h _ h' (by exact ⟨by assumption, by assumption, by assumption, by assumption⟩)
  · intro hc e he f hf ⟨hac, had, hbc, hbd⟩
    obtain ⟨ha, hb, hab⟩ := hn e he
    obtain ⟨hc', hd, hcd⟩ := hn f hf
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2, hb⟩
    let c : Fin i.1 := ⟨f.1, hc'⟩
    let d : Fin i.1 := ⟨f.2, hd⟩
    have ab := (graph_adj i a b).mpr ⟨hab, Or.inl he⟩
    have cd := (graph_adj i c d).mpr ⟨hcd, Or.inl hf⟩
    have ac := (graph_adj i a c).mpr hac
    have ad := (graph_adj i a d).mpr had
    have bc := (graph_adj i b c).mpr hbc
    have bd := (graph_adj i b d).mpr hbd
    refine hc {a, b, c, d} ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)
    · exact Finset.card_eq_four.mpr ⟨a, b, c, d, ab.ne, ac.ne, ad.ne, bc.ne, bd.ne, cd.ne, rfl⟩

private def TriangleOK (es : List Edge) (t : Triple) : Prop :=
  joins es t.1 t.2.1 ∧ joins es t.1 t.2.2 ∧ joins es t.2.1 t.2.2

private def HasVertex (t : Triple) (a : ℕ) : Prop :=
  a = t.1 ∨ a = t.2.1 ∨ a = t.2.2

private def Covers (t : Triple) (a b : ℕ) : Prop :=
  HasVertex t a ∧ HasVertex t b

private def SeparateTriangles (s t : Triple) : Prop :=
  ¬ Covers t s.1 s.2.1 ∧ ¬ Covers t s.1 s.2.2 ∧ ¬ Covers t s.2.1 s.2.2

private def Partition (es : List Edge) (ts : List Triple) : Prop :=
  (∀ t ∈ ts, TriangleOK es t) ∧
    (∀ e ∈ es, ∃ t ∈ ts, Covers t e.1 e.2) ∧ ts.Pairwise SeparateTriangles

private theorem checks_covers {α : Type} [BitstringEncoding α] {t : α → Triple} {a b : α → ℕ}
    (ht : Reads t) (ha : Reads a) (hb : Reads b) : Checks (fun x => Covers (t x) (a x) (b x)) :=
  ((Checks.eq ha ht.fst).or ((Checks.eq ha ht.snd.fst).or (Checks.eq ha ht.snd.snd))).and
    ((Checks.eq hb ht.fst).or ((Checks.eq hb ht.snd.fst).or (Checks.eq hb ht.snd.snd)))

private theorem checks_partition :
    Checks (fun z : EdgePartitionIntoTrianglesInstance × List Triple =>
      EdgePartitionIntoTriangles.WellFormed z.1 ∧ NoCrossClique z.1.2 ∧ Partition z.1.2 z.2) := by
  have z := Reads.self (α := EdgePartitionIntoTrianglesInstance × List Triple)
  have es := z.fst.snd
  have ts := z.snd
  apply Checks.and
  · apply Checks.and
    · have p := Reads.self (α := Edge × Edge)
      apply MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := (· ≠ ·)) es
      simp only [ne_eq, Prod.ext_iff]
      exact ((Checks.eq p.fst.fst p.snd.fst).and (Checks.eq p.fst.snd p.snd.snd)).not
    · apply Checks.all es
      have e := Reads.self (α := (EdgePartitionIntoTrianglesInstance × List Triple) × Edge)
      exact (Checks.lt e.snd.fst z.fst.fst.lift).and ((Checks.lt e.snd.snd z.fst.fst.lift).and
        ((Checks.eq e.snd.fst e.snd.snd).not.and (Checks.edge es.lift e.snd.snd e.snd.fst).not))
  apply Checks.and
  · apply Checks.all es
    apply Checks.all es.lift
    have p := Reads.self (α := ((EdgePartitionIntoTrianglesInstance × List Triple) × Edge) × Edge)
    have e := p.fst.snd
    have f := p.snd
    exact ((Checks.joins es.lift.lift e.fst f.fst).and
      ((Checks.joins es.lift.lift e.fst f.snd).and ((Checks.joins es.lift.lift e.snd f.fst).and
        (Checks.joins es.lift.lift e.snd f.snd)))).not
  apply Checks.and
  · apply Checks.all ts
    have t := (Reads.self (α := (EdgePartitionIntoTrianglesInstance × List Triple) × Triple)).snd
    exact (Checks.joins es.lift t.fst t.snd.fst).and ((Checks.joins es.lift t.fst t.snd.snd).and
      (Checks.joins es.lift t.snd.fst t.snd.snd))
  apply Checks.and
  · apply Checks.all es
    apply Checks.any ts.lift
    exact checks_covers Reads.self.snd Reads.self.fst.snd.fst Reads.self.fst.snd.snd
  · apply MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := SeparateTriangles) ts
    have p := Reads.self (α := Triple × Triple)
    have s := p.fst
    exact (checks_covers p.snd s.fst s.snd.fst).not.and
      ((checks_covers p.snd s.fst s.snd.snd).not.and (checks_covers p.snd s.snd.fst s.snd.snd).not)

private theorem rawAdj_bounds {n : ℕ} {es : List Edge} (hn : EndsOK n es)
    {a b : ℕ} (h : joins es a b) : a < n ∧ b < n := by
  rcases h.2 with hab | hba
  · exact ⟨(hn _ hab).1, (hn _ hab).2.1⟩
  · exact ⟨(hn _ hba).2.1, (hn _ hba).1⟩

private theorem triangle_bounds {n : ℕ} {es : List Edge} (hn : EndsOK n es)
    {t : Triple} (h : TriangleOK es t) : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n :=
  ⟨(rawAdj_bounds hn h.1).1, (rawAdj_bounds hn h.1).2, (rawAdj_bounds hn h.2.1).2⟩

private def vertices (n : ℕ) (t : Triple) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val = t.1 ∨ v.val = t.2.1 ∨ v.val = t.2.2)

private theorem mem_vertices {n : ℕ} {t : Triple} {v : Fin n} :
    v ∈ vertices n t ↔ HasVertex t v.val := by
  simp [vertices, HasVertex]

private theorem vertices_eq {n : ℕ} (a b c : Fin n) :
    vertices n (a.val, b.val, c.val) = {a, b, c} := by
  ext v
  simp [mem_vertices, HasVertex, Fin.ext_iff]

private theorem vertices_clique (i : EdgePartitionIntoTrianglesInstance) (hn : EndsOK i.1 i.2)
    {t : Triple} (h : TriangleOK i.2 t) : (Graph i).IsNClique 3 (vertices i.1 t) := by
  obtain ⟨ha, hb, hc⟩ := triangle_bounds hn h
  let a : Fin i.1 := ⟨t.1, ha⟩
  let b : Fin i.1 := ⟨t.2.1, hb⟩
  let c : Fin i.1 := ⟨t.2.2, hc⟩
  change (Graph i).IsNClique 3 (vertices i.1 (a.val, b.val, c.val))
  rw [vertices_eq]
  have hab := (graph_adj i a b).mpr h.1
  have hac := (graph_adj i a c).mpr h.2.1
  have hbc := (graph_adj i b c).mpr h.2.2
  refine ⟨?_, Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)

private theorem triangle_of_clique {i : EdgePartitionIntoTrianglesInstance} {s : Finset (Fin i.1)}
    (h : (Graph i).IsNClique 3 s) :
    ∃ t, vertices i.1 t = s ∧ TriangleOK i.2 t := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h.2
  refine ⟨(a.val, b.val, c.val), vertices_eq _ _ _, ?_⟩
  exact ⟨(graph_adj i a b).mp (h.1 (by simp) (by simp) hab),
    (graph_adj i a c).mp (h.1 (by simp) (by simp) hac),
    (graph_adj i b c).mp (h.1 (by simp) (by simp) hbc)⟩

private theorem separate_triangles {s t : Triple} (h : SeparateTriangles s t)
    (a b : ℕ) (hne : a ≠ b) (hs : Covers s a b) (ht : Covers t a b) : False := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨ha, hb⟩ := hs
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact hne rfl | exact h₁ ht | exact h₂ ht | exact h₃ ht |
      exact h₁ ht.symm | exact h₂ ht.symm | exact h₃ ht.symm

private theorem unique_cover {ts : List Triple} (ht : ts.Pairwise SeparateTriangles)
    {a b : ℕ} (hab : a ≠ b) {s t : Triple} (hs : s ∈ ts) (ht' : t ∈ ts)
    (hsa : Covers s a b) (hta : Covers t a b) : s = t := by
  induction ts with
  | nil => simp at hs
  | cons z zs ih =>
    obtain ⟨hz, hp⟩ := List.pairwise_cons.mp ht
    rcases List.mem_cons.mp hs with hsz | hsz <;> rcases List.mem_cons.mp ht' with htz | htz
    · exact hsz.trans htz.symm
    · subst s
      exact (separate_triangles (hz t htz) _ _ hab hsa hta).elim
    · subst t
      exact (separate_triangles (hz s hsz) _ _ hab hta hsa).elim
    · exact ih hp hsz htz

private theorem feasible_of_partition (i : EdgePartitionIntoTrianglesInstance)
    (hn : EndsOK i.1 i.2) {ts : List Triple} (h : Partition i.2 ts) :
    EdgePartitionIntoTrianglesFeasible i := by
  classical
  refine ⟨ts.toFinset.image (vertices i.1), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact vertices_clique i hn (h.1 _ (List.mem_toFinset.mp ht))
  · intro a b hab
    have hadj := (graph_adj i a b).mp hab
    obtain ⟨t, ht, hcov⟩ : ∃ t ∈ ts, Covers t a.val b.val := by
      rcases hadj.2 with h' | h'
      · exact h.2.1 _ h'
      · obtain ⟨t, ht, hcov⟩ := h.2.1 _ h'
        exact ⟨t, ht, hcov.symm⟩
    refine ⟨vertices i.1 t, ⟨Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩,
      mem_vertices.mpr hcov.1, mem_vertices.mpr hcov.2⟩, ?_⟩
    rintro s ⟨hs, hsa, hsb⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    congr 1
    exact unique_cover h.2.2 hadj.1 (List.mem_toFinset.mp hq) ht
      ⟨mem_vertices.mp hsa, mem_vertices.mp hsb⟩ hcov

private theorem short_partition (i : EdgePartitionIntoTrianglesInstance) (hn : EndsOK i.1 i.2)
    (hf : EdgePartitionIntoTrianglesFeasible i) :
    ∃ ts : List Triple, Partition i.2 ts ∧ ts.length ≤ i.2.length := by
  classical
  obtain ⟨T, hT, hcov⟩ := hf
  choose pick hp hq using (fun s : {s // s ∈ T} => triangle_of_clique (hT s.val s.property))
  have same_triangle (s t : {s // s ∈ T}) {a b : ℕ} (h : joins i.2 a b)
      (hs : Covers (pick s) a b) (ht : Covers (pick t) a b) : s = t := by
    obtain ⟨ha, hb⟩ := rawAdj_bounds hn h
    let u : Fin i.1 := ⟨a, ha⟩
    let v : Fin i.1 := ⟨b, hb⟩
    obtain ⟨z, -, hz⟩ := hcov u v ((graph_adj i u v).mpr h)
    have incl (s : {s // s ∈ T}) (hs : Covers (pick s) a b) :
        s.val ∈ T ∧ u ∈ s.val ∧ v ∈ s.val := by
      refine ⟨s.property, ?_⟩
      rw [← hp s]
      exact ⟨mem_vertices.mpr hs.1, mem_vertices.mpr hs.2⟩
    exact Subtype.ext ((hz _ (incl s hs)).trans (hz _ (incl t ht)).symm)
  refine ⟨T.attach.toList.map pick, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht
    exact hq s
  · intro e he
    obtain ⟨ha, hb, hab⟩ := hn e he
    let u : Fin i.1 := ⟨e.1, ha⟩
    let v : Fin i.1 := ⟨e.2, hb⟩
    obtain ⟨s, ⟨hs, hu, hv⟩, -⟩ :=
      hcov u v ((graph_adj i u v).mpr ⟨hab, Or.inl (by simpa using he)⟩)
    let a : {s // s ∈ T} := ⟨s, hs⟩
    refine ⟨pick a, List.mem_map.mpr ⟨a, by simp, rfl⟩, ?_⟩
    change u ∈ a.val at hu
    change v ∈ a.val at hv
    rw [← hp a] at hu hv
    exact ⟨mem_vertices.mp hu, mem_vertices.mp hv⟩
  · rw [List.pairwise_map]
    apply (Finset.nodup_toList T.attach).imp
    intro s t hne
    have exclusive {a b : ℕ} (h : joins i.2 a b) (hs : Covers (pick s) a b) :
        ¬ Covers (pick t) a b :=
      fun ht => hne (same_triangle s t h hs ht)
    exact ⟨exclusive (hq s).1 ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
      exclusive (hq s).2.1 ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩,
      exclusive (hq s).2.2 ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
  · simp only [List.length_map, Finset.length_toList, Finset.card_attach]
    let edge (s : {s // s ∈ T}) : Edge :=
      if ((pick s).1, (pick s).2.1) ∈ i.2 then ((pick s).1, (pick s).2.1)
      else ((pick s).2.1, (pick s).1)
    have emem (s : {s // s ∈ T}) : edge s ∈ i.2 := by
      have hs := (hq s).1.2
      unfold edge
      split
      · assumption
      · exact hs.resolve_left ‹_›
    have ecov (s : {s // s ∈ T}) : Covers (pick s) (edge s).1 (edge s).2 := by
      unfold edge
      split
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    have hcard : T.attach.card ≤ i.2.toFinset.card := by
      apply Finset.card_le_card_of_injOn edge
      · exact fun s _ => List.mem_toFinset.mpr (emem s)
      · intro s _ t _ he
        have hne := (hn _ (emem s)).2.2
        have ha : joins i.2 (edge s).1 (edge s).2 :=
          ⟨hne, Or.inl (by simpa using emem s)⟩
        exact same_triangle s t ha (ecov s) (by rw [he]; exact ecov t)
    simpa using hcard.trans (List.toFinset_card_le i.2)

/-- **EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem edgePartitionIntoTrianglesK4Free_mem_NP :
    edgePartitionIntoTrianglesK4FreeDec ∈ Cslib.Complexity.NP
    := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable EdgePartitionIntoTrianglesInstance :=
    polyDecodable_prod hn (polyDecodable_list hp)
  have hc : PolyDecodable (List Triple) := polyDecodable_list (polyDecodable_prod hn hp)
  have ends (i : EdgePartitionIntoTrianglesInstance) (h : EdgePartitionIntoTriangles.WellFormed i) :
      EndsOK i.1 i.2 := fun e he => ⟨(h.2 e he).1, (h.2 e he).2.1, (h.2 e he).2.2.1⟩
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ EdgePartitionIntoTrianglesFeasible i)
    (check := fun i ts => EdgePartitionIntoTriangles.WellFormed i ∧ NoCrossClique i.2 ∧
      Partition i.2 ts) hi hc (Polynomial.C 15 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checks_partition (fun i ts h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := EdgePartitionIntoTrianglesInstance) x <;>
      simp [edgePartitionIntoTrianglesK4FreeDec, hx]
  · have he := ends i h.1
    exact ⟨⟨h.1, (noCrossClique_iff i he).mp h.2.1⟩, feasible_of_partition i he h.2.2⟩
  · have he := ends i h.1.1
    obtain ⟨ts, ht, hl⟩ := short_partition i he h.2
    refine ⟨ts, ⟨h.1.1, (noCrossClique_iff i he).mpr h.1.2, ht⟩, ?_⟩
    have hle := hl.trans (decoded_snd_list_length_le (a := i.1) (bs := i.2) hx)
    have hm : i.1.size ≤ x.length + 1 := by
      obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
      have hb := length_normalizeNat_le p
      rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
        Option.some.inj hp] at hb
      simp only [List.length_append, length_delimit]
      omega
    have hentry (t) (hmem : t ∈ ts) : (bitEncode t).length ≤ 5 * (x.length + 1) + 2 := by
      obtain ⟨ha, hb, hc⟩ := triangle_bounds he (ht.1 t hmem)
      have := Nat.size_le_size ha.le
      have := Nat.size_le_size hb.le
      have := Nat.size_le_size hc.le
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    refine (length_bitEncode_list_le hentry).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [pow_two, ← mul_assoc, mul_comm (15 * _)]
    exact Nat.mul_le_mul (hle.trans (Nat.le_succ _)) (by omega)

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free
