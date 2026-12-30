/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP

`partitionIntoCliquesLineGraphTriangleFree_mem_NP`: PARTITION INTO CLIQUES restricted to line
graphs of triangle-free graphs belongs to NP.

A certificate for an instance `(n, E, K)` is a list `R` of records `(v, ℓ, a, b)`, each giving a
vertex `v`, the label `ℓ` of the clique of `v` and an edge `{a, b}` of a root graph `H` with
`G ≅ L(H)`. The check asks that the instance is well-formed, that `R` has at most `2 |E|` records,
that their vertices are distinct, below `n` and cover every endpoint of an edge, that `ℓ < n`,
`a, b < 2 n` and `a ≠ b`, that two records of distinct vertices name distinct edges of `H`, share an
endpoint of `H` exactly when their vertices are adjacent, and are adjacent when they carry the same
label, that no three records name the three edges of a triangle of `H`, and that `n` plus the number
of distinct labels is at most `K + |R|`. The vertices outside `R` are isolated; each of them forms
its own clique and becomes an isolated edge of `H`, which lies on no triangle, so the labelled
cliques and the `n - |R|` singletons give at most `K` cliques. Vertex numbers, labels and endpoints
of `H` are compared, never enumerated, and a yes-instance of encoded length `N` has an accepted
certificate of encoded length at most `7 N (N + 3)`, although `n` can be exponential in `N`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph WellFormed
  PartitionIntoCliquesFeasible)

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod
  length_le_length_bitEncode)

section Helpers

/-! ### The check on decoded instances -/

/-- A record `(v, ℓ, a, b)`: a vertex, the label of its clique and its edge `{a, b}` of `H`. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- The vertices `u` and `v` are joined by an edge of `E`, in either orientation. -/
private abbrev AdjIn (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- The edges of `H` named by the records, in both orientations. -/
private abbrev darts (R : List Rec) : List (ℕ × ℕ) :=
  R.flatMap fun r => [(r.2.2.1, r.2.2.2), (r.2.2.2, r.2.2.1)]

/-- Two records name distinct edges of `H`, which share an endpoint exactly when their vertices are
adjacent, and their vertices are adjacent when they carry the same label. -/
private abbrev Compatible (E : List (ℕ × ℕ)) (r s : Rec) : Prop :=
  s(r.2.2.1, r.2.2.2) ≠ s(s.2.2.1, s.2.2.2) ∧
    (AdjIn E r.1 s.1 ↔ r.2.2.1 = s.2.2.1 ∨ r.2.2.1 = s.2.2.2 ∨ r.2.2.2 = s.2.2.1 ∨
      r.2.2.2 = s.2.2.2) ∧ (r.2.1 = s.2.1 → AdjIn E r.1 s.1)

/-- The check of a list of records against a decoded instance, as described above. -/
private abbrev Valid (i : PartitionIntoCliquesInstance) (R : List Rec) : Prop :=
  WellFormed i ∧ R.length ≤ 2 * i.2.1.length ∧
    i.1 + (R.map fun r => r.2.1).dedup.length ≤ i.2.2 + R.length ∧ (R.map Prod.fst).Nodup ∧
    (∀ r ∈ R, r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.1 < 2 * i.1 ∧ r.2.2.2 < 2 * i.1 ∧
      r.2.2.1 ≠ r.2.2.2) ∧
    (∀ e ∈ i.2.1, (∃ r ∈ R, r.1 = e.1) ∧ ∃ r ∈ R, r.1 = e.2) ∧
    (∀ r ∈ R, ∀ s ∈ R, r.1 = s.1 ∨ Compatible i.2.1 r s) ∧
    ∀ p ∈ darts R, ∀ q ∈ darts R, p.1 = q.1 → (p.2, q.2) ∉ darts R

private theorem graph_adj {n K : ℕ} {E : List (ℕ × ℕ)} {v w : Fin n} :
    (Graph (n, E, K)).Adj v w ↔ v ≠ w ∧ AdjIn E v w := SimpleGraph.fromRel_adj _ _ _

/-- **Soundness.** An instance with a valid list of records is well-formed, its graph is the line
graph of a triangle-free graph, and it has a partition into at most `K` cliques. -/
private theorem valid_sound {i : PartitionIntoCliquesInstance} {R : List Rec} (h : Valid i R) :
    LineGraphWellFormed i ∧ PartitionIntoCliquesFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hwf, -, hcount, hnd, hone, hcov, hpair, htri⟩ := h
  dsimp only at hcount hone hcov hpair
  have cov {u v : ℕ} (h : AdjIn E u v) : (∃ r ∈ R, r.1 = u) ∧ ∃ r ∈ R, r.1 = v :=
    h.elim (hcov _) fun h => (hcov _ h).symm
  have total (v : Fin n) : ∃ r : Rec, r.1 = v ∧ (r ∈ R ∨ (¬∃ s ∈ R, s.1 = v) ∧
      r.2.1 = n + v ∧ r.2.2.1 = 2 * n + 2 * v ∧ r.2.2.2 = 2 * n + 2 * v + 1) := by
    by_cases h : ∃ r ∈ R, r.1 = v
    · exact h.imp fun r hr => ⟨hr.2, .inl hr.1⟩
    · exact ⟨(v, _, _, _), rfl, .inr ⟨h, rfl, rfl, rfl⟩⟩
  choose ρ hv hρ using total
  have compat (v w : Fin n) (hvw : v ≠ w) : Compatible E (ρ v) (ρ w) := by
    have hne := Fin.val_ne_of_ne hvw
    by_cases h : ρ v ∈ R ∧ ρ w ∈ R
    · exact (hpair _ h.1 _ h.2).resolve_left (by rwa [hv, hv])
    have hadj : ¬AdjIn E (ρ v).1 (ρ w).1 := fun a => by
      have := cov a
      rw [hv, hv] at this
      exact h ⟨(hρ v).resolve_right fun h => h.1 this.1, (hρ w).resolve_right fun h => h.1 this.2⟩
    simp only [Compatible, hadj, ne_eq, Sym2.eq_iff, false_iff, imp_false]
    rcases hρ v with h₁ | ⟨-, h₁⟩ <;> rcases hρ w with h₂ | ⟨-, h₂⟩
    · exact absurd ⟨h₁, h₂⟩ h
    · have := hone _ h₁
      omega
    · have := hone _ h₂
      omega
    · omega
  have bound (v : Fin n) : (ρ v).2.2.1 < 4 * n ∧ (ρ v).2.2.2 < 4 * n ∧
      (ρ v).2.2.1 ≠ (ρ v).2.2.2 := by
    rcases hρ v with h | ⟨-, h⟩
    · have := hone _ h
      omega
    · omega
  let e (v : Fin n) : Sym2 (Fin (4 * n)) := s(⟨_, (bound v).1⟩, ⟨_, (bound v).2.1⟩)
  have inj : Function.Injective e := fun v w h => by
    by_contra hvw
    exact (compat v w hvw).1 (congrArg (Sym2.map Fin.val) h)
  have key {x y : Fin (4 * n)} (h : (SimpleGraph.fromEdgeSet (Set.range e)).Adj x y) :
      ((x : ℕ), (y : ℕ)) ∈ darts R ∧ (x : ℕ) < 2 * n ∧ (y : ℕ) < 2 * n ∨
        ∃ t, (x : ℕ) = 2 * n + 2 * t ∧ (y : ℕ) = 2 * n + 2 * t + 1 ∨
          (y : ℕ) = 2 * n + 2 * t ∧ (x : ℕ) = 2 * n + 2 * t + 1 := by
    obtain ⟨⟨v, h⟩, -⟩ := h
    have h' : s((ρ v).2.2.1, (ρ v).2.2.2) = s((x : ℕ), (y : ℕ)) := congrArg (Sym2.map Fin.val) h
    rw [Sym2.eq_iff] at h'
    rcases hρ v with h | ⟨-, h⟩
    · have := hone _ h
      refine .inl ⟨List.mem_flatMap.2 ⟨_, h, ?_⟩, by omega, by omega⟩
      rcases h' with h' | h' <;> simp [h'.1, h'.2]
    · exact .inr ⟨v, by omega⟩
  refine ⟨⟨hwf, 4 * n, .fromEdgeSet (Set.range e), fun s hs => ?_, ⟨(Equiv.ofInjective e inj).trans
    (Set.equivOfEq ?_), fun {v w} => ?_⟩⟩, ?_⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    rcases key hxy with a | ⟨t, a⟩ <;> rcases key hxz with b | ⟨u, b⟩ <;>
      rcases key hyz with c | ⟨w, c⟩
    · exact htri _ a.1 _ b.1 rfl c.1
    all_goals omega
  · rw [SimpleGraph.edgeSet_fromEdgeSet, eq_comm, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ h
    exact (bound v).2.2 (congrArg Fin.val h)
  · rw [SimpleGraph.lineGraph_adj_iff_exists, graph_adj, Ne, Equiv.apply_eq_iff_eq]
    refine and_congr_right fun hvw => ?_
    rw [← hv v, ← hv w, (compat v w hvw).2.1]
    simp [e, Fin.ext_iff, or_and_right, exists_or, or_assoc, Fin.exists_iff, bound]
  · let I := Finset.univ.image fun v => (ρ v).2.1
    have hsub : (R.map Prod.fst).toFinset ⊆ Finset.range n := fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact Finset.mem_range.2 (hone r hr).1
    have hI : I ⊆ (R.map fun r => r.2.1).toFinset ∪
        (Finset.range n \ (R.map Prod.fst).toFinset).image (n + ·) := fun x hx => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rcases hρ v with h | ⟨h, h', -⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, by simpa using h, h'.symm⟩)
    have h₁ := (Finset.card_le_card hI).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
    have h₂ := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub, List.card_toFinset] at h₁
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at h₁ h₂
    refine ⟨I.card, show _ ≤ K by omega,
      fun v => I.equivFin ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
      fun j v hv' w hw' hvw => graph_adj.2 ⟨hvw, ?_⟩⟩
    rw [← hv v, ← hv w]
    exact (compat v w hvw).2.2 (by simpa using hv'.trans hw'.symm)

/-- **Completeness.** A well-formed instance whose graph is the line graph of a triangle-free graph
and has a partition into at most `K` cliques has a valid list of records. -/
private theorem valid_complete {i : PartitionIntoCliquesInstance} (hw : LineGraphWellFormed i)
    (hf : PartitionIntoCliquesFeasible i) : ∃ R, Valid i R := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hwf, k, H, htri, ⟨φ⟩⟩ := hw
  obtain ⟨k₀, hk₀, col, hcol⟩ := hf
  have hsame {v w : Fin n} (hvw : v ≠ w) (h : col v = col w) : (Graph (n, E, K)).Adj v w :=
    hcol (col v) rfl h.symm hvw
  choose pr hpr using fun v => Quot.exists_rep (φ v : Sym2 (Fin k))
  have hpr' (v : Fin n) : (φ v : Sym2 (Fin k)) = s((pr v).1, (pr v).2) := (hpr v).symm
  have hadj (v : Fin n) : H.Adj (pr v).1 (pr v).2 := by
    have := (φ v).2
    rwa [hpr' v] at this
  let U : List (Fin k) := (List.finRange n).flatMap fun v => [(pr v).1, (pr v).2]
  have hU (v : Fin n) : (pr v).1 ∈ U ∧ (pr v).2 ∈ U :=
    ⟨List.mem_flatMap.2 ⟨v, by simp⟩, List.mem_flatMap.2 ⟨v, by simp⟩⟩
  have lt {x : Fin k} (hx : x ∈ U) : U.idxOf x < 2 * n :=
    (List.idxOf_lt_length_of_mem hx).trans_eq (by simp [U, mul_comm])
  have inj {x y : Fin k} (hx : x ∈ U) : U.idxOf x = U.idxOf y ↔ x = y := List.idxOf_inj hx
  let V := (List.finRange n).filter fun v : Fin n => (v : ℕ) ∈ E.flatMap fun e => [e.1, e.2]
  have hVnd : V.Nodup := (List.nodup_finRange n).filter _
  have hV {v : Fin n} : v ∈ V ↔ ∃ e ∈ E, (v : ℕ) = e.1 ∨ (v : ℕ) = e.2 := by simp [V]
  let rc (v : Fin n) : Rec := (v, col v, U.idxOf (pr v).1, U.idxOf (pr v).2)
  refine ⟨V.map rc, hwf, ?_, ?_, ?_, ?_, fun e he => ?_, ?_, ?_⟩
  · have := (List.subperm_of_subset (hVnd.map Fin.val_injective) fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact of_decide_eq_true (List.mem_filter.1 hv).2).length_le
    simpa [mul_comm] using this
  · have hiso {v w : Fin n} (hv : v ∉ V) (h : col v = col w) : v = w := by
      by_contra hvw
      exact hv (hV.2 ((graph_adj.1 (hsame hvw h)).2.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)))
    have h₁ := Finset.card_image_of_injOn (s := V.toFinsetᶜ) (f := col) fun v hv w _ h =>
      hiso (by simpa using hv) h
    have h₂ : Disjoint (V.toFinset.image col) (V.toFinsetᶜ.image col) := by
      simp only [Finset.disjoint_left, Finset.mem_image, List.mem_toFinset, Finset.mem_compl]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      exact hw (hiso hw h ▸ hv)
    have h₃ := (Finset.card_union_of_disjoint h₂).symm.trans_le (Finset.card_le_univ _)
    rw [h₁, Finset.card_compl, List.toFinset_card_of_nodup hVnd, Fintype.card_fin,
      Fintype.card_fin] at h₃
    have h₄ : ((V.map rc).map fun r => r.2.1).dedup.length = (V.toFinset.image col).card := by
      rw [← List.card_toFinset, ← Finset.card_image_of_injective _ Fin.val_injective]
      congr 1
      ext
      simp [rc]
    rw [h₄, List.length_map]
    omega
  · rw [List.map_map]
    exact hVnd.map Fin.val_injective
  · simp only [List.forall_mem_map]
    exact fun v _ => ⟨v.2, (col v).2.trans_le (hk₀.trans hwf.2.2), lt (hU v).1, lt (hU v).2,
      fun h => (hadj v).ne ((inj (hU v).1).1 h)⟩
  · have h := hwf.1.2 e he
    exact ⟨⟨_, List.mem_map_of_mem (hV.2 ⟨e, he, .inl (Fin.val_mk h.1)⟩), rfl⟩,
      ⟨_, List.mem_map_of_mem (hV.2 ⟨e, he, .inr (Fin.val_mk h.2.1)⟩), rfl⟩⟩
  · simp only [List.forall_mem_map]
    intro v _ w _
    refine (em (v = w)).imp (congrArg Fin.val) fun hvw => ⟨?_, ?_, fun h =>
      (graph_adj.1 (hsame hvw (Fin.ext h))).2⟩
    · rw [Ne, Sym2.eq_iff]
      simp only [rc, inj (hU v).1, inj (hU v).2]
      rw [← Sym2.eq_iff, ← hpr', ← hpr']
      exact fun h => hvw (φ.injective (Subtype.ext h))
    · have h : AdjIn E v w ↔ (Graph (n, E, K)).Adj v w := by simp [graph_adj, hvw]
      rw [h, ← φ.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, hpr', hpr']
      simp [rc, inj (hU v).1, inj (hU v).2, φ.injective.ne hvw, or_and_right, exists_or, or_assoc]
  · have key {p : ℕ × ℕ} (hp : p ∈ darts (V.map rc)) :
        ∃ x ∈ U, ∃ y ∈ U, H.Adj x y ∧ p = (U.idxOf x, U.idxOf y) := by
      obtain ⟨_, hr, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hr
      rcases List.mem_pair.1 hp with hp | hp
      · exact ⟨_, (hU v).1, _, (hU v).2, hadj v, hp⟩
      · exact ⟨_, (hU v).2, _, (hU v).1, (hadj v).symm, hp⟩
    intro p hp q hq hpq hr
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := key hp
    obtain ⟨x', -, z, hz, hxz, rfl⟩ := key hq
    obtain ⟨y', -, z', -, hyz, h⟩ := key hr
    rw [Prod.mk.injEq, inj hy, inj hz] at h
    obtain rfl := (inj hx).1 hpq
    obtain ⟨rfl, rfl⟩ := h
    exact htri {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)

open Classical in
attribute [local fun_prop] PolyRaw.le in
/-- The check of a list of records against an instance is raw polynomial-time. -/
private theorem polyRaw_valid :
    PolyRaw fun z : PartitionIntoCliquesInstance × List Rec => decide (Valid z.1 z.2) := by
  simp only [Valid, Compatible, WellFormed, ← List.dedup_eq_self, Sym2.eq_iff, ne_eq,
    Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-- A valid list of records for an instance of encoded length `N` has an encoding of length at most
`7 N (N + 3)`. -/
private theorem length_valid_le {i : PartitionIntoCliquesInstance} {R : List Rec} (h : Valid i R) :
    (bitEncode R).length ≤ 7 * (bitEncode i).length * ((bitEncode i).length + 3) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hlen, -, -, hone, -⟩ := h
  have hsize {x : ℕ} (h : x < 2 * n) : x.size ≤ n.size + 1 :=
    Nat.size_le.2 (by have := Nat.lt_size_self n; omega)
  have hE := length_le_length_bitEncode E
  have h := length_bitEncode_list_le (l := R) (m := 7 * n.size + 10) fun r hr => by
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hone r hr
    have h₁ := hsize (x := r.1) (by omega)
    have h₂ := hsize (x := r.2.1) (by omega)
    have h₃ := hsize h₃
    have h₄ := hsize h₄
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hlen ⊢
  nlinarith

end Helpers

/-- **PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesLineGraphTriangleFree_mem_NP :
    partitionIntoCliquesLineGraphTriangleFreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cp)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp)))
    (P := fun i => LineGraphWellFormed i ∧ PartitionIntoCliquesFeasible i) (fun x => ?_)
    polyRaw_valid (fun _ _ h => valid_sound (of_decide_eq_true h))
    (Polynomial.C 7 * Polynomial.X * (Polynomial.X + 3)) fun i hi => ?_
  · unfold partitionIntoCliquesLineGraphTriangleFreeDec
    cases bitDecode (α := PartitionIntoCliquesInstance) x <;> simp
  · obtain ⟨R, h⟩ := valid_complete hi.1 hi.2
    exact ⟨R, decide_eq_true h, by simpa using length_valid_le h⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
